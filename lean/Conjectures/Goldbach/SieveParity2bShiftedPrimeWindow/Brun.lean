import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Divisors

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

set_option maxHeartbeats 4000000 in
lemma elem_symm_le_pow_div_fact {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (m : ℕ) :
    (∑ D ∈ P.powersetCard m, ∏ x ∈ D, f x) ≤ (∑ x ∈ P, f x) ^ m / (m.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hE : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext D; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩; simp at hc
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
        rw [Finset.disjoint_left]; intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a E))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · have himg : (∑ E ∈ s.powersetCard k, ∏ x ∈ insert a E, f x) =
            f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro E hE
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
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hpair2
            (f := fun m => S ^ m * f a ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
            (fun i _ _ => by positivity)
          rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle2
          have hch1 : (k + 1).choose k = k + 1 := by rw [Nat.choose_symm_add]; simp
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
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        calc
          (∑ D ∈ s.powersetCard (k + 1), ∏ x ∈ D, f x) + f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x
              ≤ S ^ (k + 1) / ((k + 1).factorial : ℝ) + f a * (S ^ k / (k.factorial : ℝ)) := by
                linarith [mul_le_mul_of_nonneg_left hih2 hfa]
          _ = (S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k) / ((k + 1).factorial : ℝ) := by
                rw [hfac]; field_simp [hkfac_pos.ne', (show (k + 1 : ℝ) ≠ 0 by positivity)]
          _ ≤ (f a + S) ^ (k + 1) / ((k + 1).factorial : ℝ) := div_le_div_of_nonneg_right hbinom hfac_pos.le
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha1 : a ∉ E₁ := fun h => ha ((Finset.mem_powersetCard.mp hE₁).1 h)
        have ha2 : a ∉ E₂ := fun h => ha ((Finset.mem_powersetCard.mp hE₂).1 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

set_option maxHeartbeats 4000000 in
lemma prod_one_sub_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 - f x)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (∏ x ∈ D, f x) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, (-1 : ℝ) ^ (insert a D).card * ∏ x ∈ insert a D, f x) =
            -f a * ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD, pow_succ]; ring
        rw [himg]; ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]; intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

set_option maxHeartbeats 4000000 in
lemma count_Ioo_mod_approx (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hupper : ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
    have hinj : Set.InjOn (fun n => n / d) (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxr : x % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyr : y % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      calc x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
        _ = d * (y / d) + y % d := by rw [hxy, hxr, hyr]
        _ = y := Nat.div_add_mod y d
    have hmap : Set.MapsTo (fun n => n / d)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) ((Finset.range (X / d + 1)) : Set ℕ) := by
      intro x hx
      have hxlt : x < X := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxlt.le)))
    simpa using Finset.card_le_card_of_injOn (fun n => n / d) hmap hinj
  have hlower : X / d - 1 ≤ ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card := by
    have hinj : Set.InjOn (fun q => (q + 1) * d + r) ((Finset.range (X / d - 1)) : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have h1 : (x + 1) * d = (y + 1) * d := Nat.add_right_cancel hxy
      have h2 := Nat.eq_of_mul_eq_mul_right hd h1; omega
    have hmap : Set.MapsTo (fun q => (q + 1) * d + r) ((Finset.range (X / d - 1)) : Set ℕ)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro q hq
      have hqlt : q < X / d - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hltX : (q + 1) * d + r < X := by
        have h1 : (q + 2) * d ≤ (X / d) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (X / d) * d ≤ X := Nat.div_mul_le_self X d; nlinarith
      have hpos : 0 < (q + 1) * d + r := by nlinarith
      have hmod : ((q + 1) * d + r) % d = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hltX⟩, hmod⟩)
    simpa using Finset.card_le_card_of_injOn (fun q => (q + 1) * d + r) hmap hinj
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_ge : (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := by
    have hlt : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d; have := Nat.mod_lt X hd; nlinarith
    have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith
  have hupperR : (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hupper
  have hlowerR : ((X / d : ℕ) : ℝ) - 1 ≤ (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) := by
    by_cases h0 : X / d = 0
    · rw [h0]; simp; linarith
    · have : ((X / d - 1 : ℕ) : ℝ) = ((X / d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
      rw [← this]; exact_mod_cast hlower
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
lemma unique_affine_bad_residue_general (H a q : ℕ) (hq : Nat.Prime q) (ha : ¬ q ∣ a) :
    ∃ r₀ : ℕ, r₀ < q ∧ (¬ q ∣ H → r₀ ≠ 0) ∧ ∀ m : ℕ, (a * m) % q = H % q ↔ m % q = r₀ := by
  have : Fact q.Prime := ⟨hq⟩
  have haZ : (a : ZMod q) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a q).mp h)
  let z : ZMod q := (a : ZMod q)⁻¹ * (H : ZMod q)
  refine ⟨z.val, ZMod.val_lt z, ?_, ?_⟩
  · intro hH h0
    have hHZ : (H : ZMod q) ≠ 0 := fun h => hH ((ZMod.natCast_eq_zero_iff H q).mp h)
    exact mul_ne_zero (inv_ne_zero haZ) hHZ ((ZMod.val_eq_zero z).mp h0)
  · intro m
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
      calc (m : ZMod q) = (a : ZMod q)⁻¹ * ((a : ZMod q) * (m : ZMod q)) := by
              rw [← mul_assoc, inv_mul_cancel₀ haZ, one_mul]
        _ = (a : ZMod q)⁻¹ * (H : ZMod q) := by rw [h]
    · intro h; rw [h]; dsimp only [z]; rw [← mul_assoc, mul_inv_cancel₀ haZ, one_mul]

set_option maxHeartbeats 4000000 in
lemma bad_residues_card_affine_symm (H a : ℕ) (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let d := ∏ q ∈ D, q
    ((Finset.range d).filter
      (fun m => ∀ q ∈ D, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))).card =
      ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true, Finset.filter_true, Finset.card_range]
  | @insert p s hp ih =>
    intro d
    have hp_cond := hD p (Finset.mem_insert_self p s)
    have hs_cond : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H) :=
      fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have ihs := ih hs_cond
    dsimp only at ihs
    set ds := ∏ q ∈ s, q
    have hd_eq : d = p * ds := Finset.prod_insert hp
    have hcop : Nat.Coprime p ds :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_cond.1 (hs_cond q hq).1).mpr (fun heq => hp (heq ▸ hq))
    have hds_pos : 0 < ds := Finset.prod_pos (fun q hq => (hs_cond q hq).1.pos)
    have hp_pos : 0 < p := hp_cond.1.pos
    let S_p : Finset ℕ := (Finset.range p).filter (fun r => (a * r) % p = H % p ∨ (p ∈ P₂ ∧ r = 0))
    have hSp_card : S_p.card = if p ∈ P₂ then 2 else 1 := by
      obtain ⟨r₀, hr0_lt, hr0_ne_of, hr0_iff⟩ := unique_affine_bad_residue_general H a p hp_cond.1 hp_cond.2.1
      by_cases hp2 : p ∈ P₂
      · have hr0_ne : r₀ ≠ 0 := hr0_ne_of (hp_cond.2.2 hp2)
        have hSp_eq : S_p = {r₀, 0} := by
          ext r
          simp only [S_p, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, hp2, true_and]
          constructor
          · rintro ⟨hr_lt, haff | rfl⟩
            · left; have := (hr0_iff r).mp haff; rwa [Nat.mod_eq_of_lt hr_lt] at this
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨hr0_lt, Or.inl ((hr0_iff _).mpr (Nat.mod_eq_of_lt hr0_lt))⟩
            · exact ⟨hp_pos, Or.inr rfl⟩
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_pair hr0_ne]
      · have hSp_eq : S_p = {r₀} := by
          ext r
          simp only [S_p, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hp2, false_and, or_false]
          constructor
          · rintro ⟨hr_lt, haff⟩
            have := (hr0_iff r).mp haff; rwa [Nat.mod_eq_of_lt hr_lt] at this
          · rintro rfl; exact ⟨hr0_lt, (hr0_iff _).mpr (Nat.mod_eq_of_lt hr0_lt)⟩
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_singleton]
    let S_s : Finset ℕ :=
      (Finset.range ds).filter (fun b => ∀ q ∈ s, (a * b) % q = H % q ∨ (q ∈ P₂ ∧ b % q = 0))
    have hbij : ((Finset.range d).filter
        (fun m => ∀ q ∈ insert p s, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))).card =
        (S_p ×ˢ S_s).card := by
      refine Finset.card_bij (fun m _ => (m % p, m % ds)) ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hcp := hcond p (Finset.mem_insert_self p s)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hp_pos), ?_⟩
          rcases hcp with haff | ⟨hp2, h0⟩
          · left; rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          · right; exact ⟨hp2, h0⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hds_pos), ?_⟩
          intro q hq
          have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hq
          rw [Nat.mod_mod_of_dvd m hqdvd]
          rcases hcond q (Finset.mem_insert_of_mem hq) with haff | ⟨hq2, h0⟩
          · left; rw [Nat.mul_mod, Nat.mod_mod_of_dvd m hqdvd, ← Nat.mul_mod]; exact haff
          · right; exact ⟨hq2, h0⟩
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
        · have hlt_d : m % (p * ds) < d := by rw [hd_eq]; exact Nat.mod_lt m (Nat.mul_pos hp_pos hds_pos)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, ?_⟩
          intro q hq
          have hmp : m % p = r := by
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          have hmds : m % ds = b := by
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · rw [Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp]
            rcases hr_cond with haff | ⟨hp2, h0⟩
            · left
              have hr_mod : r % q = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)
              rw [Nat.mul_mod, Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp, ← hr_mod, ← Nat.mul_mod]
              exact haff
            · right; exact ⟨hp2, h0⟩
          · have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hqs
            have hmmod : (m % (p * ds)) % q = b % q := by
              rw [Nat.mod_mod_of_dvd m (dvd_mul_of_dvd_right hqdvd p), ← Nat.mod_mod_of_dvd m hqdvd, hmds]
            rw [hmmod]
            rcases hb_cond q hqs with haff | ⟨hq2, h0⟩
            · left; rw [Nat.mul_mod, hmmod, ← Nat.mul_mod]; exact haff
            · right; exact ⟨hq2, h0⟩
        · ext
          · dsimp only; rw [Nat.mod_mod_of_dvd m (dvd_mul_right p ds)]
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          · dsimp only; rw [Nat.mod_mod_of_dvd m (dvd_mul_left ds p)]
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
    rw [hbij, Finset.card_product, hSp_card, ihs, Finset.prod_insert hp]

set_option maxHeartbeats 4000000 in
lemma count_divisible_approx_affine_symm (X H a : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H) (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    |(((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ) -
      (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ))| ≤ 2 * (∏ q ∈ D, ν q) := by
  intro ν
  set d := ∏ q ∈ D, q
  have hd_pos : 0 < d := Finset.prod_pos (fun q hq => (hD q hq).1.pos)
  let bad := (Finset.range d).filter
    (fun m => ∀ q ∈ D, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))
  have hbad_card : bad.card = ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) :=
    bad_residues_card_affine_symm H a P₂ D hD
  have hiff : ∀ m ∈ Finset.Ioo 0 X,
      (∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)) ↔ m % d ∈ bad := by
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
      · intro hdiv; obtain ⟨k, hk⟩ := hdiv; rw [hEq, hk, Nat.add_mul_mod_self_left]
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
      · left; exact hsub_iff.mp h1
      · right; exact ⟨hq2, Nat.mod_eq_zero_of_dvd h2⟩
    · rintro (h1 | ⟨hq2, h2⟩)
      · left; exact hsub_iff.mpr h1
      · right; exact ⟨hq2, Nat.dvd_of_mod_eq_zero h2⟩
  have hpart : ((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card =
      ∑ r ∈ bad, ((Finset.Ioo 0 X).filter (fun m => m % d = r)).card := by
    rw [Finset.filter_congr hiff]
    have hbi : (Finset.Ioo 0 X).filter (fun m => m % d ∈ bad) =
        bad.biUnion (fun r => (Finset.Ioo 0 X).filter (fun m => m % d = r)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion]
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
    apply Finset.prod_congr rfl; intro q _; dsimp only [ν]; split_ifs <;> norm_num
  have hprod_eq : (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ)) = ∑ _r ∈ bad, (X : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hbad_cast, Finset.prod_div_distrib, Nat.cast_prod]; ring
  rw [hpart, Nat.cast_sum, hprod_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ bad, ((((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
        ≤ ∑ r ∈ bad, |(((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ bad, (2 : ℝ) :=
          Finset.sum_le_sum fun r hr => count_Ioo_mod_approx X d r hd_pos
            (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = 2 * (∏ q ∈ D, ν q) := by rw [Finset.sum_const, nsmul_eq_mul, hbad_cast]; ring

/- For fixed a, sieve H - a * m at all primes in Q₁ and m at primes in Q₁ ∩ P₂.
On the intersection q does not divide H, so the two forbidden residues are distinct. -/
set_option maxHeartbeats 4000000 in
lemma brun_pure_sieve_affine_symm (X H a r : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H) (Q₁ P₂ : Finset ℕ)
    (hQ : ∀ q ∈ Q₁, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    let Λ : ℝ := ∑ q ∈ Q₁, ν q / (q : ℝ)
    (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ) ≤
      (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
  intro ν Λ
  let badQ := fun m => Q₁.filter (fun q => q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))
  have h1 : (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ) =
      ∑ m ∈ Finset.Ioo 0 X, if badQ m = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    apply Finset.filter_congr; intro m _; simp [badQ, Finset.filter_eq_empty_iff]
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
            (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ) := by
    trans (∑ m ∈ Finset.Ioo 0 X, ∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m) then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D; simp only [badQ, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun q hq => (Finset.mem_filter.mp (hsub hq)).1, hcard⟩,
          fun q hq => (Finset.mem_filter.mp (hsub hq)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
        exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩, hcard⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro D _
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
            (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ)) ≤
      (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
      2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro D hDmem
    have hDsub : D ⊆ Q₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDc := count_divisible_approx_affine_symm X H a hX P₂ D (fun q hq => hQ q (hDsub hq))
    have hnu_le : (∏ q ∈ D, ν q) ≤ (2 : ℝ) ^ D.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun q _ => by dsimp only [ν]; split_ifs <;> norm_num) ?_
      intro q _; dsimp only [ν]; split_ifs <;> norm_num
    have hdiff := abs_le.mp hDc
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
        ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hgt⟩; exact ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩
        · rintro ⟨j, ⟨hj1, _⟩, hsub, hcard⟩; exact ⟨hsub, by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ioc (2 * r) Q₁.card : Set ℕ) (fun j => Q₁.powersetCard j) := by
        intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
        intro D hDi hDj
        exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
      calc
        -(∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q))
            ≤ |∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| :=
              neg_le_abs _
        _ ≤ ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), |(-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ q ∈ D, f q := by
              apply Finset.sum_congr rfl; intro D hD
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
      · have : (2 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq2; linarith
      · have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hstep : (∏ q ∈ Q₁, (1 - f q)) ≤ ∏ q ∈ Q₁, Real.exp (-f q) := by
      refine Finset.prod_le_prod₀ hnn ?_
      intro q _; have := Real.add_one_le_exp (-f q); linarith
    rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hstep
  have herr_sum : (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j := by
    have hset : Q₁.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => Q₁.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩; exact ⟨D.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => Q₁.powersetCard j) := by
      intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum; intro j _
    have hin : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) =
        ((Q₁.card.choose j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
      have hc : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) = ∑ _D ∈ Q₁.powersetCard j, (2 : ℝ) ^ j :=
        Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_powersetCard.mp hD).2]
      rw [hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hin, mul_pow, mul_comm ((2 : ℝ) ^ j)]
    have hch : (Q₁.card.choose j : ℝ) ≤ (Q₁.card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow Q₁.card j
    exact mul_le_mul_of_nonneg_right hch (by positivity)
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  calc
    (((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ)
        ≤ (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
          2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
            rw [h1]; exact (h2.trans_eq hswap).trans happrox
    _ ≤ (X : ℝ) * ((∏ q ∈ Q₁, (1 - f q)) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hmain_split hX_nn, herr_sum]
    _ ≤ (X : ℝ) * (Real.exp (-Λ) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hprod_le_exp hX_nn]
    _ = (X : ℝ) * Real.exp (-Λ) +
          (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by ring

noncomputable def wExp (m : ℕ) : ℝ :=
  ∏ q ∈ m.primeFactors, Real.exp ((1 : ℝ) / (q : ℝ))

set_option maxHeartbeats 4000000 in
lemma wExp_pos (m : ℕ) : 0 < wExp m :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

set_option maxHeartbeats 4000000 in
lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/- A hit records a prime divisor in a dyadic interval for the logarithm of p.
The intervals are open on the left and closed on the right so adjacent blocks are disjoint. -/
noncomputable def hitBlock (ε : ℝ) (H j n : ℕ) : Prop :=
  let L := Real.log (H : ℝ)
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
    Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
    p ∣ n

noncomputable def typBlock (ε : ℝ) (K H n : ℕ) : Prop :=
  let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  3 * K ≤ ((Finset.range B).filter (fun j => hitBlock ε H j n)).card

noncomputable def prPj (ε : ℝ) (H j : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8))⌋₊
    ⌊Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))⌋₊).filter
    (fun q => Nat.Prime q ∧ ¬ q ∣ H)

noncomputable def prPS (ε : ℝ) (H B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((Finset.range B) \ S).biUnion (prPj ε H)

/- Collect all lower bounds on H before the choice of windows or the set
of hit blocks. This keeps the final threshold uniform in those choices. -/
structure ExcThresholds (k K : ℕ) (ε ε' : ℝ) (H : ℕ) : Prop where
  hH4 : 4 ≤ H
  hL100 : 100 ≤ Real.log (H : ℝ)
  hll40 : 40 ≤ Real.log (Real.log (H : ℝ))
  hu100 : 100 ≤ (Real.log (H : ℝ)) ^ (ε' / 8)
  hB_ge : 3 * K + 1 ≤ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  hPS_le_zp : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
      (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))
  hzp_arg : 100 ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))
  hzp_le_H14 : Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))) ≤ (H : ℝ) ^ ((1 : ℝ) / 4)
  hH_half_le : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hMmax_ge1 : (1 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / (2 * (k : ℝ)))
  hL_k10_le : (Real.log (H : ℝ)) ^ (k + 10) ≤ (H : ℝ) ^ ((1 : ℝ) / 2)
  hbrun_tail : 3 * ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤ 3 / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hbrun_rem : 2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
      (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
        (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ)))
  hrem_small : (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k ≤
      (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hexc : (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
      Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1
  hsub_cnt : ((3 * K : ℝ) *
      (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
      (Real.log (H : ℝ)) ^ (ε' / 8)
  hlogL_le : Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2)

set_option maxHeartbeats 4000000 in
lemma eventually_exc_thresholds_tail (k K : ℕ) (hk : 1 ≤ k) (_hK : 1 ≤ K)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / (2 * (k : ℝ) + 4)
    ∀ᶠ H : ℕ in Filter.atTop,
      2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
        (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
          (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ))) ∧
      (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1 ∧
      ((3 * K : ℝ) *
        (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
        (Real.log (H : ℝ)) ^ (ε' / 8) ∧
      Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2) := by
  intro ε'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by dsimp only [ε']; rw [div_lt_one (by positivity)]; linarith
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 4 ≤ H := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop 100)
  have h3 : ∀ᶠ H : ℕ in Filter.atTop, (40 : ℝ) ≤ Real.log (Real.log (H : ℝ)) :=
    hloglog.eventually (Filter.eventually_ge_atTop 40)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε' / 8) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε' / 8)).comp hlog).eventually (Filter.eventually_ge_atTop 100)
  have hlog_div_rpow : ∀ α : ℝ, 0 < α →
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
    intro α hα
    have ht := isLittleO_log_rpow_atTop hα
    filter_upwards [(ht.bound (show (0 : ℝ) < 1 by norm_num)), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hx
    exact hx
  have h10 : ∀ᶠ H : ℕ in Filter.atTop,
      2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
        (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
          (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
    have hLbig : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ Real.log (H : ℝ) :=
      hlog.eventually (Filter.eventually_ge_atTop _)
    have hll_big : ∀ᶠ H : ℕ in Filter.atTop,
        (20 * Real.log (Real.log (H : ℝ)) + 3) * (1 + Real.log 2) + Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤
          Real.log (H : ℝ) / (100 * (k : ℝ)) := by
      have hll_le : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
        hlog.eventually (hlog_div_rpow (1 / 2) (by norm_num))
      have hroot : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog).eventually (Filter.eventually_ge_atTop _)
      filter_upwards [h2, h3, hll_le, hroot] with H hL hll hll2 hr
      have hLpos : 0 < Real.log (H : ℝ) := by linarith
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hlog_lin : Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤ 42 * Real.log (Real.log (H : ℝ)) + 10 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 42 * Real.log (Real.log (H : ℝ)) + 10)]
      have h1 : (20 * Real.log (Real.log (H : ℝ)) + 3) * (1 + Real.log 2) +
          Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤ 100 * Real.log (Real.log (H : ℝ)) := by
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      have h2 : 100 * Real.log (Real.log (H : ℝ)) * (100 * (k : ℝ)) ≤
          (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        have : 100 * Real.log (Real.log (H : ℝ)) * (100 * (k : ℝ)) =
            (10000 * (k : ℝ)) * Real.log (Real.log (H : ℝ)) := by ring
        rw [this]; exact mul_le_mul hr hll2 (by linarith) (by positivity)
      have h3' : (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) = Real.log (H : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h1m := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ))
      linarith
    filter_upwards [h1, h2, h3, hLbig, hll_big] with H hH4 hL hll hLk hsmall
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    set L := Real.log (H : ℝ)
    set r := ⌈10 * Real.log L⌉₊
    have hr_le : (r : ℝ) ≤ 10 * Real.log L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2r_le : (2 * (r : ℝ)) ≤ 20 * Real.log L + 2 := by linarith
    have hfac_le : 2 * (2 * (r : ℝ) + 1) ≤ 42 * Real.log L + 10 := by linarith
    have hLHS_pos : 0 < 2 * ((2 * (r : ℝ) + 1) *
        (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r)) := by positivity
    rw [← Real.exp_log hLHS_pos, Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.mpr
    have hlog_lhs : Real.log (2 * ((2 * (r : ℝ) + 1) *
        (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r))) ≤
        Real.log (42 * Real.log L + 10) +
        (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) := by
      have hrew : 2 * ((2 * (r : ℝ) + 1) * (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r)) =
          (2 * (2 * (r : ℝ) + 1)) * (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r) := by ring
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have h1 : Real.log (2 * (2 * (r : ℝ) + 1)) ≤ Real.log (42 * Real.log L + 10) :=
        Real.log_le_log (by positivity) hfac_le
      push_cast; linarith
    have hprod_le : (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) ≤
        (20 * Real.log L + 3) * (1 + Real.log 2) + 21 * L / (100 * (k : ℝ)) := by
      have h1 : (2 * (r : ℝ)) * (L / (100 * (k : ℝ) * Real.log L)) ≤
          (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L)) :=
        mul_le_mul_of_nonneg_right h2r_le (by positivity)
      have h2 : (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L)) ≤
          21 * L / (100 * (k : ℝ)) := by
        have h21 : 20 * Real.log L + 2 ≤ 21 * Real.log L := by linarith
        calc (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L))
            ≤ (21 * Real.log L) * (L / (100 * (k : ℝ) * Real.log L)) :=
              mul_le_mul_of_nonneg_right h21 (by positivity)
          _ = 21 * L / (100 * (k : ℝ)) := by field_simp [(show Real.log L ≠ 0 by linarith), hk_pos.ne']
      have h3' : (2 * (r : ℝ)) * Real.log 2 ≤ (20 * Real.log L + 3) * (1 + Real.log 2) := by
        have : 0 ≤ Real.log 2 := hlog2_pos.le
        nlinarith
      linarith
    have htot : Real.log (42 * Real.log L + 10) +
        (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) ≤ L * (1 / (4 * (k : ℝ))) := by
      have hsum : 21 * L / (100 * (k : ℝ)) + L / (100 * (k : ℝ)) = 22 * L / (100 * (k : ℝ)) := by ring
      have h22 : 22 * L / (100 * (k : ℝ)) ≤ L * (1 / (4 * (k : ℝ))) := by
        rw [show L * (1 / (4 * (k : ℝ))) = 25 * L / (100 * (k : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact hlog_lhs.trans htot
  have h11 : ∀ᶠ H : ℕ in Filter.atTop,
      (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1 := by
    have hexp_dom : ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 : ℝ) ≤ Real.exp (x ^ (ε' / 8)) := by
      have hsub := Filter.Tendsto.comp (Real.tendsto_exp_div_pow_atTop (Nat.ceil (8 / ε') + 1))
        (tendsto_rpow_atTop (by positivity : 0 < ε' / 8))
      filter_upwards [hsub.eventually (Filter.eventually_ge_atTop 1), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hdiv : (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) ≤ Real.exp (x ^ (ε' / 8)) := by
        have hpos : 0 < (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) := by positivity
        dsimp only [Function.comp_apply] at hx
        rwa [one_le_div hpos] at hx
      have h1 : x ^ (1 : ℝ) ≤ (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) := by
        rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        have hceil : 8 / ε' ≤ (Nat.ceil (8 / ε') : ℝ) := Nat.le_ceil _
        have hmul : 1 ≤ ε' / 8 * (Nat.ceil (8 / ε') : ℝ) := by
          have := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ ε' / 8)
          rwa [show ε' / 8 * (8 / ε') = 1 by field_simp [hε'0.ne']] at this
        push_cast; nlinarith
      exact h1.trans hdiv
    filter_upwards [h2, h4, hlog.eventually hexp_dom] with H hL hu hdom
    have hLpos : 0 < Real.log (H : ℝ) := by linarith
    rw [Real.rpow_one] at hdom
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hdiv_le : Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact hdiv_le.trans hdom
  have h12 : ∀ᶠ H : ℕ in Filter.atTop,
      ((3 * K : ℝ) *
        (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
        (Real.log (H : ℝ)) ^ (ε' / 8) := by
    have hpow := hlog.eventually (hlog_div_rpow (ε' / (16 * (3 * (K : ℝ) + 1))) (by positivity))
    have hconst : ∀ᶠ H : ℕ in Filter.atTop,
        (3 * (K : ℝ)) * (3 : ℝ) ^ (3 * K) ≤ (Real.log (H : ℝ)) ^ (ε' / 16) :=
      ((tendsto_rpow_atTop (by positivity : 0 < ε' / 16)).comp hlog).eventually (Filter.eventually_ge_atTop _)
    filter_upwards [h2, h3, hpow, hconst] with H hL hll hlr hc
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1 ≤ 3 * Real.log L := by
      have hf : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
          (1 / 2 - ε' / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (by linarith)) hlog2_pos.le)
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hdiv : (1 / 2 - ε' / 4) * Real.log L / Real.log 2 ≤ Real.log L := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    have hpow1 : ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K) ≤
        (3 : ℝ) ^ (3 * K) * (Real.log L) ^ (3 * K) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hB_le (3 * K)
    have hpow2 : (Real.log L) ^ (3 * K) ≤ L ^ (ε' / 16) := by
      calc (Real.log L) ^ (3 * K)
          ≤ (L ^ (ε' / (16 * (3 * (K : ℝ) + 1)))) ^ (3 * K) := pow_le_pow_left₀ (by linarith) hlr (3 * K)
        _ = L ^ (ε' / (16 * (3 * (K : ℝ) + 1)) * ((3 * K : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]
        _ ≤ L ^ (ε' / 16) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have hnum : ((3 * K : ℕ) : ℝ) ≤ 3 * (K : ℝ) + 1 := by push_cast; linarith
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
    calc (3 * (K : ℝ)) * ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K)
        ≤ (3 * (K : ℝ)) * ((3 : ℝ) ^ (3 * K) * (Real.log L) ^ (3 * K)) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = ((3 * (K : ℝ)) * (3 : ℝ) ^ (3 * K)) * (Real.log L) ^ (3 * K) := by ring
      _ ≤ L ^ (ε' / 16) * L ^ (ε' / 16) := mul_le_mul hc hpow2 (by positivity) (by positivity)
      _ = L ^ (ε' / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
  have h13 : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2) :=
    hlog.eventually (hlog_div_rpow (ε / 2) (by positivity))
  exact h10.and (h11.and (h12.and h13))

set_option maxHeartbeats 4000000 in
lemma eventually_exc_thresholds (k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / (2 * (k : ℝ) + 4)
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, ExcThresholds k K ε ε' H := by
  intro ε'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by
    dsimp only [ε']; rw [div_lt_one (by positivity)]; linarith
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 4 ≤ H := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop 100)
  have h3 : ∀ᶠ H : ℕ in Filter.atTop, (40 : ℝ) ≤ Real.log (Real.log (H : ℝ)) :=
    hloglog.eventually (Filter.eventually_ge_atTop 40)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε' / 8) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε' / 8)).comp hlog).eventually (Filter.eventually_ge_atTop 100)
  have h5 : ∀ᶠ H : ℕ in Filter.atTop,
      3 * K + 1 ≤ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ := by
    have hc : 0 < (1 / 2 - ε' / 4) / Real.log 2 := div_pos (by linarith) hlog2_pos
    have ht := Filter.Tendsto.const_mul_atTop hc hloglog
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop ((3 * K + 1 : ℕ) : ℝ))] with H hH
    refine Nat.le_floor ?_
    have heq : (1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2 =
        ((1 / 2 - ε' / 4) / Real.log 2) * Real.log (Real.log (H : ℝ)) := by ring
    linarith
  have hlog_div_rpow : ∀ α : ℝ, 0 < α →
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
    intro α hα
    have ht := isLittleO_log_rpow_atTop hα
    filter_upwards [(ht.bound (show (0 : ℝ) < 1 by norm_num)), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hx
    exact hx
  have h6 : ∀ᶠ H : ℕ in Filter.atTop,
      2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
        (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))) ∧
      100 ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))) := by
    have hpow : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog).eventually (Filter.eventually_ge_atTop _)
    have hll_le : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
      hlog.eventually (hlog_div_rpow (1 / 4) (by norm_num))
    filter_upwards [h2, h3, hpow, hll_le] with H hL hll hpk hll4
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
        (1 / 2 - ε' / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (by linarith)) hlog2_pos.le)
    have h2B : (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ ≤ L ^ (1 / 2 - ε' / 4) := by
      calc (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
          = (2 : ℝ) ^ ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ)) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((1 / 2 - ε' / 4) * Real.log L / Real.log 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le
        _ = Real.exp (((1 / 2 - ε' / 4) * Real.log L / Real.log 2) * Real.log 2) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ = Real.exp ((1 / 2 - ε' / 4) * Real.log L) := by congr 1; field_simp [hlog2_pos.ne']
        _ = L ^ (1 / 2 - ε' / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hden_pos : 0 < 100 * (k : ℝ) * Real.log L := by positivity
    constructor
    · rw [le_div_iff₀ hden_pos]
      have h1 : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8) *
          (100 * (k : ℝ) * Real.log L) ≤
          (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by
        have hstep1 := mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hLpos.le (ε' / 8))
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
        have hstep3 := mul_le_mul hstep2
          (mul_le_mul_of_nonneg_left hll4 (show (0 : ℝ) ≤ 100 * (k : ℝ) by positivity))
          (by positivity) (by positivity)
        have hrew1 : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8) *
            (100 * (k : ℝ) * Real.log L) =
            2 * ((2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8)) *
              (100 * (k : ℝ) * Real.log L) := by ring
        have hrew2 : 2 * (L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8)) * (100 * (k : ℝ) * L ^ ((1 : ℝ) / 4)) =
            (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by ring
        linarith
      have h2' : (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) ≤
          L ^ ((1 : ℝ) / 4) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by
        have : 200 * (k : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by linarith
        gcongr
      have h3' : L ^ ((1 : ℝ) / 4) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) =
          L ^ (1 - ε' / 8) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have h4' : L ^ (1 - ε' / 8) ≤ L := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - ε' / 8 ≤ 1)
      linarith
    · rw [le_div_iff₀ hden_pos]
      have h1 : 100 * (100 * (k : ℝ) * Real.log L) ≤ L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
        have : 100 * (100 * (k : ℝ) * Real.log L) = (10000 * (k : ℝ)) * Real.log L := by ring
        rw [this]; exact mul_le_mul hpk hll4 (by linarith) (by positivity)
      have h2' : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h3' : L ^ ((1 : ℝ) / 2) ≤ L := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      linarith
  have h7 : ∀ᶠ H : ℕ in Filter.atTop,
      Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [h1, h2, h3] with H hH4 hL hll
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    rw [Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ 100 * (k : ℝ) * Real.log (Real.log (H : ℝ)) := by nlinarith
    nlinarith
  have h8 : ∀ᶠ H : ℕ in Filter.atTop,
      (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) ∧
      (Real.log (H : ℝ)) ^ (k + 10) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) ∧
      (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k ≤
        (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
    have hδ : 0 < (1 : ℝ) / (8 * ((k : ℝ) + 10) ^ 2) := by positivity
    have hlr := hlog_div_rpow (1 / (8 * ((k : ℝ) + 10) ^ 2)) hδ
    have hlrN : ∀ᶠ H : ℕ in Filter.atTop, Real.log (H : ℝ) ≤ (H : ℝ) ^ (1 / (8 * ((k : ℝ) + 10) ^ 2)) :=
      tendsto_natCast_atTop_atTop.eventually hlr
    have hHbig : ∀ᶠ H : ℕ in Filter.atTop, (2 : ℝ) ^ k ≤ (H : ℝ) ^ (1 / (8 * (k : ℝ))) :=
      ((tendsto_rpow_atTop (by positivity : 0 < 1 / (8 * (k : ℝ)))).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop _)
    filter_upwards [h1, h2, hlrN, hHbig] with H hH4 hL hlrH h2k
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hpow_le : ∀ m : ℕ, m ≤ k + 10 → (Real.log (H : ℝ)) ^ m ≤ (H : ℝ) ^ (1 / (8 * (k : ℝ))) := by
      intro m hm
      have h1 : (Real.log (H : ℝ)) ^ m ≤ ((H : ℝ) ^ (1 / (8 * ((k : ℝ) + 10) ^ 2))) ^ m :=
        pow_le_pow_left₀ (by linarith) hlrH m
      rw [← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hHpos.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hH1 ?_)
      have hmR : (m : ℝ) ≤ (k : ℝ) + 10 := by exact_mod_cast hm
      have hden1 : 0 < 8 * ((k : ℝ) + 10) ^ 2 := by positivity
      have hden2 : 0 < 8 * (k : ℝ) := by positivity
      rw [show 1 / (8 * ((k : ℝ) + 10) ^ 2) * (m : ℝ) = (m : ℝ) / (8 * ((k : ℝ) + 10) ^ 2) by ring,
        div_le_div_iff₀ hden1 hden2]
      nlinarith
    have hL10 := hpow_le 10 (by omega)
    have hLk10 := hpow_le (k + 10) (le_refl _)
    have hexp_18 : (1 : ℝ) / (8 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (H : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ (10 : ℕ)
          ≤ (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (hL10.trans (Real.rpow_le_rpow_of_exponent_le hH1 hexp_18)) (by positivity)
        _ = (H : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
    · exact hLk10.trans (Real.rpow_le_rpow_of_exponent_le hH1 hexp_18)
    · rw [le_div_iff₀ (by positivity)]
      have hL1 : (Real.log (H : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) k
      have hprod : (Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤
          (2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ (k + 10) := by
        rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hL1 (by positivity)
      calc (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ)
          = (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ)) := by ring
        _ ≤ (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ (k + 10)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((H : ℝ) ^ (1 / (8 * (k : ℝ))) * (H : ℝ) ^ (1 / (8 * (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2k hLk10 (by positivity) (by positivity)) (by positivity)
        _ = (H : ℝ) := by
              rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
              have hsum : 1 - 1 / (4 * (k : ℝ)) + (1 / (8 * (k : ℝ)) + 1 / (8 * (k : ℝ))) = 1 := by
                field_simp [hk_pos.ne']; ring
              rw [hsum, Real.rpow_one]
  have h9 : ∀ᶠ H : ℕ in Filter.atTop,
      3 * ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤ 3 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
    filter_upwards [h2, h3] with H hL hll
    have hLpos : 0 < Real.log (H : ℝ) := by linarith
    have h53 : (1 : ℝ) / 2 ≤ Real.log (5 / 3 : ℝ) := by
      have h1 : Real.log (3 / 5 : ℝ) ≤ (3 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (5 / 3 : ℝ) = -Real.log (3 / 5 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      have h3 : (5 / 3 : ℝ) * (5 / 3 : ℝ) ≥ Real.exp 1 := by linarith [Real.exp_one_lt_d9]
      have h4 := Real.log_le_log (Real.exp_pos 1) h3
      rw [Real.log_exp, Real.log_mul (by norm_num) (by norm_num)] at h4
      linarith
    have hr_ge : 10 * Real.log (Real.log (H : ℝ)) ≤ (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤
        1 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
      rw [show ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) =
          Real.exp (-((2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℕ) : ℝ) * Real.log (5 / 3 : ℝ)) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
        congr 1
        have hinv : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by rw [← Real.log_inv]; norm_num
        rw [hinv]; ring]
      rw [show (1 : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) = Real.exp (-(10 * Real.log (Real.log (H : ℝ)))) by
        rw [Real.exp_neg, ← one_div]
        congr 1
        rw [show (10 : ℝ) * Real.log (Real.log (H : ℝ)) = Real.log ((Real.log (H : ℝ)) ^ (10 : ℕ)) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hLpos 10)]]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
    have hmul3 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)
    have h3eq : 3 * ((1 : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)) = 3 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by ring
    linarith
  have htail_ev := eventually_exc_thresholds_tail k K hk hK ε hε0 hε1
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and htail_ev))))))))
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 4 H₀, le_max_left _ _, fun H hH => ?_⟩
  rcases hH₀ H ((le_max_right 4 H₀).trans hH) with
    ⟨c1, c2, c3, c4, c5, ⟨c6a, c6b⟩, c7, ⟨c8a, c8b, c8c⟩, c9, ⟨c10, c11, c12, c13⟩⟩
  have hM1 : (1 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / (2 * (k : ℝ))) := by
    refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) ?_
    have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  exact ⟨c1, c2, c3, c4, c5, c6a, c6b, c7, c8a, hM1, c8b, c9, c10, c8c, c11, c12, c13⟩

set_option maxHeartbeats 4000000 in
lemma prPS_harmonic_bounds_exc {k K H : ℕ} {ε ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (ht : ExcThresholds k K ε ε' H) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_card : S.card < 3 * K) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
    (1 / 2 - ε' / 4) * Real.log L - (3 * (K : ℝ) + 4) ≤ (∑ q ∈ prPS ε' H B S, (1 : ℝ) / (q : ℝ)) ∧
    (∑ q ∈ prPS ε' H B S, (1 : ℝ) / (q : ℝ)) ≤ (1 / 2 - ε' / 4) * Real.log L + 3 := by
  intro L B
  set u := L ^ (ε' / 8)
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hu100 : 100 ≤ u := ht.hu100
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hdisj : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) (prPj ε' H) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqi).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqj).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle; omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle; omega
  rw [prPS, Finset.sum_biUnion hdisj]
  let rawP : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊).filter Nat.Prime
  let excP : ℕ → Finset ℕ := fun j => (rawP j).filter (fun q => q ∣ H)
  have hraw_split : ∀ j, (∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ q ∈ prPj ε' H j, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    intro j
    have h1 : prPj ε' H j = (rawP j).filter (fun q => ¬ q ∣ H) := by
      ext q; simp [prPj, rawP, u, L, and_assoc]
    rw [h1, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (rawP j) (fun q => q ∣ H) (fun q => (1 : ℝ) / (q : ℝ))).symm
  have hdisj_exc : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) excP := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqi).1).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqj).1).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
  have hexc_tot_le : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    rw [← Finset.sum_biUnion hdisj_exc]
    have hsub : ((Finset.range B) \ S).biUnion excP ⊆
        (Finset.Icc 1 H).filter (fun q => Nat.Prime q ∧ q ∣ H ∧ Real.exp u < (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
      rcases Finset.mem_filter.mp hqj with ⟨hqraw, hqdvd⟩
      rcases Finset.mem_filter.mp hqraw with ⟨hqIoc, hqP⟩
      have hq_le_H : q ≤ H := Nat.le_of_dvd (by have := ht.hH4; omega) hqdvd
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hq_gt : Real.exp u < (q : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith))
          ((Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hqIoc).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hq_le_H⟩, hqP, hqdvd, hq_gt⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (excised_primes_sum_le H ht.hH4 u (by linarith))).trans ht.hexc
  have hexc_tot_nn : 0 ≤ (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hgeom : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 := by
    have hsum_half : (∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ B := by positivity
      have heq : (((1 : ℝ) / 2) ^ B - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ B := by ring
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := Finset.sum_nonneg (fun _ _ => by positivity)
    have hrew : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) =
        (55 / u) * ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [one_div_pow]; ring
    rw [hrew]
    have h55u : 55 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hgeom_sub : (∑ j ∈ (Finset.range B) \ S, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans hgeom
  have hraw_lo : (((Finset.range B) \ S).card : ℝ) * Real.log 2 - 2 ≤
      ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, (Real.log 2 - 55 / ((2 : ℝ) ^ j * u)) ≤
        ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
      apply Finset.sum_le_sum; intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hraw_up : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) ≤
      (((Finset.range B) \ S).card : ℝ) * Real.log 2 + 2 := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) ≤
        ∑ j ∈ (Finset.range B) \ S, (Real.log 2 + 55 / ((2 : ℝ) ^ j * u)) := by
      apply Finset.sum_le_sum; intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hsum_eq : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ prPj ε' H j, (1 : ℝ) / (q : ℝ)) +
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hraw_split j)
  have hcard_sdiff : ((Finset.range B) \ S).card = B - S.card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_range]
  have hB_le : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε' / 4) * Real.log L := by
    have hf := Nat.floor_le (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε' / 4)
      (by linarith [ht.hll40] : (0 : ℝ) ≤ Real.log L)) hlog2_pos.le)
    have h1 := mul_le_mul_of_nonneg_right hf hlog2_pos.le
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
  have hB_ge : (1 / 2 - ε' / 4) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
    have hf := Nat.sub_one_lt_floor ((1 / 2 - ε' / 4) * Real.log L / Real.log 2)
    have h1 := mul_le_mul_of_nonneg_right hf.le hlog2_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1; linarith
  have hcard_lo : (B : ℝ) - 3 * (K : ℝ) ≤ (((Finset.range B) \ S).card : ℝ) := by
    rw [hcard_sdiff]
    have hBge : 3 * K + 1 ≤ B := ht.hB_ge
    have hB3k : S.card ≤ B := by omega
    rw [Nat.cast_sub hB3k]
    have hSk : (S.card : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hS_card.le
    linarith
  have hcard_up : (((Finset.range B) \ S).card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range B)
  constructor
  · have hmul : ((B : ℝ) - 3 * (K : ℝ)) * Real.log 2 ≤ (((Finset.range B) \ S).card : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_lo hlog2_pos.le
    have h3k_le : 3 * (K : ℝ) * Real.log 2 ≤ 3 * (K : ℝ) := by nlinarith
    linarith
  · have hmul : (((Finset.range B) \ S).card : ℝ) * Real.log 2 ≤ (B : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_up hlog2_pos.le
    linarith

/- With all but one coordinate fixed, M is their product. The two sieve
conditions then give a prime saving and an avoidance saving for the last coordinate. -/
set_option maxHeartbeats 4000000 in
lemma sieveSet_exc_card_bound (k K H M : ℕ) (hk : 1 ≤ k)
    (ε ε' : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (ht : ExcThresholds k K ε ε' H) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_lt : S.card < 3 * K) (hM_pos : 1 ≤ M) (hM_le : M ≤ H)
    (hM_avoid : ∀ q ∈ prPS ε' H ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ S, ¬ q ∣ M) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
    let z_p := Real.exp (L / (100 * (k : ℝ) * Real.log L))
    let X := (H - 1) / M + 1
    let Q_M := (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ M)
    (((Finset.Ioo 0 X).filter (fun m =>
        ∀ q ∈ Q_M, ¬ (q ∣ (H - M * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card : ℝ) ≤
      (400 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6) * (H : ℝ) *
        (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * (wExp M / (M : ℝ)) +
      (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
  intro L B z_p X Q_M
  set P₂ := prPS ε' H B S
  set r := ⌈10 * Real.log L⌉₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hll_pos : 0 < Real.log L := by linarith [ht.hll40]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := ht.hH4; omega : 0 < H)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hzp_ge4 : 4 ≤ ⌊z_p⌋₊ := by
    refine Nat.le_floor ?_
    have h1 := Real.add_one_le_exp (L / (100 * (k : ℝ) * Real.log L))
    dsimp only [z_p]
    linarith [ht.hzp_arg]
  have hlog_zp_ge : L / (200 * (k : ℝ) * Real.log L) ≤ Real.log ((⌊z_p⌋₊ : ℕ) : ℝ) := by
    have hzp_ge100 : 100 ≤ z_p := by
      have h1 := Real.add_one_le_exp (L / (100 * (k : ℝ) * Real.log L))
      dsimp only [z_p]; linarith [ht.hzp_arg]
    have hgt : z_p - 1 < (⌊z_p⌋₊ : ℝ) := Nat.sub_one_lt_floor z_p
    have hhalf : z_p / 2 ≤ (⌊z_p⌋₊ : ℝ) := by linarith
    have h1 : Real.log (z_p / 2) ≤ Real.log ((⌊z_p⌋₊ : ℕ) : ℝ) := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have harg := ht.hzp_arg
    have hhalf_arg : L / (200 * (k : ℝ) * Real.log L) = (L / (100 * (k : ℝ) * Real.log L)) / 2 := by ring
    linarith
  have hX_lt : ∀ m ∈ Finset.Ioo 0 X, M * m < H := by
    intro m hm
    have hm_le : m ≤ (H - 1) / M := by have := (Finset.mem_Ioo.mp hm).2; omega
    have h1 : M * m ≤ M * ((H - 1) / M) := Nat.mul_le_mul_left M hm_le
    have h2 : M * ((H - 1) / M) ≤ H - 1 := Nat.mul_div_le (H - 1) M
    have := ht.hH4; omega
  have hX_le : (X : ℝ) ≤ 2 * (H : ℝ) / (M : ℝ) := by
    have hdiv : (((H - 1) / M : ℕ) : ℝ) ≤ (H : ℝ) / (M : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) hM_posR.le)
    have h1le : (1 : ℝ) ≤ (H : ℝ) / (M : ℝ) := by
      rw [one_le_div hM_posR]; exact_mod_cast hM_le
    have h2eq : (H : ℝ) / (M : ℝ) + (H : ℝ) / (M : ℝ) = 2 * (H : ℝ) / (M : ℝ) := by ring
    dsimp only [X]; push_cast; linarith
  have hP₂_sub : P₂ ⊆ Q_M := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
    have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, _⟩
    have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjB.le
    have hhi : q ≤ ⌊z_p⌋₊ := (Finset.mem_Ioc.mp hIoc).2.trans
      (Nat.floor_mono (Real.exp_le_exp.mpr (by
        have h1 := ht.hPS_le_zp
        have hu_nn : 0 ≤ L ^ (ε' / 8) := by positivity
        nlinarith)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hhi⟩, hqP, hM_avoid q hq⟩
  have hQ_cond : ∀ q ∈ Q_M, Nat.Prime q ∧ ¬ q ∣ M ∧ (q ∈ P₂ → ¬ q ∣ H) := by
    intro q hq
    refine ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2, fun hqP2 => ?_⟩
    rcases Finset.mem_biUnion.mp hqP2 with ⟨_, _, hqj⟩
    exact (Finset.mem_filter.mp hqj).2.2
  have hbrun := brun_pure_sieve_affine_symm X H M r hX_lt Q_M P₂ hQ_cond
  dsimp only at hbrun
  set ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
  set Λ : ℝ := ∑ q ∈ Q_M, ν q / (q : ℝ)
  have hΛ_eq : Λ = (∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)) := by
    have hrew : ∀ q ∈ Q_M, ν q / (q : ℝ) = (1 : ℝ) / (q : ℝ) + (if q ∈ P₂ then (1 : ℝ) / (q : ℝ) else 0) := by
      intro q _; dsimp only [ν]; split_ifs <;> ring
    rw [show Λ = ∑ q ∈ Q_M, ν q / (q : ℝ) from rfl, Finset.sum_congr rfl hrew,
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hP₂_sub]
  have hQM_lo : Real.log (L / (200 * (k : ℝ) * Real.log L)) - 30 -
      (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ) := by
    set AllZp := (Finset.Icc 1 ⌊z_p⌋₊).filter Nat.Prime
    have hsplit_q : ∑ q ∈ AllZp, (1 : ℝ) / (q : ℝ) =
        (∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ AllZp.filter (fun q => q ∣ M), (1 : ℝ) / (q : ℝ)) := by
      have h1 : Q_M = AllZp.filter (fun q => ¬ q ∣ M) := by
        ext q; simp [Q_M, AllZp, and_assoc]
      rw [h1, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not AllZp (fun q => q ∣ M) (fun q => (1 : ℝ) / (q : ℝ))).symm
    have hsubM : AllZp.filter (fun q => q ∣ M) ⊆ M.primeFactors := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqAll, hqM⟩
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hqAll).2, hqM, by omega⟩
    have hMsum_le : ∑ q ∈ AllZp.filter (fun q => q ∣ M), (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => by positivity)
    have hAll_lo := (reciprocal_prime_sum_Icc_bounds ⌊z_p⌋₊ hzp_ge4).1
    have hll_ge : Real.log (L / (200 * (k : ℝ) * Real.log L)) ≤ Real.log (Real.log ((⌊z_p⌋₊ : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hlog_zp_ge
    linarith
  have hP2_harm := prPS_harmonic_bounds_exc hε'0 hε'1 ht S hS_sub hS_lt
  dsimp only at hP2_harm
  have hQM_up : ∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ) ≤ Real.log L + 30 := by
    have hzp_le_H : ⌊z_p⌋₊ ≤ H := by
      have h1 : (⌊z_p⌋₊ : ℝ) ≤ z_p := Nat.floor_le (Real.exp_pos _).le
      have h2 : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (x := (H : ℝ))
          (by exact_mod_cast (by have := ht.hH4; omega : 1 ≤ H)) (by norm_num : (1 : ℝ) / 4 ≤ 1)
      exact_mod_cast (h1.trans ht.hzp_le_H14).trans h2
    have hsubH : Q_M ⊆ (Finset.Icc 1 H).filter Nat.Prime := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2.trans hzp_le_H⟩, (Finset.mem_filter.mp hq).2.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubH (fun _ _ _ => by positivity)).trans
      (reciprocal_prime_sum_Icc_bounds H ht.hH4).2
  have hΛ_up : Λ ≤ 3 * Real.log L := by
    have hll40 := ht.hll40
    have hP2u : ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) ≤ (1 / 2 - ε' / 4) * Real.log L + 3 := hP2_harm.2
    nlinarith
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q hq => by
    dsimp only [ν]; have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hQ_cond q hq).1.pos
    split_ifs <;> positivity
  have h5Λ : 5 * Λ ≤ (2 * r : ℝ) := by
    have hr_ge : 10 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    linarith
  have htail : (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (10 : ℕ) :=
    (tail_series_bound Λ r Q_M.card hΛ_nn h5Λ).trans ht.hbrun_tail
  have hQM_card : (Q_M.card : ℝ) ≤ z_p := by
    have hsub1 : Q_M ⊆ Finset.Icc 1 ⌊z_p⌋₊ := Finset.filter_subset _ _
    have hc : Q_M.card ≤ ⌊z_p⌋₊ := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hrem : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) ≤
      (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
    have hbase1 : 1 ≤ 2 * z_p := by
      have := Real.one_le_exp (show 0 ≤ L / (100 * (k : ℝ) * Real.log L) by positivity)
      dsimp only [z_p]; linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) ≤
        ((2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r)) := by
      calc (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j)
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z_p) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z_p) ^ (2 * r) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by push_cast; ring
    have h2m := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    exact h2m.trans ht.hbrun_rem
  have hexp_main : Real.exp (-Λ) ≤
      (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34)) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have hΛ_lo : Real.log (L / (200 * (k : ℝ) * Real.log L)) + (1 / 2 - ε' / 4) * Real.log L -
        (3 * (K : ℝ) + 34) - (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ Λ := by
      have hP2l : (1 / 2 - ε' / 4) * Real.log L - (3 * (K : ℝ) + 4) ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := hP2_harm.1
      linarith [hΛ_eq, hQM_lo, hP2l]
    have hw_eq : Real.exp (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) = wExp M := by
      unfold wExp; exact Real.exp_sum _ _
    calc Real.exp (-Λ)
        ≤ Real.exp ((3 * (K : ℝ) + 34) + (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) -
            Real.log (L / (200 * (k : ℝ) * Real.log L)) - (1 / 2 - ε' / 4) * Real.log L) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 * (K : ℝ) + 34) * Real.exp (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) /
            (Real.exp (Real.log (L / (200 * (k : ℝ) * Real.log L))) * Real.exp ((1 / 2 - ε' / 4) * Real.log L)) := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_add, div_div]
      _ = Real.exp (3 * (K : ℝ) + 34) * wExp M /
            ((L / (200 * (k : ℝ) * Real.log L)) * L ^ (1 / 2 - ε' / 4)) := by
          rw [hw_eq, Real.exp_log (by positivity), Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
      _ = (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34)) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
          field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne', hk_pos.ne', hll_pos.ne']
  have htail_le : 3 / L ^ (10 : ℕ) ≤ 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have hw1 : (1 : ℝ) ≤ wExp M := one_le_prod_real _ _ fun _ _ => Real.one_le_exp (by positivity)
    have hll1 : (1 : ℝ) ≤ Real.log L := by linarith [ht.hll40]
    have hLpow : L * L ^ (1 / 2 - ε' / 4) ≤ L ^ (10 : ℕ) := by
      rw [← Real.rpow_one_add' hLpos.le (by linarith), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
    have hdiv : 3 / L ^ (10 : ℕ) ≤ 3 / (L * L ^ (1 / 2 - ε' / 4)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hLpow
    have h1 : 3 / (L * L ^ (1 / 2 - ε' / 4)) ≤ 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) := by
      rw [show 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) =
        (3 / (L * L ^ (1 / 2 - ε' / 4))) * Real.log L by ring]
      exact le_mul_of_one_le_right (by positivity) hll1
    exact (hdiv.trans h1).trans (le_mul_of_one_le_right (by positivity) hw1)
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hwpos : 0 < wExp M := wExp_pos M
  have hcomb : Real.exp (-Λ) + (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) ≤
      (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 3) *
        (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have ht' := htail.trans htail_le
    linarith
  calc (((Finset.Ioo 0 X).filter (fun m =>
          ∀ q ∈ Q_M, ¬ (q ∣ (H - M * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ)
      ≤ (X : ℝ) * Real.exp (-Λ) + (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) := hbrun
    _ = (X : ℝ) * (Real.exp (-Λ) + (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ))) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) := by ring
    _ ≤ (2 * (H : ℝ) / (M : ℝ)) * ((200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 3) *
          (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M) + (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
          have h1 := mul_le_mul hX_le hcomb
            (add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg hΛ_nn _) (Nat.cast_nonneg _)))
            (by positivity)
          linarith
    _ = (400 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6) * (H : ℝ) *
          (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * (wExp M / (M : ℝ)) +
        (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by ring

/- The remaining coordinates only require the avoidance condition. The
separate main term, truncation tail and counting error allow a varying upper endpoint. -/
set_option maxHeartbeats 4000000 in
lemma brun_pure_sieve_1d (X r : ℕ) (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q) :
    let Λ : ℝ := ∑ q ∈ P, (1 : ℝ) / (q : ℝ)
    (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ P, ¬ q ∣ d)).card : ℝ) ≤
      (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (P.card : ℝ) ^ j) := by
  intro Λ
  let badQ := fun d => P.filter (fun q => q ∣ d)
  have h1 : (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ P, ¬ q ∣ d)).card : ℝ) =
      ∑ d ∈ Finset.Ioo 0 X, if badQ d = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; congr 2
    apply Finset.filter_congr; intro d _; simp [badQ, Finset.filter_eq_empty_iff]
  have h2 : (∑ d ∈ Finset.Ioo 0 X, if badQ d = ∅ then (1 : ℝ) else 0) ≤
      ∑ d ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ d).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum fun d _ => bonferroni_even_upper (badQ d) r
  have hswap :
      (∑ d ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ d).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) := by
    trans (∑ d ∈ Finset.Ioo 0 X, ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ q ∈ D, q ∣ d then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext D; simp only [badQ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨⟨fun q hq => (Finset.mem_filter.mp (hsub hq)).1, hc⟩,
          fun q hq => (Finset.mem_filter.mp (hsub hq)).2⟩,
        fun ⟨⟨hsub, hc⟩, hdiv⟩ => ⟨fun q hq => Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩, hc⟩⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let f : ℕ → ℝ := fun q => (1 : ℝ) / (q : ℝ)
  have hf_nn : ∀ q ∈ P, 0 ≤ f q := fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP q hq).pos
    dsimp only [f]; positivity
  have hD_err : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
      |(((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) -
        (X : ℝ) * (∏ q ∈ D, f q)| ≤ 2 := by
    intro D hD
    have hDsub : D ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hprod_pos : 0 < ∏ q ∈ D, q := Finset.prod_pos fun q hq => (hP q (hDsub hq)).pos
    have hfilt : (Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d) =
        (Finset.Ioo 0 X).filter (fun d => d % (∏ q ∈ D, q) = 0) := by
      ext d; simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hI, hd⟩
        refine ⟨hI, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
        exact Finset.prod_primes_dvd d (fun q hq => (hP q (hDsub hq)).prime)
          (fun q hq => Nat.dvd_iff_mod_eq_zero.mpr (hd q hq))
      · rintro ⟨hI, hmod⟩
        refine ⟨hI, fun q hq => Nat.dvd_iff_mod_eq_zero.mp ?_⟩
        exact dvd_trans (Finset.dvd_prod_of_mem _ hq) (Nat.dvd_iff_mod_eq_zero.mpr hmod)
    rw [hfilt]
    have hprod_eq : (X : ℝ) * (∏ q ∈ D, f q) = (X : ℝ) / ((∏ q ∈ D, q : ℕ) : ℝ) := by
      dsimp only [f]
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]
    rw [hprod_eq]
    exact count_Ioo_mod_approx X (∏ q ∈ D, q) 0 hprod_pos hprod_pos
  have hmain_plus_err :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ)) ≤
      (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) +
      2 * (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) := by
    have hdiff : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) ≤
          (-1 : ℝ) ^ D.card * ((X : ℝ) * ∏ q ∈ D, f q) + 2 := by
      intro D hD
      have hab := hD_err D hD
      have h1' : (-1 : ℝ) ^ D.card * ((((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) -
          (X : ℝ) * ∏ q ∈ D, f q) ≤ 2 := by
        set δ := (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) - (X : ℝ) * ∏ q ∈ D, f q
        calc (-1 : ℝ) ^ D.card * δ
            ≤ |(-1 : ℝ) ^ D.card * δ| := le_abs_self _
          _ = |(-1 : ℝ) ^ D.card| * |δ| := abs_mul _ _
          _ = 1 * |δ| := by rw [abs_pow, abs_neg, abs_one, one_pow]
          _ ≤ 2 := by linarith [hab]
      linarith
    calc ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ)
        ≤ ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            ((-1 : ℝ) ^ D.card * ((X : ℝ) * ∏ q ∈ D, f q) + 2) := Finset.sum_le_sum hdiff
      _ = (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) +
          2 * (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          congr 1
          · exact Finset.sum_congr rfl fun D _ => by ring
          · ring
  have hcard_le : (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (P.card : ℝ) ^ j := by
    have hpart : P.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => P.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨D.card, by omega, hsub, rfl⟩,
        fun ⟨j, hj, hsub, hc⟩ => ⟨hsub, by omega⟩⟩
    rw [hpart]
    have hc1 : (((Finset.range (2 * r + 1)).biUnion (fun j => P.powersetCard j)).card : ℝ) ≤
        ∑ j ∈ Finset.range (2 * r + 1), ((P.powersetCard j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hc1.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow P.card j
  have hprod_split :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) =
      (∏ q ∈ P, (1 - f q)) -
      (∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) := by
    have hfull := prod_one_sub_eq_powerset P f
    have hsp := Finset.sum_filter_add_sum_filter_not P.powerset (fun D => D.card ≤ 2 * r)
      (fun D => (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q)
    linarith
  have hprod_le_exp : ∏ q ∈ P, (1 - f q) ≤ Real.exp (-Λ) := by
    have h1 : ∏ q ∈ P, (1 - f q) ≤ ∏ q ∈ P, Real.exp (-f q) := by
      refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => by linarith [Real.add_one_le_exp (-f q)])
      dsimp only [f]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q hq).two_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    have h2 : ∏ q ∈ P, Real.exp (-f q) = Real.exp (-Λ) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    exact h1.trans_eq h2
  have htail_le :
      -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) ≤
      ∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ) := by
    have hpart : P.powerset.filter (fun D => ¬ D.card ≤ 2 * r) =
        (Finset.Ioc (2 * r) P.card).biUnion (fun j => P.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_Ioc, Finset.mem_powersetCard]
      exact ⟨fun ⟨hsub, hnot⟩ => ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩,
        fun ⟨j, ⟨hj1, _⟩, hsub, hc⟩ => ⟨hsub, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Ioc (2 * r) P.card : Set ℕ) (fun j => P.powersetCard j) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    calc -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q)
        ≤ |∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q| := neg_le_abs _
      _ ≤ ∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), |(-1 : ℝ) ^ D.card * ∏ q ∈ D, f q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ioc (2 * r) P.card, ∑ D ∈ P.powersetCard j, ∏ q ∈ D, f q := by
          rw [hpart, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun D hD => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Finset.prod_nonneg fun q hq => hf_nn q ((Finset.mem_powersetCard.mp hD).1 hq))]
      _ ≤ ∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum fun j _ => elem_symm_le_pow_div_fact P f hf_nn j
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hmain_le : (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) ≤
      (X : ℝ) * Real.exp (-Λ) + (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ)) := by
    rw [hprod_split, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hprod_le_exp, htail_le]) hX_nn
  linarith [h1, h2, hswap, hmain_plus_err, hmain_le, hcard_le]

end ShiftedPrimeWindow
