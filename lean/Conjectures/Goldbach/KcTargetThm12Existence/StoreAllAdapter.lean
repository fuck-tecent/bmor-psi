import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP3

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def storeAfter (x : P.Space) (d : ℕ) : P.Memory := fun q =>
  if q.val ∣ x.1.val.2 ∧ ¬ q.val ∣ d then some (line q.val x.1.val.1) else x.2 q

def storeAllMatched (x y : P.Space) : Prop :=
  P.coherent x.1.val x.2 ∧ P.coherent y.1.val y.2 ∧
    y.2 = P.storeAfter x (divisor x.1.val y.1.val)

def storeAllLive (m : ℕ) (x y : P.Space) : Prop :=
  P.allowed x.1.val y.1.val ∧ rawDet x.1.val y.1.val ∧
    (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.storeAllMatched x y

private theorem incoming_atoms {u v : Vertex} (hv : v ∈ P.states)
    (hmul : v.2 = incoming u v * divisor u v) :
    (∏ q : P.primes, if q.val ∣ incoming u v then atom (Option (ZMod q.val)) else 1) =
      primeMass (incoming u v) := by
  let a := incoming u v
  have han : a ≠ 0 := by
    intro h
    change v.2 = a * divisor u v at hmul
    exact (P.state_props hv).2.1 (by simpa only [h, zero_mul] using hmul)
  let Q := Finset.univ.filter (fun q : P.primes => q.val ∣ a)
  have himg : Q.image Subtype.val = a.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, han⟩
    · intro hp
      have hdv : p ∣ v.2 := hmul ▸ (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right _ _)
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hdv, (P.state_props hv).2.1⟩⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  rw [primeMass, ← himg, Finset.prod_image Subtype.val_injective.injOn]
  dsimp only [Q]
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun q _ => by rw [prime_line_mass]

/-- The stored factors preserve their individual state weights. The factors which
arrive for the first time contribute one atom each to the new weight and the move. -/
theorem storeAll_weight_transition (hH : 4 ≤ P.H) {x y : P.Space}
    (hallowed : P.allowed x.1.val y.1.val) (hmatched : P.storeAllMatched x y) :
    P.weight y = P.weight x * primeMass (incoming x.1.val y.1.val) ∧
      |P.lineTransition x.1.val x.2 y.1.val y.2| ≤ primeMass (incoming x.1.val y.1.val) := by
  let u := x.1.val
  let v := y.1.val
  let a := incoming u v
  let d := divisor u v
  let w (q : P.primes) := if q.val ∣ a then atom (Option (ZMod q.val)) else (1 : ℝ)
  have har := P.allowed_arithmetic hH x.1.property y.1.property hallowed
  have hmul : v.2 = a * d := har.2.2.2.1
  have hw : ∏ q, w q = primeMass a := P.incoming_atoms y.1.property hmul
  obtain ⟨hcx, hcy, hstore⟩ := hmatched
  have hlocal (q : P.primes) :
      lineMass (P.flag v q) (y.2 q) = lineMass (P.flag u q) (x.2 q) * w q ∧
        |lineStep (P.flag u q) (x.2 q) (P.flag v q) (y.2 q)| ≤ w q := by
    have hp := (P.primeFact q).out
    have hqa : q.val ∣ a ↔ ¬ q.val ∣ u.2 ∧ q.val ∣ v.2 := by
      constructor
      · intro ha
        exact ⟨fun hu => hp.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd ha hu),
          hmul ▸ ha.trans (dvd_mul_right _ _)⟩
      · rintro ⟨hu, hv⟩
        have hd : ¬ q.val ∣ d := fun h => hu (h.trans (Nat.gcd_dvd_left _ _))
        rw [hmul] at hv
        exact (hp.dvd_mul.mp hv).resolve_right hd
    have ht (hq : q.val ∣ u.2 ∧ ¬ q.val ∣ d) : y.2 q = some (line q.val u.1) := by
      rw [hstore]
      exact ite_eq_left hq
    have ht' (hq : ¬ (q.val ∣ u.2 ∧ ¬ q.val ∣ d)) : y.2 q = x.2 q := by
      rw [hstore]
      exact ite_eq_right hq
    by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
    · have hd : q.val ∣ d := Nat.dvd_gcd hu hv
      have hdet : (q.val : ℤ) ∣ det u.1 v.1 :=
        (show (q.val : ℤ) ∣ (d : ℤ) by exact_mod_cast hd).trans hallowed.2.2.2.2
      have hline : line q.val u.1 = line q.val v.1 :=
        (line_eq_iff (P.state_props x.1.property).1 (P.state_props y.1.property).1).mpr hdet
      simp [w, hqa, hu, hv, flag, primeFlags, hcx q hu, hcy q hv, lineStep, lineMass, hline, hit]
    · have hd : ¬ q.val ∣ d := fun h => hv (h.trans (Nat.gcd_dvd_right _ _))
      have h := ht ⟨hu, hd⟩
      have hnonneg : 0 ≤ 1 - atom (Option (ZMod q.val)) := sub_nonneg.mpr atom_le_one
      have hle : 1 - atom (Option (ZMod q.val)) ≤ 1 := sub_le_self _ atom_nonneg
      simpa [w, hqa, hu, hv, flag, primeFlags, hcx q hu, h, lineStep, lineMass, hit,
        abs_of_nonneg hnonneg] using hle
    · have he := ht' (fun h => hu h.1)
      have hxq := he.symm.trans (hcy q hv)
      simp [w, hqa, hu, hv, flag, primeFlags, hxq, hcy q hv, lineStep, lineMass,
        abs_of_nonneg atom_nonneg]
    · have he := ht' (fun h => hu h.1)
      rw [he]
      simp [w, hqa, hu, hv, flag, primeFlags, lineStep, lineMass]
  constructor
  · change P.weight y = P.weight x * primeMass a
    rw [← hw]
    unfold weight
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (P.κ * ·) (Finset.prod_congr rfl fun q _ => (hlocal q).1)
  · rw [← hw, lineTransition, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun q _ => (hlocal q).2)

private theorem storeAll_incoming_mass_le (hH : 4 ≤ P.H) (hY : 0 < P.Y)
    {x y : P.Space} (hallow : P.allowed x.1.val y.1.val) :
    primeMass (incoming x.1.val y.1.val) ≤ (1 : ℝ) / P.Y := by
  let a := incoming x.1.val y.1.val
  have ha := (P.allowed_arithmetic hH x.1.property y.1.property hallow).1
  have hsquarefree : Squarefree a := by
    have hf := factors_spec ha
    change Squarefree (incoming x.1.val y.1.val)
    rw [hf.2]
    exact (ADPARAMS_sqfree_prod _ _ (fun i hi => (hf.1 i hi).1) (factors_inj hH ha)).1
  have hYa : P.Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hallow.2.1).1).1
  have hY' : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  calc
    _ ≤ ∏ p ∈ a.primeFactors, (1 : ℝ) / (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
        (by linarith)
    _ = (1 : ℝ) / a := by
      simp only [one_div, Finset.prod_inv_distrib]
      congr 1
      simpa only [Nat.cast_prod] using
        congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsquarefree)
    _ ≤ _ := one_div_le_one_div_of_le hY' (by exact_mod_cast hYa)

/-- The bound (C.3) for the weighted raw matrix entry on a matched store-all move. -/
theorem storeAll_normalized_entry
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hY : 0 < P.Y)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hV : 0 < VV P.lam P.H P.Jp) {m : ℕ} {x y : P.Space}
    (h : P.storeAllLive m x y) :
    P.weight x * ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ ≤
      P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ)) * (Real.sqrt (P.weight x) * Real.sqrt (P.weight y)) := by
  obtain ⟨hallow, _, hx, hy, hmatch⟩ := h
  let a := incoming x.1.val y.1.val
  obtain ⟨hw, hstep⟩ := P.storeAll_weight_transition hH hallow hmatch
  have hraw (u : ℤ) (b₁ b₂ : ℕ) : ‖rawKernel P.ψ P.Y u b₁ b₂‖ ≤ 1 := by
    unfold rawKernel
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ _).1]
      exact (hψ _).2
    · simp
  have hentry : ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ ≤ P.scalarFactor * primeMass a := by
    simp only [kernelMatrix, hx, hy, hallow, and_self, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ P.scalarFactor * 1 * primeMass a := by
        apply mul_le_mul
        · apply mul_le_mul
          · simpa only [Complex.norm_real, Real.norm_eq_abs] using P.prefactor_norm hallow hD hη hV
          · exact hraw _ _ _
          · positivity
          · exact P.factor_nonneg hV
        · exact hstep
        · positivity
        · exact mul_nonneg (P.factor_nonneg hV) zero_le_one
      _ = _ := by rw [mul_one]
  have hsqrt :
      Real.sqrt (P.weight x) * Real.sqrt (P.weight y) * Real.sqrt (primeMass a) =
        P.weight x * primeMass a := by
    rw [hw, Real.sqrt_mul (P.weight_nonneg x)]
    change Real.sqrt (P.weight x) * (Real.sqrt (P.weight x) * Real.sqrt (primeMass a)) *
      Real.sqrt (primeMass a) = _
    calc
      _ = (Real.sqrt (P.weight x)) ^ 2 * (Real.sqrt (primeMass a)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (P.weight_nonneg x), Real.sq_sqrt (primeMass_pos a).le]
  calc
    _ ≤ P.weight x * (P.scalarFactor * primeMass a) :=
      mul_le_mul_of_nonneg_left hentry (P.weight_nonneg x)
    _ = P.scalarFactor * (Real.sqrt (P.weight x) * Real.sqrt (P.weight y)) *
        Real.sqrt (primeMass a) := by rw [mul_assoc, hsqrt]; ring
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (P.storeAll_incoming_mass_le hH hY hallow))
          (P.factor_nonneg hV)) (by positivity)

abbrev StoreRow := Σ x : P.Space, ↥(P.cofactors x.1.val.2)

/-- Columns in a block carry the terminal memory. Each row can contribute only
to the block reached by storing the primes of its departing factor. -/
def storeBlock (m : ℕ) (n : P.Memory) (r : P.StoreRow) (v : P.states) : ℝ :=
  if r.2.val = divisor r.1.1.val v.val ∧ P.storeAllLive m r.1 (v, n) then 1 else 0

def storeBlockOn (G : P.states → Prop) (m : ℕ) (n : P.Memory) (r : P.StoreRow) (v : P.states) : ℝ :=
  if G r.1.1 ∧ G v then P.storeBlock m n r v else 0

theorem storeBlock_nonzero {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (h : P.storeBlock m n r v ≠ 0) :
    r.2.val = divisor r.1.1.val v.val ∧ P.storeAllLive m r.1 (v, n) := by
  by_contra h'
  exact h (by simp only [storeBlock, h', ite_false])

theorem storeBlockOn_nonzero {G : P.states → Prop} {m : ℕ} {n : P.Memory} {r : P.StoreRow}
    {v : P.states} (h : P.storeBlockOn G m n r v ≠ 0) :
    G r.1.1 ∧ G v ∧ r.2.val = divisor r.1.1.val v.val ∧ P.storeAllLive m r.1 (v, n) := by
  have hG : G r.1.1 ∧ G v := by
    by_contra hg
    exact h (by simp only [storeBlockOn, hg, ite_false])
  rw [storeBlockOn, ite_eq_left hG] at h
  exact ⟨hG.1, hG.2, P.storeBlock_nonzero h⟩

theorem storeAllLive_departing_line (hH : 4 ≤ P.H) {m : ℕ} {x y : P.Space}
    (h : P.storeAllLive m x y) (q : P.primes)
    (hq : q.val ∣ departing x.1.val y.1.val) :
    y.2 q = some (line q.val x.1.val.1) := by
  have har := P.allowed_arithmetic hH y.1.property x.1.property (P.allowed_symm h.1)
  have heq : incoming y.1.val x.1.val = departing x.1.val y.1.val := by
    simp [incoming, departing, divisor, Nat.gcd_comm]
  rw [heq] at har
  have hqu : q.val ∣ x.1.val.2 := har.2.2.2.1 ▸ hq.trans (dvd_mul_right _ _)
  have hqv : ¬ q.val ∣ y.1.val.2 := fun hqv =>
    (P.primeFact q).out.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd hq hqv)
  have hqd : ¬ q.val ∣ divisor x.1.val y.1.val := fun hqd =>
    hqv (hqd.trans (Nat.gcd_dvd_right _ _))
  rw [h.2.2.2.2.2.2]
  exact ite_eq_left ⟨hqu, hqd⟩

def storeRowVector (f : P.Space → ℝ) (n : P.Memory) (r : P.StoreRow) : ℝ :=
  if P.storeAfter r.1 r.2.val = n then f r.1 else 0

theorem storeRows_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (f : P.Space → ℝ) :
    ∑ n, ∑ r, P.storeRowVector f n r ^ 2 ≤ (P.slotNumber : ℝ) * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ r : P.StoreRow, f r.1 ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      simp [storeRowVector, ite_pow]
    _ = ∑ x : P.Space, ∑ _d : ↥(P.cofactors x.1.val.2), f x ^ 2 := by
      rw [Fintype.sum_sigma]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast P.cofactors_card hH hJ x.1.property) (sq_nonneg (f x))

theorem storeCols_energy (f : P.Space → ℝ) :
    (∑ n : P.Memory, ∑ v : P.states, f (v, n) ^ 2) = ∑ y : P.Space, f y ^ 2 := by
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Each live move appears once, in the block of its terminal memory and the row
selected by the gcd of the two vertex labels. -/
theorem sum_storeBlocks (m : ℕ) (f g : P.Space → ℝ) :
    (∑ n, ∑ r : P.StoreRow, ∑ v : P.states,
      P.storeBlock m n r v * (P.storeRowVector f n r * g (v, n))) =
    ∑ x : P.Space, ∑ y : P.Space, if P.storeAllLive m x y then f x * g y else 0 := by
  have hlocal (n : P.Memory) (x : P.Space) (v : P.states) :
      (∑ d : ↥(P.cofactors x.1.val.2),
        P.storeBlock m n ⟨x, d⟩ v * (P.storeRowVector f n ⟨x, d⟩ * g (v, n))) =
      if P.storeAllLive m x (v, n) then f x * g (v, n) else 0 := by
    by_cases h : P.storeAllLive m x (v, n)
    · let d₀ : ↥(P.cofactors x.1.val.2) := ⟨divisor x.1.val v.val,
        (P.admissible_divisor x.1.property h.1).2⟩
      have hstore : P.storeAfter x d₀.val = n := (h.2.2.2.2.2.2).symm
      rw [ite_eq_left h, Finset.sum_eq_single d₀]
      · simp [storeBlock, storeRowVector, d₀, h, hstore]
      · intro d _ hd
        have hne : d.val ≠ divisor x.1.val v.val := fun he => hd (Subtype.ext he)
        simp [storeBlock, hne]
      · simp
    · simp [storeBlock, h]
  calc
    _ = ∑ n : P.Memory, ∑ x : P.Space, ∑ d : ↥(P.cofactors x.1.val.2), ∑ v : P.states,
      P.storeBlock m n ⟨x, d⟩ v * (P.storeRowVector f n ⟨x, d⟩ * g (v, n)) := by
        simp only [Fintype.sum_sigma]
    _ = ∑ n : P.Memory, ∑ x : P.Space, ∑ v : P.states, ∑ d : ↥(P.cofactors x.1.val.2),
      P.storeBlock m n ⟨x, d⟩ v * (P.storeRowVector f n ⟨x, d⟩ * g (v, n)) := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n : P.Memory, ∑ x : P.Space, ∑ v : P.states,
      if P.storeAllLive m x (v, n) then f x * g (v, n) else 0 := by
        simp only [hlocal]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]

end

end KcThm26.CM.MomentParams
