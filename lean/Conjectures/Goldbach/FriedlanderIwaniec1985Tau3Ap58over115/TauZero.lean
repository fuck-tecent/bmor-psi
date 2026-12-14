import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic

/-!
# Zero frequency of the cubic correlation at prime powers

In the application of Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), §§3–4, the zero frequency can be
calculated separately.  Working on units, each extra multiplicative
convolution inserts the Gram kernel of an additive character.  On a prime
power all entries of that kernel connecting units to nonunits coincide.
-/

noncomputable section
namespace Dwork.Tau
open scoped ComplexConjugate Classical
open Finset

namespace ZeroFreq

variable {q : ℕ} [NeZero q]

/-- Ramanujan sum for the standard additive character. -/
def ram (t : ZMod q) : ℂ := ∑ x : (ZMod q)ˣ, phase (t * (x : ZMod q))

private lemma conj_phase (t : ZMod q) : conj (phase t) = phase (-t) :=
  (AddChar.map_neg_eq_conj _ _).symm

private lemma sum_units (f : ZMod q → ℂ) :
    (∑ x : (ZMod q)ˣ, f (x : ZMod q)) = ∑ x : ZMod q, if IsUnit x then f x else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => (x : ZMod q)) (fun x _ => mem_filter.mpr ⟨mem_univ _, x.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨(mem_filter.mp hx).2.unit, mem_univ _, rfl⟩

private def bad (q : ℕ) [NeZero q] := univ.filter (fun x : ZMod q => ¬ IsUnit x)

private lemma split_units (f : ZMod q → ℂ) :
    (∑ x : (ZMod q)ˣ, f (x : ZMod q)) + ∑ x ∈ bad q, f x = ∑ x, f x := by
  rw [sum_units, bad, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x <;> simp [hx]

lemma ram_mul (t : ZMod q) (u : (ZMod q)ˣ) : ram (t * (u : ZMod q)) = ram t := by
  unfold ram
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  rw [mul_assoc]
  rfl

lemma ram_unit {t : ZMod q} (h : IsUnit t) : ram t = ram (1 : ZMod q) := by
  simpa only [one_mul, h.unit_spec] using ram_mul (1 : ZMod q) h.unit

lemma ram_zero : ram (0 : ZMod q) = (q.totient : ℂ) := by
  simp [ram, ZMod.card_units_eq_totient]

lemma ram_trivial (t : ZMod q) : ‖ram t‖ ≤ (q : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa [ZMod.card_units_eq_totient] using (show (q.totient : ℝ) ≤ q by
    exact_mod_cast Nat.totient_le q)

private lemma card_bad (q : ℕ) [NeZero q] : (bad q).card = q - q.totient := by
  have h := split_units (q := q) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card_units_eq_totient,
    ZMod.card] at h
  have h' : q.totient + (bad q).card = q := by exact_mod_cast h
  omega

lemma ram_nonzero_bound {t : ZMod q} (ht : t ≠ 0) : ‖ram t‖ ≤ ((q - q.totient : ℕ) : ℝ) := by
  have h := split_units (q := q) (fun x => phase (t * x))
  rw [phase_orthog, ite_eq_right ht] at h
  rw [ram, eq_neg_of_add_eq_zero_left h, norm_neg]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [card_bad]

section Local
variable [IsLocalRing (ZMod q)]

omit [NeZero q] in
private lemma unit_add {x y : ZMod q} (hy : ¬ IsUnit y) :
    IsUnit (x + y) ↔ IsUnit x := by
  refine ⟨fun h => (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right hy, fun h => ?_⟩
  have hh : IsUnit (x + y + -y) := by simpa only [add_neg_cancel_right] using h
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh).resolve_right (by simpa using hy)

/-- Translate the group of units by a multiple of a nonunit. -/
private lemma ram_shift {v : ZMod q} (hv : ¬ IsUnit v) (t y : ZMod q) :
    ram t * phase (t * v * y) = ram t := by
  have h : ¬ IsUnit (v * y) := fun hx => hv (isUnit_of_mul_isUnit_left hx)
  rw [ram, sum_units (fun x => phase (t * x)), sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight (v * y)) _ _ fun x => ?_
  change _ = if IsUnit (x + v * y) then phase (t * (x + v * y)) else 0
  simp only [unit_add h, mul_add, phase_add, ← mul_assoc]
  split_ifs <;> simp

private lemma ram_vanish {v t : ZMod q} (hv : ¬ IsUnit v) (ht : t * v ≠ 0) : ram t = 0 := by
  have he := sum_congr (s₁ := univ) rfl fun y _ => ram_shift hv t y
  rw [← mul_sum, phase_orthog, ite_eq_right ht, mul_zero, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne _))

end Local

section PrimePower
variable {p f : ℕ} [Fact p.Prime]

private lemma card_bad_pow (hf : 1 ≤ f) : (bad (p ^ f)).card = p ^ (f - 1) := by
  have hp := (Fact.out : p.Prime).pos
  rw [card_bad, Nat.totient_prime_pow (Fact.out : p.Prime) hf, Nat.mul_sub, Nat.mul_one,
    ← pow_succ, Nat.sub_add_cancel hf]
  exact Nat.sub_sub_self (Nat.pow_le_pow_right hp (Nat.sub_le f 1))

lemma ram_bound (hf : 1 ≤ f) (t : ZMod (p ^ f)) :
    ‖ram t‖ ≤ (t.val.gcd (p ^ f) : ℝ) := by
  let : NeZero f := ⟨by omega⟩
  have hp := (Fact.out : p.Prime).pos
  by_cases ht : t = 0
  · subst t
    simpa only [ZMod.val_zero, Nat.gcd_zero_left] using ram_trivial (0 : ZMod (p ^ f))
  by_cases hd : t * p = 0
  · have h : p ^ f ∣ t.val * p := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hd
    have ht' : p ^ (f - 1) ∣ t.val := by
      refine Nat.dvd_of_mul_dvd_mul_left hp ?_
      rwa [← pow_succ', Nat.sub_add_cancel hf, Nat.mul_comm p t.val]
    refine (ram_nonzero_bound ht).trans ?_
    rw [← card_bad, card_bad_pow hf]
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pow_pos hp))
      (Nat.dvd_gcd ht' (pow_dvd_pow p (Nat.sub_le f 1)))
  rw [ram_vanish (ZMod.prime_natCast_not_isUnit_pow (Fact.out : p.Prime) hf) hd, norm_zero]
  exact Nat.cast_nonneg _

lemma ram_one (hf : 1 ≤ f) :
    ram (1 : ZMod (p ^ f)) = if f = 1 then -1 else 0 := by
  rcases hf.eq_or_lt with he | he
  · subst f
    rw [ite_eq_left rfl]
    suffices aux : ∀ (q : ℕ) [Fact q.Prime], ram (1 : ZMod q) = -1 from by
      let : Fact (p ^ 1).Prime := ⟨by simpa using (Fact.out : p.Prime)⟩
      exact aux (p ^ 1)
    intro p hp
    rw [ram, sum_units (fun x : ZMod p => phase (1 * x))]
    simp only [one_mul, isUnit_iff_ne_zero, ite_not]
    have hh := phase_orthog (1 : ZMod p)
    rw [ite_eq_right one_ne_zero] at hh
    simp only [one_mul] at hh
    have hx : ∀ x : ZMod p, (if x = 0 then (0 : ℂ) else phase x) =
        phase x - (if x = 0 then 1 else 0) := by
      intro x
      split_ifs with h
      · simp [h]
      simp
    simp_rw [hx, sum_sub_distrib, hh]
    simp
  · let : NeZero f := ⟨by omega⟩
    have hlt : p < p ^ f := by
      simpa only [pow_one] using pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt he
    rw [ite_eq_right he.ne']
    exact ram_vanish (ZMod.prime_natCast_not_isUnit_pow (Fact.out : p.Prime) hf)
      (by rw [one_mul, Ne, ZMod.natCast_eq_zero_iff]; exact
        fun h => (not_le.mpr hlt) (Nat.le_of_dvd (Fact.out : p.Prime).pos h))

end PrimePower

private def advance (F : ZMod q → ℂ) (t : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, phase (x : ZMod q) * F (t * (x⁻¹ : (ZMod q)ˣ).val)

private def corr (F : ZMod q → ℂ) (a b : ZMod q) : ℂ :=
  ∑ j : (ZMod q)ˣ, F (a * (j : ZMod q)) * conj (F (b * (j : ZMod q)))

private lemma corr_phase (a b : ZMod q) : corr phase a b = ram (a - b) := by
  unfold corr ram
  refine sum_congr rfl fun j _ => ?_
  rw [conj_phase, ← phase_add, sub_mul, sub_eq_add_neg]

private lemma corr_advance (F : ZMod q → ℂ) (a b : ZMod q) :
    corr (advance F) a b =
      ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ, phase ((x : ZMod q) - (y : ZMod q)) *
        corr F (a * (x⁻¹ : (ZMod q)ˣ).val) (b * (y⁻¹ : (ZMod q)ˣ).val) := by
  unfold corr advance
  simp only [map_sum, map_mul, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, phase_add, ← conj_phase, mul_right_comm a (j : ZMod q),
    mul_right_comm b (j : ZMod q)]
  ring

/-- Rearrange the two occurrences of the additive character, keeping the outer
summation domain arbitrary to separate its unit and nonunit parts later. -/
private lemma ram_pair {ι : Type} [Fintype ι] (e : ι → ZMod q) (a b : ZMod q) :
    (∑ z : ι, ram (a - e z) * ram (e z - b)) =
      ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
        phase (a * (x : ZMod q) - b * (y : ZMod q)) *
        ∑ z : ι, phase (((y : ZMod q) - (x : ZMod q)) * e z) := by
  simp only [ram, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [← phase_add, ← phase_add]
  congr 1
  ring

private lemma ram_square (a b : ZMod q) :
    (∑ z : ZMod q, ram (a - z) * ram (z - b)) = (q : ℂ) * ram (a - b) := by
  rw [ram_pair (fun z => z)]
  simp_rw [phase_orthog, sub_eq_zero, Units.val_inj]
  rw [ram, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · rw [ite_eq_left rfl, sub_mul, mul_comm]
  · intro y _ hy
    rw [ite_eq_right hy, mul_zero]
  simp

private lemma ram_inv_sub (x y : (ZMod q)ˣ) :
    ram ((x⁻¹ : (ZMod q)ˣ).val - (y⁻¹ : (ZMod q)ˣ).val) = ram ((y : ZMod q) - (x : ZMod q)) := by
  rw [← ram_mul _ (x * y), sub_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_left,
    mul_left_comm, inv_mul_cancel, mul_one]

omit [NeZero q] in
private lemma unit_inv_shift (a x : (ZMod q)ˣ) :
    (a : ZMod q) * ((a * x)⁻¹ : (ZMod q)ˣ).val = (x⁻¹ : (ZMod q)ˣ).val := by
  rw [← Units.val_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]

private lemma ram_advance (a b : (ZMod q)ˣ) :
    (∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ, phase ((x : ZMod q) - (y : ZMod q)) *
      ram ((a : ZMod q) * (x⁻¹ : (ZMod q)ˣ).val - (b : ZMod q) * (y⁻¹ : (ZMod q)ˣ).val)) =
    ∑ z : (ZMod q)ˣ, ram ((a : ZMod q) - (z : ZMod q)) * ram ((z : ZMod q) - (b : ZMod q)) := by
  rw [ram_pair (fun z : (ZMod q)ˣ => (z : ZMod q))]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x =>
    Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun y => ?_
  change _ = phase (((a * x : (ZMod q)ˣ) : ZMod q) - ((b * y : (ZMod q)ˣ) : ZMod q)) *
    ram ((a : ZMod q) * ((a * x)⁻¹ : (ZMod q)ˣ).val - (b : ZMod q) * ((b * y)⁻¹ : (ZMod q)ˣ).val)
  rw [unit_inv_shift, unit_inv_shift, ram_inv_sub, Units.val_mul, Units.val_mul]
  rfl

private lemma ram_scalar :
    (∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ, phase ((x : ZMod q) - (y : ZMod q))) =
      ram (1 : ZMod q) * ram (1 : ZMod q) := by
  simp only [ram, one_mul, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
  rw [sub_eq_add_neg, phase_add]
  rfl

private lemma advance_eq_K3 (t : ZMod q) : advance (advance phase) t = K3 t := by
  simp only [advance, K3, K, mul_sum, phase_add, one_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_inv_rev, Units.val_mul, mul_comm (y⁻¹ : (ZMod q)ˣ).val, ← mul_assoc,
    mul_assoc t]

private lemma S_eq_corr (a b : ZMod q) : S 0 a b = corr (advance (advance phase)) a b := by
  simp only [S, corr, advance_eq_K3, zero_mul, phase_zero, one_mul]

private lemma ram_restricted [IsLocalRing (ZMod q)] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) :
    (∑ z : (ZMod q)ˣ, ram (a - (z : ZMod q)) * ram ((z : ZMod q) - b)) =
      (q : ℂ) * ram (a - b) - (bad q).card * ram (1 : ZMod q) ^ 2 := by
  have hbad : (∑ z ∈ bad q, ram (a - z) * ram (z - b)) =
      (bad q).card * ram (1 : ZMod q) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have hn : ¬ IsUnit z := (mem_filter.mp hz).2
    have hz' : ¬ IsUnit (-z) := by simpa using hn
    have h₁ : IsUnit (a - z) := by
      rw [sub_eq_add_neg]
      exact (unit_add hz').mpr ha
    have h₂ : IsUnit (z - b) := by
      rw [sub_eq_add_neg, add_comm]
      exact (unit_add hn).mpr hb.neg
    rw [ram_unit h₁, ram_unit h₂, sq]
  rw [eq_sub_iff_add_eq, ← hbad, ← ram_square]
  exact split_units (fun z => ram (a - z) * ram (z - b))

private lemma corr_advance_of_ram [IsLocalRing (ZMod q)] (F : ZMod q → ℂ) (c d : ℂ)
    (hF : ∀ a b, IsUnit a → IsUnit b → corr F a b = c * ram (a - b) + d)
    (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) :
    corr (advance F) a b = c * ((q : ℂ) * ram (a - b) - (bad q).card * ram (1 : ZMod q) ^ 2) +
      d * ram (1 : ZMod q) ^ 2 := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [corr_advance, ← ram_restricted _ _ a.isUnit b.isUnit, ← ram_advance,
    sq (ram (1 : ZMod q)), ← ram_scalar]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hF _ _ (a.isUnit.mul (x⁻¹).isUnit) (b.isUnit.mul (y⁻¹).isUnit)]
  ring

section PrimePower
variable {p f : ℕ} [Fact p.Prime]

private lemma corr_two (hf : 1 ≤ f) (a b : ZMod (p ^ f)) (ha : IsUnit a) (hb : IsUnit b) :
    corr (advance phase) a b =
      ((p ^ f : ℕ) : ℂ) * ram (a - b) - if f = 1 then 1 else 0 := by
  let : NeZero f := ⟨by omega⟩
  rw [corr_advance_of_ram phase 1 0 (fun a b _ _ => by simp [corr_phase]) a b ha hb,
    ram_one hf, card_bad_pow hf]
  by_cases h : f = 1 <;> simp [h]

theorem S_zero_eq (hf : 1 ≤ f) (a b : ZMod (p ^ f)) (ha : IsUnit a) (hb : IsUnit b) :
    S 0 a b = ((p ^ f : ℕ) : ℂ) ^ 2 * ram (a - b) -
      (if f = 1 then ((p ^ f : ℕ) : ℂ) + 1 else 0) := by
  let : NeZero f := ⟨by omega⟩
  rw [S_eq_corr, corr_advance_of_ram (advance phase) ((p ^ f : ℕ) : ℂ)
        (-(if f = 1 then 1 else 0)) (corr_two hf) a b ha hb, ram_one hf, card_bad_pow hf]
  by_cases h : f = 1
  · subst f
    simp only [ite_true, Nat.sub_self, pow_zero, Nat.cast_one]
    ring
  · simp only [h, ite_false]
    ring

end PrimePower
end ZeroFreq

theorem S_zero_bound (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    (t₁ t₂ : ZMod (p ^ f)) (h₁ : IsUnit t₁) (h₂ : IsUnit t₂) :
    ‖S 0 t₁ t₂‖ ≤ 2 * ((p ^ f : ℕ) : ℝ) ^ 2 * ((t₁ - t₂).val.gcd (p ^ f) : ℝ) := by
  let Q : ℝ := ((p ^ f : ℕ) : ℝ)
  let G : ℝ := ((t₁ - t₂).val.gcd (p ^ f) : ℝ)
  have hq : 2 ≤ Q := by
    unfold Q
    have h := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : f ≠ 0)
    exact_mod_cast (show 2 ≤ p ^ f from h)
  have hg : 1 ≤ G := by
    unfold G
    exact_mod_cast (show 1 ≤ (t₁ - t₂).val.gcd (p ^ f) from
      Nat.gcd_pos_of_pos_right _ (Nat.pow_pos (Fact.out : p.Prime).pos))
  rw [ZeroFreq.S_zero_eq hf _ _ h₁ h₂]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hmain : Q ^ 2 * ‖ZeroFreq.ram (t₁ - t₂)‖ ≤ Q ^ 2 * G :=
    mul_le_mul_of_nonneg_left (ZeroFreq.ram_bound hf _) (sq_nonneg _)
  have hrem : ‖(if f = 1 then ((p ^ f : ℕ) : ℂ) + 1 else 0)‖ ≤ Q ^ 2 * G := by
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hg)
    split_ifs
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast, norm_one]
      change Q + 1 ≤ Q ^ 2
      nlinarith
    rw [norm_zero]
    exact sq_nonneg _
  exact (add_le_add hmain hrem).trans_eq (by rw [← two_mul, mul_assoc])

end Dwork.Tau
