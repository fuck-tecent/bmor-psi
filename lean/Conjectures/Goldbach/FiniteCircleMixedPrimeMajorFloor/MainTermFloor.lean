import Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor.Defs

/-!
Main-term arithmetic floor and kernel integral tail bounds for
`Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor`.
-/

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory intervalIntegral

namespace Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux

private noncomputable def phase (m h a : ℕ) : ℂ :=
  e ((h : ℝ) * (a : ℝ) / (m : ℝ))

private lemma phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase e
  push_cast
  congr 1
  ring

private lemma phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private lemma phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q * r) h ((r * a + q * b) % (q * r)) = phase q h a * phase r h b := by
  have : NeZero (q * r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← e_add]
  congr 1
  push_cast
  have qnz : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

private lemma ram_eq_phase (q h : ℕ) :
    ram q h = ∑ a ∈ unitsBelow q, phase q h a := by
  rfl

lemma ram_coprime_eq_ram_one {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d) :
    ram d a = ram d 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ram_eq_phase, ram_eq_phase]
  refine Finset.sum_bij (fun r _ => (a * r) % d) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    change Nat.gcd ((a * r) % d) d = 1
    rw [← Nat.gcd_rec]
    exact (ha.mul_left hr'.2).symm
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_filter.mp hr₁
    have h2 := Finset.mem_filter.mp hr₂
    have hmod : Nat.ModEq d (a * r₁) (a * r₂) := heq
    exact (Nat.ModEq.cancel_left_of_coprime ha.symm hmod).eq_of_lt_of_lt
      (Finset.mem_range.mp h1.1) (Finset.mem_range.mp h2.1)
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    let invA : ℕ := ((a : ZMod d)⁻¹).val
    have hunit : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr ha
    have hmul_inv : (a : ZMod d) * (invA : ZMod d) = 1 := by
      dsimp only [invA]
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit]
    let r : ℕ := (invA * u) % d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hmod_r : (a : ZMod d) * (r : ZMod d) = (u : ZMod d) := by
      dsimp only [r]
      rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hmul_inv, one_mul]
    have hcop_r : Nat.Coprime r d := by
      have hu_unit : IsUnit (u : ZMod d) := (ZMod.isUnit_iff_coprime u d).mpr hu'.2
      have hprod_unit : IsUnit ((a : ZMod d) * (r : ZMod d)) := hmod_r ▸ hu_unit
      exact (ZMod.isUnit_iff_coprime r d).mp (isUnit_of_mul_isUnit_right hprod_unit)
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hcop_r⟩, ?_⟩
    have hcast : (((a * r) % d : ℕ) : ZMod d) = (u : ZMod d) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hmod_r]
    simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hd),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hu'.1)] using congrArg ZMod.val hcast
  · intro r _
    rw [phase_character, phase_character, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one, one_mul]

private lemma ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := by
  rw [ram_eq_phase, ram_eq_phase, ram_eq_phase]
  let combine (x : ℕ × ℕ) := (r * x.1 + q * x.2) % (q * r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q * r) := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r * a + q * b) % (q * r)) (q * r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q * r) (r * a + q * b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact hc.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact hc.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc1, hd⟩ := Finset.mem_product.mp hcd
    have congruence : r * a + q * b ≡ r * c + q * d [MOD q * r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r * a ≡ r * c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hc reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc1).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q * b ≡ q * d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hc.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q * r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul hc]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun x _ => phase_pair q r h x.1 x.2 hq hr

private lemma ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := by
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ Finset.range q, e ((h : ℝ) * (a : ℝ) / (q : ℝ)) = if q ∣ h then (q : ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a _
          exact Finset.mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [e]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (Finset.range m).image (fun b => p * b)
  have hsub : mult ⊆ Finset.range (p ^ (j + 1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hp.pos
  have hfilter : unitsBelow (p ^ (j + 1)) = Finset.range (p ^ (j + 1)) \ mult := by
    unfold unitsBelow
    rw [Finset.sdiff_eq_filter]
    apply Finset.filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨b, Finset.mem_range.mpr ?_, rfl⟩
      rw [Finset.mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, e ((h : ℝ) * (a : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ)) =
      ∑ b ∈ Finset.range m, e ((h : ℝ) * (b : ℝ) / (m : ℝ)) := by
    rw [show mult = (Finset.range m).image (fun b => p * b) from rfl,
      Finset.sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  unfold ram
  rw [hfilter, ← full _ (pow_pos hp.pos (j + 1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

lemma ram_one (h : ℕ) : ram 1 h = 1 := by
  simp [ram, unitsBelow, e]

private lemma ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

private lemma ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

lemma norm_ram_one_le_one (d : ℕ) (hd : 0 < d) : ‖ram d 1‖ ≤ 1 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [ram_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ j =>
      rw [ram_unit_power hp j 1 (by simp)]
      split_ifs <;> simp
  | coprime a b ha hb hab ia ib =>
    rw [ram_mul (by omega) (by omega) hab, norm_mul]
    have h1 := ia (by omega)
    have h2 := ib (by omega)
    nlinarith [norm_nonneg (ram a 1), norm_nonneg (ram b 1)]

noncomputable def localCoefficient (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

noncomputable def coefficient (q n : ℕ) : ℂ :=
  (ram q 1 / (q.totient : ℂ)) ^ 2 * (starRingEnd ℂ) (ram q n)

private lemma coefficient_one (n : ℕ) : coefficient 1 n = 1 := by
  simp [coefficient, ram_one]

private lemma coefficient_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    coefficient (q * r) n = coefficient q n * coefficient r n := by
  unfold coefficient
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

private lemma coefficient_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coefficient p n = (localCoefficient p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coefficient, ram_prime hp, ram_prime hp, ite_eq_right hone,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoefficient, hd] <;> field_simp

private lemma coefficient_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coefficient (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coefficient, h]

private lemma coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private lemma coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      coefficient_mul hprime.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

lemma coefficient_im_eq_zero {q : ℕ} (hq : 0 < q) (n : ℕ) : (coefficient q n).im = 0 := by
  by_cases hsq : Squarefree q
  · have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have h := coefficient_prime_product n q.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hprod] at h
    rw [h, Complex.ofReal_im]
  · rw [coefficient_not_squarefree n hq hsq, Complex.zero_im]

private noncomputable def badFactor (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private lemma badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by
  unfold badFactor; positivity

private lemma odd_tail_telescope (m : ℕ) :
    ∏ k ∈ Finset.range m, (1 + 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2)) ≤
      (18 : ℝ) / 17 * ((4 * ((m + 5 : ℕ) : ℝ) - 3) / (4 * ((m + 5 : ℕ) : ℝ) - 2)) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hfac_nonneg : 0 ≤ 1 + 1 / (4 * ((m + 5 : ℕ) : ℝ) ^ 2) := by positivity
    apply (mul_le_mul_of_nonneg_right ih hfac_nonneg).trans
    set k : ℝ := ((m + 5 : ℕ) : ℝ)
    have hk5 : (5 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 5 ≤ m + 5)
    have hk_next : ((m + 1 + 5 : ℕ) : ℝ) = k + 1 := by
      dsimp only [k]; push_cast; ring
    rw [hk_next]
    have h1 : 0 < 4 * k ^ 2 := by positivity
    have h2 : 0 < 4 * k - 2 := by linarith
    have h3 : 0 < 4 * (k + 1) - 2 := by linarith
    field_simp
    nlinarith

private lemma odd_tail_prod_le {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p ∧ 11 ≤ p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 18 / 17 := by
  let f : ℕ → ℕ := fun p => (p - 1) / 2 - 5
  have hf_inj : Set.InjOn f (↑s) := by
    intro p hp q hq heq
    obtain ⟨⟨kp, rfl⟩, hp11⟩ := hs p hp
    obtain ⟨⟨kq, rfl⟩, hq11⟩ := hs q hq
    dsimp only [f] at heq
    omega
  have hf_eq : ∀ p ∈ s, 1 + badFactor p = 1 + 1 / (4 * (((f p + 5 : ℕ) : ℝ)) ^ 2) := by
    intro p hp
    obtain ⟨⟨kp, rfl⟩, hp11⟩ := hs p hp
    have hfp : f (2 * kp + 1) + 5 = kp := by dsimp only [f]; omega
    rw [hfp]
    unfold badFactor
    push_cast
    ring
  let M := (s.image f).sup id + 1
  have hsub : s.image f ⊆ Finset.range M := by
    intro x hx
    rw [Finset.mem_range]
    have hle : x ≤ (s.image f).sup id := Finset.le_sup (f := id) hx
    omega
  calc
    ∏ p ∈ s, (1 + badFactor p)
        = ∏ p ∈ s, (1 + 1 / (4 * (((f p + 5 : ℕ) : ℝ)) ^ 2)) :=
          Finset.prod_congr rfl hf_eq
    _ = ∏ k ∈ s.image f, (1 + 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2)) :=
          (Finset.prod_image (f := fun k => 1 + 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2)) hf_inj).symm
    _ ≤ ∏ k ∈ Finset.range M, (1 + 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2)) := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
          · intro k _; positivity
          · intro k _ _; linarith [show (0 : ℝ) ≤ 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2) by positivity]
    _ ≤ (18 : ℝ) / 17 * ((4 * ((M + 5 : ℕ) : ℝ) - 3) / (4 * ((M + 5 : ℕ) : ℝ) - 2)) :=
          odd_tail_telescope M
    _ ≤ 18 / 17 := by
          have hden : 0 < 4 * ((M + 5 : ℕ) : ℝ) - 2 := by
            have : (5 : ℝ) ≤ ((M + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ M + 5)
            linarith
          have hfrac : (4 * ((M + 5 : ℕ) : ℝ) - 3) / (4 * ((M + 5 : ℕ) : ℝ) - 2) ≤ 1 := by
            rw [div_le_one hden]
            linarith
          nlinarith

private lemma prod_odd_primes_bad_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 185 / 128 := by
  let s11 := ((s.erase 3).erase 5).erase 7
  have hs11 : ∀ p ∈ s11, Odd p ∧ 11 ≤ p := by
    intro p hp
    have h7 := Finset.mem_erase.mp hp
    have h5 := Finset.mem_erase.mp h7.2
    have h3 := Finset.mem_erase.mp h5.2
    obtain ⟨hpr, hp2⟩ := hs p h3.2
    have hodd : Odd p := hpr.odd_of_ne_two (by omega)
    have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hpr
    rcases hodd with ⟨k, hk⟩
    exact ⟨⟨k, hk⟩, by omega⟩
  have hsub : s ⊆ insert 3 (insert 5 (insert 7 s11)) := by
    intro p hp
    by_cases h3 : p = 3
    · simp [h3]
    · by_cases h5 : p = 5
      · simp [h5]
      · by_cases h7 : p = 7
        · simp [h7]
        · simp [s11, h3, h5, h7, hp]
  have h3_not : (3 : ℕ) ∉ insert 5 (insert 7 s11) := by simp [s11]
  have h5_not : (5 : ℕ) ∉ insert 7 s11 := by simp [s11]
  have h7_not : (7 : ℕ) ∉ s11 := by simp [s11]
  calc
    ∏ p ∈ s, (1 + badFactor p)
        ≤ ∏ p ∈ insert 3 (insert 5 (insert 7 s11)), (1 + badFactor p) := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
          · intro p _; linarith [badFactor_nonneg p]
          · intro p _ _; linarith [badFactor_nonneg p]
    _ = (1 + badFactor 3) * ((1 + badFactor 5) * ((1 + badFactor 7) * ∏ p ∈ s11, (1 + badFactor p))) := by
          rw [Finset.prod_insert h3_not, Finset.prod_insert h5_not, Finset.prod_insert h7_not]
    _ ≤ (1 + badFactor 3) * ((1 + badFactor 5) * ((1 + badFactor 7) * (18 / 17))) := by
          have ht := odd_tail_prod_le hs11
          have h3p : 0 ≤ 1 + badFactor 3 := by linarith [badFactor_nonneg 3]
          have h5p : 0 ≤ 1 + badFactor 5 := by linarith [badFactor_nonneg 5]
          have h7p : 0 ≤ 1 + badFactor 7 := by linarith [badFactor_nonneg 7]
          gcongr
    _ = 185 / 128 := by norm_num [badFactor]

private lemma reindex_denominators (Q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Finset.Icc 1 Q, (coefficient q n).re * W q) =
    ∑ t ∈ ((Finset.range (Q + 1)).filter Nat.Prime).powerset,
      (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (Finset.range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_not_squarefree n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
          Nat.prime_of_mem_primeFactors hp⟩
    have hc := coefficient_prime_product n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub,
      fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [coefficient_prime_product n t (hprime ht), Complex.ofReal_re]

private lemma odd_nonempty_prod_ge_three {B t : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) (ht : t ⊆ B) (hne : t.Nonempty) :
    3 ≤ ∏ p ∈ t, p := by
  obtain ⟨p0, hp0⟩ := hne
  have hp0_ge : 3 ≤ p0 := (hB p0 (ht hp0)).2
  have hprod_ge : p0 ≤ ∏ p ∈ t, p := by
    rw [← Finset.mul_prod_erase t (fun x => x) hp0]
    have hrest : 1 ≤ ∏ p ∈ t.erase p0, p :=
      Finset.one_le_prod fun p hp => (hB p (ht (Finset.mem_erase.mp hp).2)).1.one_le
    exact Nat.le_mul_of_pos_right p0 hrest
  omega

private lemma prod_le_six_imp {B t : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) (ht : t ⊆ B) (hne : t.Nonempty)
    (hle : ∏ p ∈ t, p ≤ 6) : t = {3} ∨ t = {5} := by
  obtain ⟨p0, hp0⟩ := hne
  have hp0_pr := hB p0 (ht hp0)
  have hrest_eq : ∏ p ∈ t.erase p0, p = 1 := by
    by_contra hne1
    have hrest_ne : (t.erase p0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hne1 (by simp [hemp])
    have hrest_ge3 : 3 ≤ ∏ p ∈ t.erase p0, p :=
      odd_nonempty_prod_ge_three hB (fun p hp => ht (Finset.mem_erase.mp hp).2) hrest_ne
    have hprod_eq : p0 * ∏ x ∈ t.erase p0, x = ∏ x ∈ t, x :=
      Finset.mul_prod_erase t (fun x => x) hp0
    have hp0_3 : 3 ≤ p0 := hp0_pr.2
    nlinarith
  have herase_emp : t.erase p0 = ∅ := by
    by_contra hne_e
    have h3 := odd_nonempty_prod_ge_three hB (fun p hp => ht (Finset.mem_erase.mp hp).2)
      (Finset.nonempty_iff_ne_empty.mpr hne_e)
    omega
  have ht_sing : t = {p0} := by
    ext x
    constructor
    · intro hx
      by_cases hxp : x = p0
      · simp [hxp]
      · exfalso
        have : x ∈ t.erase p0 := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rw [herase_emp] at this
        exact Finset.notMem_empty x this
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact hp0
  rw [ht_sing, Finset.prod_singleton] at hle
  have h4 : p0 ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp0_pr.1
  have h6 : p0 ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp0_pr.1
  have hcases : p0 = 3 ∨ p0 = 5 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl ht_sing
  · exact Or.inr ht_sing

private lemma prod_le_eight_imp {B t : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) (ht : t ⊆ B) (hne : t.Nonempty)
    (hle : ∏ p ∈ t, p ≤ 8) : t = {3} ∨ t = {5} ∨ t = {7} := by
  obtain ⟨p0, hp0⟩ := hne
  have hp0_pr := hB p0 (ht hp0)
  have hrest_eq : ∏ p ∈ t.erase p0, p = 1 := by
    by_contra hne1
    have hrest_ne : (t.erase p0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hne1 (by simp [hemp])
    have hrest_ge3 : 3 ≤ ∏ p ∈ t.erase p0, p :=
      odd_nonempty_prod_ge_three hB (fun p hp => ht (Finset.mem_erase.mp hp).2) hrest_ne
    have hprod_eq : p0 * ∏ x ∈ t.erase p0, x = ∏ x ∈ t, x :=
      Finset.mul_prod_erase t (fun x => x) hp0
    have hp0_3 : 3 ≤ p0 := hp0_pr.2
    nlinarith
  have herase_emp : t.erase p0 = ∅ := by
    by_contra hne_e
    have h3 := odd_nonempty_prod_ge_three hB (fun p hp => ht (Finset.mem_erase.mp hp).2)
      (Finset.nonempty_iff_ne_empty.mpr hne_e)
    omega
  have ht_sing : t = {p0} := by
    ext x
    constructor
    · intro hx
      by_cases hxp : x = p0
      · simp [hxp]
      · exfalso
        have : x ∈ t.erase p0 := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rw [herase_emp] at this
        exact Finset.notMem_empty x this
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact hp0
  rw [ht_sing, Finset.prod_singleton] at hle
  have h4 : p0 ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp0_pr.1
  have h6 : p0 ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp0_pr.1
  have h8 : p0 ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp0_pr.1
  have hcases : p0 = 3 ∨ p0 = 5 ∨ p0 = 7 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ht_sing
  · exact Or.inr (Or.inl ht_sing)
  · exact Or.inr (Or.inr ht_sing)

private lemma negative_factors_nonneg {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ 2 < p)
    (W : ℕ → ℝ) (hW_bound : ∀ q ∈ Finset.Icc 1 105, |W q - (H : ℝ) / 2| ≤ ((q : ℝ) / 210) * (H : ℝ))
    (hW_cut : ∀ q, 105 < q → W q = 0) {d : ℕ} (hd : 0 < d) :
    0 ≤ ∑ t ∈ B.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
  classical
  by_cases hd105 : 105 < d
  · have hzero : ∀ t ∈ B.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) = 0 := by
      intro t ht
      have hprod_pos : 1 ≤ ∏ p ∈ t, p :=
        Finset.one_le_prod fun p hp => (hB p (Finset.mem_powerset.mp ht hp)).1.one_le
      have hgt : 105 < d * ∏ p ∈ t, p := lt_of_lt_of_le hd105 (Nat.le_mul_of_pos_right d hprod_pos)
      rw [hW_cut _ hgt, mul_zero]
    rw [Finset.sum_eq_zero hzero]
  · have hd105' : d ≤ 105 := le_of_not_gt hd105
    have hH_pos : (0 : ℝ) < (H : ℝ) := H_pos
    have hWd_lb : (1 / 2 - (d : ℝ) / 210) * (H : ℝ) ≤ W d := by
      have h := (abs_le.mp (hW_bound d (Finset.mem_Icc.mpr ⟨hd, hd105'⟩))).1
      linarith
    have hW_abs_le_H : ∀ q : ℕ, 1 ≤ q → |W q| ≤ (H : ℝ) := by
      intro q hq1
      by_cases hq105 : 105 < q
      · rw [hW_cut q hq105, abs_zero]; exact hH_pos.le
      · have h := abs_le.mp (hW_bound q (Finset.mem_Icc.mpr ⟨hq1, by omega⟩))
        have hqR : (q : ℝ) ≤ 105 := by exact_mod_cast (by omega : q ≤ 105)
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hmul : ((q : ℝ) / 210) * (H : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) := by
          have : (q : ℝ) / 210 ≤ 1 / 2 := by linarith
          exact mul_le_mul_of_nonneg_right this hH_pos.le
        rw [abs_le]
        constructor
        · linarith [h.1]
        · calc
            W q = (W q - (H : ℝ) / 2) + (H : ℝ) / 2 := by ring
            _ ≤ ((q : ℝ) / 210) * (H : ℝ) + (H : ℝ) / 2 := add_le_add h.2 le_rfl
            _ ≤ (1 / 2 : ℝ) * (H : ℝ) + (H : ℝ) / 2 := add_le_add hmul le_rfl
            _ = (H : ℝ) := by ring
    let P := B.powerset.erase ∅
    have hempty : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.sum_erase_add _ _ hempty]
    simp only [Finset.prod_empty, mul_one, one_mul]
    have hterm_ge : ∀ t ∈ P,
        -(if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) ≤
          (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
      intro t ht
      by_cases hdm : d * ∏ p ∈ t, p ≤ 105
      · rw [ite_eq_left hdm]
        apply (abs_le.mp ?_).1
        rw [abs_mul, Finset.abs_prod]
        simp_rw [abs_neg, abs_of_nonneg (badFactor_nonneg _)]
        have hdm_pos : 1 ≤ d * ∏ p ∈ t, p :=
          Nat.mul_pos hd (Finset.prod_pos fun p hp =>
            (hB p (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2 hp)).1.pos)
        have hWdm := hW_abs_le_H (d * ∏ p ∈ t, p) hdm_pos
        exact mul_le_mul_of_nonneg_left hWdm (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
      · rw [ite_eq_right hdm, hW_cut _ (by omega), mul_zero, neg_zero]
    have hsum_ge := Finset.sum_le_sum hterm_ge
    simp only [Finset.sum_neg_distrib] at hsum_ge
    suffices hsub : (∑ t ∈ P, if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) ≤
        (1 / 2 - (d : ℝ) / 210) * (H : ℝ) by
      have hstep : -((1 / 2 - (d : ℝ) / 210) * (H : ℝ)) ≤
          ∑ t ∈ P, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) :=
        (neg_le_neg hsub).trans hsum_ge
      change 0 ≤ (∑ t ∈ P, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p)) + W d
      linarith [hstep, hWd_lb]
    by_cases hd36 : 36 ≤ d
    · have hzero : ∀ t ∈ P,
          (if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) = 0 := by
        intro t ht
        have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ht).1
        have h3 := odd_nonempty_prod_ge_three hB (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2) hne
        have hgt : ¬ (d * ∏ p ∈ t, p ≤ 105) := by nlinarith
        rw [ite_eq_right hgt]
      rw [Finset.sum_eq_zero hzero]
      have hdR : (d : ℝ) ≤ 105 := by exact_mod_cast hd105'
      exact mul_nonneg (by linarith) hH_pos.le
    · by_cases hd16 : 16 ≤ d
      · let S2 : Finset (Finset ℕ) := {{3}, {5}}
        have hsub_le : (∑ t ∈ P, if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) ≤
            ∑ t ∈ S2, (∏ p ∈ t, badFactor p) * (H : ℝ) := by
          calc
            _ = ∑ t ∈ P.filter (fun t => d * ∏ p ∈ t, p ≤ 105), (∏ p ∈ t, badFactor p) * (H : ℝ) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ t ∈ S2, (∏ p ∈ t, badFactor p) * (H : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro t ht
                  have ht' := Finset.mem_filter.mp ht
                  have hne : t.Nonempty :=
                    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ht'.1).1
                  have hsubB : t ⊆ B :=
                    Finset.mem_powerset.mp (Finset.mem_erase.mp ht'.1).2
                  have hle6 : ∏ p ∈ t, p ≤ 6 := by nlinarith [ht'.2]
                  rcases prod_le_six_imp hB hsubB hne hle6 with rfl | rfl <;> simp [S2]
                · intro t _ _
                  exact mul_nonneg (Finset.prod_nonneg fun _ _ => badFactor_nonneg _) hH_pos.le
        have hS2_val : ∑ t ∈ S2, (∏ p ∈ t, badFactor p) * (H : ℝ) = (5 / 16 : ℝ) * (H : ℝ) := by
          have h35 : ({3} : Finset ℕ) ≠ {5} := by decide
          simp only [S2, Finset.sum_pair h35, Finset.prod_singleton, badFactor]
          ring
        have hdR : (d : ℝ) ≤ 35 := by exact_mod_cast (by omega : d ≤ 35)
        have hcoef : (5 / 16 : ℝ) ≤ 1 / 2 - (d : ℝ) / 210 := by linarith
        exact hsub_le.trans (hS2_val.le.trans (mul_le_mul_of_nonneg_right hcoef hH_pos.le))
      · by_cases hd12 : 12 ≤ d
        · let S3 : Finset (Finset ℕ) := {{3}, {5}, {7}}
          have hsub_le : (∑ t ∈ P, if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) ≤
              ∑ t ∈ S3, (∏ p ∈ t, badFactor p) * (H : ℝ) := by
            calc
              _ = ∑ t ∈ P.filter (fun t => d * ∏ p ∈ t, p ≤ 105), (∏ p ∈ t, badFactor p) * (H : ℝ) := by
                  rw [Finset.sum_filter]
              _ ≤ ∑ t ∈ S3, (∏ p ∈ t, badFactor p) * (H : ℝ) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                  · intro t ht
                    have ht' := Finset.mem_filter.mp ht
                    have hne : t.Nonempty :=
                      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ht'.1).1
                    have hsubB : t ⊆ B :=
                      Finset.mem_powerset.mp (Finset.mem_erase.mp ht'.1).2
                    have hle8 : ∏ p ∈ t, p ≤ 8 := by nlinarith [ht'.2]
                    rcases prod_le_eight_imp hB hsubB hne hle8 with rfl | rfl | rfl <;> simp [S3]
                  · intro t _ _
                    exact mul_nonneg (Finset.prod_nonneg fun _ _ => badFactor_nonneg _) hH_pos.le
          have hS3_val : ∑ t ∈ S3, (∏ p ∈ t, badFactor p) * (H : ℝ) = (49 / 144 : ℝ) * (H : ℝ) := by
            have h35 : ({3} : Finset ℕ) ∉ ({({5} : Finset ℕ), {7}} : Finset (Finset ℕ)) := by decide
            have h57 : ({5} : Finset ℕ) ≠ {7} := by decide
            simp only [S3, Finset.sum_insert h35, Finset.sum_pair h57, Finset.prod_singleton, badFactor]
            ring
          have hdR : (d : ℝ) ≤ 15 := by exact_mod_cast (by omega : d ≤ 15)
          have hcoef : (49 / 144 : ℝ) ≤ 1 / 2 - (d : ℝ) / 210 := by linarith
          exact hsub_le.trans (hS3_val.le.trans (mul_le_mul_of_nonneg_right hcoef hH_pos.le))
        · have hsum_bad : ∑ t ∈ P, ∏ p ∈ t, badFactor p ≤ 57 / 128 := by
            have h := Finset.prod_one_add (f := badFactor) B
            rw [← Finset.sum_erase_add _ _ hempty] at h
            simp only [Finset.prod_empty] at h
            have hprod := prod_odd_primes_bad_le hB
            dsimp only [P]
            linarith
          have hsub_le : (∑ t ∈ P, if d * ∏ p ∈ t, p ≤ 105 then (∏ p ∈ t, badFactor p) * (H : ℝ) else 0) ≤
              (∑ t ∈ P, ∏ p ∈ t, badFactor p) * (H : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (Finset.prod_nonneg fun _ _ => badFactor_nonneg _) hH_pos.le
          have hdR : (d : ℝ) ≤ 11 := by exact_mod_cast (by omega : d ≤ 11)
          have hcoef : (57 / 128 : ℝ) ≤ 1 / 2 - (d : ℝ) / 210 := by linarith
          exact hsub_le.trans (mul_le_mul_of_nonneg_right (hsum_bad.trans hcoef) hH_pos.le)

private lemma negative_factors_small_d {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ 2 < p)
    (W : ℕ → ℝ) (hW_bound : ∀ q ∈ Finset.Icc 1 105, |W q - (H : ℝ) / 2| ≤ ((q : ℝ) / 210) * (H : ℝ))
    (hW_cut : ∀ q, 105 < q → W q = 0) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    (1 / 2 - (d : ℝ) / 210 - 5147 / 17280) * (H : ℝ) ≤
      ∑ t ∈ B.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
  classical
  have hH_pos : (0 : ℝ) < (H : ℝ) := H_pos
  have hd105 : d ≤ 105 := by omega
  have hWd_lb : (1 / 2 - (d : ℝ) / 210) * (H : ℝ) ≤ W d := by
    have h := (abs_le.mp (hW_bound d (Finset.mem_Icc.mpr ⟨hd1, hd105⟩))).1
    linarith
  let P_all : Finset ℕ := insert 3 (insert 5 (insert 7 B))
  have hPall : ∀ p ∈ P_all, p.Prime ∧ 2 < p := by
    intro p hp
    simp only [P_all, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hpB
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact hB p hpB
  let P := B.powerset.erase ∅
  let Q := P_all.powerset.erase ∅
  have hPQ : P ⊆ Q := by
    intro t ht
    have ht' := Finset.mem_erase.mp ht
    refine Finset.mem_erase.mpr ⟨ht'.1, Finset.mem_powerset.mpr fun p hp => ?_⟩
    have hpB := Finset.mem_powerset.mp ht'.2 hp
    simp [P_all, hpB]
  let S3 : Finset (Finset ℕ) := {{3}, {5}, {7}}
  have hS3Q : S3 ⊆ Q := by
    intro t ht
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_powerset.mpr ?_⟩
      intro p hp; rw [Finset.mem_singleton.mp hp]; simp [P_all]
    · refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_powerset.mpr ?_⟩
      intro p hp; rw [Finset.mem_singleton.mp hp]; simp [P_all]
    · refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_powerset.mpr ?_⟩
      intro p hp; rw [Finset.mem_singleton.mp hp]; simp [P_all]
  let w : Finset ℕ → ℝ := fun t => if t ∈ S3 then 17 / 30 else 1
  have hterm_ge : ∀ t ∈ P,
      -((∏ p ∈ t, badFactor p) * w t * (H : ℝ)) ≤
        (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
    intro t ht
    have hdm_pos : 0 < d * ∏ p ∈ t, p :=
      Nat.mul_pos (by omega) (Finset.prod_pos fun p hp =>
        (hB p (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2 hp)).1.pos)
    have hW_le : |W (d * ∏ p ∈ t, p)| ≤ w t * (H : ℝ) := by
      by_cases hdm : d * ∏ p ∈ t, p ≤ 105
      · have h := abs_le.mp (hW_bound _ (Finset.mem_Icc.mpr ⟨hdm_pos, hdm⟩))
        have hdmR : ((d * ∏ p ∈ t, p : ℕ) : ℝ) ≤ 105 := by exact_mod_cast hdm
        dsimp only [w]
        by_cases htS : t ∈ S3
        · rw [ite_eq_left htS]
          have hdm14 : ((d * ∏ p ∈ t, p : ℕ) : ℝ) ≤ 14 := by
            simp only [S3, Finset.mem_insert, Finset.mem_singleton] at htS
            rcases htS with rfl | rfl | rfl <;>
              (rw [Finset.prod_singleton]; exact_mod_cast (by omega : d * _ ≤ 14))
          have hmul : (((d * ∏ p ∈ t, p : ℕ) : ℝ) / 210) * (H : ℝ) ≤ (14 / 210 : ℝ) * (H : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hH_pos.le
          rw [abs_le]; constructor <;> linarith [h.1, h.2]
        · rw [ite_eq_right htS]
          have hmul : (((d * ∏ p ∈ t, p : ℕ) : ℝ) / 210) * (H : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hH_pos.le
          rw [abs_le]
          constructor
          · linarith [h.1]
          · calc
              W (d * ∏ p ∈ t, p) = (W (d * ∏ p ∈ t, p) - (H : ℝ) / 2) + (H : ℝ) / 2 := by ring
              _ ≤ (((d * ∏ p ∈ t, p : ℕ) : ℝ) / 210) * (H : ℝ) + (H : ℝ) / 2 := add_le_add h.2 le_rfl
              _ ≤ (1 / 2 : ℝ) * (H : ℝ) + (H : ℝ) / 2 := add_le_add hmul le_rfl
              _ = 1 * (H : ℝ) := by ring
      · rw [hW_cut _ (by omega), abs_zero]
        dsimp only [w]
        split_ifs <;> positivity
    apply (abs_le.mp ?_).1
    rw [abs_mul, Finset.abs_prod]
    simp_rw [abs_neg, abs_of_nonneg (badFactor_nonneg _)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hW_le (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
  have hemptyB : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hemptyB]
  simp only [Finset.prod_empty, mul_one, one_mul]
  have hsum_ge := Finset.sum_le_sum hterm_ge
  simp only [Finset.sum_neg_distrib] at hsum_ge
  have hmono_PQ :
      ∑ t ∈ P, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) ≤
        ∑ t ∈ Q, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hPQ fun t _ _ => ?_
    have hw_nn : 0 ≤ w t := by dsimp only [w]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => badFactor_nonneg _) hw_nn) hH_pos.le
  have hQ_split :
      ∑ t ∈ Q, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) =
        ((∑ t ∈ S3, ∏ p ∈ t, badFactor p) * (17 / 30 : ℝ) +
          ∑ t ∈ Q \ S3, ∏ p ∈ t, badFactor p) * (H : ℝ) := by
    rw [← Finset.sum_sdiff hS3Q]
    have h1 : ∑ t ∈ S3, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) =
        (∑ t ∈ S3, ∏ p ∈ t, badFactor p) * (17 / 30 : ℝ) * (H : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [w, ite_eq_left ht]
    have h2 : ∑ t ∈ Q \ S3, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) =
        (∑ t ∈ Q \ S3, ∏ p ∈ t, badFactor p) * (H : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hnt : t ∉ S3 := (Finset.mem_sdiff.mp ht).2
      simp only [w, ite_eq_right hnt, mul_one]
    rw [h1, h2]
    ring
  have hS3_sum : ∑ t ∈ S3, ∏ p ∈ t, badFactor p = 49 / 144 := by
    have h35 : ({3} : Finset ℕ) ∉ ({({5} : Finset ℕ), {7}} : Finset (Finset ℕ)) := by decide
    have h57 : ({5} : Finset ℕ) ≠ {7} := by decide
    simp only [S3, Finset.sum_insert h35, Finset.sum_pair h57, Finset.prod_singleton, badFactor]
    norm_num
  have hQ_tot : ∑ t ∈ Q, ∏ p ∈ t, badFactor p ≤ 57 / 128 := by
    have hemptyA : ∅ ∈ P_all.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have h := Finset.prod_one_add (f := badFactor) P_all
    rw [← Finset.sum_erase_add _ _ hemptyA] at h
    simp only [Finset.prod_empty] at h
    have hprod := prod_odd_primes_bad_le hPall
    dsimp only [Q]
    linarith
  have hQsdiff : ∑ t ∈ Q \ S3, ∏ p ∈ t, badFactor p ≤ 57 / 128 - 49 / 144 := by
    have h := Finset.sum_sdiff hS3Q (f := fun t => ∏ p ∈ t, badFactor p)
    linarith
  have hcomb :
      ((∑ t ∈ S3, ∏ p ∈ t, badFactor p) * (17 / 30 : ℝ) +
        ∑ t ∈ Q \ S3, ∏ p ∈ t, badFactor p) ≤ 5147 / 17280 := by
    rw [hS3_sum]
    linarith
  have hmul :
      ∑ t ∈ P, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) ≤ (5147 / 17280 : ℝ) * (H : ℝ) := by
    calc
      _ ≤ ∑ t ∈ Q, (∏ p ∈ t, badFactor p) * w t * (H : ℝ) := hmono_PQ
      _ = ((∑ t ∈ S3, ∏ p ∈ t, badFactor p) * (17 / 30 : ℝ) +
            ∑ t ∈ Q \ S3, ∏ p ∈ t, badFactor p) * (H : ℝ) := hQ_split
      _ ≤ (5147 / 17280 : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hcomb hH_pos.le
  have hstep : -((5147 / 17280 : ℝ) * (H : ℝ)) ≤
      ∑ t ∈ P, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) :=
    (neg_le_neg hmul).trans hsum_ge
  have hcomb_h : (1 / 2 - (d : ℝ) / 210 - 5147 / 17280) * (H : ℝ) =
      (1 / 2 - (d : ℝ) / 210) * (H : ℝ) + -((5147 / 17280 : ℝ) * (H : ℝ)) := by ring
  change (1 / 2 - (d : ℝ) / 210 - 5147 / 17280) * (H : ℝ) ≤
    (∑ t ∈ P, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p)) + W d
  rw [hcomb_h]
  linarith [hstep, hWd_lb]

theorem main_term_arithmetic_floor {n : ℕ} (hn : Even n) (W : ℕ → ℝ)
    (hW_bound : ∀ q ∈ Finset.Icc 1 105, |W q - (H : ℝ) / 2| ≤ ((q : ℝ) / 210) * (H : ℝ))
    (hW_cut : ∀ q, 105 < q → W q = 0) :
    (38 / 100 : ℝ) * (H : ℝ) ≤ ∑ q ∈ Finset.Icc 1 105, (coefficient q n).re * W q := by
  classical
  let P := (Finset.range 106).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have h2G : 2 ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by decide, by decide⟩,
      even_iff_two_dvd.mp hn⟩
  let G' := G.erase 2
  have hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun he => hp'.2 (he ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG' : ∀ p ∈ G', p.Prime ∧ p ∣ n := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
    exact ⟨(Finset.mem_filter.mp hp'.1).2, hp'.2⟩
  have hB_only : ∀ p ∈ B, p.Prime ∧ 2 < p := fun p hp => (hB p hp).1
  have hB_eq : ∀ d : ℕ,
      ∑ t ∈ B.powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) =
        ∑ t ∈ B.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
    intro d
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [localCoefficient, badFactor, (hB p (Finset.mem_powerset.mp ht hp)).2]
  have hnonneg_ind : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ∣ n) →
      ∀ (d : ℕ), 0 < d →
        0 ≤ ∑ t ∈ (S ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ d hd
      rw [Finset.empty_union, hB_eq]
      exact negative_factors_nonneg hB_only W hW_bound hW_cut hd
    | @insert p S hp ih =>
      intro hS d hd
      have hp' := hS p (Finset.mem_insert_self _ _)
      have hS' : ∀ r ∈ S, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
      have hpSB : p ∉ S ∪ B := by simp [hp, hpB]
      have hloc_nn : 0 ≤ localCoefficient p n := by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.1.one_lt
        simp [localCoefficient, hp'.2, le_of_lt hp1]
      rw [Finset.insert_union, Finset.sum_powerset_insert hpSB]
      have hfirst := ih hS' d hd
      have hsecond : 0 ≤ ∑ t ∈ (S ∪ B).powerset,
          (∏ r ∈ insert p t, localCoefficient r n) * W (d * ∏ r ∈ insert p t, r) := by
        calc
          0 ≤ localCoefficient p n * ∑ t ∈ (S ∪ B).powerset,
                (∏ r ∈ t, localCoefficient r n) * W (d * p * ∏ r ∈ t, r) :=
              mul_nonneg hloc_nn (ih hS' (d * p) (Nat.mul_pos hd hp'.1.pos))
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hpt : p ∉ t := fun h => hpSB (Finset.mem_powerset.mp ht h)
              rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d,
                mul_assoc (localCoefficient p n)]
      linarith
  have hge_base : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ∣ n) →
      ∀ (d : ℕ), 0 < d →
        ∑ t ∈ B.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) ≤
          ∑ t ∈ (S ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ d _
      rw [Finset.empty_union, hB_eq]
    | @insert p S hp ih =>
      intro hS d hd
      have hp' := hS p (Finset.mem_insert_self _ _)
      have hS' : ∀ r ∈ S, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
      have hpSB : p ∉ S ∪ B := by simp [hp, hpB]
      have hloc_nn : 0 ≤ localCoefficient p n := by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.1.one_lt
        simp [localCoefficient, hp'.2, le_of_lt hp1]
      rw [Finset.insert_union, Finset.sum_powerset_insert hpSB]
      have hsecond : 0 ≤ ∑ t ∈ (S ∪ B).powerset,
          (∏ r ∈ insert p t, localCoefficient r n) * W (d * ∏ r ∈ insert p t, r) := by
        calc
          0 ≤ localCoefficient p n * ∑ t ∈ (S ∪ B).powerset,
                (∏ r ∈ t, localCoefficient r n) * W (d * p * ∏ r ∈ t, r) :=
              mul_nonneg hloc_nn (hnonneg_ind S hS' (d * p) (Nat.mul_pos hd hp'.1.pos))
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hpt : p ∉ t := fun h => hpSB (Finset.mem_powerset.mp ht h)
              rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d,
                mul_assoc (localCoefficient p n)]
      linarith [ih hS' d hd]
  rw [reindex_denominators 105 n W hW_cut]
  have hP_eq : P = insert 2 (G' ∪ B) := by
    rw [← hGB, ← Finset.insert_union, Finset.insert_erase h2G]
  have h2_not : (2 : ℕ) ∉ G' ∪ B := by
    simp only [G', Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨fun h => h.1 rfl, fun h => (hB 2 h).2 (even_iff_two_dvd.mp hn)⟩
  have hloc2 : localCoefficient 2 n = 1 := by
    norm_num [localCoefficient, even_iff_two_dvd.mp hn]
  have hsplit2 :
      ∑ t ∈ P.powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) =
        (∑ t ∈ (G' ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (1 * ∏ p ∈ t, p)) +
          (∑ t ∈ (G' ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (2 * ∏ p ∈ t, p)) := by
    rw [hP_eq, Finset.sum_powerset_insert h2_not]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [one_mul]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have h2t : (2 : ℕ) ∉ t := fun h => h2_not (Finset.mem_powerset.mp ht h)
      rw [Finset.prod_insert h2t, Finset.prod_insert h2t, hloc2, one_mul]
  rw [hsplit2]
  have h1 := (negative_factors_small_d hB_only W hW_bound hW_cut (d := 1) le_rfl (by omega)).trans
    (hge_base G' hG' 1 zero_lt_one)
  have h2 := (negative_factors_small_d hB_only W hW_bound hW_cut (d := 2) (by omega) le_rfl).trans
    (hge_base G' hG' 2 (by omega))
  have hH_pos : (0 : ℝ) < (H : ℝ) := H_pos
  have hc1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have hc2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  rw [hc1] at h1
  rw [hc2] at h2
  have hsum_coef : (38 / 100 : ℝ) * (H : ℝ) ≤
      (1 / 2 - 1 / 210 - 5147 / 17280) * (H : ℝ) + (1 / 2 - 2 / 210 - 5147 / 17280) * (H : ℝ) := by
    have hnum : (38 / 100 : ℝ) ≤
        (1 / 2 - 1 / 210 - 5147 / 17280) + (1 / 2 - 2 / 210 - 5147 / 17280) := by norm_num
    nlinarith
  linarith

-- Part 2: Kernel integral evaluation and tail bound

private lemma intervalIntegral_finset_sum_cont {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ k ∈ s, Continuous (f k)) :
    (∫ β in a..b, ∑ k ∈ s, f k β) = ∑ k ∈ s, ∫ β in a..b, f k β := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hx_int : IntervalIntegrable (f x) volume a b :=
      (hf x (Finset.mem_insert_self _ _)).intervalIntegrable a b
    have hs_int : IntervalIntegrable (fun β => ∑ k ∈ s, f k β) volume a b :=
      (continuous_sum_finset s f fun k hk => hf k (Finset.mem_insert_of_mem hk)).intervalIntegrable a b
    rw [intervalIntegral.integral_add hx_int hs_int,
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private lemma integral_e_int_mul (m : ℤ) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), e ((m : ℝ) * β) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [e]
    norm_num
  · set c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) Complex.I_ne_zero
    let F : ℝ → ℂ := fun β => Complex.exp ((β : ℂ) * c) / c
    have hderiv : ∀ β ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (e ((m : ℝ) * β)) β := by
      intro β _
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 β := Complex.ofRealCLM.hasDerivAt
      have hmul : HasDerivAt (fun x : ℝ => (x : ℂ) * c) (1 * c) β := hid.mul_const c
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * c))
          (Complex.exp ((β : ℂ) * c) * (1 * c)) β := hmul.cexp
      have hdiv : HasDerivAt F (Complex.exp ((β : ℂ) * c) * (1 * c) / c) β := hexp.div_const c
      have hval : Complex.exp ((β : ℂ) * c) * (1 * c) / c = e ((m : ℝ) * β) := by
        rw [one_mul, mul_div_cancel_right₀ _ hc]
        simp only [e, c]
        congr 1
        push_cast
        ring
      rwa [hval] at hdiv
    have hint : IntervalIntegrable (fun β : ℝ => e ((m : ℝ) * β)) volume (-1 / 2) (1 / 2) :=
      (continuous_e_mul (m : ℝ)).intervalIntegrable _ _
    simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hhalf : Complex.exp (((1 / 2 : ℝ) : ℂ) * c) =
        Complex.exp (((-1 / 2 : ℝ) : ℂ) * c) := by
      have hpos : ((1 / 2 : ℝ) : ℂ) * c = (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        simp only [c]; push_cast; ring
      have hneg : ((-1 / 2 : ℝ) : ℂ) * c = ((((-m : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        simp only [c]; push_cast; ring
      rw [hpos, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.sin_int_mul_pi m, Real.sin_int_mul_pi (-m)]
      have hcos : Real.cos (((-m : ℤ) : ℝ) * Real.pi) = Real.cos ((m : ℝ) * Real.pi) := by
        push_cast
        rw [neg_mul, Real.cos_neg]
      rw [hcos]
    simp only [F, hhalf, sub_self]

lemma full_kernel_integral {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), V I β * V J β * e (-(n : ℝ) * β) = ((H / 2 : ℕ) : ℂ) := by
  have hexpand : ∀ β : ℝ,
      V I β * V J β * e (-(n : ℝ) * β) =
        ∑ p ∈ I, ∑ q ∈ J, e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    unfold V
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← e_add, ← e_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_cont I _ (-1 / 2) (1 / 2) fun p _ =>
    continuous_sum_finset J _ fun q _ =>
      continuous_e_mul (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)]
  have hinner : ∀ p ∈ I,
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ q ∈ J, e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * β) = 1 := by
    intro p hp
    rw [intervalIntegral_finset_sum_cont J _ (-1 / 2) (1 / 2) fun q _ =>
      continuous_e_mul (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)]
    have hterm : ∀ q ∈ J,
        (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * β)) =
          if q = n - p then (1 : ℂ) else 0 := by
      intro q _
      rw [integral_e_int_mul]
      have hpn : p ≤ n := by
        have hp' := Finset.mem_Ioc.mp hp
        have hn' := Finset.mem_Icc.mp hn
        dsimp only [H, L, C] at hp' hn'
        omega
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' J (n - p) (fun _ => (1 : ℂ))]
    rw [ite_eq_left (sub_mem_J_of_mem_I hn hp)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_I, nsmul_eq_mul, mul_one]

noncomputable def K_int (n d : ℕ) : ℝ :=
  (∫ β in (-arcRad d)..(arcRad d), V I β * V J β * e (-(n : ℝ) * β)).re

lemma arcRad_pos {d : ℕ} (hd : 0 < d) : 0 < arcRad d := by
  unfold arcRad
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hH : (0 : ℝ) < (H : ℝ) := H_pos
  positivity

lemma arcRad_le_half {d : ℕ} (hd : 1 ≤ d) : arcRad d ≤ 1 / 2 := by
  unfold arcRad
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH : (H : ℝ) = 10 ^ 18 := by norm_num [H]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma inv_4sq_integral {w : ℝ} (hw_pos : 0 < w) (hw_le : w ≤ 1 / 2) :
    ∫ β in w..(1 / 2 : ℝ), (1 / (4 * β ^ 2) : ℝ) = 1 / (4 * w) - 1 / 2 := by
  let G : ℝ → ℝ := fun β => -(1 / (4 * β))
  have hGderiv : ∀ β ∈ Set.uIcc w (1 / 2 : ℝ), HasDerivAt G (1 / (4 * β ^ 2)) β := by
    intro β hβ
    rw [Set.uIcc_of_le hw_le] at hβ
    have hβ_ne : β ≠ 0 := ne_of_gt (lt_of_lt_of_le hw_pos hβ.1)
    have h1 : HasDerivAt (fun x : ℝ => -(4 * x)⁻¹) (-(-4 / (4 * β) ^ 2)) β := by
      have hm : HasDerivAt (fun x : ℝ => 4 * x) 4 β := by
        simpa using (hasDerivAt_id β).const_mul (4 : ℝ)
      exact (hm.inv (mul_ne_zero four_ne_zero hβ_ne)).neg
    have hGeq : G = fun x : ℝ => -(4 * x)⁻¹ := by
      ext x; simp [G, one_div]
    have hval : -(-4 / (4 * β) ^ 2) = 1 / (4 * β ^ 2) := by
      field_simp [hβ_ne]
    rw [hGeq, ← hval]
    exact h1
  have hGint : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume w (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hw_le]
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
    intro β hβ
    have hβ_ne : β ≠ 0 := ne_of_gt (lt_of_lt_of_le hw_pos hβ.1)
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hβ_ne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hGint]
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  dsimp only [G]
  field_simp [hw_ne]
  ring

lemma K_int_tail_bound {n : ℕ} (hn : n ∈ Finset.Icc L C) {d : ℕ} (hd : d ∈ Finset.Icc 1 105) :
    |K_int n d - (H : ℝ) / 2| ≤ ((d : ℝ) / 210) * (H : ℝ) := by
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hw_pos : 0 < arcRad d := arcRad_pos (by omega)
  have hw_le : arcRad d ≤ 1 / 2 := arcRad_le_half hd1
  let f : ℝ → ℂ := fun β => V I β * V J β * e (-(n : ℝ) * β)
  have hf_cont : Continuous f :=
    ((continuous_V I).mul (continuous_V J)).mul (continuous_e_mul (-(n : ℝ)))
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b => hf_cont.intervalIntegrable a b
  have hsplit1 :
      (∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β) + (∫ β in (-arcRad d)..(1 / 2 : ℝ), f β) =
        ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β :=
    intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)
  have hsplit2 :
      (∫ β in (-arcRad d)..(arcRad d), f β) + (∫ β in (arcRad d)..(1 / 2 : ℝ), f β) =
        ∫ β in (-arcRad d)..(1 / 2 : ℝ), f β :=
    intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)
  have hfull : ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β = ((H / 2 : ℕ) : ℂ) :=
    full_kernel_integral hn
  have hdiff : (∫ β in (-arcRad d)..(arcRad d), f β) - ((H / 2 : ℕ) : ℂ) =
      -((∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β) + (∫ β in (arcRad d)..(1 / 2 : ℝ), f β)) := by
    rw [← hfull, ← hsplit1, ← hsplit2]
    ring
  have hpt : ∀ β : ℝ, 0 < |β| → |β| ≤ 1 / 2 → ‖f β‖ ≤ 1 / (4 * β ^ 2) := by
    intro β hβ0 hβ12
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_e, mul_one]
    have hVI : ‖V I β‖ ≤ 1 / (2 * |β|) := norm_V_Ioc_le_inv (H / 2) H hβ0 hβ12
    have hVJ : ‖V J β‖ ≤ 1 / (2 * |β|) := by
      rw [J_eq_Ioc]
      exact norm_V_Ioc_le_inv (L - H - 1) (C - H / 2 - 1) hβ0 hβ12
    calc
      ‖V I β‖ * ‖V J β‖ ≤ (1 / (2 * |β|)) * (1 / (2 * |β|)) :=
        mul_le_mul hVI hVJ (norm_nonneg _) (by positivity)
      _ = 1 / (4 * β ^ 2) := by
        rw [div_mul_div_comm, one_mul, show (2 * |β|) * (2 * |β|) = 4 * |β| ^ 2 by ring, sq_abs]
  have hright : ‖∫ β in (arcRad d)..(1 / 2 : ℝ), f β‖ ≤ 1 / (4 * arcRad d) := by
    have hinv_int : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume (arcRad d) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hw_le]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
      intro β hβ
      have hβ_ne : β ≠ 0 := ne_of_gt (lt_of_lt_of_le hw_pos hβ.1)
      exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hβ_ne)
    calc
      ‖∫ β in (arcRad d)..(1 / 2 : ℝ), f β‖
          ≤ ∫ β in (arcRad d)..(1 / 2 : ℝ), ‖f β‖ :=
            intervalIntegral.norm_integral_le_integral_norm hw_le
      _ ≤ ∫ β in (arcRad d)..(1 / 2 : ℝ), (1 / (4 * β ^ 2) : ℝ) := by
            refine intervalIntegral.integral_mono_on hw_le ((hf_cont.norm).intervalIntegrable _ _)
              hinv_int fun β hβ => ?_
            have hβ_pos : 0 < β := lt_of_lt_of_le hw_pos hβ.1
            exact hpt β (by rwa [abs_of_pos hβ_pos]) (by rw [abs_of_pos hβ_pos]; exact hβ.2)
      _ = 1 / (4 * arcRad d) - 1 / 2 := inv_4sq_integral hw_pos hw_le
      _ ≤ 1 / (4 * arcRad d) := by linarith
  have hleft : ‖∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β‖ ≤ 1 / (4 * arcRad d) := by
    have hinv_int : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume (-1 / 2) (-arcRad d) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
      intro β hβ
      have hβ_ne : β ≠ 0 := ne_of_lt (lt_of_le_of_lt hβ.2 (by linarith))
      exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hβ_ne)
    have hsym : (∫ β in (-1 / 2 : ℝ)..(-arcRad d), (1 / (4 * β ^ 2) : ℝ)) =
        ∫ β in (arcRad d)..(1 / 2 : ℝ), (1 / (4 * β ^ 2) : ℝ) := by
      have h := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (-arcRad d))
        (f := fun β : ℝ => 1 / (4 * β ^ 2))
      simp only [neg_sq, neg_neg] at h
      have h12 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
      rw [h12] at h
      exact h
    calc
      ‖∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β‖
          ≤ ∫ β in (-1 / 2 : ℝ)..(-arcRad d), ‖f β‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ β in (-1 / 2 : ℝ)..(-arcRad d), (1 / (4 * β ^ 2) : ℝ) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hf_cont.norm).intervalIntegrable _ _) hinv_int fun β hβ => ?_
            have hβ_neg : β < 0 := lt_of_le_of_lt hβ.2 (by linarith)
            exact hpt β (by rw [abs_of_neg hβ_neg]; linarith)
              (by rw [abs_of_neg hβ_neg]; linarith [hβ.1])
      _ = 1 / (4 * arcRad d) - 1 / 2 := by rw [hsym, inv_4sq_integral hw_pos hw_le]
      _ ≤ 1 / (4 * arcRad d) := by linarith
  have hH2 : (((H / 2 : ℕ) : ℂ)).re = (H : ℝ) / 2 := by
    rw [Complex.natCast_re]
    norm_num [H]
  have hnorm_diff : ‖(∫ β in (-arcRad d)..(arcRad d), f β) - ((H / 2 : ℕ) : ℂ)‖ ≤
      1 / (2 * arcRad d) := by
    rw [hdiff, norm_neg]
    calc
      ‖(∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β) + (∫ β in (arcRad d)..(1 / 2 : ℝ), f β)‖
          ≤ ‖∫ β in (-1 / 2 : ℝ)..(-arcRad d), f β‖ + ‖∫ β in (arcRad d)..(1 / 2 : ℝ), f β‖ :=
            norm_add_le _ _
      _ ≤ 1 / (4 * arcRad d) + 1 / (4 * arcRad d) := add_le_add hleft hright
      _ = 1 / (2 * arcRad d) := by ring
  have hre : |K_int n d - (H : ℝ) / 2| ≤ 1 / (2 * arcRad d) := by
    have hre_eq : K_int n d - (H : ℝ) / 2 =
        ((∫ β in (-arcRad d)..(arcRad d), f β) - ((H / 2 : ℕ) : ℂ)).re := by
      simp [K_int, f, hH2]
    rw [hre_eq]
    exact (Complex.abs_re_le_norm _).trans hnorm_diff
  have hrad_eq : 1 / (2 * arcRad d) = ((d : ℝ) / 210) * (H : ℝ) := by
    unfold arcRad
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt H_pos
    field_simp
    ring
  rwa [hrad_eq] at hre

theorem main_term_floor {n : ℕ} (hn : n ∈ Finset.Icc L C) (heven : Even n) :
    (38 / 100 : ℝ) * (H : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 105,
        coefficient d n * (∫ β in (-arcRad d)..(arcRad d), V I β * V J β * e (-(n : ℝ) * β))).re := by
  let W : ℕ → ℝ := fun q => if q ≤ 105 then K_int n q else 0
  have hW_bound : ∀ q ∈ Finset.Icc 1 105, |W q - (H : ℝ) / 2| ≤ ((q : ℝ) / 210) * (H : ℝ) := by
    intro q hq
    have hq105 : q ≤ 105 := (Finset.mem_Icc.mp hq).2
    simpa only [W, ite_eq_left hq105] using K_int_tail_bound hn hq
  have hW_cut : ∀ q, 105 < q → W q = 0 := fun q hq => by
    simp only [W, ite_eq_right (not_le.mpr hq)]
  have hfloor := main_term_arithmetic_floor heven W hW_bound hW_cut
  have hre_eq :
      (∑ d ∈ Finset.Icc 1 105,
        coefficient d n * (∫ β in (-arcRad d)..(arcRad d), V I β * V J β * e (-(n : ℝ) * β))).re =
        ∑ d ∈ Finset.Icc 1 105, (coefficient d n).re * W d := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd105 : d ≤ 105 := (Finset.mem_Icc.mp hd).2
    rw [Complex.mul_re, coefficient_im_eq_zero hd1 n, zero_mul, sub_zero]
    simp only [W, ite_eq_left hd105, K_int]
  rwa [hre_eq]

end Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux
