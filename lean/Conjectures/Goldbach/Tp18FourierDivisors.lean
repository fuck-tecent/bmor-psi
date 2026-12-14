import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Tp18FourierDivisorsAux

private noncomputable def Sdef (c d : ℤ) (m : ℕ) (a : ℤ) : ℕ :=
  (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
    Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c * x.1 ^ 2 + d * x.2 ^ 2) a)).card

private noncomputable def wdef (c d : ℤ) (m : ℕ) (a : ℤ) : ℚ :=
  if Int.gcd a m = 1 then (Sdef c d m a : ℚ) else 0

private noncomputable def Rdef (c d : ℤ) (m : ℕ) (a : ℤ) : ℚ :=
  wdef c d m a / (∑ x ∈ Finset.range m, wdef c d m x)

private noncomputable def Vdef (c d : ℤ) (q : ℕ) (j : Bool) (a : ℤ) : ℚ :=
  if j then Rdef c d q a
  else if Int.gcd a q = 1 then (1 : ℚ) / (Nat.totient q : ℚ) else 0

private noncomputable def Gdef (c d : ℤ) (m : ℕ) (j : Bool) (N : ℤ) : ℚ :=
  (m : ℚ) * ∑ a ∈ Finset.range m, Rdef c d m a *
    (if j then Rdef c d m (N - a) else if Int.gcd (N - a) m = 1 then 1 / (Nat.totient m : ℚ) else 0)

private noncomputable def Hdef (q : ℕ) (f : ℤ → ℚ) (b : ℕ) : ℂ :=
  ∑ a ∈ Finset.range q, (f a : ℂ) * Complex.exp
    (2 * Real.pi * Complex.I * a * b / (q : ℂ))

private noncomputable def Adef (c d : ℤ) (q : ℕ) (j : Bool) (N : ℤ) : ℂ :=
  ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
    Hdef q (Rdef c d q) b * Hdef q (Vdef c d q j) b *
      Complex.exp (-2 * Real.pi * Complex.I * b * N / (q : ℂ))

private noncomputable def Good (c d : ℤ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun x =>
    Nat.Coprime x.1 n ∧ Int.gcd (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) n = 1)

private lemma int_gcd_eq_nat_gcd (a : ℤ) (m : ℕ) : Int.gcd a (m : ℤ) = Nat.gcd a.natAbs m := by
  simp [Int.gcd]

private lemma int_gcd_eq_one_iff (a : ℤ) (m : ℕ) :
    Int.gcd a (m : ℤ) = 1 ↔ Nat.Coprime a.natAbs m := by
  rw [int_gcd_eq_nat_gcd, Nat.Coprime]

private lemma int_gcd_natCast_eq_one_iff (a m : ℕ) :
    Int.gcd (a : ℤ) (m : ℤ) = 1 ↔ Nat.Coprime a m := by
  rw [int_gcd_eq_one_iff, Int.natAbs_natCast]

private lemma int_gcd_eq_of_modEq {m : ℕ} {a b : ℤ} (h : Int.ModEq (m : ℤ) a b) :
    Int.gcd a (m : ℤ) = Int.gcd b (m : ℤ) := by
  have hdvd_le : ∀ {x y : ℤ}, Int.ModEq (m : ℤ) x y → Int.gcd x (m : ℤ) ∣ Int.gcd y (m : ℤ) := by
    intro x y hxy
    have hsub : (m : ℤ) ∣ (y - x) := Int.modEq_iff_dvd.mp hxy
    have hgx : (Int.gcd x (m : ℤ) : ℤ) ∣ x := Int.gcd_dvd_left x (m : ℤ)
    have hgm : (Int.gcd x (m : ℤ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right x (m : ℤ)
    have hgy : (Int.gcd x (m : ℤ) : ℤ) ∣ y := by
      have := dvd_add hgx (hgm.trans hsub)
      simpa using this
    exact Int.dvd_gcd hgy hgm
  exact Nat.dvd_antisymm (hdvd_le h) (hdvd_le h.symm)

private lemma Sdef_congr {c d : ℤ} {m : ℕ} {a b : ℤ} (h : Int.ModEq (m : ℤ) a b) :
    Sdef c d m a = Sdef c d m b := by
  unfold Sdef
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hx, hcop, hmod⟩
    exact ⟨hx, hcop, hmod.trans h⟩
  · rintro ⟨hx, hcop, hmod⟩
    exact ⟨hx, hcop, hmod.trans h.symm⟩

private lemma wdef_congr {c d : ℤ} {m : ℕ} {a b : ℤ} (h : Int.ModEq (m : ℤ) a b) :
    wdef c d m a = wdef c d m b := by
  unfold wdef
  rw [int_gcd_eq_of_modEq h, Sdef_congr h]

private lemma Rdef_congr {c d : ℤ} {m : ℕ} {a b : ℤ} (h : Int.ModEq (m : ℤ) a b) :
    Rdef c d m a = Rdef c d m b := by
  unfold Rdef
  rw [wdef_congr h]

private lemma Vdef_congr {c d : ℤ} {q : ℕ} {j : Bool} {a b : ℤ} (h : Int.ModEq (q : ℤ) a b) :
    Vdef c d q j a = Vdef c d q j b := by
  unfold Vdef
  cases j
  · simp [int_gcd_eq_of_modEq h]
  · simp [Rdef_congr h]

private lemma prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hd : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using hd))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hpb⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private lemma good_card_pos {c d : ℤ} (hcd : Int.gcd c d = 1) {q : ℕ} (hq : 0 < q) :
    0 < (Good c d q).card := by
  rw [Finset.card_pos]
  let P : Finset ℕ := q.primeFactors.filter (fun p => ¬ ((p : ℤ) ∣ c))
  let v : ℕ := ∏ p ∈ P, p
  let u₀ : ℕ := HMod.hMod 1 q
  let v₀ : ℕ := HMod.hMod v q
  refine ⟨(u₀, v₀), ?_⟩
  simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨Nat.mod_lt 1 hq, Nat.mod_lt v hq⟩, ?_, ?_⟩
  · have hmod : Nat.ModEq q u₀ 1 := Nat.mod_modEq 1 q
    rw [Nat.Coprime, hmod.gcd_eq]
    exact Nat.gcd_one_left q
  · have hu_mod : Int.ModEq (q : ℤ) (u₀ : ℤ) ((1 : ℕ) : ℤ) :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq 1 q)
    have hv_mod : Int.ModEq (q : ℤ) (v₀ : ℤ) (v : ℤ) :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq v q)
    have hpoly : Int.ModEq (q : ℤ) (c * (u₀ : ℤ) ^ 2 + d * (v₀ : ℤ) ^ 2)
        (c + d * (v : ℤ) ^ 2) := by
      have h1 := ((hu_mod.pow 2).mul_left c).add ((hv_mod.pow 2).mul_left d)
      simpa using h1
    rw [int_gcd_eq_of_modEq hpoly, int_gcd_eq_one_iff]
    refine Nat.coprime_of_dvd fun p hp hp1 hpq => ?_
    have hp_int : (p : ℤ) ∣ (c + d * (v : ℤ) ^ 2) := Int.natCast_dvd.mpr hp1
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
    by_cases hpc : (p : ℤ) ∣ c
    · have hpdv : (p : ℤ) ∣ d * (v : ℤ) ^ 2 := by
        have := dvd_sub hp_int hpc
        simpa using this
      have hpdv_nat : p ∣ d.natAbs * v ^ 2 := by
        have h1 := Int.natCast_dvd.mp hpdv
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h1
      rcases hp.dvd_mul.mp hpdv_nat with hpd | hpv2
      · have hpd_int : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
        have hpg : p ∣ Int.gcd c d := Int.dvd_gcd hpc hpd_int
        rw [hcd] at hpg
        exact hp.not_dvd_one hpg
      · have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv2
        obtain ⟨r, hrP, hpr⟩ := prime_dvd_finset_prod hp P (fun x => x) hpv
        have hr_mem := (Finset.mem_filter.mp hrP).1
        have hr_not := (Finset.mem_filter.mp hrP).2
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
        exact hr_not (hpeqr ▸ hpc)
    · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hp_mem, hpc⟩
      have hpv : p ∣ v := Finset.dvd_prod_of_mem (fun x => x) hpP
      have hpdv : (p : ℤ) ∣ d * (v : ℤ) ^ 2 := by
        have h1 : (p : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr hpv
        exact dvd_mul_of_dvd_right (dvd_pow h1 (by norm_num)) d
      have := dvd_sub hp_int hpdv
      simp only [add_sub_cancel_right] at this
      exact hpc this

private lemma sum_w_eq_card_good (c d : ℤ) (q : ℕ) (hq : 0 < q) :
    (∑ a ∈ Finset.range q, wdef c d q (a : ℤ)) = ((Good c d q).card : ℚ) := by
  have hnat : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), Sdef c d q (a : ℤ)) =
      (Good c d q).card := by
    unfold Sdef
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good]
      constructor
      · rintro ⟨a, ⟨_, ha_cop⟩, hx, hx1, hmod⟩
        refine ⟨hx, hx1, ?_⟩
        rw [int_gcd_eq_of_modEq hmod, int_gcd_natCast_eq_one_iff]
        exact ha_cop
      · rintro ⟨hx, hx1, hgcd⟩
        let a : ℕ := Int.toNat (Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ))
        have hnn : 0 ≤ Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
        have ha_cast : (a : ℤ) = Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ) :=
          Int.toNat_of_nonneg hnn
        have ha_lt : a < q := by
          have hlt : (a : ℤ) < (q : ℤ) := by
            rw [ha_cast]
            exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq)
          exact Int.ofNat_lt.mp hlt
        have hmod : Int.ModEq (q : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (a : ℤ) := by
          rw [ha_cast]
          exact (Int.mod_modEq _ _).symm
        have ha_cop : Nat.Coprime a q := by
          rw [← int_gcd_natCast_eq_one_iff, ← int_gcd_eq_of_modEq hmod]
          exact hgcd
        exact ⟨a, ⟨ha_lt, ha_cop⟩, hx, hx1, hmod⟩
    · intro a₁ ha₁ a₂ ha₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2.2
      have h2 := (Finset.mem_filter.mp hx₂).2.2
      have h12 : Int.ModEq (q : ℤ) (a₁ : ℤ) (a₂ : ℤ) := h1.symm.trans h2
      have hnat12 : Nat.ModEq q a₁ a₂ := Int.natCast_modEq_iff.mp h12
      exact hne (Nat.ModEq.eq_of_lt_of_lt hnat12
        (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1))
  rw [← hnat, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold wdef
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((int_gcd_natCast_eq_one_iff a q).mp h1))
  · exact False.elim (h1 ((int_gcd_natCast_eq_one_iff a q).mpr h2))
  · rfl

private lemma sum_w_fiber_eq_card_good (c d : ℤ) {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q)
    {r : ℕ} (hr : r < m) (_hrm : Nat.Coprime r m) :
    (∑ t ∈ Finset.range (q / m), wdef c d q ((r : ℤ) + (m : ℤ) * (t : ℤ))) =
      (((Good c d q).filter (fun x =>
        Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ))).card : ℚ) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
  have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
  have hnat : (∑ t ∈ (Finset.range (q / m)).filter (fun t => Nat.Coprime (r + m * t) q),
      Sdef c d q ((r + m * t : ℕ) : ℤ)) =
      ((Good c d q).filter (fun x =>
        Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ))).card := by
    unfold Sdef
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good]
      constructor
      · rintro ⟨t, ⟨ht, hcop⟩, hx, hx1, hmod⟩
        have hgcd : Int.gcd (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ) = 1 := by
          rw [int_gcd_eq_of_modEq hmod, int_gcd_natCast_eq_one_iff]
          exact hcop
        have hmodm : Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ) := by
          have h1 : Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) ((r + m * t : ℕ) : ℤ) :=
            hmod.of_dvd (Int.natCast_dvd_natCast.mpr hmq)
          have h2 : Int.ModEq (m : ℤ) ((r + m * t : ℕ) : ℤ) (r : ℤ) := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-(t : ℤ), ?_⟩
            push_cast
            ring
          exact h1.trans h2
        exact ⟨⟨hx, hx1, hgcd⟩, hmodm⟩
      · rintro ⟨⟨hx, hx1, hgcd⟩, hmodm⟩
        let a : ℕ := Int.toNat (Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ))
        have hnn : 0 ≤ Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
        have ha_cast : (a : ℤ) = Int.emod (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q : ℤ) :=
          Int.toNat_of_nonneg hnn
        have ha_lt : a < q := by
          have hlt : (a : ℤ) < (q : ℤ) := by
            rw [ha_cast]
            exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq)
          exact Int.ofNat_lt.mp hlt
        have hmod : Int.ModEq (q : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (a : ℤ) := by
          rw [ha_cast]
          exact (Int.mod_modEq _ _).symm
        have ham : Int.ModEq (m : ℤ) (a : ℤ) (r : ℤ) :=
          (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hmq)).symm.trans hmodm
        have ha_mod_m : HMod.hMod a m = r := by
          have hnm : Nat.ModEq m a r := Int.natCast_modEq_iff.mp ham
          rw [Nat.ModEq] at hnm
          rwa [Nat.mod_eq_of_lt hr] at hnm
        let t : ℕ := a / m
        have ha_eq : r + m * t = a := by
          have hdiv := Nat.mod_add_div a m
          rw [ha_mod_m] at hdiv
          exact hdiv
        have ht_lt : t < q / m := by
          have : m * t < m * (q / m) := by
            calc
              m * t ≤ r + m * t := Nat.le_add_left _ _
              _ = a := ha_eq
              _ < q := ha_lt
              _ = m * (q / m) := hqm.symm
          exact Nat.lt_of_mul_lt_mul_left this
        have ha_cop : Nat.Coprime (r + m * t) q := by
          rw [ha_eq, ← int_gcd_natCast_eq_one_iff, ← int_gcd_eq_of_modEq hmod]
          exact hgcd
        exact ⟨t, ⟨ht_lt, ha_cop⟩, hx, hx1, ha_eq.symm ▸ hmod⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2.2
      have h2 := (Finset.mem_filter.mp hx₂).2.2
      have h12 : Nat.ModEq q (r + m * t₁) (r + m * t₂) :=
        Int.natCast_modEq_iff.mp (h1.symm.trans h2)
      have hlt1 : r + m * t₁ < q := by
        have ht1' : t₁ + 1 ≤ q / m := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
        have : r + m * t₁ < m * (t₁ + 1) := by rw [mul_add, mul_one]; omega
        exact lt_of_lt_of_le this (by calc m * (t₁ + 1) ≤ m * (q / m) := Nat.mul_le_mul_left m ht1'
          _ = q := hqm)
      have hlt2 : r + m * t₂ < q := by
        have ht2' : t₂ + 1 ≤ q / m := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
        have : r + m * t₂ < m * (t₂ + 1) := by rw [mul_add, mul_one]; omega
        exact lt_of_lt_of_le this (by calc m * (t₂ + 1) ≤ m * (q / m) := Nat.mul_le_mul_left m ht2'
          _ = q := hqm)
      have heq := Nat.ModEq.eq_of_lt_of_lt h12 hlt1 hlt2
      have hm_eq : m * t₁ = m * t₂ := by omega
      exact hne (Nat.eq_of_mul_eq_mul_left hm_pos hm_eq)
  rw [← hnat, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcast : ((r + m * t : ℕ) : ℤ) = (r : ℤ) + (m : ℤ) * (t : ℤ) := by push_cast; ring
  rw [← hcast]
  unfold wdef
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((int_gcd_natCast_eq_one_iff (r + m * t) q).mp h1))
  · exact False.elim (h1 ((int_gcd_natCast_eq_one_iff (r + m * t) q).mpr h2))
  · rfl

private lemma split_smooth_coprime {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q) :
    ∃ q₁ q₂ : ℕ, 0 < q₁ ∧ 0 < q₂ ∧ q₁ * q₂ = q ∧ Nat.Coprime q₁ q₂ ∧ m ∣ q₁ ∧
      (∀ p : ℕ, p.Prime → (p ∣ q₁ ↔ p ∣ m)) := by
  let q₁ : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => p ∣ m), p ^ (q.factorization p)
  let q₂ : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ m), p ^ (q.factorization p)
  have hmul : q₁ * q₂ = q := by
    have h1 := Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ m)
      (fun p => p ^ (q.factorization p))
    have h2 : (∏ p ∈ q.primeFactors, p ^ (q.factorization p)) = q := by
      have := Nat.prod_factorization_pow_eq_self hq.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using this
    exact h1.trans h2
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; exact hq.ne' hmul.symm
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hq.ne' hmul.symm
  have hprime_q₁ : ∀ p : ℕ, p.Prime → p ∣ q₁ → p ∣ m := by
    intro p hp hp1
    obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp _ _ hp1
    have hr_mem := (Finset.mem_filter.mp hr).1
    have hr_dvd := (Finset.mem_filter.mp hr).2
    have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
    have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
    have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
    exact hpeqr ▸ hr_dvd
  have hprime_q₂ : ∀ p : ℕ, p.Prime → p ∣ q₂ → ¬ p ∣ m := by
    intro p hp hp2
    obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp _ _ hp2
    have hr_mem := (Finset.mem_filter.mp hr).1
    have hr_not := (Finset.mem_filter.mp hr).2
    have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
    have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
    have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
    exact hpeqr ▸ hr_not
  have hcop : Nat.Coprime q₁ q₂ :=
    Nat.coprime_of_dvd fun p hp hp1 hp2 => hprime_q₂ p hp hp2 (hprime_q₁ p hp hp1)
  have hcop_m_q₂ : Nat.Coprime m q₂ :=
    Nat.coprime_of_dvd fun p hp hpm hp2 => hprime_q₂ p hp hp2 hpm
  have hmq₁ : m ∣ q₁ := by
    rw [← hmul] at hmq
    exact hcop_m_q₂.dvd_of_dvd_mul_right hmq
  refine ⟨q₁, q₂, hq₁_pos, hq₂_pos, hmul, hcop, hmq₁, fun p hp => ⟨hprime_q₁ p hp, fun hpm => hpm.trans hmq₁⟩⟩

private lemma coprime_iff_of_same_primes {a b n : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) :
    Nat.Coprime n a ↔ Nat.Coprime n b := by
  constructor
  · intro hna
    exact Nat.coprime_of_dvd fun p hp hpn hpb =>
      hp.not_dvd_one (hna ▸ Nat.dvd_gcd hpn ((h p hp).mpr hpb))
  · intro hnb
    exact Nat.coprime_of_dvd fun p hp hpn hpa =>
      hp.not_dvd_one (hnb ▸ Nat.dvd_gcd hpn ((h p hp).mp hpa))

private lemma good_crt_card (c d : ℤ) {m q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (hmq₁ : m ∣ q₁) (r : ℕ) :
    ((Good c d (q₁ * q₂)).filter (fun x =>
      Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ))).card =
    ((Good c d q₁).filter (fun x =>
      Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ))).card *
      (Good c d q₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => ((HMod.hMod x.1 q₁, HMod.hMod x.2 q₁), (HMod.hMod x.1 q₂, HMod.hMod x.2 q₂)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good] at hx ⊢
    rcases hx with ⟨⟨⟨hx1, hx2⟩, hx1_cop, hgcd⟩, hmodm⟩
    have hcop12 := Nat.coprime_mul_iff_right.mp hx1_cop
    have hgcd12 : Int.gcd (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q₁ : ℤ) = 1 ∧
        Int.gcd (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (q₂ : ℤ) = 1 := by
      rw [int_gcd_eq_one_iff, Nat.coprime_mul_iff_right] at hgcd
      exact ⟨(int_gcd_eq_one_iff _ _).mpr hgcd.1, (int_gcd_eq_one_iff _ _).mpr hgcd.2⟩
    have hmod1 : Int.ModEq (q₁ : ℤ) (c * (HMod.hMod x.1 q₁ : ℤ) ^ 2 + d * (HMod.hMod x.2 q₁ : ℤ) ^ 2)
        (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (q₁ : ℤ) (HMod.hMod x.1 q₁ : ℤ) (x.1 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.1 q₁)
      have hm2 : Int.ModEq (q₁ : ℤ) (HMod.hMod x.2 q₁ : ℤ) (x.2 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.2 q₁)
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    have hmod2 : Int.ModEq (q₂ : ℤ) (c * (HMod.hMod x.1 q₂ : ℤ) ^ 2 + d * (HMod.hMod x.2 q₂ : ℤ) ^ 2)
        (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (q₂ : ℤ) (HMod.hMod x.1 q₂ : ℤ) (x.1 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.1 q₂)
      have hm2 : Int.ModEq (q₂ : ℤ) (HMod.hMod x.2 q₂ : ℤ) (x.2 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.2 q₂)
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    refine ⟨⟨⟨⟨Nat.mod_lt _ hq₁, Nat.mod_lt _ hq₁⟩, ?_, ?_⟩, ?_⟩,
      ⟨⟨Nat.mod_lt _ hq₂, Nat.mod_lt _ hq₂⟩, ?_, ?_⟩⟩
    · rw [Nat.Coprime, (Nat.mod_modEq x.1 q₁).gcd_eq]; exact hcop12.1
    · rw [int_gcd_eq_of_modEq hmod1]; exact hgcd12.1
    · exact (hmod1.of_dvd (Int.natCast_dvd_natCast.mpr hmq₁)).trans hmodm
    · rw [Nat.Coprime, (Nat.mod_modEq x.1 q₂).gcd_eq]; exact hcop12.2
    · rw [int_gcd_eq_of_modEq hmod2]; exact hgcd12.2
  · intro x hx y hy heq
    simp only [Prod.mk.injEq] at heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good] at hx hy
    have h1 : Nat.ModEq (q₁ * q₂) x.1 y.1 :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1.1, heq.2.1⟩
    have h2 : Nat.ModEq (q₁ * q₂) x.2 y.2 :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1.2, heq.2.2⟩
    exact Prod.ext
      (Nat.ModEq.eq_of_lt_of_lt h1 hx.1.1.1 hy.1.1.1)
      (Nat.ModEq.eq_of_lt_of_lt h2 hx.1.1.2 hy.1.1.2)
  · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Good] at hy
    rcases hy with ⟨⟨⟨⟨hu₁, hv₁⟩, hu₁_cop, hgcd₁⟩, hmodm⟩, ⟨⟨hu₂, hv₂⟩, hu₂_cop, hgcd₂⟩⟩
    let u : ℕ := HMod.hMod (Nat.chineseRemainder hcop u₁ u₂).val (q₁ * q₂)
    let v : ℕ := HMod.hMod (Nat.chineseRemainder hcop v₁ v₂).val (q₁ * q₂)
    have hq_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
    have hu_m1 : HMod.hMod u q₁ = u₁ := by
      dsimp only [u]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q₁ q₂)]
      have h := (Nat.chineseRemainder hcop u₁ u₂).property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu₁] at h
      exact h
    have hu_m2 : HMod.hMod u q₂ = u₂ := by
      dsimp only [u]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q₂ q₁)]
      have h := (Nat.chineseRemainder hcop u₁ u₂).property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu₂] at h
      exact h
    have hv_m1 : HMod.hMod v q₁ = v₁ := by
      dsimp only [v]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q₁ q₂)]
      have h := (Nat.chineseRemainder hcop v₁ v₂).property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv₁] at h
      exact h
    have hv_m2 : HMod.hMod v q₂ = v₂ := by
      dsimp only [v]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q₂ q₁)]
      have h := (Nat.chineseRemainder hcop v₁ v₂).property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv₂] at h
      exact h
    have hpoly1 : Int.ModEq (q₁ : ℤ) (c * (u : ℤ) ^ 2 + d * (v : ℤ) ^ 2)
        (c * (u₁ : ℤ) ^ 2 + d * (v₁ : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (q₁ : ℤ) (u : ℤ) (u₁ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hu_m1, Nat.mod_eq_of_lt hu₁])
      have hm2 : Int.ModEq (q₁ : ℤ) (v : ℤ) (v₁ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hv_m1, Nat.mod_eq_of_lt hv₁])
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    have hpoly2 : Int.ModEq (q₂ : ℤ) (c * (u : ℤ) ^ 2 + d * (v : ℤ) ^ 2)
        (c * (u₂ : ℤ) ^ 2 + d * (v₂ : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (q₂ : ℤ) (u : ℤ) (u₂ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hu_m2, Nat.mod_eq_of_lt hu₂])
      have hm2 : Int.ModEq (q₂ : ℤ) (v : ℤ) (v₂ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hv_m2, Nat.mod_eq_of_lt hv₂])
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good]
      refine ⟨⟨⟨Nat.mod_lt _ hq_pos, Nat.mod_lt _ hq_pos⟩, ?_, ?_⟩, ?_⟩
      · rw [Nat.coprime_mul_iff_right]
        constructor
        · rw [Nat.Coprime, ← (Nat.mod_modEq u q₁).gcd_eq, hu_m1]; exact hu₁_cop
        · rw [Nat.Coprime, ← (Nat.mod_modEq u q₂).gcd_eq, hu_m2]; exact hu₂_cop
      · rw [int_gcd_eq_one_iff, Nat.coprime_mul_iff_right]
        constructor
        · rw [← int_gcd_eq_one_iff, int_gcd_eq_of_modEq hpoly1]; exact hgcd₁
        · rw [← int_gcd_eq_one_iff, int_gcd_eq_of_modEq hpoly2]; exact hgcd₂
      · exact (hpoly1.of_dvd (Int.natCast_dvd_natCast.mpr hmq₁)).trans hmodm
    · simp only [Prod.mk.injEq]
      exact ⟨⟨hu_m1, hv_m1⟩, ⟨hu_m2, hv_m2⟩⟩

private lemma good_smooth_lift_card (c d : ℤ) {m q₁ : ℕ} (hq₁ : 0 < q₁) (hmq₁ : m ∣ q₁)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ q₁ ↔ p ∣ m)) {r : ℕ} (hrm : Nat.Coprime r m) :
    ((Good c d q₁).filter (fun x =>
      Int.ModEq (m : ℤ) (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) (r : ℤ))).card =
    Sdef c d m (r : ℤ) * ((q₁ / m) * (q₁ / m)) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq₁ hq₁
  have hqm : m * (q₁ / m) = q₁ := Nat.mul_div_cancel' hmq₁
  unfold Sdef
  rw [← Finset.card_range (q₁ / m), ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => ((HMod.hMod x.1 m, HMod.hMod x.2 m), (x.1 / m, x.2 / m)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good] at hx ⊢
    rcases hx with ⟨⟨⟨hx1, hx2⟩, hx1_cop, _⟩, hmodm⟩
    have hcop_m : Nat.Coprime (HMod.hMod x.1 m) m := by
      rw [Nat.Coprime, (Nat.mod_modEq x.1 m).gcd_eq]
      exact (coprime_iff_of_same_primes hsame).mp hx1_cop
    have hpoly : Int.ModEq (m : ℤ) (c * (HMod.hMod x.1 m : ℤ) ^ 2 + d * (HMod.hMod x.2 m : ℤ) ^ 2)
        (c * (x.1 : ℤ) ^ 2 + d * (x.2 : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (m : ℤ) (HMod.hMod x.1 m : ℤ) (x.1 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.1 m)
      have hm2 : Int.ModEq (m : ℤ) (HMod.hMod x.2 m : ℤ) (x.2 : ℤ) :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.2 m)
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    have hd1 : x.1 / m < q₁ / m := by
      have : m * (x.1 / m) < m * (q₁ / m) := by
        calc
          m * (x.1 / m) ≤ x.1 := Nat.mul_div_le x.1 m
          _ < q₁ := hx1
          _ = m * (q₁ / m) := hqm.symm
      exact Nat.lt_of_mul_lt_mul_left this
    have hd2 : x.2 / m < q₁ / m := by
      have : m * (x.2 / m) < m * (q₁ / m) := by
        calc
          m * (x.2 / m) ≤ x.2 := Nat.mul_div_le x.2 m
          _ < q₁ := hx2
          _ = m * (q₁ / m) := hqm.symm
      exact Nat.lt_of_mul_lt_mul_left this
    exact ⟨⟨⟨Nat.mod_lt _ hm_pos, Nat.mod_lt _ hm_pos⟩, hcop_m, hpoly.trans hmodm⟩, ⟨hd1, hd2⟩⟩
  · intro x _ y _ heq
    simp only [Prod.mk.injEq] at heq
    apply Prod.ext
    · rw [← Nat.mod_add_div x.1 m, ← Nat.mod_add_div y.1 m, heq.1.1, heq.2.1]
    · rw [← Nat.mod_add_div x.2 m, ← Nat.mod_add_div y.2 m, heq.1.2, heq.2.2]
  · rintro ⟨⟨u₀, v₀⟩, ⟨t₁, t₂⟩⟩ hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hy
    rcases hy with ⟨⟨⟨hu₀, hv₀⟩, hu₀_cop, hmodm⟩, ⟨ht₁, ht₂⟩⟩
    let u : ℕ := u₀ + m * t₁
    let v : ℕ := v₀ + m * t₂
    have hu_lt : u < q₁ := by
      have ht1' : t₁ + 1 ≤ q₁ / m := ht₁
      have : u₀ + m * t₁ < m * (t₁ + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (t₁ + 1) ≤ m * (q₁ / m) := Nat.mul_le_mul_left m ht1'
        _ = q₁ := hqm)
    have hv_lt : v < q₁ := by
      have ht2' : t₂ + 1 ≤ q₁ / m := ht₂
      have : v₀ + m * t₂ < m * (t₂ + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (t₂ + 1) ≤ m * (q₁ / m) := Nat.mul_le_mul_left m ht2'
        _ = q₁ := hqm)
    have hu_mod : HMod.hMod u m = u₀ := by
      dsimp only [u]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu₀]
    have hv_mod : HMod.hMod v m = v₀ := by
      dsimp only [v]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀]
    have hu_div : u / m = t₁ := by
      dsimp only [u]
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hu₀, zero_add]
    have hv_div : v / m = t₂ := by
      dsimp only [v]
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hv₀, zero_add]
    have hpoly : Int.ModEq (m : ℤ) (c * (u : ℤ) ^ 2 + d * (v : ℤ) ^ 2)
        (c * (u₀ : ℤ) ^ 2 + d * (v₀ : ℤ) ^ 2) := by
      have hm1 : Int.ModEq (m : ℤ) (u : ℤ) (u₀ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hu_mod, Nat.mod_eq_of_lt hu₀])
      have hm2 : Int.ModEq (m : ℤ) (v : ℤ) (v₀ : ℤ) :=
        Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, hv_mod, Nat.mod_eq_of_lt hv₀])
      exact ((hm1.pow 2).mul_left c).add ((hm2.pow 2).mul_left d)
    have hmod_r : Int.ModEq (m : ℤ) (c * (u : ℤ) ^ 2 + d * (v : ℤ) ^ 2) (r : ℤ) :=
      hpoly.trans hmodm
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Good]
      refine ⟨⟨⟨hu_lt, hv_lt⟩, ?_, ?_⟩, hmod_r⟩
      · rw [coprime_iff_of_same_primes hsame, Nat.Coprime, ← (Nat.mod_modEq u m).gcd_eq, hu_mod]
        exact hu₀_cop
      · rw [int_gcd_eq_one_iff, coprime_iff_of_same_primes hsame, ← int_gcd_eq_one_iff,
          int_gcd_eq_of_modEq hmod_r, int_gcd_natCast_eq_one_iff]
        exact hrm
    · simp only [Prod.mk.injEq]
      exact ⟨⟨hu_mod, hv_mod⟩, ⟨hu_div, hv_div⟩⟩

private lemma proj_Rdef {c d : ℤ} (hcd : Int.gcd c d = 1) {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q)
    {r : ℕ} (hr : r < m) :
    (∑ t ∈ Finset.range (q / m), Rdef c d q ((r : ℤ) + (m : ℤ) * (t : ℤ))) = Rdef c d m (r : ℤ) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
  obtain ⟨q₁, q₂, hq₁_pos, hq₂_pos, hmul, hcop, hmq₁, hsame⟩ := split_smooth_coprime hq hmq
  let K : ℚ := (((q₁ / m) * (q₁ / m) * (Good c d q₂).card : ℕ) : ℚ)
  have hfiber : ∀ r' : ℕ, r' < m →
      (∑ t ∈ Finset.range (q / m), wdef c d q ((r' : ℤ) + (m : ℤ) * (t : ℤ))) = K * wdef c d m (r' : ℤ) := by
    intro r' hr'
    by_cases hrm : Nat.Coprime r' m
    · rw [sum_w_fiber_eq_card_good c d hq hmq hr' hrm, ← hmul,
        good_crt_card c d hq₁_pos hq₂_pos hcop hmq₁ r',
        good_smooth_lift_card c d hq₁_pos hmq₁ hsame hrm]
      have hgcd : Int.gcd (r' : ℤ) (m : ℤ) = 1 := (int_gcd_natCast_eq_one_iff r' m).mpr hrm
      unfold wdef
      simp only [hgcd, ↓reduceIte, K]
      push_cast
      ring
    · have hgcd : Int.gcd (r' : ℤ) (m : ℤ) ≠ 1 :=
        fun h => hrm ((int_gcd_natCast_eq_one_iff r' m).mp h)
      have hzero : ∀ t ∈ Finset.range (q / m), wdef c d q ((r' : ℤ) + (m : ℤ) * (t : ℤ)) = 0 := by
        intro t _
        unfold wdef
        have hne : Int.gcd ((r' : ℤ) + (m : ℤ) * (t : ℤ)) (q : ℤ) ≠ 1 := by
          intro heq
          have hcop_q : Nat.Coprime (r' + m * t) q := by
            have hcast : ((r' + m * t : ℕ) : ℤ) = (r' : ℤ) + (m : ℤ) * (t : ℤ) := by push_cast; ring
            rw [← hcast] at heq
            exact (int_gcd_natCast_eq_one_iff _ _).mp heq
          have hcop_m : Nat.Coprime (r' + m * t) m := hcop_q.coprime_dvd_right hmq
          have hmod : Nat.ModEq m (r' + m * t) r' := by
            rw [Nat.ModEq, Nat.add_mul_mod_self_left]
          have hcop_r : Nat.Coprime r' m := by
            rw [Nat.Coprime, ← hmod.gcd_eq]
            exact hcop_m
          exact hrm hcop_r
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_eq_zero hzero]
      unfold wdef
      simp only [hgcd, ↓reduceIte, mul_zero]
  have hsum_q : (∑ x ∈ Finset.range q, wdef c d q (x : ℤ)) =
      K * (∑ x ∈ Finset.range m, wdef c d m (x : ℤ)) := by
    have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
    have hreindex : (∑ x ∈ Finset.range q, wdef c d q (x : ℤ)) =
        ∑ r' ∈ Finset.range m, ∑ t ∈ Finset.range (q / m), wdef c d q ((r' : ℤ) + (m : ℤ) * (t : ℤ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun x => (HMod.hMod x m, x / m)) (fun p => p.1 + m * p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        refine ⟨Nat.mod_lt _ hm_pos, ?_⟩
        have : m * (x / m) < m * (q / m) := by
          calc
            m * (x / m) ≤ x := Nat.mul_div_le x m
            _ < q := hx
            _ = m * (q / m) := hqm.symm
        exact Nat.lt_of_mul_lt_mul_left this
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        have ht : p.2 + 1 ≤ q / m := hp.2
        have : p.1 + m * p.2 < m * (p.2 + 1) := by rw [mul_add, mul_one]; omega
        exact lt_of_lt_of_le this (by calc m * (p.2 + 1) ≤ m * (q / m) := Nat.mul_le_mul_left m ht
          _ = q := hqm)
      · intro x _
        exact Nat.mod_add_div x m
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        apply Prod.ext
        · dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · dsimp only
          rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hp.1, zero_add]
      · intro x _
        dsimp only
        have hx : ((HMod.hMod x m : ℕ) : ℤ) + (m : ℤ) * ((x / m : ℕ) : ℤ) = (x : ℤ) := by
          have := Nat.mod_add_div x m
          exact_mod_cast this
        rw [hx]
    rw [hreindex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' hr' => hfiber r' (Finset.mem_range.mp hr')
  have hK_pos : 0 < K := by
    have hdiv_pos : 0 < q₁ / m := Nat.div_pos (Nat.le_of_dvd hq₁_pos hmq₁) hm_pos
    have hg2_pos : 0 < (Good c d q₂).card := good_card_pos hcd hq₂_pos
    dsimp only [K]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hdiv_pos hdiv_pos) hg2_pos
  have hDm_pos : 0 < ∑ x ∈ Finset.range m, wdef c d m (x : ℤ) := by
    rw [sum_w_eq_card_good c d m hm_pos]
    exact_mod_cast good_card_pos hcd hm_pos
  unfold Rdef
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hfiber r hr, hsum_q]
  field_simp [hK_pos.ne', hDm_pos.ne']

private lemma units_crt_card {m q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (hmq₁ : m ∣ q₁)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ q₁ ↔ p ∣ m)) {r : ℕ} (hr : r < m) (hrm : Nat.Coprime r m) :
    ((Finset.range (q₁ * q₂ / m)).filter (fun t => Nat.Coprime (r + m * t) (q₁ * q₂))).card =
    (q₁ / m) * Nat.totient q₂ := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq₁ hq₁
  have hmq : m ∣ q₁ * q₂ := dvd_mul_of_dvd_left hmq₁ q₂
  have hqm : m * (q₁ * q₂ / m) = q₁ * q₂ := Nat.mul_div_cancel' hmq
  have hq₁m : m * (q₁ / m) = q₁ := Nat.mul_div_cancel' hmq₁
  have htot : Nat.totient q₂ = ((Finset.range q₂).filter (fun x => Nat.Coprime x q₂)).card := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext x
    simp [Nat.coprime_comm]
  rw [htot, ← Finset.card_range (q₁ / m), ← Finset.card_product]
  refine Finset.card_bij
    (fun t _ => ((HMod.hMod (r + m * t) q₁) / m, HMod.hMod (r + m * t) q₂))
    ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    refine ⟨?_, Nat.mod_lt _ hq₂, ?_⟩
    · have hlt : HMod.hMod (r + m * t) q₁ < q₁ := Nat.mod_lt _ hq₁
      have : m * (HMod.hMod (r + m * t) q₁ / m) < m * (q₁ / m) := by
        calc
          m * (HMod.hMod (r + m * t) q₁ / m) ≤ HMod.hMod (r + m * t) q₁ := Nat.mul_div_le _ m
          _ < q₁ := hlt
          _ = m * (q₁ / m) := hq₁m.symm
      exact Nat.lt_of_mul_lt_mul_left this
    · rw [Nat.Coprime, (Nat.mod_modEq (r + m * t) q₂).gcd_eq]
      exact (Nat.coprime_mul_iff_right.mp ht.2).2
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Prod.mk.injEq] at heq
    simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    have hmod_r1 : HMod.hMod (HMod.hMod (r + m * t₁) q₁) m = r := by
      rw [Nat.mod_mod_of_dvd _ hmq₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hmod_r2 : HMod.hMod (HMod.hMod (r + m * t₂) q₁) m = r := by
      rw [Nat.mod_mod_of_dvd _ hmq₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hq1_eq : HMod.hMod (r + m * t₁) q₁ = HMod.hMod (r + m * t₂) q₁ := by
      rw [← Nat.mod_add_div (HMod.hMod (r + m * t₁) q₁) m,
        ← Nat.mod_add_div (HMod.hMod (r + m * t₂) q₁) m, hmod_r1, hmod_r2, heq.1]
    have h12 : Nat.ModEq (q₁ * q₂) (r + m * t₁) (r + m * t₂) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hq1_eq, heq.2⟩
    have hlt1 : r + m * t₁ < q₁ * q₂ := by
      have ht1' : t₁ + 1 ≤ q₁ * q₂ / m := ht₁.1
      have : r + m * t₁ < m * (t₁ + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (t₁ + 1) ≤ m * (q₁ * q₂ / m) := Nat.mul_le_mul_left m ht1'
        _ = q₁ * q₂ := hqm)
    have hlt2 : r + m * t₂ < q₁ * q₂ := by
      have ht2' : t₂ + 1 ≤ q₁ * q₂ / m := ht₂.1
      have : r + m * t₂ < m * (t₂ + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (t₂ + 1) ≤ m * (q₁ * q₂ / m) := Nat.mul_le_mul_left m ht2'
        _ = q₁ * q₂ := hqm)
    have hsum_eq := Nat.ModEq.eq_of_lt_of_lt h12 hlt1 hlt2
    exact Nat.eq_of_mul_eq_mul_left hm_pos (by omega)
  · rintro ⟨s, u⟩ hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hy
    rcases hy with ⟨hs, hu_lt, hu_cop⟩
    let a₁ : ℕ := r + m * s
    have ha₁_lt : a₁ < q₁ := by
      have hs' : s + 1 ≤ q₁ / m := hs
      have : r + m * s < m * (s + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (s + 1) ≤ m * (q₁ / m) := Nat.mul_le_mul_left m hs'
        _ = q₁ := hq₁m)
    let a : ℕ := HMod.hMod (Nat.chineseRemainder hcop a₁ u).val (q₁ * q₂)
    have ha_lt : a < q₁ * q₂ := Nat.mod_lt _ (Nat.mul_pos hq₁ hq₂)
    have ha_m1 : HMod.hMod a q₁ = a₁ := by
      dsimp only [a]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q₁ q₂)]
      have h := (Nat.chineseRemainder hcop a₁ u).property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha₁_lt] at h
      exact h
    have ha_m2 : HMod.hMod a q₂ = u := by
      dsimp only [a]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q₂ q₁)]
      have h := (Nat.chineseRemainder hcop a₁ u).property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu_lt] at h
      exact h
    have ha_mod_m : HMod.hMod a m = r := by
      rw [← Nat.mod_mod_of_dvd a hmq₁, ha_m1]
      dsimp only [a₁]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    let t : ℕ := a / m
    have ha_eq : r + m * t = a := by
      have hdiv := Nat.mod_add_div a m
      rw [ha_mod_m] at hdiv
      exact hdiv
    have ht_lt : t < q₁ * q₂ / m := by
      have : m * t < m * (q₁ * q₂ / m) := by
        calc
          m * t ≤ r + m * t := Nat.le_add_left _ _
          _ = a := ha_eq
          _ < q₁ * q₂ := ha_lt
          _ = m * (q₁ * q₂ / m) := hqm.symm
      exact Nat.lt_of_mul_lt_mul_left this
    have ha_cop : Nat.Coprime (r + m * t) (q₁ * q₂) := by
      rw [ha_eq, Nat.coprime_mul_iff_right]
      constructor
      · rw [coprime_iff_of_same_primes hsame, Nat.Coprime, ← (Nat.mod_modEq a m).gcd_eq, ha_mod_m]
        exact hrm
      · rw [Nat.Coprime, ← (Nat.mod_modEq a q₂).gcd_eq, ha_m2]
        exact hu_cop
    refine ⟨t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ht_lt, ha_cop⟩
    · simp only [Prod.mk.injEq]
      rw [ha_eq, ha_m1, ha_m2]
      refine ⟨?_, rfl⟩
      dsimp only [a₁]
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr, zero_add]

private lemma totient_smooth_eq {m q₁ : ℕ} (hq₁ : 0 < q₁) (hmq₁ : m ∣ q₁)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ q₁ ↔ p ∣ m)) :
    Nat.totient q₁ = (q₁ / m) * Nat.totient m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq₁ hq₁
  have hqm : m * (q₁ / m) = q₁ := Nat.mul_div_cancel' hmq₁
  have h1 : Nat.totient q₁ = ((Finset.range q₁).filter (fun x => Nat.Coprime x q₁)).card := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext x; simp [Nat.coprime_comm]
  have h2 : Nat.totient m = ((Finset.range m).filter (fun x => Nat.Coprime x m)).card := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext x; simp [Nat.coprime_comm]
  rw [h1, h2, ← Finset.card_range (q₁ / m), ← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x / m, HMod.hMod x m)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ hm_pos, ?_⟩
    · have : m * (x / m) < m * (q₁ / m) := by
        calc
          m * (x / m) ≤ x := Nat.mul_div_le x m
          _ < q₁ := hx.1
          _ = m * (q₁ / m) := hqm.symm
      exact Nat.lt_of_mul_lt_mul_left this
    · rw [Nat.Coprime, (Nat.mod_modEq x m).gcd_eq]
      exact (coprime_iff_of_same_primes hsame).mp hx.2
  · intro x _ y _ heq
    simp only [Prod.mk.injEq] at heq
    rw [← Nat.mod_add_div x m, ← Nat.mod_add_div y m, heq.1, heq.2]
  · rintro ⟨s, r⟩ hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hy
    rcases hy with ⟨hs, hr, hrm⟩
    let x : ℕ := r + m * s
    have hx_lt : x < q₁ := by
      have hs' : s + 1 ≤ q₁ / m := hs
      have : r + m * s < m * (s + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (s + 1) ≤ m * (q₁ / m) := Nat.mul_le_mul_left m hs'
        _ = q₁ := hqm)
    have hx_mod : HMod.hMod x m = r := by
      dsimp only [x]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hx_div : x / m = s := by
      dsimp only [x]
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr, zero_add]
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hx_lt, ?_⟩
      rw [coprime_iff_of_same_primes hsame, Nat.Coprime, ← (Nat.mod_modEq x m).gcd_eq, hx_mod]
      exact hrm
    · simp [hx_div, hx_mod]

private lemma proj_units {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q) {r : ℕ} (hr : r < m) :
    (∑ t ∈ Finset.range (q / m),
      if Int.gcd ((r : ℤ) + (m : ℤ) * (t : ℤ)) q = 1 then (1 : ℚ) / (Nat.totient q : ℚ) else 0) =
    if Int.gcd (r : ℤ) m = 1 then (1 : ℚ) / (Nat.totient m : ℚ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
  by_cases hrm : Nat.Coprime r m
  · have hgcd_r : Int.gcd (r : ℤ) (m : ℤ) = 1 := (int_gcd_natCast_eq_one_iff r m).mpr hrm
    simp only [hgcd_r, ↓reduceIte]
    obtain ⟨q₁, q₂, hq₁_pos, hq₂_pos, hmul, hcop, hmq₁, hsame⟩ := split_smooth_coprime hq hmq
    have hsum : (∑ t ∈ Finset.range (q / m),
        if Int.gcd ((r : ℤ) + (m : ℤ) * (t : ℤ)) q = 1 then (1 : ℚ) / (Nat.totient q : ℚ) else 0) =
        (((Finset.range (q / m)).filter (fun t => Nat.Coprime (r + m * t) q)).card : ℚ) /
          (Nat.totient q : ℚ) := by
      rw [← Finset.sum_filter]
      have heq_f : (Finset.range (q / m)).filter (fun t : ℕ => Int.gcd ((r : ℤ) + (m : ℤ) * (t : ℤ)) (q : ℤ) = 1) =
          (Finset.range (q / m)).filter (fun t : ℕ => Nat.Coprime (r + m * t) q) := by
        ext t
        have hcast : ((r + m * t : ℕ) : ℤ) = (r : ℤ) + (m : ℤ) * (t : ℤ) := by push_cast; ring
        simp only [Finset.mem_filter, ← hcast, int_gcd_natCast_eq_one_iff]
      rw [heq_f, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum, ← hmul, units_crt_card hq₁_pos hq₂_pos hcop hmq₁ hsame hr hrm,
      Nat.totient_mul hcop, totient_smooth_eq hq₁_pos hmq₁ hsame]
    have hdiv_pos : 0 < q₁ / m := Nat.div_pos (Nat.le_of_dvd hq₁_pos hmq₁) hm_pos
    have htm_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
    have ht2_pos : 0 < Nat.totient q₂ := Nat.totient_pos.mpr hq₂_pos
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hdiv_pos.ne', Nat.cast_ne_zero.mpr htm_pos.ne',
      Nat.cast_ne_zero.mpr ht2_pos.ne']
  · have hgcd_r : Int.gcd (r : ℤ) (m : ℤ) ≠ 1 :=
      fun h => hrm ((int_gcd_natCast_eq_one_iff r m).mp h)
    simp only [hgcd_r, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : Int.gcd ((r : ℤ) + (m : ℤ) * (t : ℤ)) (q : ℤ) ≠ 1 := by
      intro heq
      have hcast : ((r + m * t : ℕ) : ℤ) = (r : ℤ) + (m : ℤ) * (t : ℤ) := by push_cast; ring
      rw [← hcast] at heq
      have hcop_m : Nat.Coprime (r + m * t) m :=
        ((int_gcd_natCast_eq_one_iff _ _).mp heq).coprime_dvd_right hmq
      have hmod : Nat.ModEq m (r + m * t) r := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      have hcop_r : Nat.Coprime r m := by
        rw [Nat.Coprime, ← hmod.gcd_eq]
        exact hcop_m
      exact hrm hcop_r
    simp only [hne, ↓reduceIte]

private lemma proj_Vdef {c d : ℤ} (hcd : Int.gcd c d = 1) {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q)
    (j : Bool) {r : ℕ} (hr : r < m) :
    (∑ t ∈ Finset.range (q / m), Vdef c d q j ((r : ℤ) + (m : ℤ) * (t : ℤ))) = Vdef c d m j (r : ℤ) := by
  unfold Vdef
  cases j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact proj_units hq hmq hr
  · simp only [↓reduceIte]
    exact proj_Rdef hcd hq hmq hr

private lemma Hdef_lift {m q : ℕ} (hq : 0 < q) (hmq : m ∣ q) {f_q f_m : ℤ → ℚ}
    (hproj : ∀ r : ℕ, r < m → (∑ t ∈ Finset.range (q / m), f_q ((r : ℤ) + (m : ℤ) * (t : ℤ))) = f_m (r : ℤ))
    (b : ℕ) :
    Hdef m f_m b = Hdef q f_q (b * (q / m)) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
  have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
  have hdiv_pos : 0 < q / m := Nat.div_pos (Nat.le_of_dvd hq hmq) hm_pos
  unfold Hdef
  have hreindex :
      (∑ a ∈ Finset.range q, (f_q (a : ℤ) : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * (a : ℂ) * ((b * (q / m) : ℕ) : ℂ) / (q : ℂ))) =
      ∑ r ∈ Finset.range m, ∑ t ∈ Finset.range (q / m),
        (f_q ((r : ℤ) + (m : ℤ) * (t : ℤ)) : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * ((r + m * t : ℕ) : ℂ) * ((b * (q / m) : ℕ) : ℂ) / (q : ℂ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => (HMod.hMod x m, x / m)) (fun p => p.1 + m * p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      refine ⟨Nat.mod_lt _ hm_pos, ?_⟩
      have : m * (x / m) < m * (q / m) := by
        calc
          m * (x / m) ≤ x := Nat.mul_div_le x m
          _ < q := hx
          _ = m * (q / m) := hqm.symm
      exact Nat.lt_of_mul_lt_mul_left this
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      have ht : p.2 + 1 ≤ q / m := hp.2
      have : p.1 + m * p.2 < m * (p.2 + 1) := by rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (by calc m * (p.2 + 1) ≤ m * (q / m) := Nat.mul_le_mul_left m ht
        _ = q := hqm)
    · intro x _
      exact Nat.mod_add_div x m
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      apply Prod.ext
      · dsimp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
      · dsimp only
        rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hp.1, zero_add]
    · intro x _
      dsimp only
      have hx_nat : HMod.hMod x m + m * (x / m) = x := Nat.mod_add_div x m
      have hx_int : ((HMod.hMod x m : ℕ) : ℤ) + (m : ℤ) * ((x / m : ℕ) : ℤ) = (x : ℤ) := by
        exact_mod_cast hx_nat
      rw [hx_nat, hx_int]
  rw [hreindex]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hexp_eq : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((r + m * t : ℕ) : ℂ) * ((b * (q / m) : ℕ) : ℂ) / (q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (m : ℂ)) := by
    intro t
    have hq_cast : (q : ℂ) = (m : ℂ) * ((q / m : ℕ) : ℂ) := by exact_mod_cast hqm.symm
    have hsplit : 2 * Real.pi * Complex.I * ((r + m * t : ℕ) : ℂ) * ((b * (q / m) : ℕ) : ℂ) / (q : ℂ) =
        2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (m : ℂ) + ((t * b : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hq_cast]
      push_cast
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hd_ne : ((q / m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
      field_simp [hm_ne, hd_ne]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp_rw [hexp_eq]
  rw [← Finset.sum_mul, ← Rat.cast_sum, hproj r (Finset.mem_range.mp hr)]

private lemma sum_divisors_prim_eq_sum_range {q : ℕ} (hq : 0 < q) (F : ℕ → ℂ) :
    (∑ m ∈ q.divisors, ∑ b ∈ (Finset.range m).filter (fun b => Nat.Coprime b m), F (b * (q / m))) =
    ∑ k ∈ Finset.range q, F k := by
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => F (p.2 * (q / p.1)))]
  refine Finset.sum_nbij'
    (fun p => p.2 * (q / p.1))
    (fun k => ⟨q / Nat.gcd k q, k / Nat.gcd k q⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, b⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hmq, _⟩, hb_lt, _⟩
    have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
    have hd_pos : 0 < q / m := Nat.div_pos (Nat.le_of_dvd hq hmq) (Nat.pos_of_dvd_of_pos hmq hq)
    calc
      b * (q / m) < m * (q / m) := Nat.mul_lt_mul_of_pos_right hb_lt hd_pos
      _ = q := hqm
  · intro k hk
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hk ⊢
    let g := Nat.gcd k q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hq
    have hgq : g ∣ q := Nat.gcd_dvd_right k q
    have hgk : g ∣ k := Nat.gcd_dvd_left k q
    refine ⟨⟨Nat.div_dvd_of_dvd hgq, hq.ne'⟩, ?_, Nat.coprime_div_gcd_div_gcd hg_pos⟩
    have : g * (k / g) < g * (q / g) := by
      rw [Nat.mul_div_cancel' hgk, Nat.mul_div_cancel' hgq]
      exact hk
    exact Nat.lt_of_mul_lt_mul_left this
  · rintro ⟨m, b⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hmq, _⟩, _, hcop⟩
    have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
    have hd_pos : 0 < q / m := Nat.div_pos (Nat.le_of_dvd hq hmq) (Nat.pos_of_dvd_of_pos hmq hq)
    have hgcd : Nat.gcd (b * (q / m)) q = q / m := by
      calc
        Nat.gcd (b * (q / m)) q = Nat.gcd (b * (q / m)) (m * (q / m)) := by rw [hqm]
        _ = Nat.gcd b m * (q / m) := Nat.gcd_mul_right b (q / m) m
        _ = q / m := by rw [hcop.gcd_eq_one, one_mul]
    ext
    · dsimp only
      rw [hgcd]
      exact Nat.div_eq_of_eq_mul_left hd_pos hqm.symm
    · dsimp only
      rw [hgcd, Nat.mul_div_cancel b hd_pos]
  · intro k _
    dsimp only
    let g := Nat.gcd k q
    have hgq : g ∣ q := Nat.gcd_dvd_right k q
    have hgk : g ∣ k := Nat.gcd_dvd_left k q
    have hqg : q / (q / g) = g := Nat.div_div_self hgq hq.ne'
    rw [hqg, Nat.div_mul_cancel hgk]
  · intro _ _
    rfl

private lemma sum_exp_mod (q : ℕ) (hq : 0 < q) (z : ℤ) :
    (∑ k ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (k : ℂ) / (q : ℂ))) =
      if (q : ℤ) ∣ z then (q : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (q : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (k : ℂ) / (q : ℂ)) = ζ ^ k := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hd : (q : ℤ) ∣ z
  · simp only [hd, ↓reduceIte]
    obtain ⟨t, ht⟩ := hd
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      have harg : 2 * Real.pi * Complex.I * (z : ℂ) / (q : ℂ) = (t : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [ht]
        push_cast
        field_simp [hq_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hz_eq : (z : ℂ) = ((q : ℤ) * n : ℤ) := by
        have hmul : 2 * Real.pi * Complex.I * (z : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := (div_eq_iff hq_ne).mp hn
        have hcancel : (z : ℂ) = (n : ℂ) * (q : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          linear_combination hmul
        rw [hcancel]
        push_cast
        ring
      have hz_int : z = (q : ℤ) * n := Int.cast_injective hz_eq
      exact hd ⟨n, hz_int⟩
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (q : ℂ)) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hq_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζq, sub_self, zero_div]

private lemma main_result (c d : ℤ) (_hc : 0 < c) (_hd : 0 < d) (hcd : Int.gcd c d = 1)
    (q : ℕ) (hq : 0 < q) (j : Bool) (N : ℤ) :
    (∑ m ∈ q.divisors, Adef c d m j N) = (Gdef c d q j N : ℂ) := by
  have hA_eq : ∀ m ∈ q.divisors, Adef c d m j N =
      ∑ b ∈ (Finset.range m).filter (fun b => Nat.Coprime b m),
        Hdef q (Rdef c d q) (b * (q / m)) * Hdef q (Vdef c d q j) (b * (q / m)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((b * (q / m) : ℕ) : ℂ) * (N : ℂ) / (q : ℂ)) := by
    intro m hm
    have hmq : m ∣ q := (Nat.mem_divisors.mp hm).1
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
    have hqm : m * (q / m) = q := Nat.mul_div_cancel' hmq
    have hd_pos : 0 < q / m := Nat.div_pos (Nat.le_of_dvd hq hmq) hm_pos
    unfold Adef
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Hdef_lift hq hmq (fun r hr => proj_Rdef hcd hq hmq hr) b,
      Hdef_lift hq hmq (fun r hr => proj_Vdef hcd hq hmq j hr) b]
    congr 2
    have hq_cast : (q : ℂ) = (m : ℂ) * ((q / m : ℕ) : ℂ) := by exact_mod_cast hqm.symm
    rw [hq_cast]
    push_cast
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hd_ne : ((q / m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp [hm_ne, hd_ne]
  rw [Finset.sum_congr rfl hA_eq]
  rw [sum_divisors_prim_eq_sum_range hq (fun k =>
    Hdef q (Rdef c d q) k * Hdef q (Vdef c d q j) k *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ)))]
  have hexpand :
      (∑ k ∈ Finset.range q,
        Hdef q (Rdef c d q) k * Hdef q (Vdef c d q j) k *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ))) =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
        (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
          (∑ k ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ))) := by
    have hstep1 : ∀ k ∈ Finset.range q,
        Hdef q (Rdef c d q) k * Hdef q (Vdef c d q j) k *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ)) =
        ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
          (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ)) := by
      intro k _
      unfold Hdef
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (q : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (q : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (Rdef c d q (a : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (q : ℂ)) *
            ((Vdef c d q j (b : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (q : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ))
            = (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (q : ℂ)) *
               Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (q : ℂ)) *
               Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (q : ℂ))) := by ring
        _ = (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ)) := by
            rw [hexp]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have hinner : ∀ a ∈ Finset.range q,
      (∑ b ∈ Finset.range q,
        (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
          (∑ k ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ)))) =
      (q : ℂ) * ((Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (N - (a : ℤ)) : ℂ)) := by
    intro a _
    let b₀ : ℕ := Int.toNat (Int.emod (N - (a : ℤ)) (q : ℤ))
    have hnn : 0 ≤ Int.emod (N - (a : ℤ)) (q : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
    have hb₀_cast : (b₀ : ℤ) = Int.emod (N - (a : ℤ)) (q : ℤ) := Int.toNat_of_nonneg hnn
    have hb₀_lt : b₀ < q := by
      have hlt : (b₀ : ℤ) < (q : ℤ) := by
        rw [hb₀_cast]
        exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq)
      exact Int.ofNat_lt.mp hlt
    have hb₀_mod : Int.ModEq (q : ℤ) (b₀ : ℤ) (N - (a : ℤ)) := by
      rw [hb₀_cast]
      exact Int.mod_modEq _ _
    have hiff : ∀ b ∈ Finset.range q, (q : ℤ) ∣ ((a : ℤ) + (b : ℤ) - N) ↔ b = b₀ := by
      intro b hb
      have hb_lt : b < q := Finset.mem_range.mp hb
      constructor
      · intro hdvd
        have hmb : Int.ModEq (q : ℤ) (b : ℤ) (N - (a : ℤ)) := by
          rw [Int.modEq_iff_dvd]
          have : N - (a : ℤ) - (b : ℤ) = -((a : ℤ) + (b : ℤ) - N) := by ring
          rw [this]
          exact dvd_neg.mpr hdvd
        have hbb₀ : Nat.ModEq q b b₀ := Int.natCast_modEq_iff.mp (hmb.trans hb₀_mod.symm)
        exact Nat.ModEq.eq_of_lt_of_lt hbb₀ hb_lt hb₀_lt
      · rintro rfl
        have h := Int.modEq_iff_dvd.mp hb₀_mod
        have : (a : ℤ) + (b₀ : ℤ) - N = -(N - (a : ℤ) - (b₀ : ℤ)) := by ring
        rw [this]
        exact dvd_neg.mpr h
    have hsimp : ∀ b ∈ Finset.range q,
        (Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b : ℤ) : ℂ) *
          (∑ k ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + (b : ℤ) - N : ℤ) : ℂ) * (k : ℂ) / (q : ℂ))) =
        if b = b₀ then (q : ℂ) * ((Rdef c d q (a : ℤ) : ℂ) * (Vdef c d q j (b₀ : ℤ) : ℂ)) else 0 := by
      intro b hb
      rw [sum_exp_mod q hq _, if_congr (hiff b hb) rfl rfl]
      by_cases hbb : b = b₀
      · subst hbb; simp [mul_comm]
      · simp [hbb]
    rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' (Finset.range q) b₀]
    simp only [Finset.mem_range.mpr hb₀_lt, ↓reduceIte]
    rw [Vdef_congr hb₀_mod]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  unfold Gdef Vdef
  push_cast
  rfl

end Tp18FourierDivisorsAux

theorem Conjectures.Goldbach.Tp18FourierDivisors : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    let V := fun (q : ℕ) (j : Bool) (a : ℤ) => if j then R q a
      else if Int.gcd a q = 1 then (1 : ℚ)/(Nat.totient q : ℚ) else 0
    let H := fun (q : ℕ) (f : ℤ → ℚ) (b : ℕ) =>
      ∑ a ∈ Finset.range q, (f a : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * a * b / (q : ℂ))
    let A := fun (q : ℕ) (j : Bool) (N : ℤ) =>
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        H q (R q) b * H q (V q j) b *
          Complex.exp (-2 * Real.pi * Complex.I * b * N / (q : ℂ))
    ∀ q : ℕ, 0 < q → ∀ (j : Bool) (N : ℤ),
      (∑ m ∈ q.divisors, A m j N) = (G q j N : ℂ)) := by
  classical
  exact Tp18FourierDivisorsAux.main_result
