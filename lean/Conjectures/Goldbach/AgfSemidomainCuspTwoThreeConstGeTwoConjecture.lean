import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

-- Polynomial decomposition adapted from Conjectures.Goldbach.R20SemidomainNatpolySumTwoIrreduciblesConstGeTwo
-- Goldbach-Proofs repository, revision c16c29f20 (skayla).
namespace Conjectures.Goldbach.CuspPolynomialDecompositionAux

private lemma poly_ext {p q : Polynomial ℕ} (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma coeff_monomial_ite (n a j : ℕ) :
    (Polynomial.monomial n a).coeff j = if j = n then a else 0 := by
  by_cases h : j = n
  · subst h; simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, ite_true]
  · simp only [Polynomial.coeff_monomial, h, ite_false]
    exact Finsupp.single_eq_of_ne h

private lemma coeff_X_ite (j : ℕ) :
    (Polynomial.X : Polynomial ℕ).coeff j = if j = 1 then 1 else 0 := by
  rw [Polynomial.coeff_X]
  exact if_congr eq_comm rfl rfl

private lemma coeff_sum_monomial (s : Finset ℕ) (f : Polynomial ℕ) (j : ℕ) :
    (∑ i ∈ s, Polynomial.monomial i (f.coeff i)).coeff j = if j ∈ s then f.coeff j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_monomial_ite]
  rw [Finset.sum_ite_eq]

private lemma natDegree_pos_of_card_gt_one (f : Polynomial ℕ)
    (hc : 1 < f.support.card) : 1 ≤ f.natDegree := by
  have hne : (f.support \ {0}).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hcard := Finset.card_le_card h
    simp only [Finset.card_singleton] at hcard
    omega
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_singleton, Polynomial.mem_support_iff] at hk
  have hk_le : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero hk.1
  omega

private lemma coeff_mul_ge_mul_coeff {a b : Polynomial ℕ} (i j : ℕ) :
    a.coeff i * b.coeff j ≤ (a * b).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => a.coeff x.1 * b.coeff x.2)
    (fun _ _ => Nat.zero_le _) ((Finset.mem_antidiagonal (a := (i, j))).mpr rfl)

private lemma mul_coeff_zero_pos {p a b : Polynomial ℕ} (hp : p = a * b) (hp0 : 1 ≤ p.coeff 0) :
    1 ≤ a.coeff 0 ∧ 1 ≤ b.coeff 0 := by
  have h0 : a.coeff 0 * b.coeff 0 = p.coeff 0 := by
    rw [hp, Polynomial.mul_coeff_zero]
  have hpos : 0 < a.coeff 0 * b.coeff 0 := by omega
  exact ⟨Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos⟩

private lemma isUnit_of_natDegree_zero_of_coeff_one {p a b : Polynomial ℕ} (hp : p = a * b)
    (ha0 : a.natDegree = 0) {k : ℕ} (hpk : p.coeff k = 1) : IsUnit a := by
  have ha : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
  have hc : (Polynomial.C (a.coeff 0) * b).coeff k = a.coeff 0 * b.coeff k :=
    Polynomial.coeff_C_mul b
  rw [hp, ha] at hpk
  rw [hc] at hpk
  have ha1 : a.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_right hpk
  rw [ha, ha1, Polynomial.C_1]
  exact isUnit_one

private lemma irreducible_of_zero_middle_high (p : Polynomial ℕ)
    (hp0 : 1 ≤ p.coeff 0) (hpd : 1 ≤ p.natDegree) (hlc : p.coeff p.natDegree = 1)
    (hgap : ∀ i : ℕ, p.natDegree ≤ 2 * i → i < p.natDegree → p.coeff i = 0) :
    Irreducible p := by
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, _, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h := congrArg Polynomial.natDegree hcr
    rw [Polynomial.natDegree_C] at h
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hpne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hpne hab
    obtain ⟨ha0_pos, hb0_pos⟩ := mul_coeff_zero_pos hab hp0
    have hd : a.natDegree + b.natDegree = p.natDegree := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab]
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha_pos
    · exact Or.inl (isUnit_of_natDegree_zero_of_coeff_one hab ha0 hlc)
    · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | hb_pos
      · exact Or.inr (isUnit_of_natDegree_zero_of_coeff_one (hab.trans (mul_comm a b)) hb0 hlc)
      · exfalso
        rcases le_total a.natDegree b.natDegree with hle | hle
        · have hzero := hgap b.natDegree (by omega) (by omega)
          have hblc : 1 ≤ b.coeff b.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 b.natDegree
          rw [zero_add, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff 0 * b.coeff b.natDegree := Nat.mul_pos ha0_pos hblc
          omega
        · have hzero := hgap a.natDegree (by omega) (by omega)
          have halc : 1 ≤ a.coeff a.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) a.natDegree 0
          rw [add_zero, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff a.natDegree * b.coeff 0 := Nat.mul_pos halc hb0_pos
          omega

private lemma irreducible_of_coeff0_one_zero_middle_low (p : Polynomial ℕ)
    (hp0 : p.coeff 0 = 1) (hpd : 1 ≤ p.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p.natDegree → p.coeff i = 0) :
    Irreducible p := by
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, _, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h := congrArg Polynomial.natDegree hcr
    rw [Polynomial.natDegree_C] at h
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hpne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hpne hab
    have h0 : a.coeff 0 * b.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hab, hp0]
    have ha0_eq : a.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_right h0
    have hb0_eq : b.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_left h0
    have hd : a.natDegree + b.natDegree = p.natDegree := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab]
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha_pos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, ha0_eq, Polynomial.C_1]
      exact isUnit_one
    · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | hb_pos
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hb0_eq, Polynomial.C_1]
        exact isUnit_one
      · exfalso
        rcases le_total a.natDegree b.natDegree with hle | hle
        · have hzero := hgap a.natDegree ha_pos (by omega)
          have halc : 1 ≤ a.coeff a.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) a.natDegree 0
          rw [add_zero, ← hab, hzero, hb0_eq, mul_one] at hge
          omega
        · have hzero := hgap b.natDegree hb_pos (by omega)
          have hblc : 1 ≤ b.coeff b.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 b.natDegree
          rw [zero_add, ← hab, hzero, ha0_eq, one_mul] at hge
          omega

private lemma irreducible_even_high (p : Polynomial ℕ) (m : ℕ)
    (hp0 : p.coeff 0 = 1) (hdeg : p.natDegree = 2 * m) (_hm : 1 ≤ m)
    (hlow : ∀ i : ℕ, 1 ≤ i → i < m → p.coeff i = 0)
    (j : ℕ) (hjm : m < j) (hj2m : j < 2 * m) (hj : p.coeff j ≠ 0) :
    Irreducible p := by
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, _, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h := congrArg Polynomial.natDegree hcr
    rw [Polynomial.natDegree_C] at h
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hpne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hpne hab
    have h0 : a.coeff 0 * b.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hab, hp0]
    have ha0_eq : a.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_right h0
    have hb0_eq : b.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_left h0
    have hd : a.natDegree + b.natDegree = 2 * m := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hdeg]
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha_pos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, ha0_eq, Polynomial.C_1]
      exact isUnit_one
    · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | hb_pos
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hb0_eq, Polynomial.C_1]
        exact isUnit_one
      · exfalso
        have ham : m ≤ a.natDegree := by
          by_contra hlt
          have hzero := hlow a.natDegree ha_pos (by omega)
          have halc : 1 ≤ a.coeff a.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) a.natDegree 0
          rw [add_zero, ← hab, hzero, hb0_eq, mul_one] at hge
          omega
        have hbm : m ≤ b.natDegree := by
          by_contra hlt
          have hzero := hlow b.natDegree hb_pos (by omega)
          have hblc : 1 ≤ b.coeff b.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 b.natDegree
          rw [zero_add, ← hab, hzero, ha0_eq, one_mul] at hge
          omega
        have ha_deg : a.natDegree = m := by omega
        have hb_deg : b.natDegree = m := by omega
        have ha_mid : ∀ x : ℕ, 1 ≤ x → x < m → a.coeff x = 0 := by
          intro x hx1 hxm
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) x 0
          rw [add_zero, ← hab, hlow x hx1 hxm, hb0_eq, mul_one] at hge
          omega
        have hb_mid : ∀ y : ℕ, 1 ≤ y → y < m → b.coeff y = 0 := by
          intro y hy1 hym
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 y
          rw [zero_add, ← hab, hlow y hy1 hym, ha0_eq, one_mul] at hge
          omega
        have hsum_zero : (a * b).coeff j = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero ?_
          intro x hx
          rw [Finset.mem_antidiagonal] at hx
          by_cases hx1m : m < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          · by_cases hx1eq : x.1 = m
            · have hy1 : 1 ≤ x.2 := by omega
              have hym : x.2 < m := by omega
              rw [hb_mid x.2 hy1 hym, mul_zero]
            · by_cases hx10 : x.1 = 0
              · have hy2 : b.natDegree < x.2 := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hy2, mul_zero]
              · rw [ha_mid x.1 (by omega) (by omega), zero_mul]
        rw [hab, hsum_zero] at hj
        exact hj rfl

private lemma irreducible_even_low (p : Polynomial ℕ) (m : ℕ)
    (hp0 : 1 ≤ p.coeff 0) (hdeg : p.natDegree = 2 * m) (hlc : p.coeff (2 * m) = 1) (_hm : 1 ≤ m)
    (hhigh : ∀ i : ℕ, m < i → i < 2 * m → p.coeff i = 0)
    (j : ℕ) (hj0 : 0 < j) (hjm : j < m) (hj : p.coeff j ≠ 0) :
    Irreducible p := by
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, _, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h := congrArg Polynomial.natDegree hcr
    rw [Polynomial.natDegree_C] at h
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hpne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hpne hab
    obtain ⟨ha0_pos, hb0_pos⟩ := mul_coeff_zero_pos hab hp0
    have hd : a.natDegree + b.natDegree = 2 * m := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hdeg]
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha_pos
    · exact Or.inl (isUnit_of_natDegree_zero_of_coeff_one hab ha0 hlc)
    · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | hb_pos
      · exact Or.inr (isUnit_of_natDegree_zero_of_coeff_one (hab.trans (mul_comm a b)) hb0 hlc)
      · exfalso
        have ham : a.natDegree ≤ m := by
          by_contra hgt
          have hzero := hhigh a.natDegree (by omega) (by omega)
          have halc : 1 ≤ a.coeff a.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) a.natDegree 0
          rw [add_zero, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff a.natDegree * b.coeff 0 := Nat.mul_pos halc hb0_pos
          omega
        have hbm : b.natDegree ≤ m := by
          by_contra hgt
          have hzero := hhigh b.natDegree (by omega) (by omega)
          have hblc : 1 ≤ b.coeff b.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 b.natDegree
          rw [zero_add, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff 0 * b.coeff b.natDegree := Nat.mul_pos ha0_pos hblc
          omega
        have ha_deg : a.natDegree = m := by omega
        have hb_deg : b.natDegree = m := by omega
        have ham_pos : 1 ≤ a.coeff m := by
          rw [← ha_deg]; exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
        have hbm_pos : 1 ≤ b.coeff m := by
          rw [← hb_deg]; exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
        rw [hab, Polynomial.coeff_mul] at hj
        obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        rw [Finset.mem_antidiagonal] at hxmem
        have hmul_ne := mul_ne_zero_iff.mp hxne
        by_cases hx10 : 0 < x.1
        · have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) x.1 m
          rw [← hab, hhigh (x.1 + m) (by omega) (by omega)] at hge
          have hpos : 1 ≤ a.coeff x.1 * b.coeff m :=
            Nat.mul_pos (Nat.pos_of_ne_zero hmul_ne.1) hbm_pos
          omega
        · have hx20 : 0 < x.2 := by omega
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) m x.2
          rw [← hab, hhigh (m + x.2) (by omega) (by omega)] at hge
          have hpos : 1 ≤ a.coeff m * b.coeff x.2 :=
            Nat.mul_pos ham_pos (Nat.pos_of_ne_zero hmul_ne.2)
          omega

private lemma irreducible_trinomial_mid_one (p : Polynomial ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hp0 : 1 ≤ p.coeff 0) (hdeg : p.natDegree = 2 * m) (hpm : p.coeff m = 1)
    (hlow : ∀ i : ℕ, 1 ≤ i → i < m → p.coeff i = 0) :
    Irreducible p := by
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, _, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h := congrArg Polynomial.natDegree hcr
    rw [Polynomial.natDegree_C] at h
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hpne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hpne hab
    obtain ⟨ha0_pos, hb0_pos⟩ := mul_coeff_zero_pos hab hp0
    have hd : a.natDegree + b.natDegree = 2 * m := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hdeg]
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha_pos
    · exact Or.inl (isUnit_of_natDegree_zero_of_coeff_one hab ha0 hpm)
    · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | hb_pos
      · exact Or.inr (isUnit_of_natDegree_zero_of_coeff_one (hab.trans (mul_comm a b)) hb0 hpm)
      · exfalso
        have ham : m ≤ a.natDegree := by
          by_contra hlt
          have hzero := hlow a.natDegree ha_pos (by omega)
          have halc : 1 ≤ a.coeff a.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) a.natDegree 0
          rw [add_zero, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff a.natDegree * b.coeff 0 := Nat.mul_pos halc hb0_pos
          omega
        have hbm : m ≤ b.natDegree := by
          by_contra hlt
          have hzero := hlow b.natDegree hb_pos (by omega)
          have hblc : 1 ≤ b.coeff b.natDegree :=
            Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
          have hge := coeff_mul_ge_mul_coeff (a := a) (b := b) 0 b.natDegree
          rw [zero_add, ← hab, hzero] at hge
          have hpos : 1 ≤ a.coeff 0 * b.coeff b.natDegree := Nat.mul_pos ha0_pos hblc
          omega
        have ha_deg : a.natDegree = m := by omega
        have hb_deg : b.natDegree = m := by omega
        have ham_pos : 1 ≤ a.coeff m := by
          rw [← ha_deg]; exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
        have hbm_pos : 1 ≤ b.coeff m := by
          rw [← hb_deg]; exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb)
        have hpair : ({(0, m), (m, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
        have hne_pair : ((0, m) : ℕ × ℕ) ≠ (m, 0) := by
          intro h
          have h' := congrArg Prod.fst h
          omega
        have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ × ℕ => a.coeff x.1 * b.coeff x.2) hpair
        rw [Finset.sum_pair hne_pair, ← Polynomial.coeff_mul, ← hab, hpm] at hle
        dsimp only at hle
        have h1 : 1 ≤ a.coeff 0 * b.coeff m := Nat.mul_pos ha0_pos hbm_pos
        have h2 : 1 ≤ a.coeff m * b.coeff 0 := Nat.mul_pos ham_pos hb0_pos
        omega

private lemma natDegree_eq_of_coeff_bound {p : Polynomial ℕ} {d : ℕ}
    (hpd : 1 ≤ p.coeff d) (hzero : ∀ i : ℕ, d < i → p.coeff i = 0) :
    p.natDegree = d := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero
  · exact Polynomial.le_natDegree_of_ne_zero (by omega)

end Conjectures.Goldbach.CuspPolynomialDecompositionAux

theorem Conjectures.Goldbach.CuspPolynomialDecomposition : (by
    classical
    exact ∀ (f : Polynomial ℕ) (_ : 2 ≤ f.coeff 0) (_ : 1 < f.support.card),
      Irreducible f ∨
        ∃ u v : Polynomial ℕ, Irreducible u ∧ Irreducible v ∧ f = u + v) := by
  classical
  intro f hc0 hcard
  have hd : 1 ≤ f.natDegree :=
    Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_pos_of_card_gt_one
      f hcard
  set d := f.natDegree
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hc0
  have hcd_pos : 1 ≤ f.coeff d :=
    Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hf_hi : ∀ i : ℕ, d < i → f.coeff i = 0 :=
    fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi
  by_cases hcd1 : f.coeff d = 1
  · set M := (d + 1) / 2
    have hM_pos : 1 ≤ M := by omega
    by_cases hmid : ∃ k ∈ Finset.Ico M d, f.coeff k ≠ 0
    · right
      obtain ⟨k, hk_mem, hk_ne⟩ := hmid
      rw [Finset.mem_Ico] at hk_mem
      have hd2 : 2 ≤ d := by omega
      let u : Polynomial ℕ :=
        Polynomial.C (f.coeff 0 - 1) +
          (∑ i ∈ Finset.Ioo 0 M, Polynomial.monomial i (f.coeff i)) +
          Polynomial.X ^ d
      let v : Polynomial ℕ :=
        1 + ∑ i ∈ Finset.Ico M d, Polynomial.monomial i (f.coeff i)
      have hu_coeff : ∀ j : ℕ, u.coeff j =
          (if j = 0 then f.coeff 0 - 1 else 0) +
          (if 0 < j ∧ j < M then f.coeff j else 0) +
          (if j = d then 1 else 0) := by
        intro j
        simp only [u, Polynomial.coeff_add, Polynomial.coeff_C,
          Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
          Finset.mem_Ioo, Polynomial.coeff_X_pow]
      have hv_coeff : ∀ j : ℕ, v.coeff j =
          (if j = 0 then 1 else 0) +
          (if M ≤ j ∧ j < d then f.coeff j else 0) := by
        intro j
        simp only [v, Polynomial.coeff_add, Polynomial.coeff_one,
          Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
          Finset.mem_Ico]
      have huv : f = u + v := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
        intro j
        rw [Polynomial.coeff_add, hu_coeff j, hv_coeff j]
        by_cases hj0 : j = 0
        · subst hj0; split_ifs <;> omega
        · by_cases hjd : j = d
          · subst hjd; split_ifs <;> omega
          · by_cases hjgt : d < j
            · have hf0 := hf_hi j hjgt
              split_ifs <;> omega
            · split_ifs <;> omega
      have hu_deg : u.natDegree = d := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
        · rw [hu_coeff d]; split_ifs <;> omega
        · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
      have hu_irred : Irreducible u := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
        · rw [hu_coeff 0]; split_ifs <;> omega
        · rw [hu_deg]; exact hd
        · rw [hu_deg, hu_coeff d]; split_ifs <;> omega
        · intro i hi1 hi2
          rw [hu_deg] at hi1 hi2
          rw [hu_coeff i]
          split_ifs <;> omega
      have hv_deg_lt : v.natDegree < d := by
        have hv_le : v.natDegree ≤ d - 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro i hi
          rw [hv_coeff i]
          split_ifs <;> omega
        omega
      have hv_deg_pos : 1 ≤ v.natDegree := by
        have hvk : v.coeff k ≠ 0 := by
          rw [hv_coeff k]
          split_ifs <;> omega
        exact le_trans (by omega : 1 ≤ k) (Polynomial.le_natDegree_of_ne_zero hvk)
      have hv_irred : Irreducible v := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
        · rw [hv_coeff 0]; split_ifs <;> omega
        · exact hv_deg_pos
        · intro i hi1 hi2
          rw [hv_coeff i]
          split_ifs <;> omega
      exact ⟨u, v, hu_irred, hv_irred, huv⟩
    · left
      push Not at hmid
      apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
      · omega
      · exact hd
      · exact hcd1
      · intro i hi1 hi2
        exact hmid i (Finset.mem_Ico.mpr ⟨by omega, hi2⟩)
  · have hcd2 : 2 ≤ f.coeff d := by omega
    right
    by_cases hd1 : d = 1
    · have hfc1 : 2 ≤ f.coeff 1 := hd1 ▸ hcd2
      let u : Polynomial ℕ := 1 + Polynomial.monomial 1 (f.coeff 1 - 1)
      let v : Polynomial ℕ := Polynomial.C (f.coeff 0 - 1) + Polynomial.X
      have hu_coeff : ∀ j : ℕ, u.coeff j =
          (if j = 0 then 1 else 0) + (if j = 1 then f.coeff 1 - 1 else 0) := by
        intro j
        simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
          Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
      have hv_coeff : ∀ j : ℕ, v.coeff j =
          (if j = 0 then f.coeff 0 - 1 else 0) + (if j = 1 then 1 else 0) := by
        intro j
        simp only [v, Polynomial.coeff_add, Polynomial.coeff_C,
          Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_X_ite]
      have huv : f = u + v := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
        intro j
        rw [Polynomial.coeff_add, hu_coeff j, hv_coeff j]
        by_cases hj0 : j = 0
        · subst hj0; simp only [zero_ne_one, ite_true, ite_false]; omega
        · by_cases hj1 : j = 1
          · subst hj1; simp only [one_ne_zero, ite_true, ite_false]; omega
          · have hf0 := hf_hi j (by omega)
            simp only [hj0, hj1, ite_false, hf0]
      have hu_deg : u.natDegree = 1 := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
        · rw [hu_coeff 1]; simp only [one_ne_zero, ite_true, ite_false]; omega
        · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
      have hv_deg : v.natDegree = 1 := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
        · rw [hv_coeff 1]; simp only [one_ne_zero, ite_true, ite_false]; omega
        · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
      have hu_irred : Irreducible u := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
        · rw [hu_coeff 0]; simp only [zero_ne_one, ite_true, ite_false]
        · rw [hu_deg]
        · intro i hi1 hi2; rw [hu_deg] at hi2; omega
      have hv_irred : Irreducible v := by
        apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
        · rw [hv_coeff 0]; simp only [zero_ne_one, ite_true, ite_false]; omega
        · rw [hv_deg]
        · rw [hv_deg, hv_coeff 1]; simp only [one_ne_zero, ite_true, ite_false]
        · intro i hi1 hi2; rw [hv_deg] at hi1 hi2; omega
      exact ⟨u, v, hu_irred, hv_irred, huv⟩
    · have hd2 : 2 ≤ d := by omega
      rcases Nat.even_or_odd d with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
      · have hd_eq : d = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        by_cases hupper : ∃ j ∈ Finset.Ioo m d, f.coeff j ≠ 0
        · obtain ⟨j, hj_mem, hj_ne⟩ := hupper
          rw [Finset.mem_Ioo] at hj_mem
          let u : Polynomial ℕ :=
            1 + (∑ i ∈ Finset.Ico m d, Polynomial.monomial i (f.coeff i)) +
              Polynomial.monomial d (f.coeff d - 1)
          let v : Polynomial ℕ :=
            Polynomial.C (f.coeff 0 - 1) +
              (∑ i ∈ Finset.Ioo 0 m, Polynomial.monomial i (f.coeff i)) +
              Polynomial.X ^ d
          have hu_coeff : ∀ k : ℕ, u.coeff k =
              (if k = 0 then 1 else 0) +
              (if m ≤ k ∧ k < d then f.coeff k else 0) +
              (if k = d then f.coeff d - 1 else 0) := by
            intro k
            simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
              Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
              Finset.mem_Ico,
              Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
          have hv_coeff : ∀ k : ℕ, v.coeff k =
              (if k = 0 then f.coeff 0 - 1 else 0) +
              (if 0 < k ∧ k < m then f.coeff k else 0) +
              (if k = d then 1 else 0) := by
            intro k
            simp only [v, Polynomial.coeff_add, Polynomial.coeff_C,
              Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
              Finset.mem_Ioo, Polynomial.coeff_X_pow]
          have huv : f = u + v := by
            apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
            intro k
            rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
            by_cases hk0 : k = 0
            · subst hk0; split_ifs <;> omega
            · by_cases hkd : k = d
              · subst hkd; split_ifs <;> omega
              · by_cases hkgt : d < k
                · have hf0 := hf_hi k hkgt
                  split_ifs <;> omega
                · split_ifs <;> omega
          have hu_deg : u.natDegree = 2 * m := by
            apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
            · rw [← hd_eq, hu_coeff d]; split_ifs <;> omega
            · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
          have hv_deg : v.natDegree = d := by
            apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
            · rw [hv_coeff d]; split_ifs <;> omega
            · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
          have hu_irred : Irreducible u := by
            apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_even_high
              u m (by rw [hu_coeff 0]; split_ifs <;> omega) hu_deg hm1
              (fun i hi1 hi2 => by rw [hu_coeff i]; split_ifs <;> omega)
              j hj_mem.1 (by omega) (by rw [hu_coeff j]; split_ifs <;> omega)
          have hv_irred : Irreducible v := by
            apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
            · rw [hv_coeff 0]; split_ifs <;> omega
            · rw [hv_deg]; exact hd
            · rw [hv_deg, hv_coeff d]; split_ifs <;> omega
            · intro i hi1 hi2
              rw [hv_deg] at hi1 hi2
              rw [hv_coeff i]
              split_ifs <;> omega
          exact ⟨u, v, hu_irred, hv_irred, huv⟩
        · push Not at hupper
          by_cases hlower : ∃ j ∈ Finset.Ioo 0 m, f.coeff j ≠ 0
          · obtain ⟨j, hj_mem, hj_ne⟩ := hlower
            rw [Finset.mem_Ioo] at hj_mem
            let u : Polynomial ℕ := 1 + Polynomial.monomial d (f.coeff d - 1)
            let v : Polynomial ℕ :=
              Polynomial.C (f.coeff 0 - 1) +
                (∑ i ∈ Finset.Icc 1 m, Polynomial.monomial i (f.coeff i)) +
                Polynomial.X ^ d
            have hu_coeff : ∀ k : ℕ, u.coeff k =
                (if k = 0 then 1 else 0) + (if k = d then f.coeff d - 1 else 0) := by
              intro k
              simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
                Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
            have hv_coeff : ∀ k : ℕ, v.coeff k =
                (if k = 0 then f.coeff 0 - 1 else 0) +
                (if 1 ≤ k ∧ k ≤ m then f.coeff k else 0) +
                (if k = d then 1 else 0) := by
              intro k
              simp only [v, Polynomial.coeff_add, Polynomial.coeff_C,
                Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
                Finset.mem_Icc, Polynomial.coeff_X_pow]
            have huv : f = u + v := by
              apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
              intro k
              rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
              by_cases hk0 : k = 0
              · subst hk0; split_ifs <;> omega
              · by_cases hkd : k = d
                · subst hkd; split_ifs <;> omega
                · by_cases hkgt : d < k
                  · have hf0 := hf_hi k hkgt
                    split_ifs <;> omega
                  · by_cases hkm : m < k ∧ k < d
                    · have h0 := hupper k (Finset.mem_Ioo.mpr hkm)
                      split_ifs <;> omega
                    · split_ifs <;> omega
            have hu_deg : u.natDegree = d := by
              apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
              · rw [hu_coeff d]; split_ifs <;> omega
              · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
            have hv_deg : v.natDegree = 2 * m := by
              apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
              · rw [← hd_eq, hv_coeff d]; split_ifs <;> omega
              · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
            have hu_irred : Irreducible u := by
              apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
              · rw [hu_coeff 0]; split_ifs <;> omega
              · rw [hu_deg]; exact hd
              · intro i hi1 hi2
                rw [hu_deg] at hi2
                rw [hu_coeff i]
                split_ifs <;> omega
            have hv_irred : Irreducible v := by
              apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_even_low
                v m (by rw [hv_coeff 0]; split_ifs <;> omega) hv_deg
                (by rw [← hd_eq, hv_coeff d]; split_ifs <;> omega) hm1
                (fun i hi1 hi2 => by rw [hv_coeff i]; split_ifs <;> omega)
                j hj_mem.1 hj_mem.2 (by rw [hv_coeff j]; split_ifs <;> omega)
            exact ⟨u, v, hu_irred, hv_irred, huv⟩
          · push Not at hlower
            have hzero_other : ∀ k : ℕ, 1 ≤ k → k < d → k ≠ m → f.coeff k = 0 := by
              intro k hk1 hkd hkm
              rcases lt_trichotomy k m with hlt | rfl | hgt
              · exact hlower k (Finset.mem_Ioo.mpr ⟨hk1, hlt⟩)
              · exact absurd rfl hkm
              · exact hupper k (Finset.mem_Ioo.mpr ⟨hgt, hkd⟩)
            by_cases hcm0 : f.coeff m = 0
            · let u : Polynomial ℕ := 1 + Polynomial.monomial d (f.coeff d - 1)
              let v : Polynomial ℕ := Polynomial.C (f.coeff 0 - 1) + Polynomial.X ^ d
              have hu_coeff : ∀ k : ℕ, u.coeff k =
                  (if k = 0 then 1 else 0) + (if k = d then f.coeff d - 1 else 0) := by
                intro k
                simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
                  Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
              have hv_coeff : ∀ k : ℕ, v.coeff k =
                  (if k = 0 then f.coeff 0 - 1 else 0) + (if k = d then 1 else 0) := by
                intro k
                simp only [v, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
              have huv : f = u + v := by
                apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
                intro k
                rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
                by_cases hkgt : d < k
                · have hf0 := hf_hi k hkgt
                  split_ifs <;> omega
                · by_cases hkm : k = m
                  · subst hkm; split_ifs <;> omega
                  · by_cases hk0 : k = 0
                    · subst hk0; split_ifs <;> omega
                    · by_cases hkd : k = d
                      · subst hkd; split_ifs <;> omega
                      · have hf0 := hzero_other k (by omega) (by omega) hkm
                        simp only [hk0, hkd, hf0, ite_false, add_zero]
              have hu_deg : u.natDegree = d := by
                apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                · rw [hu_coeff d]; split_ifs <;> omega
                · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
              have hv_deg : v.natDegree = d := by
                apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                · rw [hv_coeff d]; split_ifs <;> omega
                · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
              have hu_irred : Irreducible u := by
                apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
                · rw [hu_coeff 0]; split_ifs <;> omega
                · rw [hu_deg]; exact hd
                · intro i hi1 hi2; rw [hu_deg] at hi2; rw [hu_coeff i]; split_ifs <;> omega
              have hv_irred : Irreducible v := by
                apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
                · rw [hv_coeff 0]; split_ifs <;> omega
                · rw [hv_deg]; exact hd
                · rw [hv_deg, hv_coeff d]; split_ifs <;> omega
                · intro i hi1 hi2; rw [hv_deg] at hi1 hi2; rw [hv_coeff i]; split_ifs <;> omega
              exact ⟨u, v, hu_irred, hv_irred, huv⟩
            · by_cases hcm1 : f.coeff m = 1
              · let u : Polynomial ℕ :=
                  1 + Polynomial.X ^ m + Polynomial.monomial d (f.coeff d - 1)
                let v : Polynomial ℕ := Polynomial.C (f.coeff 0 - 1) + Polynomial.X ^ d
                have hu_coeff : ∀ k : ℕ, u.coeff k =
                    (if k = 0 then 1 else 0) + (if k = m then 1 else 0) +
                      (if k = d then f.coeff d - 1 else 0) := by
                  intro k
                  simp only [u, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
                    Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
                have hv_coeff : ∀ k : ℕ, v.coeff k =
                    (if k = 0 then f.coeff 0 - 1 else 0) + (if k = d then 1 else 0) := by
                  intro k
                  simp only [v, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
                have huv : f = u + v := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
                  intro k
                  rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
                  by_cases hkgt : d < k
                  · have hf0 := hf_hi k hkgt
                    split_ifs <;> omega
                  · by_cases hkm : k = m
                    · subst hkm; split_ifs <;> omega
                    · by_cases hk0 : k = 0
                      · subst hk0; split_ifs <;> omega
                      · by_cases hkd : k = d
                        · subst hkd; split_ifs <;> omega
                        · have hf0 := hzero_other k (by omega) (by omega) hkm
                          simp only [hk0, hkd, hkm, hf0, ite_false, add_zero]
                have hu_deg : u.natDegree = 2 * m := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                  · rw [← hd_eq, hu_coeff d]; split_ifs <;> omega
                  · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
                have hv_deg : v.natDegree = d := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                  · rw [hv_coeff d]; split_ifs <;> omega
                  · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
                have hu_irred : Irreducible u := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_trinomial_mid_one
                    u m hm1 (by rw [hu_coeff 0]; split_ifs <;> omega) hu_deg
                    (by rw [hu_coeff m]; split_ifs <;> omega)
                    (fun i hi1 hi2 => by rw [hu_coeff i]; split_ifs <;> omega)
                have hv_irred : Irreducible v := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
                  · rw [hv_coeff 0]; split_ifs <;> omega
                  · rw [hv_deg]; exact hd
                  · rw [hv_deg, hv_coeff d]; split_ifs <;> omega
                  · intro i hi1 hi2; rw [hv_deg] at hi1 hi2; rw [hv_coeff i]; split_ifs <;> omega
                exact ⟨u, v, hu_irred, hv_irred, huv⟩
              · have hcm2 : 2 ≤ f.coeff m := by omega
                let u : Polynomial ℕ := 1 + Polynomial.monomial m (f.coeff m - 1)
                let v : Polynomial ℕ :=
                  Polynomial.C (f.coeff 0 - 1) + Polynomial.X ^ m + Polynomial.monomial d (f.coeff d)
                have hu_coeff : ∀ k : ℕ, u.coeff k =
                    (if k = 0 then 1 else 0) + (if k = m then f.coeff m - 1 else 0) := by
                  intro k
                  simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
                    Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
                have hv_coeff : ∀ k : ℕ, v.coeff k =
                    (if k = 0 then f.coeff 0 - 1 else 0) + (if k = m then 1 else 0) +
                      (if k = d then f.coeff d else 0) := by
                  intro k
                  simp only [v, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
                    Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
                have huv : f = u + v := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
                  intro k
                  rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
                  by_cases hkgt : d < k
                  · have hf0 := hf_hi k hkgt
                    split_ifs <;> omega
                  · by_cases hkm : k = m
                    · subst hkm; split_ifs <;> omega
                    · by_cases hk0 : k = 0
                      · subst hk0; split_ifs <;> omega
                      · by_cases hkd : k = d
                        · subst hkd; split_ifs <;> omega
                        · have hf0 := hzero_other k (by omega) (by omega) hkm
                          simp only [hk0, hkd, hkm, hf0, ite_false, add_zero]
                have hu_deg : u.natDegree = m := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                  · rw [hu_coeff m]; split_ifs <;> omega
                  · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
                have hv_deg : v.natDegree = 2 * m := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
                  · rw [← hd_eq, hv_coeff d]; split_ifs <;> omega
                  · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
                have hu_irred : Irreducible u := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
                  · rw [hu_coeff 0]; split_ifs <;> omega
                  · rw [hu_deg]; exact hm1
                  · intro i hi1 hi2; rw [hu_deg] at hi2; rw [hu_coeff i]; split_ifs <;> omega
                have hv_irred : Irreducible v := by
                  apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_trinomial_mid_one
                    v m hm1 (by rw [hv_coeff 0]; split_ifs <;> omega) hv_deg
                    (by rw [hv_coeff m]; split_ifs <;> omega)
                    (fun i hi1 hi2 => by rw [hv_coeff i]; split_ifs <;> omega)
                exact ⟨u, v, hu_irred, hv_irred, huv⟩
      · have hd_eq : d = 2 * m + 1 := hm_eq
        set M := (d + 1) / 2
        have hM_eq : M = m + 1 := by omega
        let u : Polynomial ℕ :=
          1 + (∑ i ∈ Finset.Ico M d, Polynomial.monomial i (f.coeff i)) +
            Polynomial.monomial d (f.coeff d - 1)
        let v : Polynomial ℕ :=
          Polynomial.C (f.coeff 0 - 1) +
            (∑ i ∈ Finset.Ioo 0 M, Polynomial.monomial i (f.coeff i)) +
            Polynomial.X ^ d
        have hu_coeff : ∀ k : ℕ, u.coeff k =
            (if k = 0 then 1 else 0) +
            (if M ≤ k ∧ k < d then f.coeff k else 0) +
            (if k = d then f.coeff d - 1 else 0) := by
          intro k
          simp only [u, Polynomial.coeff_add, Polynomial.coeff_one,
            Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
            Finset.mem_Ico,
            Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_monomial_ite]
        have hv_coeff : ∀ k : ℕ, v.coeff k =
            (if k = 0 then f.coeff 0 - 1 else 0) +
            (if 0 < k ∧ k < M then f.coeff k else 0) +
            (if k = d then 1 else 0) := by
          intro k
          simp only [v, Polynomial.coeff_add, Polynomial.coeff_C,
            Conjectures.Goldbach.CuspPolynomialDecompositionAux.coeff_sum_monomial,
            Finset.mem_Ioo, Polynomial.coeff_X_pow]
        have huv : f = u + v := by
          apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.poly_ext
          intro k
          rw [Polynomial.coeff_add, hu_coeff k, hv_coeff k]
          by_cases hk0 : k = 0
          · subst hk0; split_ifs <;> omega
          · by_cases hkd : k = d
            · subst hkd; split_ifs <;> omega
            · by_cases hkgt : d < k
              · have hf0 := hf_hi k hkgt
                split_ifs <;> omega
              · split_ifs <;> omega
        have hu_deg : u.natDegree = d := by
          apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
          · rw [hu_coeff d]; split_ifs <;> omega
          · intro i hi; rw [hu_coeff i]; split_ifs <;> omega
        have hv_deg : v.natDegree = d := by
          apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.natDegree_eq_of_coeff_bound
          · rw [hv_coeff d]; split_ifs <;> omega
          · intro i hi; rw [hv_coeff i]; split_ifs <;> omega
        have hu_irred : Irreducible u := by
          apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_coeff0_one_zero_middle_low
          · rw [hu_coeff 0]; split_ifs <;> omega
          · rw [hu_deg]; exact hd
          · intro i hi1 hi2
            rw [hu_deg] at hi2
            rw [hu_coeff i]
            split_ifs <;> omega
        have hv_irred : Irreducible v := by
          apply Conjectures.Goldbach.CuspPolynomialDecompositionAux.irreducible_of_zero_middle_high
          · rw [hv_coeff 0]; split_ifs <;> omega
          · rw [hv_deg]; exact hd
          · rw [hv_deg, hv_coeff d]; split_ifs <;> omega
          · intro i hi1 hi2
            rw [hv_deg] at hi1 hi2
            rw [hv_coeff i]
            split_ifs <;> omega
        exact ⟨u, v, hu_irred, hv_irred, huv⟩


theorem Conjectures.Goldbach.AgfSemidomainCuspTwoThreeConstGeTwoConjecture : (by
  classical
  exact
    let inCusp : Polynomial ℕ → Prop := fun f => f.coeff 1 = 0
    let isCuspAtom : Polynomial ℕ → Prop := fun f =>
      inCusp f ∧ f ≠ 0 ∧ f ≠ 1 ∧
      ∀ u v : Polynomial ℕ, inCusp u → inCusp v → u * v = f → u = 1 ∨ v = 1
    ∀ f : Polynomial ℕ,
      inCusp f → 2 ≤ f.coeff 0 → 1 ≤ f.natDegree →
      (isCuspAtom f ∨ ∃ g h : Polynomial ℕ, isCuspAtom g ∧ isCuspAtom h ∧ g + h = f)) := by
  classical
  intro inCusp isCuspAtom f hf hc hd
  have unit_eq {p : Polynomial ℕ} (h : IsUnit p) : p = 1 := by
    obtain ⟨n, hn, rfl⟩ := Polynomial.isUnit_iff.mp h
    rw [Nat.isUnit_iff.mp hn, map_one]
  have atom {p : Polynomial ℕ} (hp : Irreducible p) (h : inCusp p) : isCuspAtom p := by
    refine ⟨h, hp.ne_zero, hp.ne_one, ?_⟩
    intro u v _ _ he
    exact (hp.2 he.symm).imp unit_eq unit_eq
  have h0 : 0 ∈ f.support := Polynomial.mem_support_iff.mpr (by omega)
  have hn : f ≠ 0 := by
    rintro rfl
    simp at hc
  have htop : f.natDegree ∈ f.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hcard : 1 < f.support.card :=
    Finset.one_lt_card.mpr ⟨0, h0, f.natDegree, htop, by omega⟩
  rcases Conjectures.Goldbach.CuspPolynomialDecomposition f hc hcard with
    hir | ⟨g, h, hg, hh, he⟩
  · exact Or.inl (atom hir hf)
  · change f.coeff 1 = 0 at hf
    rw [he, Polynomial.coeff_add] at hf
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp hf
    exact Or.inr ⟨g, h, atom hg h1, atom hh h2, he.symm⟩
