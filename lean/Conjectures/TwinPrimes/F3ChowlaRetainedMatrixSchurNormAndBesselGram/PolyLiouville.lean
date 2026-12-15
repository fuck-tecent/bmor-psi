import Mathlib

namespace F3ChowlaRetainedMatrix

open Polynomial Finset BigOperators
open scoped Classical

noncomputable section

/-- Monic polynomial of degree `n` over `ZMod 3` built from its `n` lower coefficients. -/
def monicOfCoeffs (n : ℕ) (c : Fin n → ZMod 3) : Polynomial (ZMod 3) :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

lemma coeff_monicOfCoeffs (n : ℕ) (c : Fin n → ZMod 3) (k : ℕ) :
    (monicOfCoeffs n c).coeff k =
      if k = n then 1
      else if hk : k < n then c ⟨k, hk⟩
      else 0 := by
  unfold monicOfCoeffs
  rw [coeff_add, coeff_X_pow]
  have hsum_coeff : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff k =
      ∑ i : Fin n, (C (c i) * X ^ (i : ℕ)).coeff k :=
    map_sum (Polynomial.lcoeff (ZMod 3) k) _ _
  rw [hsum_coeff]
  have hsum : (∑ i : Fin n, (C (c i) * X ^ (i : ℕ)).coeff k) =
      if hk : k < n then c ⟨k, hk⟩ else 0 := by
    simp_rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun b _ => ?_
      have hne : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
      simp [hne]
  rw [hsum]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

lemma monicOfCoeffs_injective (n : ℕ) : Function.Injective (monicOfCoeffs n) := by
  intro c₁ c₂ h
  funext i
  have h1 := congrArg (fun p => p.coeff i.1) h
  rw [coeff_monicOfCoeffs, coeff_monicOfCoeffs] at h1
  have hne : (i : ℕ) ≠ n := ne_of_lt i.isLt
  simp [hne, i.isLt] at h1
  exact h1

lemma monicOfCoeffs_natDegree (n : ℕ) (c : Fin n → ZMod 3) :
    (monicOfCoeffs n c).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_monicOfCoeffs]
    have h1 : k ≠ n := ne_of_gt hk
    have h2 : ¬ k < n := not_lt_of_ge (le_of_lt hk)
    simp [h1, h2]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_monicOfCoeffs]
    simp

lemma monicOfCoeffs_monic (n : ℕ) (c : Fin n → ZMod 3) :
    (monicOfCoeffs n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicOfCoeffs_natDegree, coeff_monicOfCoeffs]
  simp

lemma eq_monicOfCoeffs_of_monic {n : ℕ} {f : Polynomial (ZMod 3)}
    (hm : f.Monic) (hd : f.natDegree = n) :
    f = monicOfCoeffs n (fun i => f.coeff i.1) := by
  ext k
  rw [coeff_monicOfCoeffs]
  split_ifs with h1 h2
  · subst h1
    rw [← hd]
    exact hm.leadingCoeff
  · rfl
  · have hgt : f.natDegree < k := by omega
    exact coeff_eq_zero_of_natDegree_lt hgt

/-- Canonical Finset of all monic polynomials of degree `n` over `ZMod 3`. -/
def monicFinset (n : ℕ) : Finset (Polynomial (ZMod 3)) :=
  Finset.univ.image (monicOfCoeffs n)

lemma mem_monicFinset {n : ℕ} {f : Polynomial (ZMod 3)} :
    f ∈ monicFinset n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨monicOfCoeffs_monic n c, monicOfCoeffs_natDegree n c⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i => f.coeff i.1, Finset.mem_univ _, ?_⟩
    exact (eq_monicOfCoeffs_of_monic hm hd).symm

lemma eq_monicFinset {n : ℕ} {MN : Finset (Polynomial (ZMod 3))}
    (hMN : ∀ f : Polynomial (ZMod 3), f ∈ MN ↔ f.Monic ∧ f.natDegree = n) :
    MN = monicFinset n := by
  ext f
  rw [hMN, mem_monicFinset]

lemma card_monicFinset (n : ℕ) : (monicFinset n).card = 3 ^ n := by
  unfold monicFinset
  rw [Finset.card_image_of_injective _ (monicOfCoeffs_injective n), Finset.card_univ]
  simp [ZMod.card]

/-- Canonical Finset of all monic polynomials of degree `≤ B` over `ZMod 3`. -/
def monicFinsetLe (B : ℕ) : Finset (Polynomial (ZMod 3)) :=
  (Finset.range (B + 1)).biUnion monicFinset

lemma mem_monicFinsetLe {B : ℕ} {f : Polynomial (ZMod 3)} :
    f ∈ monicFinsetLe B ↔ f.Monic ∧ f.natDegree ≤ B := by
  unfold monicFinsetLe
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_monicFinset]
  constructor
  · rintro ⟨m, hm, hmon, hdeg⟩
    exact ⟨hmon, by omega⟩
  · rintro ⟨hmon, hdeg⟩
    exact ⟨f.natDegree, by omega, hmon, rfl⟩

lemma card_monicFinsetLe_le (B : ℕ) : (monicFinsetLe B).card ≤ 3 ^ (B + 1) := by
  induction B with
  | zero =>
    unfold monicFinsetLe
    simp [card_monicFinset]
  | succ B ih =>
    have hsplit : monicFinsetLe (B + 1) = monicFinsetLe B ∪ monicFinset (B + 1) := by
      unfold monicFinsetLe
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    rw [hsplit]
    calc (monicFinsetLe B ∪ monicFinset (B + 1)).card
        ≤ (monicFinsetLe B).card + (monicFinset (B + 1)).card := Finset.card_union_le _ _
      _ ≤ 3 ^ (B + 1) + 3 ^ (B + 1) := by rw [card_monicFinset]; exact Nat.add_le_add_right ih _
      _ ≤ 3 ^ (B + 2) := by
          have : 3 ^ (B + 2) = 3 * 3 ^ (B + 1) := by ring
          omega

/-! ### Basic Monic / Divisibility / GCD / LCM Helpers -/

lemma monic_of_mul_monic {a b : Polynomial (ZMod 3)}
    (ha : a.Monic) (hab : (a * b).Monic) : b.Monic := by
  rw [Polynomial.Monic] at ha hab ⊢
  rw [Polynomial.leadingCoeff_mul, ha, one_mul] at hab
  exact hab

lemma mul_divByMonic_eq_of_dvd {f r : Polynomial (ZMod 3)}
    (hr : r.Monic) (hdvd : r ∣ f) : r * (f /ₘ r) = f := by
  have hmod : f %ₘ r = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hr).mpr hdvd
  have h := Polynomial.modByMonic_add_div f r
  rw [hmod, zero_add] at h
  exact h

lemma divByMonic_mul_left_eq {r q : Polynomial (ZMod 3)} (hr : r.Monic) :
    (r * q) /ₘ r = q := by
  have h1 : r * ((r * q) /ₘ r) = r * q := mul_divByMonic_eq_of_dvd hr ⟨q, rfl⟩
  exact mul_left_cancel₀ hr.ne_zero h1

lemma monic_divByMonic_of_dvd {f r : Polynomial (ZMod 3)}
    (hf : f.Monic) (hr : r.Monic) (hdvd : r ∣ f) :
    (f /ₘ r).Monic ∧ (f /ₘ r).natDegree = f.natDegree - r.natDegree := by
  have heq : r * (f /ₘ r) = f := mul_divByMonic_eq_of_dvd hr hdvd
  have hq : (f /ₘ r).Monic := monic_of_mul_monic hr (heq.symm ▸ hf)
  refine ⟨hq, ?_⟩
  have hdeg : r.natDegree + (f /ₘ r).natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hr.ne_zero hq.ne_zero, heq]
  omega

lemma monic_add_of_degree_lt {p q : Polynomial (ZMod 3)}
    (hp : p.Monic) (hlt : q.degree < p.degree) :
    (p + q).Monic ∧ (p + q).natDegree = p.natDegree := by
  refine ⟨hp.add_of_left hlt, ?_⟩
  have hdeg : (p + q).degree = p.degree := Polynomial.degree_add_eq_left_of_degree_lt hlt
  exact Polynomial.natDegree_eq_of_degree_eq hdeg

lemma monic_sub_of_degree_lt {p q : Polynomial (ZMod 3)}
    (hp : p.Monic) (hlt : q.degree < p.degree) :
    (p - q).Monic ∧ (p - q).natDegree = p.natDegree := by
  rw [sub_eq_add_neg]
  have hlt' : (-q).degree < p.degree := by rwa [Polynomial.degree_neg]
  exact monic_add_of_degree_lt hp hlt'

lemma natDegree_le_of_dvd_ne_zero {a b : Polynomial (ZMod 3)}
    (hdvd : a ∣ b) (hb : b ≠ 0) : a.natDegree ≤ b.natDegree :=
  Polynomial.natDegree_le_of_dvd hdvd hb

/-- Monic GCD of two polynomials over `ZMod 3`. -/
def monicGcd (a b : Polynomial (ZMod 3)) : Polynomial (ZMod 3) :=
  let g := EuclideanDomain.gcd a b
  if g = 0 then 0 else C g.leadingCoeff⁻¹ * g

lemma monicGcd_monic {a b : Polynomial (ZMod 3)} (h : a ≠ 0 ∨ b ≠ 0) :
    (monicGcd a b).Monic := by
  unfold monicGcd
  dsimp only
  set g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := by
    intro h0
    rcases h with ha | hb
    · exact ha (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a b))
    · exact hb (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a b))
  rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hg)]
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact inv_mul_cancel₀ hlc

lemma monicGcd_dvd_left (a b : Polynomial (ZMod 3)) : monicGcd a b ∣ a := by
  unfold monicGcd
  dsimp only
  set g := EuclideanDomain.gcd a b
  split_ifs with hg
  · rw [← hg]; exact EuclideanDomain.gcd_dvd_left a b
  · have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    rcases EuclideanDomain.gcd_dvd_left a b with ⟨q, hq⟩
    refine ⟨C g.leadingCoeff * q, ?_⟩
    calc a = g * q := hq
      _ = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * q) := by
            rw [← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
      _ = (C g.leadingCoeff⁻¹ * g) * (C g.leadingCoeff * q) := by ring

lemma monicGcd_dvd_right (a b : Polynomial (ZMod 3)) : monicGcd a b ∣ b := by
  unfold monicGcd
  dsimp only
  set g := EuclideanDomain.gcd a b
  split_ifs with hg
  · rw [← hg]; exact EuclideanDomain.gcd_dvd_right a b
  · have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    rcases EuclideanDomain.gcd_dvd_right a b with ⟨q, hq⟩
    refine ⟨C g.leadingCoeff * q, ?_⟩
    calc b = g * q := hq
      _ = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * q) := by
            rw [← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
      _ = (C g.leadingCoeff⁻¹ * g) * (C g.leadingCoeff * q) := by ring

lemma dvd_monicGcd {a b d : Polynomial (ZMod 3)} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ monicGcd a b := by
  unfold monicGcd
  dsimp only
  set g := EuclideanDomain.gcd a b
  split_ifs with hg
  · rw [← hg]; exact EuclideanDomain.dvd_gcd ha hb
  · exact dvd_mul_of_dvd_right (EuclideanDomain.dvd_gcd ha hb) _

lemma eq_monicGcd_of_spec {a b g : Polynomial (ZMod 3)}
    (ha : a ≠ 0 ∨ b ≠ 0) (hg_mon : g.Monic) (hga : g ∣ a) (hgb : g ∣ b)
    (hmax : ∀ d, d ∣ a → d ∣ b → d ∣ g) :
    g = monicGcd a b := by
  have hm_mon : (monicGcd a b).Monic := monicGcd_monic ha
  have h1 : g ∣ monicGcd a b := dvd_monicGcd hga hgb
  have h2 : monicGcd a b ∣ g := hmax _ (monicGcd_dvd_left a b) (monicGcd_dvd_right a b)
  rcases h1 with ⟨u, hu⟩
  have hu_mon : u.Monic := monic_of_mul_monic hg_mon (hu.symm ▸ hm_mon)
  have hdeg1 : g.natDegree ≤ (monicGcd a b).natDegree := natDegree_le_of_dvd_ne_zero ⟨u, hu⟩ hm_mon.ne_zero
  have hdeg2 : (monicGcd a b).natDegree ≤ g.natDegree := natDegree_le_of_dvd_ne_zero h2 hg_mon.ne_zero
  have hu_deg : u.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hg_mon.ne_zero hu_mon.ne_zero
    rw [← hu] at hmul
    omega
  have hu_one : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hu_deg
  rw [hu, hu_one, mul_one]

lemma monicGcd_comm (a b : Polynomial (ZMod 3)) (h : a ≠ 0 ∨ b ≠ 0) :
    monicGcd a b = monicGcd b a := by
  refine eq_monicGcd_of_spec h.symm (monicGcd_monic h)
    (monicGcd_dvd_right a b) (monicGcd_dvd_left a b) ?_
  intro d hdb hda
  exact dvd_monicGcd hda hdb

lemma isCoprime_div_monicGcd {a b : Polynomial (ZMod 3)} (h : a ≠ 0 ∨ b ≠ 0) :
    IsCoprime (a /ₘ monicGcd a b) (b /ₘ monicGcd a b) := by
  set g := monicGcd a b
  have hg_mon : g.Monic := monicGcd_monic h
  have ha_eq : g * (a /ₘ g) = a := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_left a b)
  have hb_eq : g * (b /ₘ g) = b := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_right a b)
  set e := EuclideanDomain.gcd a b
  have he_ne : e ≠ 0 := by
    intro h0
    rcases h with ha | hb
    · exact ha (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a b))
    · exact hb (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a b))
  have hg_def : g = C e.leadingCoeff⁻¹ * e := by
    show monicGcd a b = _
    unfold monicGcd
    simp [e, he_ne]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  refine ⟨C e.leadingCoeff⁻¹ * EuclideanDomain.gcdA a b,
          C e.leadingCoeff⁻¹ * EuclideanDomain.gcdB a b, ?_⟩
  have hmul : g * ((C e.leadingCoeff⁻¹ * EuclideanDomain.gcdA a b) * (a /ₘ g) +
      (C e.leadingCoeff⁻¹ * EuclideanDomain.gcdB a b) * (b /ₘ g)) = g * 1 := by
    calc g * ((C e.leadingCoeff⁻¹ * EuclideanDomain.gcdA a b) * (a /ₘ g) +
          (C e.leadingCoeff⁻¹ * EuclideanDomain.gcdB a b) * (b /ₘ g))
        = C e.leadingCoeff⁻¹ * ((g * (a /ₘ g)) * EuclideanDomain.gcdA a b +
            (g * (b /ₘ g)) * EuclideanDomain.gcdB a b) := by ring
      _ = C e.leadingCoeff⁻¹ * (a * EuclideanDomain.gcdA a b +
            b * EuclideanDomain.gcdB a b) := by rw [ha_eq, hb_eq]
      _ = C e.leadingCoeff⁻¹ * e := by rw [← hbez]
      _ = g * 1 := by rw [← hg_def, mul_one]
  exact mul_left_cancel₀ hg_mon.ne_zero hmul

/-- Monic LCM of two monic polynomials over `ZMod 3`. -/
def monicLcm (a b : Polynomial (ZMod 3)) : Polynomial (ZMod 3) :=
  (a * b) /ₘ monicGcd a b

lemma monicLcm_spec {a b : Polynomial (ZMod 3)} (ha : a.Monic) (hb : b.Monic) :
    (monicLcm a b).Monic ∧
    a ∣ monicLcm a b ∧
    b ∣ monicLcm a b ∧
    (∀ x, a ∣ x → b ∣ x → monicLcm a b ∣ x) ∧
    (monicLcm a b).natDegree ≤ a.natDegree + b.natDegree := by
  set g := monicGcd a b
  have hg_mon : g.Monic := monicGcd_monic (Or.inl ha.ne_zero)
  have ha_eq : g * (a /ₘ g) = a := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_left a b)
  have hb_eq : g * (b /ₘ g) = b := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_right a b)
  have hab_dvd : g ∣ a * b := dvd_mul_of_dvd_left (monicGcd_dvd_left a b) b
  have hL_mon_deg := monic_divByMonic_of_dvd (ha.mul hb) hg_mon hab_dvd
  have hL_eq_a : monicLcm a b = a * (b /ₘ g) := by
    unfold monicLcm
    have hmul : g * (a * (b /ₘ g)) = a * b := by
      calc g * (a * (b /ₘ g)) = a * (g * (b /ₘ g)) := by ring
        _ = a * b := by rw [hb_eq]
    rw [← hmul, divByMonic_mul_left_eq hg_mon]
  have hL_eq_b : monicLcm a b = b * (a /ₘ g) := by
    unfold monicLcm
    have hmul : g * (b * (a /ₘ g)) = a * b := by
      calc g * (b * (a /ₘ g)) = (g * (a /ₘ g)) * b := by ring
        _ = a * b := by rw [ha_eq]
    rw [← hmul, divByMonic_mul_left_eq hg_mon]
  refine ⟨hL_mon_deg.1, ⟨b /ₘ g, hL_eq_a⟩, ⟨a /ₘ g, hL_eq_b⟩, ?_, ?_⟩
  · intro x hax hbx
    have hgx : g ∣ x := dvd_trans (monicGcd_dvd_left a b) hax
    rcases hgx with ⟨x', hx'⟩
    have ha' : a /ₘ g ∣ x' := by
      rcases hax with ⟨u, hu⟩
      refine ⟨u, mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      calc g * x' = x := hx'.symm
        _ = a * u := hu
        _ = g * (a /ₘ g) * u := by rw [ha_eq]
        _ = g * ((a /ₘ g) * u) := by ring
    have hb' : b /ₘ g ∣ x' := by
      rcases hbx with ⟨v, hv⟩
      refine ⟨v, mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      calc g * x' = x := hx'.symm
        _ = b * v := hv
        _ = g * (b /ₘ g) * v := by rw [hb_eq]
        _ = g * ((b /ₘ g) * v) := by ring
    have hcop : IsCoprime (a /ₘ g) (b /ₘ g) := isCoprime_div_monicGcd (Or.inl ha.ne_zero)
    have hab' : (a /ₘ g) * (b /ₘ g) ∣ x' := hcop.mul_dvd ha' hb'
    rcases hab' with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    calc x = g * x' := hx'
      _ = g * ((a /ₘ g) * (b /ₘ g) * w) := by rw [hw]
      _ = (g * (a /ₘ g)) * (b /ₘ g) * w := by ring
      _ = a * (b /ₘ g) * w := by rw [ha_eq]
      _ = monicLcm a b * w := by rw [← hL_eq_a]
  · unfold monicLcm
    rw [hL_mon_deg.2, Polynomial.natDegree_mul ha.ne_zero hb.ne_zero]
    exact Nat.sub_le _ _

/-! ### Polynomial Möbius, Liouville, and Square-Sieve Identity -/

/-- Canonical polynomial Möbius function over `ZMod 3`. -/
def polyMu (f : Polynomial (ZMod 3)) : ℤ :=
  if f = 0 then 0
  else if Squarefree f then (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card
  else 0

lemma polyMu_spec :
    ∀ f : Polynomial (ZMod 3),
      (f = 0 → polyMu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → polyMu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → polyMu f = 0)) := by
  intro f
  unfold polyMu
  refine ⟨fun h => by simp [h], fun h => ⟨fun hs => by simp [h, hs], fun hns => by simp [h, hns]⟩⟩

lemma norm_polyMu_le_one (f : Polynomial (ZMod 3)) : ‖(polyMu f : ℂ)‖ ≤ 1 := by
  unfold polyMu
  split_ifs with h1 h2
  · simp
  · simp
  · simp

lemma monic_square_squarefree_exists :
    ∀ n : ℕ, ∀ F : Polynomial (ZMod 3), F.Monic → F.natDegree = n →
      ∃ D S : Polynomial (ZMod 3), D.Monic ∧ S.Monic ∧ Squarefree S ∧ F = D ^ 2 * S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hdeg
    by_cases hsq : Squarefree F
    · exact ⟨1, F, Polynomial.monic_one, hF, hsq, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp_dvd, hp_not_unit⟩
      have hp_ne : p ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_dvd_iff] at hp_dvd
        exact hF.ne_zero hp_dvd
      set q := C p.leadingCoeff⁻¹ * p
      have hq_mon : q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
      have hq_not_unit : ¬ IsUnit q := by
        intro hu
        have hlc : IsUnit (C p.leadingCoeff) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
        have hp_eq : p = C p.leadingCoeff * q := by
          simp only [q, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne), map_one, one_mul]
        exact hp_not_unit (hp_eq ▸ hlc.mul hu)
      have hq_deg_pos : 0 < q.natDegree := by
        by_contra h0
        have hdeg0 : q.natDegree = 0 := by omega
        have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
        exact hq_not_unit (hq1 ▸ isUnit_one)
      have hq2_dvd : q ^ 2 ∣ F := by
        rcases hp_dvd with ⟨r, hr⟩
        refine ⟨C (p.leadingCoeff ^ 2) * r, ?_⟩
        have hmul : q ^ 2 * C (p.leadingCoeff ^ 2) = p * p := by
          simp only [q, sq, map_mul]
          have hc : C p.leadingCoeff⁻¹ * C p.leadingCoeff = 1 := by
            rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne), map_one]
          calc C p.leadingCoeff⁻¹ * p * (C p.leadingCoeff⁻¹ * p) *
                (C p.leadingCoeff * C p.leadingCoeff)
              = (C p.leadingCoeff⁻¹ * C p.leadingCoeff) *
                (C p.leadingCoeff⁻¹ * C p.leadingCoeff) * (p * p) := by ring
            _ = p * p := by rw [hc]; ring
        calc F = p * p * r := hr
          _ = q ^ 2 * C (p.leadingCoeff ^ 2) * r := by rw [hmul]
          _ = q ^ 2 * (C (p.leadingCoeff ^ 2) * r) := by ring
      have hq2_mon : (q ^ 2).Monic := hq_mon.pow 2
      have hF'_spec := monic_divByMonic_of_dvd hF hq2_mon hq2_dvd
      have hF'_eq : q ^ 2 * (F /ₘ (q ^ 2)) = F := mul_divByMonic_eq_of_dvd hq2_mon hq2_dvd
      have hq2_deg : (q ^ 2).natDegree = 2 * q.natDegree := by
        rw [Polynomial.natDegree_pow]
      have hlt : (F /ₘ (q ^ 2)).natDegree < n := by
        have h2le : 2 * q.natDegree ≤ F.natDegree := by
          rw [← hq2_deg]
          exact natDegree_le_of_dvd_ne_zero hq2_dvd hF.ne_zero
        omega
      rcases ih _ hlt (F /ₘ (q ^ 2)) hF'_spec.1 rfl with ⟨D', S, hD'_mon, hS_mon, hS_sq, hdecomp⟩
      refine ⟨q * D', S, hq_mon.mul hD'_mon, hS_mon, hS_sq, ?_⟩
      calc F = q ^ 2 * (F /ₘ (q ^ 2)) := hF'_eq.symm
        _ = q ^ 2 * (D' ^ 2 * S) := by rw [hdecomp]
        _ = (q * D') ^ 2 * S := by ring

lemma monic_square_squarefree_unique {D₁ D₂ S₁ S₂ : Polynomial (ZMod 3)}
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) (hS₁ : Squarefree S₁) (hS₂ : Squarefree S₂)
    (heq : D₁ ^ 2 * S₁ = D₂ ^ 2 * S₂) : D₁ = D₂ := by
  set g := monicGcd D₁ D₂
  have hg_mon : g.Monic := monicGcd_monic (Or.inl hD₁.ne_zero)
  set e₁ := D₁ /ₘ g
  set e₂ := D₂ /ₘ g
  have he₁_eq : g * e₁ = D₁ := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_left D₁ D₂)
  have he₂_eq : g * e₂ = D₂ := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_right D₁ D₂)
  have he₁_mon : e₁.Monic := (monic_divByMonic_of_dvd hD₁ hg_mon (monicGcd_dvd_left D₁ D₂)).1
  have he₂_mon : e₂.Monic := (monic_divByMonic_of_dvd hD₂ hg_mon (monicGcd_dvd_right D₁ D₂)).1
  have hcop : IsCoprime e₁ e₂ := isCoprime_div_monicGcd (Or.inl hD₁.ne_zero)
  have hcancel : e₁ ^ 2 * S₁ = e₂ ^ 2 * S₂ := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hg_mon.ne_zero) ?_
    calc g ^ 2 * (e₁ ^ 2 * S₁) = (g * e₁) ^ 2 * S₁ := by ring
      _ = D₁ ^ 2 * S₁ := by rw [he₁_eq]
      _ = D₂ ^ 2 * S₂ := heq
      _ = (g * e₂) ^ 2 * S₂ := by rw [← he₂_eq]
      _ = g ^ 2 * (e₂ ^ 2 * S₂) := by ring
  have hcop_sq : IsCoprime (e₁ ^ 2) (e₂ ^ 2) := (hcop.pow_left).pow_right
  have he₁_dvd : e₁ * e₁ ∣ S₂ := by
    rw [← sq]
    exact hcop_sq.dvd_of_dvd_mul_left ⟨S₁, hcancel.symm⟩
  have he₂_dvd : e₂ * e₂ ∣ S₁ := by
    rw [← sq]
    exact hcop_sq.symm.dvd_of_dvd_mul_left ⟨S₂, hcancel⟩
  have he₁_unit : IsUnit e₁ := hS₂ e₁ he₁_dvd
  have he₂_unit : IsUnit e₂ := hS₁ e₂ he₂_dvd
  have he₁_one : e₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero he₁_mon
    (Polynomial.natDegree_eq_zero_of_isUnit he₁_unit)
  have he₂_one : e₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero he₂_mon
    (Polynomial.natDegree_eq_zero_of_isUnit he₂_unit)
  calc D₁ = g * e₁ := he₁_eq.symm
    _ = g * 1 := by rw [he₁_one]
    _ = g * e₂ := by rw [he₂_one]
    _ = D₂ := he₂_eq

lemma lam_eq_polyMu_of_decomp {lam : Polynomial (ZMod 3) → ℤ}
    (hlam : ∀ f : Polynomial (ZMod 3),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    {F D S : Polynomial (ZMod 3)} (hD : D.Monic) (hS : S.Monic) (hS_sq : Squarefree S)
    (heq : F = D ^ 2 * S) :
    lam F = polyMu S := by
  have hF_ne : F ≠ 0 := by rw [heq]; exact mul_ne_zero (pow_ne_zero 2 hD.ne_zero) hS.ne_zero
  rw [(hlam F).2 hF_ne, (polyMu_spec S).2 hS.ne_zero |>.1 hS_sq]
  have hcard : (UniqueFactorizationMonoid.normalizedFactors F).card =
      2 * (UniqueFactorizationMonoid.normalizedFactors D).card +
      (UniqueFactorizationMonoid.normalizedFactors S).card := by
    rw [heq, sq, UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero hD.ne_zero hD.ne_zero) hS.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_mul hD.ne_zero hD.ne_zero]
    simp only [Multiset.card_add]
    ring
  rw [hcard, pow_add, pow_mul]
  norm_num

/-- Square-sieve identity: for monic `F` and `B ≥ F.natDegree / 2`,
`lam F = ∑_{d monic, deg d ≤ B, d² ∣ F} polyMu (F /ₘ d²)`. -/
lemma lam_eq_sum_polyMu_div_sq {lam : Polynomial (ZMod 3) → ℤ}
    (hlam : ∀ f : Polynomial (ZMod 3),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    {F : Polynomial (ZMod 3)} (hF : F.Monic) {B : ℕ} (hB : F.natDegree / 2 ≤ B) :
    lam F = ((monicFinsetLe B).filter (fun d => d ^ 2 ∣ F)).sum (fun d => polyMu (F /ₘ (d ^ 2))) := by
  rcases monic_square_squarefree_exists F.natDegree F hF rfl with ⟨D, S, hD, hS, hS_sq, heq⟩
  have hD_deg : D.natDegree ≤ F.natDegree / 2 := by
    have h1 : (D ^ 2).natDegree ≤ F.natDegree :=
      natDegree_le_of_dvd_ne_zero ⟨S, heq⟩ hF.ne_zero
    rw [Polynomial.natDegree_pow] at h1
    omega
  have hD_mem : D ∈ (monicFinsetLe B).filter (fun d => d ^ 2 ∣ F) := by
    rw [Finset.mem_filter, mem_monicFinsetLe]
    exact ⟨⟨hD, le_trans hD_deg hB⟩, ⟨S, heq⟩⟩
  rw [Finset.sum_eq_single D]
  · have hdiv : F /ₘ (D ^ 2) = S := by
      rw [heq, divByMonic_mul_left_eq (hD.pow 2)]
    rw [hdiv]
    exact lam_eq_polyMu_of_decomp hlam hD hS hS_sq heq
  · intro d hd hdne
    rw [Finset.mem_filter, mem_monicFinsetLe] at hd
    rcases hd with ⟨⟨hd_mon, _⟩, hd2_dvd⟩
    have hq_eq : d ^ 2 * (F /ₘ (d ^ 2)) = F := mul_divByMonic_eq_of_dvd (hd_mon.pow 2) hd2_dvd
    have hq_mon : (F /ₘ (d ^ 2)).Monic := (monic_divByMonic_of_dvd hF (hd_mon.pow 2) hd2_dvd).1
    by_cases hsq : Squarefree (F /ₘ (d ^ 2))
    · exfalso
      exact hdne (monic_square_squarefree_unique hd_mon hD hsq hS_sq (hq_eq.trans heq))
    · exact ((polyMu_spec _).2 hq_mon.ne_zero).2 hsq
  · intro hnot; exact absurd hD_mem hnot

/-- Truncated square-sieve main part has norm `≤ 1` and tail is bounded by the count of large square divisors. -/
lemma norm_trunc_main_and_tail {lam : Polynomial (ZMod 3) → ℤ}
    (hlam : ∀ f : Polynomial (ZMod 3),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    {F : Polynomial (ZMod 3)} (hF : F.Monic) (u : ℕ) :
    let Lmain : ℤ := ((monicFinsetLe u).filter (fun d => d ^ 2 ∣ F)).sum (fun d => polyMu (F /ₘ (d ^ 2)))
    ‖(Lmain : ℂ)‖ ≤ 1 ∧
    ‖((lam F - Lmain : ℤ) : ℂ)‖ ≤
      (((monicFinsetLe (F.natDegree / 2)).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ F)).card : ℝ) := by
  intro Lmain
  rcases monic_square_squarefree_exists F.natDegree F hF rfl with ⟨D, S, hD, hS, hS_sq, heq⟩
  have hzero_other : ∀ d : Polynomial (ZMod 3), d.Monic → d ^ 2 ∣ F → d ≠ D →
      polyMu (F /ₘ (d ^ 2)) = 0 := by
    intro d hd_mon hd2_dvd hdne
    have hq_eq : d ^ 2 * (F /ₘ (d ^ 2)) = F := mul_divByMonic_eq_of_dvd (hd_mon.pow 2) hd2_dvd
    have hq_mon : (F /ₘ (d ^ 2)).Monic := (monic_divByMonic_of_dvd hF (hd_mon.pow 2) hd2_dvd).1
    by_cases hsq : Squarefree (F /ₘ (d ^ 2))
    · exact absurd (monic_square_squarefree_unique hd_mon hD hsq hS_sq (hq_eq.trans heq)) hdne
    · exact ((polyMu_spec _).2 hq_mon.ne_zero).2 hsq
  constructor
  · by_cases hDu : D.natDegree ≤ u
    · have hD_mem : D ∈ (monicFinsetLe u).filter (fun d => d ^ 2 ∣ F) := by
        rw [Finset.mem_filter, mem_monicFinsetLe]
        exact ⟨⟨hD, hDu⟩, ⟨S, heq⟩⟩
      have hL : Lmain = polyMu (F /ₘ (D ^ 2)) := by
        refine Finset.sum_eq_single D ?_ (fun h => absurd hD_mem h)
        intro d hd hdne
        rw [Finset.mem_filter, mem_monicFinsetLe] at hd
        exact hzero_other d hd.1.1 hd.2 hdne
      rw [hL]
      exact norm_polyMu_le_one _
    · have hL : Lmain = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_filter, mem_monicFinsetLe] at hd
        have hdne : d ≠ D := fun h => hDu (h ▸ hd.1.2)
        exact hzero_other d hd.1.1 hd.2 hdne
      rw [hL]
      simp
  · set B := max u (F.natDegree / 2)
    have hfull : lam F = ((monicFinsetLe B).filter (fun d => d ^ 2 ∣ F)).sum
        (fun d => polyMu (F /ₘ (d ^ 2))) :=
      lam_eq_sum_polyMu_div_sq hlam hF (le_max_right u _)
    have hmain_eq : Lmain = (((monicFinsetLe B).filter (fun d => d ^ 2 ∣ F)).filter
        (fun d => d.natDegree ≤ u)).sum (fun d => polyMu (F /ₘ (d ^ 2))) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, mem_monicFinsetLe]
      constructor
      · rintro ⟨⟨hm, hdu⟩, hdvd⟩
        exact ⟨⟨⟨hm, le_trans hdu (le_max_left _ _)⟩, hdvd⟩, hdu⟩
      · rintro ⟨⟨⟨hm, _⟩, hdvd⟩, hdu⟩
        exact ⟨⟨hm, hdu⟩, hdvd⟩
    have htail_eq : lam F - Lmain =
        ((monicFinsetLe (F.natDegree / 2)).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ F)).sum
          (fun d => polyMu (F /ₘ (d ^ 2))) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        ((monicFinsetLe B).filter (fun d => d ^ 2 ∣ F))
        (fun d => d.natDegree ≤ u)
        (fun d => polyMu (F /ₘ (d ^ 2)))).symm
      rw [← hfull, ← hmain_eq] at hsplit
      have hdiff : lam F - Lmain =
          (((monicFinsetLe B).filter (fun d => d ^ 2 ∣ F)).filter
            (fun d => ¬ d.natDegree ≤ u)).sum (fun d => polyMu (F /ₘ (d ^ 2))) := by
        linarith
      rw [hdiff]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, mem_monicFinsetLe, not_le]
      constructor
      · rintro ⟨⟨⟨hm, _⟩, hdvd⟩, hgt⟩
        have hdeg : d.natDegree ≤ F.natDegree / 2 := by
          have h1 : (d ^ 2).natDegree ≤ F.natDegree := natDegree_le_of_dvd_ne_zero hdvd hF.ne_zero
          rw [Polynomial.natDegree_pow] at h1
          omega
        exact ⟨⟨hm, hdeg⟩, hgt, hdvd⟩
      · rintro ⟨⟨hm, hdeg⟩, hgt, hdvd⟩
        exact ⟨⟨⟨hm, le_trans hdeg (le_max_right _ _)⟩, hdvd⟩, hgt⟩
    rw [htail_eq, Int.cast_sum]
    calc ‖∑ d ∈ (monicFinsetLe (F.natDegree / 2)).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ F),
            (polyMu (F /ₘ (d ^ 2)) : ℂ)‖
        ≤ ∑ d ∈ (monicFinsetLe (F.natDegree / 2)).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ F),
            ‖(polyMu (F /ₘ (d ^ 2)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ (monicFinsetLe (F.natDegree / 2)).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ F),
            (1 : ℝ) := Finset.sum_le_sum fun d _ => norm_polyMu_le_one _
      _ = _ := by simp

/-! ### Progression Parametrization and Counting in `monicFinset N` -/

/-- Bijection between `monicFinset (N - L.natDegree)` and `{X ∈ monicFinset N : L ∣ X - X₀}`
when `L` is monic with `L.natDegree ≤ N` and `R₀ = X₀ %ₘ L`. -/
lemma monicFinset_progression_bijection {N : ℕ} {L X₀ : Polynomial (ZMod 3)}
    (hL : L.Monic) (hLN : L.natDegree ≤ N) :
    let R₀ := X₀ %ₘ L
    (∀ Y ∈ monicFinset (N - L.natDegree),
      L * Y + R₀ ∈ (monicFinset N).filter (fun X => L ∣ (X - X₀))) ∧
    (∀ X ∈ (monicFinset N).filter (fun X => L ∣ (X - X₀)),
      ∃ Y ∈ monicFinset (N - L.natDegree), L * Y + R₀ = X) := by
  intro R₀
  have hR₀_deg : R₀.degree < L.degree := Polynomial.degree_modByMonic_lt X₀ hL
  have hL_deg : L.degree = (L.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hL.ne_zero
  have hQ₀ : R₀ + L * (X₀ /ₘ L) = X₀ := Polynomial.modByMonic_add_div X₀ L
  constructor
  · intro Y hY
    rw [mem_monicFinset] at hY
    rw [Finset.mem_filter, mem_monicFinset]
    have hLY_mon : (L * Y).Monic := hL.mul hY.1
    have hLY_deg : (L * Y).natDegree = N := by
      rw [Polynomial.natDegree_mul hL.ne_zero hY.1.ne_zero, hY.2]
      omega
    have hR₀_lt : R₀.degree < (L * Y).degree := by
      rw [Polynomial.degree_eq_natDegree hLY_mon.ne_zero, hLY_deg]
      exact lt_of_lt_of_le hR₀_deg (by rw [hL_deg]; exact_mod_cast hLN)
    have hsum := monic_add_of_degree_lt hLY_mon hR₀_lt
    refine ⟨⟨hsum.1, hsum.2.trans hLY_deg⟩, ?_⟩
    refine ⟨Y - X₀ /ₘ L, ?_⟩
    calc L * Y + R₀ - X₀ = L * Y + R₀ - (R₀ + L * (X₀ /ₘ L)) := by rw [hQ₀]
      _ = L * (Y - X₀ /ₘ L) := by ring
  · intro X hX
    rw [Finset.mem_filter, mem_monicFinset] at hX
    rcases hX with ⟨⟨hX_mon, hX_deg⟩, hL_dvd⟩
    have hL_dvd' : L ∣ (X - R₀) := by
      rcases hL_dvd with ⟨q, hq⟩
      refine ⟨q + X₀ /ₘ L, ?_⟩
      calc X - R₀ = (X - X₀) + (X₀ - R₀) := by ring
        _ = L * q + (R₀ + L * (X₀ /ₘ L) - R₀) := by rw [hq, hQ₀]
        _ = L * (q + X₀ /ₘ L) := by ring
    have hR₀_lt : R₀.degree < X.degree := by
      rw [Polynomial.degree_eq_natDegree hX_mon.ne_zero, hX_deg]
      exact lt_of_lt_of_le hR₀_deg (by rw [hL_deg]; exact_mod_cast hLN)
    have hsub := monic_sub_of_degree_lt hX_mon hR₀_lt
    have hY_spec := monic_divByMonic_of_dvd hsub.1 hL hL_dvd'
    refine ⟨(X - R₀) /ₘ L, ?_, ?_⟩
    · rw [mem_monicFinset]
      exact ⟨hY_spec.1, by rw [hY_spec.2, hsub.2, hX_deg]⟩
    · have heq := mul_divByMonic_eq_of_dvd hL hL_dvd'
      rw [heq]
      ring

lemma card_monicFinset_mod_eq_le (N : ℕ) {D : Polynomial (ZMod 3)} (hD : D.Monic)
    (X₀ : Polynomial (ZMod 3)) :
    ((monicFinset N).filter (fun X => D ∣ (X - X₀))).card ≤
      if D.natDegree ≤ N then 3 ^ (N - D.natDegree) else 1 := by
  split_ifs with hDN
  · have hbij := monicFinset_progression_bijection (N := N) (X₀ := X₀) hD hDN
    set R₀ := X₀ %ₘ D
    have hsub : (monicFinset N).filter (fun X => D ∣ (X - X₀)) ⊆
        (monicFinset (N - D.natDegree)).image (fun Y => D * Y + R₀) := by
      intro X hX
      rcases hbij.2 X hX with ⟨Y, hY, rfl⟩
      exact Finset.mem_image.mpr ⟨Y, hY, rfl⟩
    calc ((monicFinset N).filter (fun X => D ∣ (X - X₀))).card
        ≤ ((monicFinset (N - D.natDegree)).image (fun Y => D * Y + R₀)).card :=
            Finset.card_le_card hsub
      _ ≤ (monicFinset (N - D.natDegree)).card := Finset.card_image_le
      _ = 3 ^ (N - D.natDegree) := card_monicFinset _
  · refine Finset.card_le_one.mpr ?_
    intro X₁ hX₁ X₂ hX₂
    rw [Finset.mem_filter, mem_monicFinset] at hX₁ hX₂
    have hdvd : D ∣ (X₁ - X₂) := by
      have h1 := dvd_sub hX₁.2 hX₂.2
      have heq : (X₁ - X₀) - (X₂ - X₀) = X₁ - X₂ := by ring
      rwa [heq] at h1
    by_contra hne
    have hsub_ne : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : D.natDegree ≤ (X₁ - X₂).natDegree :=
      natDegree_le_of_dvd_ne_zero hdvd hsub_ne
    have hsub_lt : (X₁ - X₂).natDegree < N := by
      have hle : (X₁ - X₂).natDegree ≤ N := by
        calc (X₁ - X₂).natDegree ≤ max X₁.natDegree X₂.natDegree := Polynomial.natDegree_sub_le X₁ X₂
          _ = N := by rw [hX₁.1.2, hX₂.1.2, max_self]
      by_contra hge
      have heqN : (X₁ - X₂).natDegree = N := by omega
      have hcoeff : (X₁ - X₂).coeff N = 0 := by
        have h1 : X₁.coeff N = 1 := hX₁.1.2 ▸ hX₁.1.1.leadingCoeff
        have h2 : X₂.coeff N = 1 := hX₂.1.2 ▸ hX₂.1.1.leadingCoeff
        rw [Polynomial.coeff_sub, h1, h2, sub_self]
      have hnz : (X₁ - X₂).coeff N ≠ 0 := by
        rw [← heqN]
        exact Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
      exact hnz hcoeff
    omega

lemma card_monicFinset_dvd_linear_le {N : ℕ} {a b d : Polynomial (ZMod 3)}
    (ha : a ≠ 0) (hd : d.Monic) (hdeg : 2 * d.natDegree ≤ N + a.natDegree) :
    ((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).card ≤
      3 ^ (N + a.natDegree - 2 * d.natDegree) := by
  by_cases hne : ((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).Nonempty
  · rcases hne with ⟨X₀, hX₀⟩
    rw [Finset.mem_filter] at hX₀
    set g := monicGcd (d ^ 2) a
    have hg_mon : g.Monic := monicGcd_monic (Or.inr ha)
    have hd2_mon : (d ^ 2).Monic := hd.pow 2
    set D' := (d ^ 2) /ₘ g
    set a' := a /ₘ g
    have hD'_spec := monic_divByMonic_of_dvd hd2_mon hg_mon (monicGcd_dvd_left (d ^ 2) a)
    have hD'_eq : g * D' = d ^ 2 := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_left (d ^ 2) a)
    have ha'_eq : g * a' = a := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_right (d ^ 2) a)
    have hcop : IsCoprime D' a' := isCoprime_div_monicGcd (Or.inr ha)
    have hsub : (monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b) ⊆
        (monicFinset N).filter (fun X => D' ∣ (X - X₀)) := by
      intro X hX
      rw [Finset.mem_filter] at hX ⊢
      refine ⟨hX.1, ?_⟩
      have hdvd_diff : d ^ 2 ∣ a * (X - X₀) := by
        have hsub' := dvd_sub hX.2 hX₀.2
        have heq : (a * X + b) - (a * X₀ + b) = a * (X - X₀) := by ring
        rwa [heq] at hsub'
      have hD'_dvd : D' ∣ a' * (X - X₀) := by
        rcases hdvd_diff with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ hg_mon.ne_zero ?_⟩
        calc g * (a' * (X - X₀)) = (g * a') * (X - X₀) := by ring
          _ = a * (X - X₀) := by rw [ha'_eq]
          _ = d ^ 2 * q := hq
          _ = (g * D') * q := by rw [← hD'_eq]
          _ = g * (D' * q) := by ring
      exact hcop.dvd_of_dvd_mul_left hD'_dvd
    have hcard := le_trans (Finset.card_le_card hsub) (card_monicFinset_mod_eq_le N hD'_spec.1 X₀)
    have hg_le : g.natDegree ≤ a.natDegree :=
      natDegree_le_of_dvd_ne_zero (monicGcd_dvd_right (d ^ 2) a) ha
    have hd2_deg : (d ^ 2).natDegree = 2 * d.natDegree := Polynomial.natDegree_pow d 2
    split_ifs at hcard with hD'N
    · refine le_trans hcard (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [hD'_spec.2, hd2_deg]
      omega
    · refine le_trans hcard (Nat.one_le_pow _ _ (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Tail sum over large square divisors `u < deg d ≤ (N + deg a)/2`. -/
lemma tail_sum_linear_bound {N u : ℕ} {a b : Polynomial (ZMod 3)}
    (ha : a ≠ 0) :
    (∑ X ∈ monicFinset N,
      (((monicFinsetLe ((N + a.natDegree) / 2)).filter
        (fun d => u < d.natDegree ∧ d ^ 2 ∣ a * X + b)).card : ℝ)) ≤
      (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - (u : ℝ)) := by
  set B := (N + a.natDegree) / 2
  set S_d := (monicFinsetLe B).filter (fun d => u < d.natDegree)
  have hswap : (∑ X ∈ monicFinset N,
      (((monicFinsetLe B).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ a * X + b)).card : ℝ)) =
      ∑ d ∈ S_d, (((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).card : ℝ) := by
    have hnat : (∑ X ∈ monicFinset N,
        ((monicFinsetLe B).filter (fun d => u < d.natDegree ∧ d ^ 2 ∣ a * X + b)).card) =
        ∑ d ∈ S_d, ((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hgt
      · refine Finset.sum_congr rfl fun X _ => by simp [hgt]
      · simp [hgt]
    exact_mod_cast hnat
  rw [hswap]
  have hstep1 : (∑ d ∈ S_d, (((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).card : ℝ)) ≤
      ∑ d ∈ S_d, (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (d.natDegree : ℝ)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_filter, mem_monicFinsetLe] at hd
    have h2le : 2 * d.natDegree ≤ N + a.natDegree := by omega
    have hcard := card_monicFinset_dvd_linear_le (N := N) (b := b) ha hd.1.1 h2le
    have hcardR : (((monicFinset N).filter (fun X => d ^ 2 ∣ a * X + b)).card : ℝ) ≤
        ((3 ^ (N + a.natDegree - 2 * d.natDegree) : ℕ) : ℝ) := by exact_mod_cast hcard
    refine le_trans hcardR ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hexp : ((N + a.natDegree - 2 * d.natDegree : ℕ) : ℝ) =
        (N : ℝ) + (a.natDegree : ℝ) - 2 * (d.natDegree : ℝ) := by
      rw [Nat.cast_sub h2le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hexp]
  -- Group S_d by degree m ∈ Finset.Icc (u + 1) B
  have hgroup : (∑ d ∈ S_d, (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (d.natDegree : ℝ))) =
      ∑ m ∈ Finset.Icc (u + 1) B,
        (3 : ℝ) ^ (m : ℝ) * (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (m : ℝ)) := by
    have hSd_eq : S_d = (Finset.Icc (u + 1) B).biUnion monicFinset := by
      ext d
      simp only [S_d, Finset.mem_filter, mem_monicFinsetLe, Finset.mem_biUnion, Finset.mem_Icc,
        mem_monicFinset]
      constructor
      · rintro ⟨⟨hm, hle⟩, hgt⟩
        exact ⟨d.natDegree, ⟨by omega, hle⟩, hm, rfl⟩
      · rintro ⟨m, ⟨h1, h2⟩, hm, rfl⟩
        exact ⟨⟨hm, h2⟩, by omega⟩
    rw [hSd_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hconst : ∀ d ∈ monicFinset m,
          (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (d.natDegree : ℝ)) =
          (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (m : ℝ)) := fun d hd => by
        rw [(mem_monicFinset.mp hd).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_monicFinset]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun d hd₁ hd₂ => hne ?_
      rw [← (mem_monicFinset.mp hd₁).2, (mem_monicFinset.mp hd₂).2]
  have hgeom : (∑ m ∈ Finset.Icc (u + 1) B,
      (3 : ℝ) ^ (m : ℝ) * (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (m : ℝ))) ≤
      (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - (u : ℝ)) := by
    have hsimp : ∀ m ∈ Finset.Icc (u + 1) B,
        (3 : ℝ) ^ (m : ℝ) * (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - 2 * (m : ℝ)) =
        (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ)) * ((1 / 3 : ℝ) ^ m) := by
      intro m _
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      have h1 : (m : ℝ) + ((N : ℝ) + (a.natDegree : ℝ) - 2 * (m : ℝ)) =
          ((N : ℝ) + (a.natDegree : ℝ)) + (-(m : ℝ)) := by ring
      rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_natCast, one_div, inv_pow]
    rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum]
    have hsum_le : ∑ m ∈ Finset.Icc (u + 1) B, (1 / 3 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ u := by
      by_cases hle : u + 1 ≤ B
      · have hsub : Finset.Icc (u + 1) B = (Finset.range (B - u)).image (fun j => u + 1 + j) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨m - (u + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [hsub, Finset.sum_image (fun a _ b _ h => by omega)]
        have hpow : ∀ j ∈ Finset.range (B - u),
            (1 / 3 : ℝ) ^ (u + 1 + j) = (1 / 3 : ℝ) ^ (u + 1) * (1 / 3 : ℝ) ^ j := fun j _ => by
          rw [pow_add]
        rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
        calc (1 / 3 : ℝ) ^ (u + 1) * ∑ j ∈ Finset.range (B - u), (1 / 3 : ℝ) ^ j
            ≤ (1 / 3 : ℝ) ^ (u + 1) * ((1 - (1 / 3 : ℝ))⁻¹) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hge := geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1) (B - u)
                rw [hge]
                have hpos : 0 ≤ (1 / 3 : ℝ) ^ (B - u) := by positivity
                have hsimp' : ((1 / 3 : ℝ) ^ (B - u) - 1) / (1 / 3 - 1) =
                    (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (B - u)) := by ring
                have hinv : (1 - (1 / 3 : ℝ))⁻¹ = 3 / 2 := by norm_num
                rw [hsimp', hinv]
                linarith
          _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ u := by
                rw [pow_succ]; norm_num; ring
          _ ≤ (1 / 3 : ℝ) ^ u := by
                have : 0 ≤ (1 / 3 : ℝ) ^ u := by positivity
                linarith
      · have hempty : Finset.Icc (u + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        positivity
    calc (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ)) * ∑ m ∈ Finset.Icc (u + 1) B, (1 / 3 : ℝ) ^ m
        ≤ (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ)) * (1 / 3 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by norm_num) _)
      _ = (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - (u : ℝ)) := by
            rw [sub_eq_add_neg,
                Real.rpow_add (by norm_num : (0 : ℝ) < 3) ((N : ℝ) + (a.natDegree : ℝ)) (-(u : ℝ)),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, one_div, inv_pow]
  exact le_trans hstep1 (hgroup ▸ hgeom)

/-- Stratum cardinality bound: for fixed `r ∈ monicFinset k`, the number of `s ∈ monicFinset k`
with `k - (monicGcd r s).natDegree = i` is at most `3 ^ (2 * i)`. -/
lemma card_gcd_stratum_le {k i : ℕ} {r : Polynomial (ZMod 3)} (hr : r ∈ monicFinset k) :
    ((monicFinset k).filter (fun s => k - (monicGcd r s).natDegree = i)).card ≤ 3 ^ (2 * i) := by
  rw [mem_monicFinset] at hr
  let φ : Polynomial (ZMod 3) → Polynomial (ZMod 3) × Polynomial (ZMod 3) :=
    fun s => (r /ₘ monicGcd r s, s /ₘ monicGcd r s)
  have hmaps : ∀ s ∈ (monicFinset k).filter (fun s => k - (monicGcd r s).natDegree = i),
      φ s ∈ monicFinset i ×ˢ monicFinset i := by
    intro s hs
    rw [Finset.mem_filter, mem_monicFinset] at hs
    rcases hs with ⟨⟨hs_mon, hs_deg⟩, hki⟩
    have hg_mon : (monicGcd r s).Monic := monicGcd_monic (Or.inl hr.1.ne_zero)
    have hr' := monic_divByMonic_of_dvd hr.1 hg_mon (monicGcd_dvd_left r s)
    have hs' := monic_divByMonic_of_dvd hs_mon hg_mon (monicGcd_dvd_right r s)
    rw [Finset.mem_product, mem_monicFinset, mem_monicFinset]
    exact ⟨⟨hr'.1, by rw [hr'.2, hr.2, hki]⟩, ⟨hs'.1, by rw [hs'.2, hs_deg, hki]⟩⟩
  have hinj : Set.InjOn φ ((monicFinset k).filter (fun s => k - (monicGcd r s).natDegree = i)) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicFinset] at hs₁ hs₂
    have hg₁ : (monicGcd r s₁).Monic := monicGcd_monic (Or.inl hr.1.ne_zero)
    have hg₂ : (monicGcd r s₂).Monic := monicGcd_monic (Or.inl hr.1.ne_zero)
    have hr₁_eq : monicGcd r s₁ * (r /ₘ monicGcd r s₁) = r :=
      mul_divByMonic_eq_of_dvd hg₁ (monicGcd_dvd_left r s₁)
    have hr₂_eq : monicGcd r s₂ * (r /ₘ monicGcd r s₂) = r :=
      mul_divByMonic_eq_of_dvd hg₂ (monicGcd_dvd_left r s₂)
    have h1 : r /ₘ monicGcd r s₁ = r /ₘ monicGcd r s₂ := congrArg Prod.fst hfeq
    have h2 : s₁ /ₘ monicGcd r s₁ = s₂ /ₘ monicGcd r s₂ := congrArg Prod.snd hfeq
    have hr'₁_ne : r /ₘ monicGcd r s₁ ≠ 0 :=
      (monic_divByMonic_of_dvd hr.1 hg₁ (monicGcd_dvd_left r s₁)).1.ne_zero
    have hg_eq : monicGcd r s₁ = monicGcd r s₂ :=
      mul_right_cancel₀ hr'₁_ne (by rw [hr₁_eq, h1, hr₂_eq])
    calc s₁ = monicGcd r s₁ * (s₁ /ₘ monicGcd r s₁) :=
          (mul_divByMonic_eq_of_dvd hg₁ (monicGcd_dvd_right r s₁)).symm
      _ = monicGcd r s₂ * (s₂ /ₘ monicGcd r s₂) := by rw [h2, hg_eq]
      _ = s₂ := mul_divByMonic_eq_of_dvd hg₂ (monicGcd_dvd_right r s₂)
  calc ((monicFinset k).filter (fun s => k - (monicGcd r s).natDegree = i)).card
      ≤ (monicFinset i ×ˢ monicFinset i).card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = 3 ^ i * 3 ^ i := by rw [Finset.card_product, card_monicFinset]
    _ = 3 ^ (2 * i) := by rw [← pow_add, two_mul]

end

end F3ChowlaRetainedMatrix
