import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonLatCoreFI

/-!
# Type II Dispersion S2 Poisson: Exact 2-Adic Sheared Sublattice Decomposition

Provides the exact 2-adic predicate `validB2`, the double-count density identity
`card_validB2_range_eq`, and the sheared sublattice decomposition `latList2_spec`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 3: Exact 2-Adic Sheared Sublattice Decomposition (`latList2`) -/

private lemma pow_padicValNat_two_dvd_and_odd {n : ℕ} (hn : n ≠ 0) :
    let v₂ := padicValNat 2 n
    2 ^ v₂ ∣ n ∧ Odd (n / 2 ^ v₂) := by
  set v₂ := padicValNat 2 n
  have hv : v₂ = n.factorization 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (Nat.factorization_def n Nat.prime_two).symm ▸ (padicValNat_def' : padicValNat 2 n = multiplicity 2 n)
  have hdvd : 2 ^ v₂ ∣ n := by rw [hv]; exact Nat.ordProj_dvd n 2
  refine ⟨hdvd, Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => ?_⟩
  have h2 : 2 ∣ n / 2 ^ v₂ := ⟨t, by omega⟩
  have hdvd1 : 2 ^ (v₂ + 1) ∣ n := by
    rcases h2 with ⟨q, hq⟩; refine ⟨q, ?_⟩
    have hmul := Nat.mul_div_cancel' hdvd
    rw [← hmul, hq, pow_succ]; ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hdvd1
  omega

/-- Exact 2-adic predicate on `(b₁, b₂)` decoupled from `Δ_odd`:
`b₁, b₂` odd, `2^{v₂} ∣ 4^k (b₂² z₁ - b₁² z₂)`, and the 2-adic quotient mod `4` is primary. -/
def validB2 (k : ℕ) (z₁ z₂ : GaussianInt) (b₁ b₂ : ℤ) : Prop :=
  let Δ := gCross z₁ z₂
  let v₂ := padicValNat 2 Δ.natAbs
  let Δ_odd := Δ.natAbs / 2 ^ v₂
  let s_Δ : ℤ := if 0 < Δ then 1 else -1
  let num1 : ℤ := (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re)
  let num2 : ℤ := (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)
  let w1m4 : ℤ := ((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4
  let w2m4 : ℤ := ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4
  Odd b₁.natAbs ∧ Odd b₂.natAbs ∧
  (2 ^ v₂ : ℤ) ∣ num1 ∧ (2 ^ v₂ : ℤ) ∣ num2 ∧
  ((w1m4 = 1 ∧ w2m4 = 0) ∨ (w1m4 = 3 ∧ w2m4 = 2))

lemma validB2_iff_of_dvd_gCross {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) {b₁ b₂ : ℤ}
    (hd1 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re))
    (hd2 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)) :
    validB2 k z₁ z₂ b₁ b₂ ↔
      Odd b₁.natAbs ∧ Odd b₂.natAbs ∧ IsPrimary (wMapInt k z₁ z₂ b₁ b₂) := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set Δ_odd := Δ.natAbs / 2 ^ v₂
  set s_Δ : ℤ := if 0 < Δ then 1 else -1
  obtain ⟨h2dvd, hodd_Δodd⟩ := pow_padicValNat_two_dvd_and_odd (Int.natAbs_ne_zero.mpr hΔ)
  have hΔabs_eq : 2 ^ v₂ * Δ_odd = Δ.natAbs := Nat.mul_div_cancel' h2dvd
  have hΔ_eq : Δ = s_Δ * (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) := by
    have h1 : (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) = (Δ.natAbs : ℤ) := by exact_mod_cast hΔabs_eq
    by_cases hpos : 0 < Δ
    · dsimp only [s_Δ]; rw [if_pos hpos, one_mul, h1, Int.natAbs_of_nonneg hpos.le]
    · dsimp only [s_Δ]; rw [if_neg hpos]
      have hneg : Δ ≤ 0 := le_of_not_gt hpos
      have habs : (Δ.natAbs : ℤ) = -Δ := Int.ofNat_natAbs_of_nonpos hneg
      linarith
  have h2dvdZ : (2 ^ v₂ : ℤ) ∣ Δ := ⟨s_Δ * (Δ_odd : ℤ), by rw [hΔ_eq]; ring⟩
  have hsq_mod4 : (s_Δ * (Δ_odd : ℤ)) ^ 2 % 4 = 1 := by
    have hs2 : s_Δ ^ 2 = 1 := by dsimp only [s_Δ]; split_ifs <;> norm_num
    have hodd' : Odd Δ_odd := hodd_Δodd
    rcases hodd' with ⟨t, ht⟩
    rw [mul_pow, hs2, one_mul, ht]; push_cast
    have : (2 * (t : ℤ) + 1) ^ 2 = 1 + 4 * ((t : ℤ) * (t : ℤ) + (t : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_left]; norm_num
  have hmod4_eq : ∀ x : ℤ, Δ ∣ x →
      ((x / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = (x / Δ) % 4 := by
    intro x hx
    have hmul := Int.mul_ediv_cancel' hx
    have h2pos : (2 ^ v₂ : ℤ) ≠ 0 := by positivity
    have hq : x / (2 ^ v₂ : ℤ) = (s_Δ * (Δ_odd : ℤ)) * (x / Δ) := by
      apply Int.eq_of_mul_eq_mul_left h2pos
      rw [Int.mul_ediv_cancel' (dvd_trans h2dvdZ hx)]
      calc x = Δ * (x / Δ) := hmul.symm
        _ = (2 ^ v₂ : ℤ) * ((s_Δ * (Δ_odd : ℤ)) * (x / Δ)) := by rw [hΔ_eq]; ring
    rw [hq, show (s_Δ * (Δ_odd : ℤ)) * (x / Δ) * s_Δ * (Δ_odd : ℤ) =
        (s_Δ * (Δ_odd : ℤ)) ^ 2 * (x / Δ) by ring, Int.mul_emod, hsq_mod4, one_mul, Int.emod_emod]
  unfold validB2 IsPrimary wMapInt
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ↔ _
  rw [hmod4_eq _ hd1, hmod4_eq _ hd2]
  have hprim_iff : ∀ a b : ℤ,
      ((a % 4 = 1 ∧ b % 4 = 0) ∨ (a % 4 = 3 ∧ b % 4 = 2)) ↔
      (a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) := by intro a b; omega
  rw [hprim_iff]
  constructor
  · rintro ⟨h1, h2, _, _, hp⟩; exact ⟨h1, h2, hp⟩
  · rintro ⟨h1, h2, hp⟩; exact ⟨h1, h2, dvd_trans h2dvdZ hd1, dvd_trans h2dvdZ hd2, hp⟩

/-- `validB2` depends only on `(b₁, b₂)` modulo `2 ^ (v₂ + 2)` (and hence modulo `2 ^ (v₂ + 3)`). -/
lemma validB2_periodic {k : ℕ} {z₁ z₂ : GaussianInt} {b₁ b₂ t₁ t₂ : ℤ} :
    let v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
    validB2 k z₁ z₂ (b₁ + (2 ^ (v₂ + 2) : ℤ) * t₁) (b₂ + (2 ^ (v₂ + 2) : ℤ) * t₂) ↔
      validB2 k z₁ z₂ b₁ b₂ := by
  set v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
  have h2dvd_pow : (2 : ℤ) ∣ (2 ^ (v₂ + 2) : ℤ) := ⟨(2 ^ (v₂ + 1) : ℤ), by rw [pow_succ]; ring⟩
  have hodd_iff : ∀ b t : ℤ, Odd (b + (2 ^ (v₂ + 2) : ℤ) * t).natAbs ↔ Odd b.natAbs := by
    intro b t
    have hmod : (b + (2 ^ (v₂ + 2) : ℤ) * t) % 2 = b % 2 := by
      rcases h2dvd_pow with ⟨m, hm⟩
      rw [hm, mul_assoc, Int.add_mul_emod_self_left]
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  have hsq_mod : ∀ b t : ℤ, (2 ^ (v₂ + 2) : ℤ) ∣ ((b + (2 ^ (v₂ + 2) : ℤ) * t) ^ 2 - b ^ 2) := by
    intro b t
    refine ⟨2 * b * t + (2 ^ (v₂ + 2) : ℤ) * t ^ 2, ?_⟩; ring
  have hlin_mod : ∀ (c₁ c₂ : ℤ),
      (2 ^ (v₂ + 2) : ℤ) ∣ ((4 ^ k : ℤ) * ((b₂ + (2 ^ (v₂ + 2) : ℤ) * t₂) ^ 2 * c₁ -
        (b₁ + (2 ^ (v₂ + 2) : ℤ) * t₁) ^ 2 * c₂) - (4 ^ k : ℤ) * (b₂ ^ 2 * c₁ - b₁ ^ 2 * c₂)) := by
    intro c₁ c₂
    have h1 := hsq_mod b₂ t₂; have h2 := hsq_mod b₁ t₁
    have hcomb := dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h1 c₁) (dvd_mul_of_dvd_left h2 c₂)) (4 ^ k : ℤ)
    convert hcomb using 1; ring
  have h2v_dvd_2v2 : (2 ^ v₂ : ℤ) ∣ (2 ^ (v₂ + 2) : ℤ) := ⟨4, by rw [pow_add]; ring⟩
  have hstep : ∀ x y : ℤ, (2 ^ (v₂ + 2) : ℤ) ∣ (x - y) →
      ((2 ^ v₂ : ℤ) ∣ x ↔ (2 ^ v₂ : ℤ) ∣ y) ∧
      ((2 ^ v₂ : ℤ) ∣ y → (x / (2 ^ v₂ : ℤ)) % 4 = (y / (2 ^ v₂ : ℤ)) % 4) := by
    intro x y hxy
    have h1 : (2 ^ v₂ : ℤ) ∣ (x - y) := dvd_trans h2v_dvd_2v2 hxy
    refine ⟨⟨fun hx => by convert dvd_sub hx h1 using 1; ring,
             fun hy => by convert dvd_add hy h1 using 1; ring⟩, fun hy => ?_⟩
    rcases hxy with ⟨q, hq⟩
    have hx_eq : x = y + (2 ^ v₂ : ℤ) * (4 * q) := by
      have hpow : (2 ^ (v₂ + 2) : ℤ) = (2 ^ v₂ : ℤ) * 4 := by rw [pow_add]; norm_num
      rw [hpow] at hq; linarith
    have hdiv : x / (2 ^ v₂ : ℤ) = y / (2 ^ v₂ : ℤ) + 4 * q := by
      rw [hx_eq, Int.add_mul_ediv_left _ _ (by positivity)]
    rw [hdiv, Int.add_mul_emod_self_left]
  obtain ⟨hd1_iff, hm1_eq⟩ := hstep _ _ (hlin_mod z₁.re z₂.re)
  obtain ⟨hd2_iff, hm2_eq⟩ := hstep _ _ (hlin_mod (-z₁.im) (-z₂.im))
  have hsign2 : ∀ u v : ℤ, (4 ^ k : ℤ) * (u * z₂.im - v * z₁.im) =
      (4 ^ k : ℤ) * (v * (-z₁.im) - u * (-z₂.im)) := fun u v => by ring
  unfold validB2
  dsimp only
  simp_rw [hodd_iff, hsign2]
  have hmod_congr : ∀ a b c : ℤ, a % 4 = b % 4 → (a * c) % 4 = (b * c) % 4 := fun a b c h => by
    rw [Int.mul_emod, h, ← Int.mul_emod]
  constructor
  · rintro ⟨ho1, ho2, hd1, hd2, hp⟩
    have hd1' := hd1_iff.mp hd1
    have hd2' := hd2_iff.mp hd2
    have h1 := hmod_congr _ _ ((if 0 < gCross z₁ z₂ then (1 : ℤ) else -1) * (((gCross z₁ z₂).natAbs / 2 ^ v₂ : ℕ) : ℤ)) (hm1_eq hd1')
    have h2 := hmod_congr _ _ ((if 0 < gCross z₁ z₂ then (1 : ℤ) else -1) * (((gCross z₁ z₂).natAbs / 2 ^ v₂ : ℕ) : ℤ)) (hm2_eq hd2')
    simp only [← mul_assoc] at h1 h2
    refine ⟨ho1, ho2, hd1', hd2', ?_⟩
    change ((_ * _ * _) % 4 = 1 ∧ (_ * _ * _) % 4 = 0) ∨ ((_ * _ * _) % 4 = 3 ∧ (_ * _ * _) % 4 = 2) at hp ⊢
    rwa [h1, h2] at hp
  · rintro ⟨ho1, ho2, hd1, hd2, hp⟩
    have hd1' := hd1_iff.mpr hd1
    have hd2' := hd2_iff.mpr hd2
    have h1 := hmod_congr _ _ ((if 0 < gCross z₁ z₂ then (1 : ℤ) else -1) * (((gCross z₁ z₂).natAbs / 2 ^ v₂ : ℕ) : ℤ)) (hm1_eq hd1)
    have h2 := hmod_congr _ _ ((if 0 < gCross z₁ z₂ then (1 : ℤ) else -1) * (((gCross z₁ z₂).natAbs / 2 ^ v₂ : ℕ) : ℤ)) (hm2_eq hd2)
    simp only [← mul_assoc] at h1 h2
    refine ⟨ho1, ho2, hd1', hd2', ?_⟩
    change ((_ * _ * _) % 4 = 1 ∧ (_ * _ * _) % 4 = 0) ∨ ((_ * _ * _) % 4 = 3 ∧ (_ * _ * _) % 4 = 2) at hp ⊢
    rwa [h1, h2]

/-- Exact count of solutions `(t₁, t₂) ∈ [0, 2^v)²` to `t₁ * a + t₂ * b ≡ c (mod 2^v)` when `b` is odd. -/
private lemma card_linear_mod_pow2_eq (v : ℕ) (a b c : ℤ) (hb_odd : ¬ (2 ∣ b.natAbs)) :
    ((Finset.range (2 ^ v) ×ˢ Finset.range (2 ^ v)).filter
      (fun tt => (2 ^ v : ℤ) ∣ ((tt.1 : ℤ) * a + (tt.2 : ℤ) * b - c))).card = 2 ^ v := by
  have hcop : Nat.Coprime b.natAbs (2 ^ v) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hb_odd).symm.pow_right _
  have hcopZ : IsCoprime b (2 ^ v : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by change Nat.gcd b.natAbs ((2 ^ v : ℤ).natAbs) = 1; simpa using hcop.gcd_eq_one)
  rcases hcopZ with ⟨invb, kb, hbez⟩
  trans (Finset.range (2 ^ v)).card
  swap
  · exact Finset.card_range (2 ^ v)
  symm
  refine Finset.card_bij (fun t₁ _ => (t₁, (((c - (t₁ : ℤ) * a) * invb) % (2 ^ v : ℤ)).toNat)) ?_ ?_ ?_
  · intro t₁ ht₁
    set y := ((c - (t₁ : ℤ) * a) * invb) % (2 ^ v : ℤ)
    have hy_nn : 0 ≤ y := Int.emod_nonneg _ (by positivity)
    have hy_lt : y.toNat < 2 ^ v := by
      have hlt := Int.emod_lt_of_pos ((c - (t₁ : ℤ) * a) * invb) (by positivity : (0 : ℤ) < (2 ^ v : ℤ))
      have hcast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      have hltZ : (y.toNat : ℤ) < ((2 ^ v : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast hltZ
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, Finset.mem_range.mpr hy_lt⟩, ?_⟩
    rw [Int.toNat_of_nonneg hy_nn]
    have hy_dvd : (2 ^ v : ℤ) ∣ (y - (c - (t₁ : ℤ) * a) * invb) := by
      dsimp only [y]; exact ⟨-(((c - (t₁ : ℤ) * a) * invb) / (2 ^ v : ℤ)), by
        have := Int.emod_add_mul_ediv ((c - (t₁ : ℤ) * a) * invb) (2 ^ v : ℤ); linarith⟩
    have hcomb := dvd_sub (dvd_mul_of_dvd_left hy_dvd b)
      (show (2 ^ v : ℤ) ∣ (2 ^ v : ℤ) * (kb * (c - (t₁ : ℤ) * a)) from dvd_mul_right _ _)
    convert hcomb using 1
    linear_combination (c - (t₁ : ℤ) * a) * hbez
  · intro t₁ _ t₂ _ heq; exact congrArg Prod.fst heq
  · intro tt htt
    rcases Finset.mem_filter.mp htt with ⟨httR, hdvd⟩
    rcases Finset.mem_product.mp httR with ⟨ht1, ht2⟩
    have ht2_lt : tt.2 < 2 ^ v := Finset.mem_range.mp ht2
    set y := ((c - (tt.1 : ℤ) * a) * invb) % (2 ^ v : ℤ)
    have hy_nn : 0 ≤ y := Int.emod_nonneg _ (by positivity)
    have hy_lt : y.toNat < 2 ^ v := by
      have hlt := Int.emod_lt_of_pos ((c - (tt.1 : ℤ) * a) * invb) (by positivity : (0 : ℤ) < (2 ^ v : ℤ))
      have hcast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      have hltZ : (y.toNat : ℤ) < ((2 ^ v : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast hltZ
    have hd_y : (2 ^ v : ℤ) ∣ ((tt.2 : ℤ) - y) := by
      have h1 := dvd_mul_of_dvd_right hdvd invb
      have h2 : (2 ^ v : ℤ) ∣ (y - (c - (tt.1 : ℤ) * a) * invb) := by
        dsimp only [y]; exact ⟨-(((c - (tt.1 : ℤ) * a) * invb) / (2 ^ v : ℤ)), by
          have := Int.emod_add_mul_ediv ((c - (tt.1 : ℤ) * a) * invb) (2 ^ v : ℤ); linarith⟩
      have h3 := dvd_sub (dvd_add h1 (show (2 ^ v : ℤ) ∣ (2 ^ v : ℤ) * (kb * (tt.2 : ℤ)) from dvd_mul_right _ _)) h2
      convert h3 using 1; linear_combination -(tt.2 : ℤ) * hbez
    have heq2 : y.toNat = tt.2 := by
      rcases hd_y with ⟨q, hq⟩
      have hcast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      have hdiff : (tt.2 : ℤ) - (y.toNat : ℤ) = (2 ^ v : ℤ) * q := by linarith
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hdiff; omega
    exact ⟨tt.1, ht1, Prod.ext rfl heq2⟩

/-- Any `w ∈ validWMod2 k (v₂ + 3)` matching `4^k * bb.i² mod M` forces `validB2 k z₁ z₂ bb.1 bb.2`. -/
private lemma validB2_of_mem_validWMod2 {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0)
    {bb w : ℕ × ℕ}
    (hw : w ∈ (validWMod2 k (padicValNat 2 (gCross z₁ z₂).natAbs + 3) z₁ z₂).filter (fun w =>
      ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % ((4 ^ k * 2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs + 3) : ℕ) : ℤ) =
        ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % ((4 ^ k * 2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs + 3) : ℕ) : ℤ) ∧
      ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % ((4 ^ k * 2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs + 3) : ℕ) : ℤ) =
        ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % ((4 ^ k * 2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs + 3) : ℕ) : ℤ))) :
    validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ) := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set Δ_odd := Δ.natAbs / 2 ^ v₂
  set r : ℕ := v₂ + 3
  set M : ℕ := 4 ^ k * 2 ^ r
  set s_Δ : ℤ := if 0 < Δ then 1 else -1
  set num1 : ℤ := (4 ^ k : ℤ) * ((bb.2 : ℤ) ^ 2 * z₁.re - (bb.1 : ℤ) ^ 2 * z₂.re)
  set num2 : ℤ := (4 ^ k : ℤ) * ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)
  obtain ⟨h2dvd, hodd_Δodd⟩ := pow_padicValNat_two_dvd_and_odd (Int.natAbs_ne_zero.mpr hΔ)
  have hΔabs_eq : 2 ^ v₂ * Δ_odd = Δ.natAbs := Nat.mul_div_cancel' h2dvd
  have hM_eq_pow2 : M = 2 ^ (2 * k + r) := by
    dsimp only [M]; rw [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_add]
  have hΔ_sign : Δ = s_Δ * (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) := by
    have h1 : (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) = (Δ.natAbs : ℤ) := by exact_mod_cast hΔabs_eq
    by_cases hpos : 0 < Δ
    · dsimp only [s_Δ]; rw [if_pos hpos, one_mul, h1, Int.natAbs_of_nonneg hpos.le]
    · dsimp only [s_Δ]; rw [if_neg hpos]; have := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos); linarith
  have h84k_dvd_M : (8 * (4 ^ k : ℤ)) ∣ (M : ℤ) := by
    rw [hM_eq_pow2, show 2 * k + r = (2 * k + 3) + v₂ by omega, pow_add]
    refine ⟨(2 ^ v₂ : ℤ), ?_⟩; rw [pow_add, pow_mul]; norm_num; ring
  have h2v_dvd_M : (2 ^ v₂ : ℤ) ∣ (M : ℤ) := by
    rw [hM_eq_pow2]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : v₂ ≤ 2 * k + r)
  have hsq_mod4 : (s_Δ * (Δ_odd : ℤ)) ^ 2 % 4 = 1 := by
    have hs2 : s_Δ ^ 2 = 1 := by dsimp only [s_Δ]; split_ifs <;> norm_num
    have hodd' : Odd Δ_odd := hodd_Δodd
    rcases hodd' with ⟨t, ht⟩
    rw [mul_pow, hs2, one_mul, ht]; push_cast
    have : (2 * (t : ℤ) + 1) ^ 2 = 1 + 4 * ((t : ℤ) * (t : ℤ) + (t : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_left]; norm_num
  rcases Finset.mem_filter.mp hw with ⟨hwW, heq1, heq2⟩
  rcases Finset.mem_filter.mp hwW with ⟨_, hprim_w, him1_8, him2_8⟩
  have hodd_b : ∀ (b : ℕ) (y : ℤ), ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (M : ℤ) = y % (M : ℤ) →
      y % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) → Odd (b : ℤ).natAbs := by
    intro b y hme hy8
    have h1 : ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
      rw [← Int.emod_emod_of_dvd _ h84k_dvd_M, hme, Int.emod_emod_of_dvd _ h84k_dvd_M, hy8]
    have h4posZ : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
    rw [show (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) * 8 by ring, Int.mul_emod_mul_of_pos _ _ h4posZ] at h1
    have hb2_mod8 : ((b : ℤ) ^ 2) % 8 = 1 := mul_left_cancel₀ h4posZ.ne' (by linarith)
    rw [Int.natAbs_natCast, Nat.odd_iff]
    by_contra hev
    have h2 : 2 ∣ b := by omega
    rcases h2 with ⟨t, rfl⟩
    have : ((2 * t : ℕ) : ℤ) ^ 2 = 4 * (t : ℤ) ^ 2 := by push_cast; ring
    rw [this] at hb2_mod8; omega
  have hodd1 := hodd_b bb.1 _ heq1 him1_8
  have hodd2 := hodd_b bb.2 _ heq2 him2_8
  have hd1w : (M : ℤ) ∣ (((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← heq1, sub_self, Int.zero_emod])
  have hd2w : (M : ℤ) ∣ (((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← heq2, sub_self, Int.zero_emod])
  have hΔ1 : (M : ℤ) ∣ (Δ * (w.1 : ℤ) - num1) := by
    have := dvd_sub (dvd_mul_of_dvd_right hd2w z₁.re) (dvd_mul_of_dvd_right hd1w z₂.re)
    convert this using 1; dsimp only [Δ, gCross, num1]; ring
  have hΔ2 : (M : ℤ) ∣ (Δ * (w.2 : ℤ) - num2) := by
    have := dvd_sub (dvd_mul_of_dvd_right hd1w z₂.im) (dvd_mul_of_dvd_right hd2w z₁.im)
    convert this using 1; dsimp only [Δ, gCross, num2]; ring
  have h2v_Δ : (2 ^ v₂ : ℤ) ∣ Δ := ⟨s_Δ * (Δ_odd : ℤ), by rw [hΔ_sign]; ring⟩
  have hd1 : (2 ^ v₂ : ℤ) ∣ num1 := by
    have := dvd_sub (dvd_mul_of_dvd_left h2v_Δ (w.1 : ℤ)) (dvd_trans h2v_dvd_M hΔ1)
    convert this using 1; ring
  have hd2 : (2 ^ v₂ : ℤ) ∣ num2 := by
    have := dvd_sub (dvd_mul_of_dvd_left h2v_Δ (w.2 : ℤ)) (dvd_trans h2v_dvd_M hΔ2)
    convert this using 1; ring
  have h4_eq : ∀ (x : ℤ) (wu : ℕ), (M : ℤ) ∣ (Δ * (wu : ℤ) - x) → (2 ^ v₂ : ℤ) ∣ x →
      ((x / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = ((wu % 4 : ℕ) : ℤ) := by
    intro x wu hMx h2x
    have h4v : (2 ^ v₂ : ℤ) * 4 ∣ (M : ℤ) := by
      have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (8 * (4 ^ k : ℤ)) := by
        dsimp only [M, r]; rw [pow_add]; push_cast; ring
      rw [hMc]; exact ⟨2 * (4 ^ k : ℤ), by ring⟩
    have h1 := dvd_trans h4v hMx
    have h2 : (4 : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * (wu : ℤ) - x / (2 ^ v₂ : ℤ)) := by
      rcases h1 with ⟨c, hc⟩; refine ⟨c, ?_⟩
      apply Int.eq_of_mul_eq_mul_left (by positivity : (2 ^ v₂ : ℤ) ≠ 0)
      have hx := Int.mul_ediv_cancel' h2x
      rw [hΔ_sign] at hc; linear_combination hc - hx
    have h3 := dvd_sub (dvd_mul_of_dvd_left h2 (s_Δ * (Δ_odd : ℤ)))
      (dvd_mul_of_dvd_left (show (4 : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) ^ 2 - 1) by
        have := Int.emod_add_mul_ediv ((s_Δ * (Δ_odd : ℤ)) ^ 2) 4
        rw [hsq_mod4] at this; exact ⟨(s_Δ * (Δ_odd : ℤ)) ^ 2 / 4, by linarith⟩) (wu : ℤ))
    have h4 : (4 : ℤ) ∣ ((wu : ℤ) - (x / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) := by
      convert h3 using 1; ring
    rcases h4 with ⟨c, hc⟩; omega
  refine ⟨hodd1, hodd2, hd1, hd2, ?_⟩
  change (((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 1 ∧ ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 0) ∨
    (((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 3 ∧ ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 2)
  rw [h4_eq num1 w.1 hΔ1 hd1, h4_eq num2 w.2 hΔ2 hd2]
  rcases hprim_w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Fiber count of `validWMod2 k (v₂ + 3)` over a fixed pair `(b₁, b₂) ∈ [0, 2^(v₂+3))²`:
equals `2^v₂` when `validB2 k z₁ z₂ b₁ b₂` holds, and `0` otherwise. -/
private lemma card_validWMod2_fiber_eq {k : ℕ} {z₁ z₂ : GaussianInt}
    (hz₁_prim : IsPrimitive z₁) (hΔ : gCross z₁ z₂ ≠ 0) (bb : ℕ × ℕ) :
    let v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
    let r := v₂ + 3
    let M := 4 ^ k * 2 ^ r
    ((validWMod2 k r z₁ z₂).filter (fun w =>
      ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
      ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card =
    if validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ) then 2 ^ v₂ else 0 := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set Δ_odd := Δ.natAbs / 2 ^ v₂
  set r : ℕ := v₂ + 3
  set R : ℕ := 2 ^ r
  set M : ℕ := 4 ^ k * R
  dsimp only
  change ((validWMod2 k r z₁ z₂).filter (fun w =>
    ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
    ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card =
    if validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ) then 2 ^ v₂ else 0
  have h2v_pos : 0 < 2 ^ v₂ := by positivity
  obtain ⟨h2dvd, hodd_Δodd⟩ := pow_padicValNat_two_dvd_and_odd (Int.natAbs_ne_zero.mpr hΔ)
  have hΔabs_eq : 2 ^ v₂ * Δ_odd = Δ.natAbs := Nat.mul_div_cancel' h2dvd
  have hM_eq_pow2 : M = 2 ^ (2 * k + r) := by
    dsimp only [M, R]
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [h4, ← pow_add]
  set s_Δ : ℤ := if 0 < Δ then 1 else -1
  have hΔ_sign : Δ = s_Δ * (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) := by
    have h1 : (2 ^ v₂ : ℤ) * (Δ_odd : ℤ) = (Δ.natAbs : ℤ) := by exact_mod_cast hΔabs_eq
    by_cases hpos : 0 < Δ
    · dsimp only [s_Δ]; rw [if_pos hpos, one_mul, h1, Int.natAbs_of_nonneg hpos.le]
    · dsimp only [s_Δ]; rw [if_neg hpos]; have := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos); linarith
  set Wset := validWMod2 k r z₁ z₂
  set Fw := Wset.filter (fun w =>
    ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
    ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))
  set num1 : ℤ := (4 ^ k : ℤ) * ((bb.2 : ℤ) ^ 2 * z₁.re - (bb.1 : ℤ) ^ 2 * z₂.re)
  set num2 : ℤ := (4 ^ k : ℤ) * ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)
  have h84k_dvd_M : (8 * (4 ^ k : ℤ)) ∣ (M : ℤ) := by
    rw [hM_eq_pow2]
    have : 2 * k + r = (2 * k + 3) + v₂ := by omega
    rw [this, pow_add]; refine ⟨(2 ^ v₂ : ℤ), ?_⟩
    rw [pow_add, pow_mul]; norm_num; ring
  have h2v_dvd_M : (2 ^ v₂ : ℤ) ∣ (M : ℤ) := by
    rw [hM_eq_pow2]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : v₂ ≤ 2 * k + r)
  have hsq_mod4 : (s_Δ * (Δ_odd : ℤ)) ^ 2 % 4 = 1 := by
    have hs2 : s_Δ ^ 2 = 1 := by dsimp only [s_Δ]; split_ifs <;> norm_num
    have hodd' : Odd Δ_odd := hodd_Δodd
    rcases hodd' with ⟨t, ht⟩
    rw [mul_pow, hs2, one_mul, ht]; push_cast
    have : (2 * (t : ℤ) + 1) ^ 2 = 1 + 4 * ((t : ℤ) * (t : ℤ) + (t : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_left]; norm_num
  by_cases hval : validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ)
  · rw [if_pos hval]
    rcases hval with ⟨hodd1, hodd2, hd1, hd2, hprim4⟩
    have hz1_odd : ¬ (2 ∣ z₁.re.natAbs ∧ 2 ∣ z₁.im.natAbs) := by
      rintro ⟨h1, h2⟩
      have : 2 ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd h1 h2
      rw [hz₁_prim] at this; omega
    set Q : ℕ := 8 * 4 ^ k
    have hQ_eq : M = 2 ^ v₂ * Q := by
      dsimp only [M, R, r, Q]; rw [pow_add]; norm_num; ring
    have hQ_pos : 0 < Q := by positivity
    have hcop_Q : Nat.Coprime Δ_odd Q := by
      have : Q = 2 ^ (2 * k + 3) := by dsimp only [Q]; rw [pow_add, pow_mul]; norm_num; ring
      rw [this]
      have hodd' : Odd Δ_odd := hodd_Δodd
      exact Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        rcases hodd' with ⟨t, ht⟩; rcases h2 with ⟨s, hs⟩; omega).symm
    let invOdd : ℤ := s_Δ * Nat.gcdA Δ_odd Q
    have hinv_spec : (Q : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * invOdd - 1) := by
      have hbez : (Δ_odd : ℤ) * Nat.gcdA Δ_odd Q + (Q : ℤ) * Nat.gcdB Δ_odd Q = 1 := by
        have h := Nat.gcd_eq_gcd_ab Δ_odd Q
        rw [hcop_Q.gcd_eq_one, Nat.cast_one] at h; exact h.symm
      have hs2 : s_Δ * s_Δ = 1 := by dsimp only [s_Δ]; split_ifs <;> norm_num
      refine ⟨-(Nat.gcdB Δ_odd Q), ?_⟩
      dsimp only [invOdd]
      linear_combination (Nat.gcdA Δ_odd Q * (Δ_odd : ℤ)) * hs2 + hbez
    set u1Z : ℤ := ((num1 / (2 ^ v₂ : ℤ)) * invOdd) % (Q : ℤ)
    set u2Z : ℤ := ((num2 / (2 ^ v₂ : ℤ)) * invOdd) % (Q : ℤ)
    have h4_dvd_Q : (4 : ℤ) ∣ (Q : ℤ) := ⟨2 * (4 ^ k : ℤ), by dsimp only [Q]; push_cast; ring⟩
    have hinv_mod4 : invOdd % 4 = (s_Δ * (Δ_odd : ℤ)) % 4 := by
      have h1 : (4 : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * invOdd - 1) := dvd_trans h4_dvd_Q hinv_spec
      have h2 : (4 : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) ^ 2 - 1) := by
        have := Int.emod_add_mul_ediv ((s_Δ * (Δ_odd : ℤ)) ^ 2) 4
        rw [hsq_mod4] at this; exact ⟨(s_Δ * (Δ_odd : ℤ)) ^ 2 / 4, by linarith⟩
      have h3 : (4 : ℤ) ∣ (s_Δ * (Δ_odd : ℤ)) * (invOdd - s_Δ * (Δ_odd : ℤ)) := by
        convert dvd_sub h1 h2 using 1; ring
      have h4 : (4 : ℤ) ∣ (s_Δ * (Δ_odd : ℤ)) ^ 2 * (invOdd - s_Δ * (Δ_odd : ℤ)) := by
        convert dvd_mul_of_dvd_right h3 (s_Δ * (Δ_odd : ℤ)) using 1; ring
      have h5 : (4 : ℤ) ∣ (invOdd - s_Δ * (Δ_odd : ℤ)) := by
        have h6 := dvd_sub h4 (dvd_mul_of_dvd_left h2 (invOdd - s_Δ * (Δ_odd : ℤ)))
        convert h6 using 1; ring
      rcases h5 with ⟨c, hc⟩; omega
    have hu1_m4 : u1Z % 4 = ((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 := by
      dsimp only [u1Z]
      rw [Int.emod_emod_of_dvd _ h4_dvd_Q, Int.mul_emod, hinv_mod4, ← Int.mul_emod, mul_assoc]
    have hu2_m4 : u2Z % 4 = ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 := by
      dsimp only [u2Z]
      rw [Int.emod_emod_of_dvd _ h4_dvd_Q, Int.mul_emod, hinv_mod4, ← Int.mul_emod, mul_assoc]
    have hΔ_u1 : (M : ℤ) ∣ (Δ * u1Z - num1) := by
      have h1 : (Q : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * u1Z - num1 / (2 ^ v₂ : ℤ)) := by
        have ha : (Q : ℤ) ∣ (u1Z - (num1 / (2 ^ v₂ : ℤ)) * invOdd) := by
          dsimp only [u1Z]; exact ⟨-(((num1 / (2 ^ v₂ : ℤ)) * invOdd) / (Q : ℤ)), by
            have := Int.emod_add_mul_ediv ((num1 / (2 ^ v₂ : ℤ)) * invOdd) (Q : ℤ); linarith⟩
        have hb := dvd_add (dvd_mul_of_dvd_right ha (s_Δ * (Δ_odd : ℤ)))
          (dvd_mul_of_dvd_right hinv_spec (num1 / (2 ^ v₂ : ℤ)))
        convert hb using 1; ring
      rcases h1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
      have hd1' : (2 ^ v₂ : ℤ) * (num1 / (2 ^ v₂ : ℤ)) = num1 := Int.mul_ediv_cancel' hd1
      rw [hMc, hΔ_sign]; linear_combination (2 ^ v₂ : ℤ) * hc + hd1'
    have hΔ_u2 : (M : ℤ) ∣ (Δ * u2Z - num2) := by
      have h1 : (Q : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * u2Z - num2 / (2 ^ v₂ : ℤ)) := by
        have ha : (Q : ℤ) ∣ (u2Z - (num2 / (2 ^ v₂ : ℤ)) * invOdd) := by
          dsimp only [u2Z]; exact ⟨-(((num2 / (2 ^ v₂ : ℤ)) * invOdd) / (Q : ℤ)), by
            have := Int.emod_add_mul_ediv ((num2 / (2 ^ v₂ : ℤ)) * invOdd) (Q : ℤ); linarith⟩
        have hb := dvd_add (dvd_mul_of_dvd_right ha (s_Δ * (Δ_odd : ℤ)))
          (dvd_mul_of_dvd_right hinv_spec (num2 / (2 ^ v₂ : ℤ)))
        convert hb using 1; ring
      rcases h1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
      have hd2' : (2 ^ v₂ : ℤ) * (num2 / (2 ^ v₂ : ℤ)) = num2 := Int.mul_ediv_cancel' hd2
      rw [hMc, hΔ_sign]; linear_combination (2 ^ v₂ : ℤ) * hc + hd2'
    have hu1_nn : 0 ≤ u1Z := Int.emod_nonneg _ (by omega)
    have hu2_nn : 0 ≤ u2Z := Int.emod_nonneg _ (by omega)
    have hu1_lt : u1Z.toNat < Q := by have := Int.emod_lt_of_pos ((num1 / (2 ^ v₂ : ℤ)) * invOdd) (by omega : (0 : ℤ) < (Q : ℤ)); omega
    have hu2_lt : u2Z.toNat < Q := by have := Int.emod_lt_of_pos ((num2 / (2 ^ v₂ : ℤ)) * invOdd) (by omega : (0 : ℤ) < (Q : ℤ)); omega
    have hQ_im1 : (Q : ℤ) ∣ ((u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) := by
      have h1 : (M : ℤ) ∣ (Δ * ((u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2)) := by
        have hc := dvd_add (dvd_mul_of_dvd_right hΔ_u1 z₁.im) (dvd_mul_of_dvd_right hΔ_u2 z₁.re)
        convert hc using 1; dsimp only [num1, num2, Δ, gCross]; ring
      have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
      rw [hMc, hΔ_sign] at h1
      have h2 : (Q : ℤ) ∣ ((s_Δ * (Δ_odd : ℤ)) * ((u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2)) := by
        rcases h1 with ⟨c, hc⟩; refine ⟨c, ?_⟩
        apply Int.eq_of_mul_eq_mul_left (by positivity : (2 ^ v₂ : ℤ) ≠ 0); linarith
      have h3 := dvd_sub (dvd_mul_of_dvd_right h2 invOdd)
        (dvd_mul_of_dvd_left hinv_spec ((u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2))
      convert h3 using 1; ring
    have hauto_z2 : ∀ t₁ t₂ : ℤ,
        (M : ℤ) ∣ (((u1Z + (Q : ℤ) * t₁) * z₁.im + (u2Z + (Q : ℤ) * t₂) * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) →
        (M : ℤ) ∣ (((u1Z + (Q : ℤ) * t₁) * z₂.im + (u2Z + (Q : ℤ) * t₂) * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) := by
      intro t₁ t₂ h1
      set w1 := u1Z + (Q : ℤ) * t₁
      set w2 := u2Z + (Q : ℤ) * t₂
      have hΔw1 : (M : ℤ) ∣ (Δ * w1 - num1) := by
        have hΔQ : (M : ℤ) ∣ (Δ * (Q : ℤ) * t₁) := by
          have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
          rw [hMc, hΔ_sign]; exact ⟨s_Δ * (Δ_odd : ℤ) * t₁, by ring⟩
        convert dvd_add hΔ_u1 hΔQ using 1; dsimp only [w1]; ring
      have hΔw2 : (M : ℤ) ∣ (Δ * w2 - num2) := by
        have hΔQ : (M : ℤ) ∣ (Δ * (Q : ℤ) * t₂) := by
          have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
          rw [hMc, hΔ_sign]; exact ⟨s_Δ * (Δ_odd : ℤ) * t₂, by ring⟩
        convert dvd_add hΔ_u2 hΔQ using 1; dsimp only [w2]; ring
      have hid_re : z₁.re * ((w1 * z₂.im + w2 * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) =
          z₂.re * ((w1 * z₁.im + w2 * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) + (Δ * w1 - num1) := by
        dsimp only [Δ, gCross, num1]; ring
      have hid_im : z₁.im * ((w1 * z₂.im + w2 * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) =
          z₂.im * ((w1 * z₁.im + w2 * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) - (Δ * w2 - num2) := by
        dsimp only [Δ, gCross, num2]; ring
      have hd_re : (M : ℤ) ∣ z₁.re * ((w1 * z₂.im + w2 * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) := by
        rw [hid_re]; exact dvd_add (dvd_mul_of_dvd_right h1 _) hΔw1
      have hd_im : (M : ℤ) ∣ z₁.im * ((w1 * z₂.im + w2 * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) := by
        rw [hid_im]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) hΔw2
      have hcop_M : ∀ c : ℤ, ¬ (2 ∣ c.natAbs) → IsCoprime c (M : ℤ) := by
        intro c hc
        rw [Int.isCoprime_iff_gcd_eq_one]
        have hcopN : Nat.Coprime c.natAbs M := by
          rw [hM_eq_pow2]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc).symm.pow_right _
        exact hcopN.gcd_eq_one
      by_cases hre2 : 2 ∣ z₁.re.natAbs
      · have him2 : ¬ (2 ∣ z₁.im.natAbs) := fun h => hz1_odd ⟨hre2, h⟩
        exact (hcop_M z₁.im him2).symm.dvd_of_dvd_mul_left hd_im
      · exact (hcop_M z₁.re hre2).symm.dvd_of_dvd_mul_left hd_re
    set c1 : ℤ := -(((u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) / (Q : ℤ))
    have hc1_eq : (u1Z * z₁.im + u2Z * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2 = -(Q : ℤ) * c1 := by
      have := Int.mul_ediv_cancel' hQ_im1; dsimp only [c1]; linarith
    have hlin_iff : ∀ t₁ t₂ : ℤ,
        (M : ℤ) ∣ (((u1Z + (Q : ℤ) * t₁) * z₁.im + (u2Z + (Q : ℤ) * t₂) * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) ↔
        (2 ^ v₂ : ℤ) ∣ (t₁ * z₁.im + t₂ * z₁.re - c1) := by
      intro t₁ t₂
      have hMc : (M : ℤ) = (Q : ℤ) * (2 ^ v₂ : ℤ) := by have := hQ_eq; exact_mod_cast (by linarith : M = Q * 2 ^ v₂)
      have hrew : ((u1Z + (Q : ℤ) * t₁) * z₁.im + (u2Z + (Q : ℤ) * t₂) * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2 =
          (Q : ℤ) * (t₁ * z₁.im + t₂ * z₁.re - c1) := by
        linear_combination hc1_eq
      rw [hMc, hrew]; exact mul_dvd_mul_iff_left (by omega : (Q : ℤ) ≠ 0)
    have hFw_modQ : ∀ w ∈ Fw, (Q : ℤ) ∣ ((w.1 : ℤ) - u1Z) ∧ (Q : ℤ) ∣ ((w.2 : ℤ) - u2Z) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, heq1, heq2⟩
      have hd1w : (M : ℤ) ∣ (((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) - (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← heq1, sub_self, Int.zero_emod])
      have hd2w : (M : ℤ) ∣ (((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) - (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← heq2, sub_self, Int.zero_emod])
      have hΔ1 : (M : ℤ) ∣ (Δ * (w.1 : ℤ) - num1) := by
        have := dvd_sub (dvd_mul_of_dvd_right hd2w z₁.re) (dvd_mul_of_dvd_right hd1w z₂.re)
        convert this using 1; dsimp only [Δ, gCross, num1]; ring
      have hΔ2 : (M : ℤ) ∣ (Δ * (w.2 : ℤ) - num2) := by
        have := dvd_sub (dvd_mul_of_dvd_right hd1w z₂.im) (dvd_mul_of_dvd_right hd2w z₁.im)
        convert this using 1; dsimp only [Δ, gCross, num2]; ring
      have hcancel : ∀ x y : ℤ, (M : ℤ) ∣ (Δ * x - Δ * y) → (Q : ℤ) ∣ (x - y) := by
        intro x y hxy
        have hMc : (M : ℤ) = (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hQ_eq
        rw [hMc, show Δ * x - Δ * y = (2 ^ v₂ : ℤ) * ((s_Δ * (Δ_odd : ℤ)) * (x - y)) by rw [hΔ_sign]; ring] at hxy
        have h2 := (mul_dvd_mul_iff_left (by positivity : (2 ^ v₂ : ℤ) ≠ 0)).mp hxy
        have h3 := dvd_sub (dvd_mul_of_dvd_right h2 invOdd) (dvd_mul_of_dvd_left hinv_spec (x - y))
        convert h3 using 1; ring
      exact ⟨hcancel _ _ (by convert dvd_sub hΔ1 hΔ_u1 using 1; ring),
             hcancel _ _ (by convert dvd_sub hΔ2 hΔ_u2 using 1; ring)⟩
    set Tsol := (Finset.range (2 ^ v₂) ×ˢ Finset.range (2 ^ v₂)).filter
      (fun tt => (2 ^ v₂ : ℤ) ∣ ((tt.1 : ℤ) * z₁.im + (tt.2 : ℤ) * z₁.re - c1))
    have hFw_eq_Tsol : Fw.card = Tsol.card := by
      symm
      refine Finset.card_bij (fun tt _ => (u1Z.toNat + Q * tt.1, u2Z.toNat + Q * tt.2)) ?_ ?_ ?_
      · intro tt htt
        rcases Finset.mem_filter.mp htt with ⟨httR, hlin⟩
        rcases Finset.mem_product.mp httR with ⟨ht1, ht2⟩
        have ht1_lt : tt.1 < 2 ^ v₂ := Finset.mem_range.mp ht1
        have ht2_lt : tt.2 < 2 ^ v₂ := Finset.mem_range.mp ht2
        have hw1_cast : ((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) = u1Z + (Q : ℤ) * (tt.1 : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hu1_nn]
        have hw2_cast : ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) = u2Z + (Q : ℤ) * (tt.2 : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hu2_nn]
        have hM1 := (hlin_iff (tt.1 : ℤ) (tt.2 : ℤ)).mpr hlin
        have hM2 := hauto_z2 (tt.1 : ℤ) (tt.2 : ℤ) hM1
        rw [← hw1_cast, ← hw2_cast] at hM1 hM2
        have heq1 : ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) =
            (((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₁.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₁.re) % (M : ℤ) := by
          rcases hM1 with ⟨q, hq⟩
          have : ((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₁.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₁.re =
              (4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2 + (M : ℤ) * q := by linarith
          rw [this, Int.add_mul_emod_self_left]
        have heq2 : ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) =
            (((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₂.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₂.re) % (M : ℤ) := by
          rcases hM2 with ⟨q, hq⟩
          have : ((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₂.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₂.re =
              (4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2 + (M : ℤ) * q := by linarith
          rw [this, Int.add_mul_emod_self_left]
        have hprim_w : (((u1Z.toNat + Q * tt.1) % 4 = 1 ∧ (u2Z.toNat + Q * tt.2) % 4 = 0) ∨
            ((u1Z.toNat + Q * tt.1) % 4 = 3 ∧ (u2Z.toNat + Q * tt.2) % 4 = 2)) := by
          have h4Q : 4 ∣ Q := Int.natCast_dvd_natCast.mp h4_dvd_Q
          rcases h4Q with ⟨q4, hq4⟩
          have hm1 : (((u1Z.toNat + Q * tt.1) % 4 : ℕ) : ℤ) = u1Z % 4 := by
            rw [hq4, show u1Z.toNat + 4 * q4 * tt.1 = u1Z.toNat + 4 * (q4 * tt.1) by ring,
                Nat.add_mul_mod_self_left]
            have : (u1Z.toNat : ℤ) = u1Z := Int.toNat_of_nonneg hu1_nn
            omega
          have hm2 : (((u2Z.toNat + Q * tt.2) % 4 : ℕ) : ℤ) = u2Z % 4 := by
            rw [hq4, show u2Z.toNat + 4 * q4 * tt.2 = u2Z.toNat + 4 * (q4 * tt.2) by ring,
                Nat.add_mul_mod_self_left]
            have : (u2Z.toNat : ℤ) = u2Z := Int.toNat_of_nonneg hu2_nn
            omega
          rw [hu1_m4] at hm1; rw [hu2_m4] at hm2
          have hprim4' : (((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 1 ∧
              ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 0) ∨
              (((num1 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 3 ∧
              ((num2 / (2 ^ v₂ : ℤ)) * s_Δ * (Δ_odd : ℤ)) % 4 = 2) := hprim4
          rcases hprim4' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; omega
          · right; omega
        have hmod8_1 : (((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₁.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₁.re) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
          rw [← Int.emod_emod_of_dvd _ h84k_dvd_M, ← heq1, Int.emod_emod_of_dvd _ h84k_dvd_M]
          have h8 := odd_sq_emod_eight (by simpa using hodd1 : Odd bb.1)
          have h4posZ : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
          rw [show (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) * 8 by ring, Int.mul_emod_mul_of_pos _ _ h4posZ, h8, mul_one]
        have hmod8_2 : (((u1Z.toNat + Q * tt.1 : ℕ) : ℤ) * z₂.im + ((u2Z.toNat + Q * tt.2 : ℕ) : ℤ) * z₂.re) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
          rw [← Int.emod_emod_of_dvd _ h84k_dvd_M, ← heq2, Int.emod_emod_of_dvd _ h84k_dvd_M]
          have h8 := odd_sq_emod_eight (by simpa using hodd2 : Odd bb.2)
          have h4posZ : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
          rw [show (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) * 8 by ring, Int.mul_emod_mul_of_pos _ _ h4posZ, h8, mul_one]
        have hlt1M : u1Z.toNat + Q * tt.1 < M := by
          rw [hQ_eq]; calc u1Z.toNat + Q * tt.1 < Q + Q * tt.1 := Nat.add_lt_add_right hu1_lt _
            _ = Q * (tt.1 + 1) := by ring
            _ ≤ Q * 2 ^ v₂ := Nat.mul_le_mul_left Q ht1_lt
            _ = 2 ^ v₂ * Q := mul_comm _ _
        have hlt2M : u2Z.toNat + Q * tt.2 < M := by
          rw [hQ_eq]; calc u2Z.toNat + Q * tt.2 < Q + Q * tt.2 := Nat.add_lt_add_right hu2_lt _
            _ = Q * (tt.2 + 1) := by ring
            _ ≤ Q * 2 ^ v₂ := Nat.mul_le_mul_left Q ht2_lt
            _ = 2 ^ v₂ * Q := mul_comm _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hlt1M, Finset.mem_range.mpr hlt2M⟩,
          hprim_w, hmod8_1, hmod8_2⟩, heq1, heq2⟩
      · intro tt₁ _ tt₂ _ heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hQ_pos (by omega))
          (Nat.eq_of_mul_eq_mul_left hQ_pos (by omega))
      · intro w hw
        obtain ⟨hq1, hq2⟩ := hFw_modQ w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, heq1, heq2⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hwW).1 with ⟨hw1_lt, hw2_lt⟩
        have hw1_lt' : w.1 < 2 ^ v₂ * Q := by rw [← hQ_eq]; exact Finset.mem_range.mp hw1_lt
        have hw2_lt' : w.2 < 2 ^ v₂ * Q := by rw [← hQ_eq]; exact Finset.mem_range.mp hw2_lt
        rcases hq1 with ⟨t1Z, ht1Z⟩; rcases hq2 with ⟨t2Z, ht2Z⟩
        have hu1_ltZ : u1Z < (Q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hQ_pos)
        have hu2_ltZ : u2Z < (Q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hQ_pos)
        have h1_nn : 0 ≤ t1Z := by
          by_contra hlt; have hle : t1Z ≤ -1 := by omega
          have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)
          linarith
        have h2_nn : 0 ≤ t2Z := by
          by_contra hlt; have hle : t2Z ≤ -1 := by omega
          have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)
          linarith
        have ht1_lt : t1Z.toNat < 2 ^ v₂ := by
          by_contra hge
          have hgeN : 2 ^ v₂ ≤ t1Z.toNat := Nat.le_of_not_lt hge
          have hc : (t1Z.toNat : ℤ) = t1Z := Int.toNat_of_nonneg h1_nn
          have hle : (2 ^ v₂ : ℤ) ≤ t1Z := by
            have h1 : ((2 ^ v₂ : ℕ) : ℤ) ≤ (t1Z.toNat : ℤ) := by exact_mod_cast hgeN
            push_cast at h1; linarith
          have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)
          have hw1Z : (w.1 : ℤ) < (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hw1_lt'
          linarith
        have ht2_lt : t2Z.toNat < 2 ^ v₂ := by
          by_contra hge
          have hgeN : 2 ^ v₂ ≤ t2Z.toNat := Nat.le_of_not_lt hge
          have hc : (t2Z.toNat : ℤ) = t2Z := Int.toNat_of_nonneg h2_nn
          have hle : (2 ^ v₂ : ℤ) ≤ t2Z := by
            have h1 : ((2 ^ v₂ : ℕ) : ℤ) ≤ (t2Z.toNat : ℤ) := by exact_mod_cast hgeN
            push_cast at h1; linarith
          have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)
          have hw2Z : (w.2 : ℤ) < (2 ^ v₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hw2_lt'
          linarith
        have hw1_eq : u1Z.toNat + Q * t1Z.toNat = w.1 := by
          have hu : (u1Z.toNat : ℤ) = u1Z := Int.toNat_of_nonneg hu1_nn
          have ht : (t1Z.toNat : ℤ) = t1Z := Int.toNat_of_nonneg h1_nn
          have hZ : ((u1Z.toNat + Q * t1Z.toNat : ℕ) : ℤ) = (w.1 : ℤ) := by push_cast; rw [hu, ht]; linarith
          exact_mod_cast hZ
        have hw2_eq : u2Z.toNat + Q * t2Z.toNat = w.2 := by
          have hu : (u2Z.toNat : ℤ) = u2Z := Int.toNat_of_nonneg hu2_nn
          have ht : (t2Z.toNat : ℤ) = t2Z := Int.toNat_of_nonneg h2_nn
          have hZ : ((u2Z.toNat + Q * t2Z.toNat : ℕ) : ℤ) = (w.2 : ℤ) := by push_cast; rw [hu, ht]; linarith
          exact_mod_cast hZ
        have hlin : (2 ^ v₂ : ℤ) ∣ ((t1Z.toNat : ℤ) * z₁.im + (t2Z.toNat : ℤ) * z₁.re - c1) := by
          rw [← hlin_iff]
          have h1c : u1Z + (Q : ℤ) * (t1Z.toNat : ℤ) = (w.1 : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hw1_eq; push_cast at this; rwa [Int.toNat_of_nonneg hu1_nn] at this
          have h2c : u2Z + (Q : ℤ) * (t2Z.toNat : ℤ) = (w.2 : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hw2_eq; push_cast at this; rwa [Int.toNat_of_nonneg hu2_nn] at this
          rw [h1c, h2c]
          exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← heq1, sub_self, Int.zero_emod])
        exact ⟨(t1Z.toNat, t2Z.toNat), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr ht1_lt, Finset.mem_range.mpr ht2_lt⟩, hlin⟩, Prod.ext hw1_eq hw2_eq⟩
    rw [hFw_eq_Tsol]
    by_cases hre2 : 2 ∣ z₁.re.natAbs
    · have him2 : ¬ (2 ∣ z₁.im.natAbs) := fun h => hz1_odd ⟨hre2, h⟩
      have hswap : Tsol.card = ((Finset.range (2 ^ v₂) ×ˢ Finset.range (2 ^ v₂)).filter
          (fun tt => (2 ^ v₂ : ℤ) ∣ ((tt.1 : ℤ) * z₁.re + (tt.2 : ℤ) * z₁.im - c1))).card := by
        refine Finset.card_bij (fun tt _ => (tt.2, tt.1)) ?_ ?_ ?_
        · intro tt htt; rcases Finset.mem_filter.mp htt with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨ha, hb⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, ?_⟩
          convert h2 using 1; ring
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro tt htt; rcases Finset.mem_filter.mp htt with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨ha, hb⟩
          exact ⟨(tt.2, tt.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by convert h2 using 1; ring⟩, rfl⟩
      rw [hswap]; exact card_linear_mod_pow2_eq v₂ z₁.re z₁.im c1 him2
    · exact card_linear_mod_pow2_eq v₂ z₁.im z₁.re c1 hre2
  · rw [if_neg hval, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun w hw => hval (validB2_of_mem_validWMod2 (k := k) hΔ hw)

/-- Exact 2-adic double-count density identity via `twoAdic_local_counts_eq` and `card_validWMod2_scale`! -/
theorem card_validB2_range_eq {k : ℕ} {z₁ z₂ : GaussianInt}
    (hz₁_prim : IsPrimitive z₁) (hΔ : gCross z₁ z₂ ≠ 0) :
    let v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
    (((Finset.range (2 ^ (v₂ + 3)) ×ˢ Finset.range (2 ^ (v₂ + 3))).filter
        (fun bb : ℕ × ℕ => validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ))).card : ℝ) /
      ((2 ^ (v₂ + 3) : ℝ) ^ 2) =
    ((validWMod2 k 3 z₁ z₂).card : ℝ) / (4 * (2 ^ v₂ : ℝ)) := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set r : ℕ := v₂ + 3
  set R : ℕ := 2 ^ r
  set M : ℕ := 4 ^ k * R
  have hr3 : 3 ≤ r := by omega
  have h2v_pos : 0 < 2 ^ v₂ := by positivity
  set Wset := validWMod2 k r z₁ z₂
  set Bset := (Finset.range R ×ˢ Finset.range R).filter (fun bb : ℕ × ℕ => validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ))
  set Triples := (Wset ×ˢ (Finset.range R ×ˢ Finset.range R)).filter (fun t =>
    ((4 ^ k : ℤ) * (t.2.1 : ℤ) ^ 2) % (M : ℤ) = ((t.1.1 : ℤ) * z₁.im + (t.1.2 : ℤ) * z₁.re) % (M : ℤ) ∧
    ((4 ^ k : ℤ) * (t.2.2 : ℤ) ^ 2) % (M : ℤ) = ((t.1.1 : ℤ) * z₂.im + (t.1.2 : ℤ) * z₂.re) % (M : ℤ))
  have hcount_W : Triples.card = 16 * (2 ^ v₂) ^ 2 * (validWMod2 k 3 z₁ z₂).card := by
    have hfiber_W : ∀ w ∈ Wset,
        (((Finset.range R ×ˢ Finset.range R).filter (fun bb =>
          ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
          ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card) =
        sqCount2 k r ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) *
        sqCount2 k r ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) := by
      intro w hw
      have h1d : ∀ y : ℤ, y % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) →
          ((Finset.range R).filter (fun b : ℕ => ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (M : ℤ) = y % (M : ℤ))).card =
            sqCount2 k r y := by
        intro y hy
        unfold sqCount2; dsimp only [R]
        refine congrArg Finset.card ?_
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro _
        have hQk_dvd_M : (8 * (4 ^ k : ℤ)) ∣ (M : ℤ) := by
          have h8 : 8 ∣ R := by
            dsimp only [R, r]; rw [pow_add]; exact ⟨2 ^ v₂, by norm_num; ring⟩
          rcases h8 with ⟨q, hq⟩
          refine ⟨(q : ℤ), ?_⟩
          have : M = 8 * 4 ^ k * q := by dsimp only [M]; rw [hq]; ring
          exact_mod_cast this
        have h4_dvd_yM : (4 ^ k : ℤ) ∣ (y % (M : ℤ)) := by
          have h1 : (y % (M : ℤ)) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
            rw [Int.emod_emod_of_dvd y hQk_dvd_M, hy]
          have hdiv := Int.emod_add_mul_ediv (y % (M : ℤ)) (8 * (4 ^ k : ℤ))
          rw [h1] at hdiv
          refine ⟨1 + 8 * ((y % (M : ℤ)) / (8 * (4 ^ k : ℤ))), ?_⟩; linarith
        have hM_cast : (M : ℤ) = (4 ^ k : ℤ) * (R : ℤ) := by dsimp only [M]; push_cast; rfl
        have hmul_mod : ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % ((4 ^ k : ℤ) * (R : ℤ)) =
            (4 ^ k : ℤ) * (((b : ℤ) ^ 2) % (R : ℤ)) := Int.mul_emod_mul_of_pos _ _ (by positivity)
        have hc_nn : 0 ≤ (y % (M : ℤ)) / (4 ^ k : ℤ) :=
          Int.ediv_nonneg (Int.emod_nonneg y (by positivity)) (by positivity)
        have hc_lt : (y % (M : ℤ)) / (4 ^ k : ℤ) < (R : ℤ) := by
          have hlt := Int.emod_lt_of_pos y (by positivity : (0 : ℤ) < (M : ℤ))
          have hmul := Int.mul_ediv_cancel' h4_dvd_yM
          rw [hM_cast] at hlt
          exact lt_of_mul_lt_mul_left (hmul.trans_lt hlt) (by positivity)
        have hnat_c : (((y % (M : ℤ)) / (4 ^ k : ℤ)).toNat : ℤ) = (y % (M : ℤ)) / (4 ^ k : ℤ) :=
          Int.toNat_of_nonneg hc_nn
        have hc_mod : (((y % (M : ℤ)) / (4 ^ k : ℤ)).toNat) % R = (((y % (M : ℤ)) / (4 ^ k : ℤ)).toNat) :=
          Nat.mod_eq_of_lt (by omega)
        have hdiv' : (4 ^ k : ℤ) * ((y % (M : ℤ)) / (4 ^ k : ℤ)) = y % ((4 ^ k : ℤ) * (R : ℤ)) := by
          rw [← hM_cast]; exact Int.mul_ediv_cancel' h4_dvd_yM
        have hM2r : (M : ℤ) = (4 ^ k : ℤ) * (2 ^ r : ℤ) := by
          rw [hM_cast]; dsimp only [R]; push_cast; rfl
        have hnat_c' : (((y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ)).toNat : ℤ) =
            (y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ) := by
          rw [← hM2r]; exact hnat_c
        have hc_mod' : (((y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ)).toNat) % (2 ^ r) =
            (((y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ)).toNat) := by
          rw [← hM2r]; exact hc_mod
        rw [hM_cast, hmul_mod, ← hdiv']
        have h4ne : (4 ^ k : ℤ) ≠ 0 := by positivity
        dsimp only [R]
        constructor
        · intro h
          have h2 := mul_left_cancel₀ h4ne h
          rw [hM2r, ← hnat_c'] at h2
          rw [hc_mod']
          have hb_eq : (((b * b) % (2 ^ r) : ℕ) : ℤ) = ((b : ℤ) ^ 2) % ((2 ^ r : ℕ) : ℤ) := by push_cast; rw [sq]
          have hcast : (((b * b) % (2 ^ r) : ℕ) : ℤ) =
              (((y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ)).toNat : ℤ) :=
            hb_eq.trans (by simpa using h2)
          have hcastN : (b * b) % (2 ^ r) = ((y % ((4 ^ k : ℤ) * (2 ^ r : ℤ))) / (4 ^ k : ℤ)).toNat := by
            exact_mod_cast hcast
          simpa [Nat.cast_mul, Nat.cast_pow] using hcastN
        · intro h
          rw [hc_mod'] at h
          have hb_eq : (((b * b) % (2 ^ r) : ℕ) : ℤ) = ((b : ℤ) ^ 2) % ((2 ^ r : ℕ) : ℤ) := by push_cast; rw [sq]
          have h2 : ((b : ℤ) ^ 2) % ((2 ^ r : ℕ) : ℤ) = (y % (M : ℤ)) / (4 ^ k : ℤ) := by
            rw [← hb_eq, h, hM2r]; exact hnat_c'
          rw [h2]
      have hprod : ((Finset.range R ×ˢ Finset.range R).filter (fun bb : ℕ × ℕ =>
          ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
          ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))) =
          ((Finset.range R).filter (fun b : ℕ => ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ))) ×ˢ
          ((Finset.range R).filter (fun b : ℕ => ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))) := by
        ext ⟨b₁, b₂⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
      rw [hprod, Finset.card_product]
      have hw' := (Finset.mem_filter.mp hw).2
      rw [h1d _ hw'.2.1, h1d _ hw'.2.2]
    have hsum_T : Triples.card = ∑ w ∈ Wset,
        (((Finset.range R ×ˢ Finset.range R).filter (fun bb =>
          ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
          ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum_T, Finset.sum_congr rfl hfiber_W, (twoAdic_local_counts_eq k r hr3 z₁ z₂).2,
        card_validWMod2_scale k r hr3 z₁ z₂]
    have hsub : r - 3 = v₂ := by omega
    rw [hsub]; ring
  have hcount_B : Triples.card = 2 ^ v₂ * Bset.card := by
    have hsum_T : Triples.card = ∑ bb ∈ Finset.range R ×ˢ Finset.range R,
        (Wset.filter (fun w =>
          ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
          ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun bb _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hfb : ∀ bb ∈ Finset.range R ×ˢ Finset.range R,
        (Wset.filter (fun w =>
          ((4 ^ k : ℤ) * (bb.1 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (M : ℤ) ∧
          ((4 ^ k : ℤ) * (bb.2 : ℤ) ^ 2) % (M : ℤ) = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (M : ℤ))).card =
        if validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ) then 2 ^ v₂ else 0 := fun bb _ =>
      card_validWMod2_fiber_eq (k := k) hz₁_prim hΔ bb
    rw [hsum_T, Finset.sum_congr rfl hfb, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnat_eq : 2 ^ v₂ * Bset.card = 16 * (2 ^ v₂) ^ 2 * (validWMod2 k 3 z₁ z₂).card :=
    hcount_B.symm.trans hcount_W
  have hB_eq : Bset.card = 16 * 2 ^ v₂ * (validWMod2 k 3 z₁ z₂).card :=
    Nat.eq_of_mul_eq_mul_left h2v_pos (by linarith : 2 ^ v₂ * Bset.card = 2 ^ v₂ * (16 * 2 ^ v₂ * (validWMod2 k 3 z₁ z₂).card))
  have hR_eq : (2 ^ (v₂ + 3) : ℝ) ^ 2 = 64 * (2 ^ v₂ : ℝ) ^ 2 := by rw [pow_add]; ring
  dsimp only
  change (Bset.card : ℝ) / ((2 ^ (v₂ + 3) : ℝ) ^ 2) = ((validWMod2 k 3 z₁ z₂).card : ℝ) / (4 * (2 ^ v₂ : ℝ))
  rw [hB_eq]
  push_cast
  have h2ne : (2 ^ v₂ : ℝ) ≠ 0 := by positivity
  rw [hR_eq]; field_simp [h2ne]; ring

/-- Exact 2-adic sheared sublattice list `latList2 k z₁ z₂`:
- If `v₂ ≤ 2 * k + 3`: unsheared cosets mod `2 ^ (v₂ + 2)` (at most `1024 * 16^k`).
- If `2 * k + 4 ≤ v₂`: sheared sublattices `b₁ = 1 + 2 n₁`, `b₂ = u b₁ + 2^(v₂ - 2k + 1) n₂`
  for valid `u ∈ [0, 2^(v₂ - 2k + 1))` (at most `8` sublattices!). -/
noncomputable def latList2 (k : ℕ) (z₁ z₂ : GaussianInt) : List SignedShearedLat :=
  let v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
  if _hsmall : v₂ ≤ 2 * k + 3 then
    let M₂ := 2 ^ (v₂ + 2)
    ((Finset.range M₂ ×ˢ Finset.range M₂).filter (fun bb : ℕ × ℕ =>
      validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ))).toList.map fun bb =>
      { sgn := 1, u₀ := (bb.1 : ℤ), v₀ := (bb.2 : ℤ), a₁₁ := M₂, μ := 0, q := 1, E := 1, g := 1,
        ha₁₁ := Nat.one_le_pow _ 2 (by norm_num), hq := le_rfl, hE := le_rfl, hg := le_rfl }
  else
    let s := v₂ - 2 * k
    ((Finset.range (2 ^ (s + 1))).filter (fun u : ℕ =>
      validB2 k z₁ z₂ 1 (u : ℤ))).toList.map fun (u : ℕ) =>
      { sgn := 1, u₀ := 1, v₀ := (u : ℤ), a₁₁ := 2, μ := (u : ℤ), q := 2 ^ s, E := 1, g := 1,
        ha₁₁ := by norm_num, hq := Nat.one_le_pow _ 2 (by norm_num), hE := le_rfl, hg := le_rfl }

/-- Master 2-adic sheared sublattice decomposition theorem. -/
theorem latList2_spec {k : ℕ} {z₁ z₂ : GaussianInt}
    (hz₁_prim : IsPrimitive z₁) (hz₁_odd : Odd z₁.norm) (hz₂_odd : Odd z₂.norm)
    (hΔ : gCross z₁ z₂ ≠ 0) :
    let v₂ := padicValNat 2 (gCross z₁ z₂).natAbs
    let L := latList2 k z₁ z₂
    L.length ≤ 1024 * 16 ^ k ∧
    (∀ b₁ b₂ : ℤ, (if validB2 k z₁ z₂ b₁ b₂ then (1 : ℝ) else 0) =
      (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum) ∧
    (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
      ((validWMod2 k 3 z₁ z₂).card : ℝ) / (4 * (2 ^ v₂ : ℝ)) ∧
    (∀ Λ ∈ L,
      (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧ Λ.E = 1 ∧ Λ.g = 1 ∧
      Λ.a₂₂ ∣ 2 ^ (v₂ + 3) ∧
      Λ.a₂₂ ≤ 32 * 4 ^ k * 2 ^ v₂ ∧
      2 ^ v₂ ≤ 4 ^ k * Λ.a₂₂ ∧
      2 ^ v₂ ≤ 4 ^ k * Λ.det ∧
      (∀ n : ℤ × ℤ, validB2 k z₁ z₂ (Λ.pt n).1 (Λ.pt n).2) ∧
      (∀ m₁ m₂ : ℤ,
        let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
        let h₂ : ℤ := m₂
        (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re) ∧
        (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im))) := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set L := latList2 k z₁ z₂
  have h2_mem_div : ∀ Λ ∈ L, Λ.a₂₂ ∣ 2 ^ (v₂ + 3) := by
    intro Λ hΛ
    dsimp only [L, latList2] at hΛ
    split_ifs at hΛ with hsmall
    · rcases List.mem_map.mp hΛ with ⟨bb, _, rfl⟩
      unfold SignedShearedLat.a₂₂; dsimp only [v₂, Δ]; rw [mul_one]
      exact Nat.pow_dvd_pow 2 (by omega)
    · rcases List.mem_map.mp hΛ with ⟨u, _, rfl⟩
      unfold SignedShearedLat.a₂₂; dsimp only [v₂, Δ]
      rw [show 2 * 2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs - 2 * k) =
          2 ^ (padicValNat 2 (gCross z₁ z₂).natAbs - 2 * k + 1) by rw [pow_succ, mul_comm]]
      exact Nat.pow_dvd_pow 2 (by omega)
  -- Helper: prove indicator identity + length + per-lattice properties in both cases
  have hmain : L.length ≤ 1024 * 16 ^ k ∧
      (∀ b₁ b₂ : ℤ, (if validB2 k z₁ z₂ b₁ b₂ then (1 : ℝ) else 0) =
        (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum) ∧
      (∀ Λ ∈ L,
        (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧ Λ.E = 1 ∧ Λ.g = 1 ∧
        Λ.a₂₂ ∣ 2 ^ (v₂ + 3) ∧
        Λ.a₂₂ ≤ 32 * 4 ^ k * 2 ^ v₂ ∧
        2 ^ v₂ ≤ 4 ^ k * Λ.a₂₂ ∧
        2 ^ v₂ ≤ 4 ^ k * Λ.det ∧
        (∀ n : ℤ × ℤ, validB2 k z₁ z₂ (Λ.pt n).1 (Λ.pt n).2) ∧
        (∀ m₁ m₂ : ℤ,
          let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
          let h₂ : ℤ := m₂
          (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re) ∧
          (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im))) := by
    by_cases hsmall : v₂ ≤ 2 * k + 3
    · have hL_eq : L = ((Finset.range (2 ^ (v₂ + 2)) ×ˢ Finset.range (2 ^ (v₂ + 2))).filter
          (fun bb : ℕ × ℕ => validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ))).toList.map fun bb =>
          { sgn := 1, u₀ := (bb.1 : ℤ), v₀ := (bb.2 : ℤ), a₁₁ := 2 ^ (v₂ + 2), μ := 0, q := 1, E := 1, g := 1,
            ha₁₁ := Nat.one_le_pow _ 2 (by norm_num), hq := le_rfl, hE := le_rfl, hg := le_rfl } := by
        dsimp only [L, latList2]; rw [dif_pos hsmall]
      set M₂ := 2 ^ (v₂ + 2)
      set F2 := (Finset.range M₂ ×ˢ Finset.range M₂).filter (fun bb : ℕ × ℕ => validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ))
      refine ⟨?_, ?_, ?_⟩
      · rw [hL_eq, List.length_map, Finset.length_toList]
        have h1 : F2.card ≤ M₂ * M₂ := by
          calc F2.card ≤ (Finset.range M₂ ×ˢ Finset.range M₂).card := Finset.card_filter_le _ _
            _ = M₂ * M₂ := by rw [Finset.card_product, Finset.card_range]
        have hM2_le : M₂ ≤ 32 * 4 ^ k := by
          dsimp only [M₂]
          have h1 : 2 ^ (v₂ + 2) ≤ 2 ^ (2 * k + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (2 * k + 5) = 32 * 4 ^ k := by rw [pow_add, pow_mul]; norm_num; ring
          omega
        calc F2.card ≤ M₂ * M₂ := h1
          _ ≤ (32 * 4 ^ k) * (32 * 4 ^ k) := Nat.mul_le_mul hM2_le hM2_le
          _ = 1024 * 16 ^ k := by
              have h4 : (4 ^ k) * (4 ^ k) = 16 ^ k := by rw [← mul_pow]; norm_num
              linarith
      · intro b₁ b₂
        rw [hL_eq, List.map_map]
        have hconv : (F2.toList.map ((fun Λ : SignedShearedLat => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0) ∘
            (fun bb : ℕ × ℕ => SignedShearedLat.mk 1 (bb.1 : ℤ) (bb.2 : ℤ) M₂ 0 1 1 1
              (Nat.one_le_pow _ 2 (by norm_num)) le_rfl le_rfl le_rfl))).sum =
            ∑ bb ∈ F2, if ((M₂ : ℤ) ∣ (b₁ - (bb.1 : ℤ)) ∧ (M₂ : ℤ) ∣ (b₂ - (bb.2 : ℤ))) then (1 : ℝ) else 0 := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          change ∑ bb ∈ F2, _ = _
          refine Finset.sum_congr rfl fun bb _ => ?_
          simp [Function.comp, SignedShearedLat.mem, SignedShearedLat.a₂₂]
        rw [hconv]
        set r1 : ℕ := (b₁ % (M₂ : ℤ)).toNat
        set r2 : ℕ := (b₂ % (M₂ : ℤ)).toNat
        have hr1_lt : r1 < M₂ := by
          have := Int.emod_lt_of_pos b₁ (by positivity : (0 : ℤ) < (M₂ : ℤ))
          have := Int.emod_nonneg b₁ (by positivity : (M₂ : ℤ) ≠ 0); omega
        have hr2_lt : r2 < M₂ := by
          have := Int.emod_lt_of_pos b₂ (by positivity : (0 : ℤ) < (M₂ : ℤ))
          have := Int.emod_nonneg b₂ (by positivity : (M₂ : ℤ) ≠ 0); omega
        have hb1_eq : b₁ = (r1 : ℤ) + (M₂ : ℤ) * (b₁ / (M₂ : ℤ)) := by
          have hnn : 0 ≤ b₁ % (M₂ : ℤ) := Int.emod_nonneg b₁ (by positivity)
          have hcast : (r1 : ℤ) = b₁ % (M₂ : ℤ) := Int.toNat_of_nonneg hnn
          rw [hcast]; exact (Int.emod_add_mul_ediv b₁ (M₂ : ℤ)).symm
        have hb2_eq : b₂ = (r2 : ℤ) + (M₂ : ℤ) * (b₂ / (M₂ : ℤ)) := by
          have hnn : 0 ≤ b₂ % (M₂ : ℤ) := Int.emod_nonneg b₂ (by positivity)
          have hcast : (r2 : ℤ) = b₂ % (M₂ : ℤ) := Int.toNat_of_nonneg hnn
          rw [hcast]; exact (Int.emod_add_mul_ediv b₂ (M₂ : ℤ)).symm
        have hper : validB2 k z₁ z₂ b₁ b₂ ↔ validB2 k z₁ z₂ (r1 : ℤ) (r2 : ℤ) := by
          conv_lhs => rw [hb1_eq, hb2_eq]
          exact validB2_periodic
        have huniq : ∀ bb ∈ F2, ((M₂ : ℤ) ∣ (b₁ - (bb.1 : ℤ)) ∧ (M₂ : ℤ) ∣ (b₂ - (bb.2 : ℤ))) ↔ bb = (r1, r2) := by
          intro bb hbb
          have h1lt : bb.1 < M₂ := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hbb).1).1
          have h2lt : bb.2 < M₂ := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hbb).1).2
          constructor
          · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
            have h1eq : (r1 : ℤ) - (bb.1 : ℤ) = (M₂ : ℤ) * (q1 - b₁ / (M₂ : ℤ)) := by linarith
            have h2eq : (r2 : ℤ) - (bb.2 : ℤ) = (M₂ : ℤ) * (q2 - b₂ / (M₂ : ℤ)) := by linarith
            have hq10 : q1 - b₁ / (M₂ : ℤ) = 0 := by nlinarith
            have hq20 : q2 - b₂ / (M₂ : ℤ) = 0 := by nlinarith
            rw [hq10, mul_zero] at h1eq; rw [hq20, mul_zero] at h2eq
            exact Prod.ext (by omega) (by omega)
          · rintro rfl; exact ⟨⟨b₁ / (M₂ : ℤ), by linarith⟩, ⟨b₂ / (M₂ : ℤ), by linarith⟩⟩
        rw [hper]
        by_cases hr : validB2 k z₁ z₂ (r1 : ℤ) (r2 : ℤ)
        · have hmem : (r1, r2) ∈ F2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr1_lt, Finset.mem_range.mpr hr2_lt⟩, hr⟩
          rw [if_pos hr, Finset.sum_eq_single (r1, r2)]
          · rw [if_pos ((huniq _ hmem).mpr rfl)]
          · intro bb hbb hne; rw [if_neg (fun h => hne ((huniq bb hbb).mp h))]
          · intro h; exact absurd hmem h
        · rw [if_neg hr]; symm
          refine Finset.sum_eq_zero fun bb hbb => ?_
          rw [if_neg (fun h => by
            have heq := (huniq bb hbb).mp h
            have h1 : bb.1 = r1 := congrArg Prod.fst heq
            have h2 : bb.2 = r2 := congrArg Prod.snd heq
            rw [← h1, ← h2] at hr
            exact hr (Finset.mem_filter.mp hbb).2)]
      · intro Λ hΛ
        have hdiv := h2_mem_div Λ hΛ
        rw [hL_eq] at hΛ
        rcases List.mem_map.mp hΛ with ⟨bb, hbb, rfl⟩
        have hbb_val : validB2 k z₁ z₂ (bb.1 : ℤ) (bb.2 : ℤ) := (Finset.mem_filter.mp (Finset.mem_toList.mp hbb)).2
        have h2v_dvd_84k : (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) := by
          have : 8 * 4 ^ k = 2 ^ (2 * k + 3) := by rw [pow_add, pow_mul]; norm_num; ring
          rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 hsmall
        refine ⟨Or.inl rfl, rfl, rfl, hdiv, ?_, ?_, ?_, ?_, ?_⟩
        · unfold SignedShearedLat.a₂₂; dsimp only [M₂]; rw [mul_one, pow_add, show 2 ^ 2 = 4 by norm_num]
          have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
          calc 2 ^ v₂ * 4 ≤ 32 * 1 * 2 ^ v₂ := by omega
            _ ≤ 32 * 4 ^ k * 2 ^ v₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 h1)
        · unfold SignedShearedLat.a₂₂; dsimp only [M₂]; rw [mul_one, pow_add, show 2 ^ 2 = 4 by norm_num]
          have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
          calc 2 ^ v₂ ≤ 1 * (2 ^ v₂ * 4) := by omega
            _ ≤ 4 ^ k * (2 ^ v₂ * 4) := Nat.mul_le_mul_right _ h1
        · unfold SignedShearedLat.det SignedShearedLat.a₂₂; dsimp only [M₂]; rw [mul_one, pow_add, show 2 ^ 2 = 4 by norm_num]
          have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
          have h2 : 1 ≤ 2 ^ v₂ := Nat.one_le_pow v₂ 2 (by norm_num)
          calc 2 ^ v₂ ≤ 1 * (2 ^ v₂ * 4 * (2 ^ v₂ * 4)) := by nlinarith
            _ ≤ 4 ^ k * (2 ^ v₂ * 4 * (2 ^ v₂ * 4)) := Nat.mul_le_mul_right _ h1
        · intro n; unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂
          dsimp only [M₂]; rw [mul_zero, zero_mul, add_zero, mul_one]
          exact validB2_periodic.mpr hbb_val
        · intro m₁ m₂; exact ⟨dvd_mul_of_dvd_left h2v_dvd_84k _, dvd_mul_of_dvd_left h2v_dvd_84k _⟩
    · -- Case 2: `2 * k + 4 ≤ v₂`, so `s := v₂ - 2 * k ≥ 4`!
      have hs4 : 4 ≤ v₂ - 2 * k := by omega
      set s := v₂ - 2 * k
      have hv₂_eq : v₂ = 2 * k + s := by omega
      have hL_eq : L = ((Finset.range (2 ^ (s + 1))).filter (fun u : ℕ =>
          validB2 k z₁ z₂ 1 (u : ℤ))).toList.map (fun u : ℕ =>
          SignedShearedLat.mk 1 1 (u : ℤ) 2 (u : ℤ) (2 ^ s) 1 1
            (by norm_num) (Nat.one_le_pow _ 2 (by norm_num)) le_rfl le_rfl) := by
        dsimp only [L, latList2]; rw [dif_neg hsmall]
      set U2 := (Finset.range (2 ^ (s + 1))).filter (fun u : ℕ => validB2 k z₁ z₂ 1 (u : ℤ))
      -- Key 2-adic scaling lemma: for ANY odd `b₁` and ANY `u, n₂`, `validB2 b₁ (u * b₁ + 2^(s+1) n₂) ↔ validB2 1 u`!
      have hscale : ∀ (b₁ u n₂ : ℤ), Odd b₁.natAbs →
          (validB2 k z₁ z₂ b₁ (u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) ↔ validB2 k z₁ z₂ 1 u) := by
        intro b₁ u n₂ hb1_odd
        have hb1_sq_mod8 : b₁ ^ 2 % 8 = 1 := by
          have := odd_sq_emod_eight hb1_odd
          rwa [Int.natAbs_sq] at this
        have hb1_sq_odd : Odd (b₁ ^ 2).natAbs := by
          rw [Int.natAbs_pow]; exact hb1_odd.pow
        have hcop_b1 : IsCoprime (b₁ ^ 2) (2 ^ v₂ : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hnot2 : ¬ (2 ∣ (b₁ ^ 2).natAbs) := by
            rcases hb1_sq_odd with ⟨t, ht⟩; omega
          change Nat.gcd (b₁ ^ 2).natAbs ((2 ^ v₂ : ℤ).natAbs) = 1
          simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.pow_right v₂ |>.gcd_eq_one
        have h4k2s : (4 ^ k : ℤ) * (2 ^ s : ℤ) = (2 ^ v₂ : ℤ) := by
          rw [hv₂_eq, pow_add, show (4 ^ k : ℤ) = (2 ^ (2 * k) : ℤ) by rw [pow_mul]; norm_num]
        have h2v_mul_4 : (4 ^ k : ℤ) * (2 ^ (s + 2) : ℤ) = (2 ^ v₂ : ℤ) * 4 := by
          rw [show (2 ^ (s + 2) : ℤ) = (2 ^ s : ℤ) * 4 by rw [pow_add]; norm_num, ← mul_assoc, h4k2s]
        have hsq_exp : (u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) ^ 2 =
            b₁ ^ 2 * u ^ 2 + (2 ^ (s + 2) : ℤ) * (u * b₁ * n₂ + (2 ^ s : ℤ) * n₂ ^ 2) := by
          rw [show (2 ^ (s + 1) : ℤ) = (2 ^ s : ℤ) * 2 by rw [pow_succ],
              show (2 ^ (s + 2) : ℤ) = (2 ^ s : ℤ) * 4 by rw [pow_add]; norm_num]; ring
        have hodd_b2 : Odd (u * b₁ + (2 ^ (s + 1) : ℤ) * n₂).natAbs ↔ Odd u.natAbs := by
          have h2dvd : (2 : ℤ) ∣ (2 ^ (s + 1) : ℤ) := ⟨(2 ^ s : ℤ), by rw [pow_succ]; ring⟩
          have hm : (u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) % 2 = (u * b₁) % 2 := by
            rcases h2dvd with ⟨m, hm⟩; rw [hm, mul_assoc, Int.add_mul_emod_self_left]
          have hb1m : b₁ % 2 = 1 := by
            have := Nat.odd_iff.mp hb1_odd; omega
          rw [Int.mul_emod, hb1m, mul_one, Int.emod_emod] at hm
          rw [Nat.odd_iff, Nat.odd_iff]; omega
        have hlin_rel : ∀ c₁ c₂ : ℤ,
            ((2 ^ v₂ : ℤ) ∣ ((4 ^ k : ℤ) * ((u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) ^ 2 * c₁ - b₁ ^ 2 * c₂)) ↔
             (2 ^ v₂ : ℤ) ∣ ((4 ^ k : ℤ) * (u ^ 2 * c₁ - 1 ^ 2 * c₂))) ∧
            ((2 ^ v₂ : ℤ) ∣ ((4 ^ k : ℤ) * (u ^ 2 * c₁ - 1 ^ 2 * c₂)) →
              (((4 ^ k : ℤ) * ((u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) ^ 2 * c₁ - b₁ ^ 2 * c₂)) / (2 ^ v₂ : ℤ)) % 4 =
              (((4 ^ k : ℤ) * (u ^ 2 * c₁ - 1 ^ 2 * c₂)) / (2 ^ v₂ : ℤ)) % 4) := by
          intro c₁ c₂
          set T := (4 ^ k : ℤ) * (u ^ 2 * c₁ - 1 ^ 2 * c₂)
          set K := (u * b₁ * n₂ + (2 ^ s : ℤ) * n₂ ^ 2) * c₁
          have hrew : (4 ^ k : ℤ) * ((u * b₁ + (2 ^ (s + 1) : ℤ) * n₂) ^ 2 * c₁ - b₁ ^ 2 * c₂) =
              b₁ ^ 2 * T + (2 ^ v₂ : ℤ) * (4 * K) := by
            rw [hsq_exp]; dsimp only [T, K]; linear_combination K * h2v_mul_4
          rw [hrew]
          constructor
          · rw [dvd_add_left (dvd_mul_right _ _)]
            exact ⟨fun h => hcop_b1.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
          · intro hT
            have hdiv : (b₁ ^ 2 * T + (2 ^ v₂ : ℤ) * (4 * K)) / (2 ^ v₂ : ℤ) =
                b₁ ^ 2 * (T / (2 ^ v₂ : ℤ)) + 4 * K := by
              rw [Int.add_mul_ediv_left _ _ (by positivity), Int.mul_ediv_assoc _ hT]
            rw [hdiv, Int.add_mul_emod_self_left, Int.mul_emod]
            have hb1_m4 : b₁ ^ 2 % 4 = 1 := by omega
            rw [hb1_m4, one_mul, Int.emod_emod]
        obtain ⟨hd1_iff, hm1_eq⟩ := hlin_rel z₁.re z₂.re
        obtain ⟨hd2_iff, hm2_eq⟩ := hlin_rel (-z₁.im) (-z₂.im)
        have hsign2 : ∀ x y : ℤ, (4 ^ k : ℤ) * (x * z₂.im - y * z₁.im) =
            (4 ^ k : ℤ) * (y * (-z₁.im) - x * (-z₂.im)) := fun x y => by ring
        unfold validB2; dsimp only
        simp_rw [hsign2, hodd_b2]
        have hodd1_1 : Odd (1 : ℤ).natAbs := by norm_num
        have hmod4_congr : ∀ a b sgn d : ℤ, a % 4 = b % 4 → (a * sgn * d) % 4 = (b * sgn * d) % 4 := by
          intro a b sgn d h
          rw [Int.mul_emod, Int.mul_emod a sgn, h, ← Int.mul_emod b sgn, ← Int.mul_emod]
        constructor
        · rintro ⟨_, ho2, hd1, hd2, hp⟩
          have hd1' := hd1_iff.mp hd1; have hd2' := hd2_iff.mp hd2
          refine ⟨hodd1_1, ho2, hd1', hd2', ?_⟩
          have hm1' := hmod4_congr _ _ (if 0 < gCross z₁ z₂ then 1 else -1)
            (((gCross z₁ z₂).natAbs / 2 ^ padicValNat 2 (gCross z₁ z₂).natAbs : ℕ) : ℤ) (hm1_eq hd1')
          have hm2' := hmod4_congr _ _ (if 0 < gCross z₁ z₂ then 1 else -1)
            (((gCross z₁ z₂).natAbs / 2 ^ padicValNat 2 (gCross z₁ z₂).natAbs : ℕ) : ℤ) (hm2_eq hd2')
          rw [hm1', hm2'] at hp
          exact hp
        · rintro ⟨_, ho2, hd1, hd2, hp⟩
          have hd1' := hd1_iff.mpr hd1; have hd2' := hd2_iff.mpr hd2
          refine ⟨hb1_odd, ho2, hd1', hd2', ?_⟩
          have hm1' := hmod4_congr _ _ (if 0 < gCross z₁ z₂ then 1 else -1)
            (((gCross z₁ z₂).natAbs / 2 ^ padicValNat 2 (gCross z₁ z₂).natAbs : ℕ) : ℤ) (hm1_eq hd1)
          have hm2' := hmod4_congr _ _ (if 0 < gCross z₁ z₂ then 1 else -1)
            (((gCross z₁ z₂).natAbs / 2 ^ padicValNat 2 (gCross z₁ z₂).natAbs : ℕ) : ℤ) (hm2_eq hd2)
          rw [hm1', hm2']
          exact hp
      -- Bound `U2.card ≤ 8`: every `u ∈ U2` satisfies `(u * u) % 2^s = c % 2^s`!
      have hU2_le8 : U2.card ≤ 8 := by
        by_cases hemp : U2 = ∅
        · rw [hemp, Finset.card_empty]; norm_num
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hval_u0 := (Finset.mem_filter.mp hu₀).2
          have h4k2s : (4 ^ k : ℤ) * (2 ^ s : ℤ) = (2 ^ v₂ : ℤ) := by
            rw [hv₂_eq, pow_add, show (4 ^ k : ℤ) = (2 ^ (2 * k) : ℤ) by rw [pow_mul]; norm_num]
          have hsub_u : ∀ u ∈ U2, (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 - (u₀ : ℤ) ^ 2) := by
            intro u hu
            have hvu := (Finset.mem_filter.mp hu).2
            have hd1u : (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 * z₁.re - z₂.re) := by
              have h := hvu.2.2.1; rw [← h4k2s] at h
              have := (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
              simpa using this
            have hd2u : (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 * z₁.im - z₂.im) := by
              have h := hvu.2.2.2.1; rw [← h4k2s] at h
              have := (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
              convert this.neg_right using 1; ring
            have hd10 : (2 ^ s : ℤ) ∣ ((u₀ : ℤ) ^ 2 * z₁.re - z₂.re) := by
              have h := hval_u0.2.2.1; rw [← h4k2s] at h
              have := (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
              simpa using this
            have hd20 : (2 ^ s : ℤ) ∣ ((u₀ : ℤ) ^ 2 * z₁.im - z₂.im) := by
              have h := hval_u0.2.2.2.1; rw [← h4k2s] at h
              have := (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
              convert this.neg_right using 1; ring
            have hre := dvd_sub hd1u hd10
            have him := dvd_sub hd2u hd20
            have hnorm : (2 ^ s : ℤ) ∣ (((u : ℤ) ^ 2 - (u₀ : ℤ) ^ 2) * z₁.norm) := by
              have := dvd_add (dvd_mul_of_dvd_left hre z₁.re) (dvd_mul_of_dvd_left him z₁.im)
              convert this using 1; rw [gnorm_eq]; ring
            have hcop_z1 : IsCoprime z₁.norm (2 ^ s : ℤ) := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have hnot2 : ¬ (2 ∣ z₁.norm.natAbs) := by
                rcases hz₁_odd with ⟨t, ht⟩; omega
              have hcopN := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.pow_right s
              change Nat.gcd z₁.norm.natAbs ((2 ^ s : ℤ).natAbs) = 1
              simpa using hcopN.gcd_eq_one
            exact hcop_z1.symm.dvd_of_dvd_mul_right hnorm
          set S0 := (Finset.range (2 ^ s)).filter (fun u => (u * u) % (2 ^ s) = (u₀ * u₀) % (2 ^ s))
          have hS0_card : S0.card = 4 := by
            have hu0_odd : Odd u₀ := by simpa using hval_u0.2.1
            have hc8 : (u₀ * u₀) % 8 = 1 := by
              have := odd_sq_emod_eight hu0_odd; rw [sq] at this; exact_mod_cast this
            exact card_sq_mod_pow2_eq_four (by omega : 3 ≤ s) hc8
          have hsub : U2 ⊆ (S0 ×ˢ Finset.range 2).image (fun p => p.1 + p.2 * 2 ^ s) := by
            intro u hu
            have hu_lt : u < 2 * 2 ^ s := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
              rwa [pow_succ, mul_comm] at this
            have hmod : (u * u) % (2 ^ s) = (u₀ * u₀) % (2 ^ s) := by
              rcases hsub_u u hu with ⟨q, hq⟩
              have h1 : ((u * u : ℕ) : ℤ) = ((u₀ * u₀ : ℕ) : ℤ) + (2 ^ s : ℤ) * q := by
                push_cast; rw [← sq, ← sq]; linarith
              have h2 : (((u * u) % (2 ^ s) : ℕ) : ℤ) = (((u₀ * u₀) % (2 ^ s) : ℕ) : ℤ) := by
                rw [Int.natCast_emod, Int.natCast_emod, h1, Nat.cast_pow, Nat.cast_ofNat, Int.add_mul_emod_self_left]
              exact_mod_cast h2
            refine Finset.mem_image.mpr ⟨(u % 2 ^ s, u / 2 ^ s), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmod]
            · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))
            · rw [mul_comm]; exact Nat.mod_add_div u (2 ^ s)
          calc U2.card ≤ ((S0 ×ˢ Finset.range 2).image (fun p => p.1 + p.2 * 2 ^ s)).card := Finset.card_le_card hsub
            _ ≤ (S0 ×ˢ Finset.range 2).card := Finset.card_image_le
            _ = S0.card * 2 := by rw [Finset.card_product, Finset.card_range]
            _ = 8 := by rw [hS0_card]
      refine ⟨?_, ?_, ?_⟩
      · rw [hL_eq, List.length_map, Finset.length_toList]
        have : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by norm_num)
        nlinarith
      · intro b₁ b₂
        rw [hL_eq, List.map_map]
        have hconv : (U2.toList.map ((fun Λ : SignedShearedLat => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0) ∘
            (fun u : ℕ => SignedShearedLat.mk 1 1 (u : ℤ) 2 (u : ℤ) (2 ^ s) 1 1
              (by norm_num) (Nat.one_le_pow _ 2 (by norm_num)) le_rfl le_rfl))).sum =
            ∑ u ∈ U2, if ((2 : ℤ) ∣ (b₁ - 1) ∧ (2 ^ (s + 1) : ℤ) ∣ (b₂ - (u : ℤ) * b₁)) then (1 : ℝ) else 0 := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          change ∑ u ∈ U2, _ = _
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Function.comp, Int.cast_one, one_mul]
          have h2eq : ((2 * 2 ^ s : ℕ) : ℤ) = (2 ^ (s + 1) : ℤ) := by rw [pow_succ]; push_cast; ring
          have hsub : b₂ - (u : ℤ) - (u : ℤ) * (b₁ - 1) = b₂ - (u : ℤ) * b₁ := by ring
          have hiff : (SignedShearedLat.mk 1 1 (u : ℤ) 2 (u : ℤ) (2 ^ s) 1 1
              (by norm_num) (Nat.one_le_pow _ 2 (by norm_num)) le_rfl le_rfl).mem b₁ b₂ ↔
              ((2 : ℤ) ∣ (b₁ - 1) ∧ (2 ^ (s + 1) : ℤ) ∣ (b₂ - (u : ℤ) * b₁)) := by
            unfold SignedShearedLat.mem SignedShearedLat.a₂₂; dsimp only
            rw [h2eq, hsub]; norm_num
          simp only [hiff]
        rw [hconv]
        by_cases hb1 : Odd b₁.natAbs
        · have hb1_d : (2 : ℤ) ∣ (b₁ - 1) := by
            have := Nat.odd_iff.mp hb1; omega
          have hcop_b1 : Nat.Coprime b₁.natAbs (2 ^ (s + 1)) :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by rcases hb1 with ⟨t, ht⟩; omega)).symm.pow_right _
          have hcop_b1Z : IsCoprime b₁ (2 ^ (s + 1) : ℤ) :=
            Int.isCoprime_iff_gcd_eq_one.mpr (by change Nat.gcd b₁.natAbs ((2 ^ (s + 1) : ℤ).natAbs) = 1; simpa using hcop_b1.gcd_eq_one)
          have ⟨invb, kb, hbez⟩ := hcop_b1Z
          set u0 : ℕ := ((b₂ * invb) % (2 ^ (s + 1) : ℤ)).toNat
          have hu0_nn : 0 ≤ (b₂ * invb) % (2 ^ (s + 1) : ℤ) := Int.emod_nonneg _ (by positivity)
          have hu0_lt : u0 < 2 ^ (s + 1) := by
            have hlt := Int.emod_lt_of_pos (b₂ * invb) (by positivity : (0 : ℤ) < (2 ^ (s + 1) : ℤ))
            have hcast : (u0 : ℤ) = (b₂ * invb) % (2 ^ (s + 1) : ℤ) := Int.toNat_of_nonneg hu0_nn
            have hltZ : (u0 : ℤ) < ((2 ^ (s + 1) : ℕ) : ℤ) := by push_cast; linarith
            exact_mod_cast hltZ
          have hu0_dvd : (2 ^ (s + 1) : ℤ) ∣ (b₂ - (u0 : ℤ) * b₁) := by
            have h1 : (2 ^ (s + 1) : ℤ) ∣ ((u0 : ℤ) - b₂ * invb) := by
              have hc : (u0 : ℤ) = (b₂ * invb) % (2 ^ (s + 1) : ℤ) := Int.toNat_of_nonneg hu0_nn
              rw [hc]; exact ⟨-((b₂ * invb) / (2 ^ (s + 1) : ℤ)), by
                have := Int.emod_add_mul_ediv (b₂ * invb) (2 ^ (s + 1) : ℤ); linarith⟩
            have hcomb := dvd_sub (show (2 ^ (s + 1) : ℤ) ∣ (2 ^ (s + 1) : ℤ) * (kb * b₂) from dvd_mul_right _ _)
              (dvd_mul_of_dvd_left h1 b₁)
            convert hcomb using 1; linear_combination -b₂ * hbez
          have ⟨n₂, hn2⟩ := hu0_dvd
          have hb2_eq : b₂ = (u0 : ℤ) * b₁ + (2 ^ (s + 1) : ℤ) * n₂ := by linarith
          have hval_iff : validB2 k z₁ z₂ b₁ b₂ ↔ validB2 k z₁ z₂ 1 (u0 : ℤ) := by
            rw [hb2_eq]; exact hscale b₁ (u0 : ℤ) n₂ hb1
          have huniq : ∀ u ∈ U2, ((2 : ℤ) ∣ (b₁ - 1) ∧ (2 ^ (s + 1) : ℤ) ∣ (b₂ - (u : ℤ) * b₁)) ↔ u = u0 := by
            intro u hu
            have hu_lt : u < 2 ^ (s + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
            constructor
            · rintro ⟨_, hd⟩
              have hd2 : (2 ^ (s + 1) : ℤ) ∣ (((u0 : ℤ) - (u : ℤ)) * b₁) := by
                have := dvd_sub hd hu0_dvd; convert this using 1; ring
              have hd3 : (2 ^ (s + 1) : ℤ) ∣ ((u0 : ℤ) - (u : ℤ)) :=
                hcop_b1Z.symm.dvd_of_dvd_mul_right hd2
              rcases hd3 with ⟨q, hq⟩
              have hq0 : q = 0 := by nlinarith
              rw [hq0, mul_zero] at hq; omega
            · rintro rfl; exact ⟨hb1_d, hu0_dvd⟩
          rw [hval_iff]
          by_cases hu0 : validB2 k z₁ z₂ 1 (u0 : ℤ)
          · have hmem : u0 ∈ U2 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu0_lt, hu0⟩
            rw [if_pos hu0, Finset.sum_eq_single u0]
            · rw [if_pos ((huniq u0 hmem).mpr rfl)]
            · intro u hu hne; rw [if_neg (fun h => hne ((huniq u hu).mp h))]
            · intro h; exact absurd hmem h
          · rw [if_neg hu0]; symm
            refine Finset.sum_eq_zero fun u hu => ?_
            rw [if_neg (fun h => by have heq := (huniq u hu).mp h; rw [← heq] at hu0; exact hu0 (Finset.mem_filter.mp hu).2)]
        · have hb1_nd : ¬ ((2 : ℤ) ∣ (b₁ - 1)) := by
            intro ⟨t, ht⟩; apply hb1; rw [Nat.odd_iff]; omega
          rw [if_neg (fun h => hb1 h.1)]; symm
          exact Finset.sum_eq_zero fun u _ => if_neg (fun h => hb1_nd h.1)
      · intro Λ hΛ
        have hdiv := h2_mem_div Λ hΛ
        rw [hL_eq] at hΛ
        rcases List.mem_map.mp hΛ with ⟨u, hu, rfl⟩
        have hu_val : validB2 k z₁ z₂ 1 (u : ℤ) := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
        have h4k2s : (4 ^ k : ℤ) * (2 ^ s : ℤ) = (2 ^ v₂ : ℤ) := by
          rw [hv₂_eq, pow_add, show (4 ^ k : ℤ) = (2 ^ (2 * k) : ℤ) by rw [pow_mul]; norm_num]
        have h4k2sN : 4 ^ k * 2 ^ s = 2 ^ v₂ := by exact_mod_cast h4k2s
        refine ⟨Or.inl rfl, rfl, rfl, hdiv, ?_, ?_, ?_, ?_, ?_⟩
        · unfold SignedShearedLat.a₂₂; dsimp only
          have h2s : 2 ^ s ≤ 2 ^ v₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
          calc 2 * 2 ^ s ≤ 32 * 1 * 2 ^ v₂ := by omega
            _ ≤ 32 * 4 ^ k * 2 ^ v₂ := by gcongr
        · unfold SignedShearedLat.a₂₂; dsimp only
          have : 4 ^ k * (2 * 2 ^ s) = 2 * (4 ^ k * 2 ^ s) := by ring
          omega
        · unfold SignedShearedLat.det SignedShearedLat.a₂₂; dsimp only
          have : 4 ^ k * (2 * (2 * 2 ^ s)) = 4 * (4 ^ k * 2 ^ s) := by ring
          omega
        · intro n
          unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
          have hb1_odd : Odd (1 + 2 * n.1).natAbs := by rw [Nat.odd_iff]; omega
          have hrew : (u : ℤ) + 2 * (u : ℤ) * n.1 + ((2 * 2 ^ s : ℕ) : ℤ) * n.2 =
              (u : ℤ) * (1 + 2 * n.1) + (2 ^ (s + 1) : ℤ) * n.2 := by
            rw [pow_succ]; push_cast; ring
          change validB2 k z₁ z₂ (1 + 2 * n.1) ((u : ℤ) + 2 * (u : ℤ) * n.1 + ((2 * 2 ^ s : ℕ) : ℤ) * n.2)
          rw [hrew]; exact (hscale (1 + 2 * n.1) (u : ℤ) n.2 hb1_odd).mpr hu_val
        · intro m₁ m₂
          set h₁ : ℤ := (2 ^ s : ℤ) * m₁ - (u : ℤ) * m₂
          have hsq : (2 ^ s : ℤ) ∣ (h₁ ^ 2 - (u : ℤ) ^ 2 * m₂ ^ 2) := by
            dsimp only [h₁]; refine ⟨(2 ^ s : ℤ) * m₁ ^ 2 - 2 * m₁ * (u : ℤ) * m₂, ?_⟩; ring
          have hd1u : (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 * z₁.re - z₂.re) := by
            have h := hu_val.2.2.1; rw [← h4k2s] at h
            simpa using (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
          have hd2u : (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 * z₁.im - z₂.im) := by
            have h := hu_val.2.2.2.1; rw [← h4k2s] at h
            have h' := (mul_dvd_mul_iff_left (by positivity : (4 ^ k : ℤ) ≠ 0)).mp h
            convert h'.neg_right using 1; ring
          have hgoal : ∀ c₁ c₂ : ℤ, (2 ^ s : ℤ) ∣ ((u : ℤ) ^ 2 * c₁ - c₂) →
              (2 ^ v₂ : ℤ) ∣ ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
            intro c₁ c₂ hc
            have h1 : (2 ^ s : ℤ) ∣ (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
              have := dvd_add (dvd_mul_of_dvd_left hsq c₁) (dvd_mul_of_dvd_right hc (m₂ ^ 2))
              convert this using 1; ring
            have h2 : (2 ^ v₂ : ℤ) ∣ (4 ^ k : ℤ) * (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
              rw [← h4k2s]; exact mul_dvd_mul_left _ h1
            rw [show ((8 * 4 ^ k : ℕ) : ℤ) * (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) =
                8 * ((4 ^ k : ℤ) * (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂)) by push_cast; ring]
            exact dvd_mul_of_dvd_right h2 8
          exact ⟨hgoal z₁.re z₂.re hd1u, hgoal z₁.im z₂.im hd2u⟩
  refine ⟨hmain.1, hmain.2.1, ?_, hmain.2.2⟩
  -- Density sum follows AUTOMATICALLY from `sum_density_eq_card_div_sq` + `card_validB2_range_eq`!
  rw [SignedShearedLat.sum_density_eq_card_div_sq (M := 2 ^ (v₂ + 3)) (Nat.one_le_pow _ 2 (by norm_num)) (validB2 k z₁ z₂) L h2_mem_div hmain.2.1]
  simpa using card_validB2_range_eq (k := k) hz₁_prim hΔ

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
