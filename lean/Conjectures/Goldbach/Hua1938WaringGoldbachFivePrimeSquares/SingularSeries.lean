import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Reduced Residue Set and Gauss-Sum Algebraic Properties -/

/-- The reduced residue system `{r in [0, q) : gcd(r, q) = 1}`. -/
def redRes (q : ℕ) : Finset ℕ :=
  (range q).filter (fun r => Nat.Coprime r q)

lemma card_redRes (q : ℕ) : (redRes q).card = Nat.totient q := by
  unfold redRes
  rw [Nat.totient_eq_card_coprime]
  refine congrArg Finset.card ?_
  ext r
  simp only [mem_filter, mem_range, Nat.coprime_comm]

lemma ePhase_rat_mod (q : ℕ) (hq : 0 < q) (m n : ℕ) (h : m % q = n % q) :
    ePhase ((m : ℝ) / (q : ℝ)) = ePhase ((n : ℝ) / (q : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : ((q : ℤ) ∣ (m : ℤ) - (n : ℤ)) := by
    have hZ : (m : ℤ) % (q : ℤ) = (n : ℤ) % (q : ℤ) := by exact_mod_cast h
    have : ((m : ℤ) - (n : ℤ)) % (q : ℤ) = 0 := by
      rw [Int.sub_emod, hZ, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨k, hk⟩ := hdiv
  have hdiff : (m : ℝ) / (q : ℝ) = (n : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hkR : (m : ℝ) - (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hqR]
    linarith
  rw [hdiff, ePhase_add_int]

lemma ePhase_neg_rat_mod (q : ℕ) (hq : 0 < q) (m n : ℕ) (h : m % q = n % q) :
    ePhase (-((m : ℝ) / (q : ℝ))) = ePhase (-((n : ℝ) / (q : ℝ))) := by
  rw [ePhase_neg, ePhase_neg, ePhase_rat_mod q hq m n h]

lemma G_gauss_eq_sum_redRes (q a : ℕ) :
    G_gauss q a = ∑ r ∈ redRes q, ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) := rfl

lemma G_gauss_mod (q a b : ℕ) (hq : 0 < q) (h : a % q = b % q) :
    G_gauss q a = G_gauss q b := by
  simp only [G_gauss_eq_sum_redRes]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hmod : (a * r ^ 2) % q = (b * r ^ 2) % q := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  simpa [Nat.cast_mul, Nat.cast_pow] using ePhase_rat_mod q hq (a * r ^ 2) (b * r ^ 2) hmod

lemma G_gauss_mul_sq (q a c : ℕ) (hq : 0 < q) (hc : Nat.Coprime c q) :
    G_gauss q (a * c ^ 2) = G_gauss q a := by
  simp only [G_gauss_eq_sum_redRes]
  let f : ℕ → ℕ := fun r => (c * r) % q
  have hmaps : ∀ r ∈ redRes q, f r ∈ redRes q := by
    intro r hr
    have hrC : Nat.Coprime r q := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hcr : Nat.Coprime (c * r) q := hc.mul_left hrC
    have hmod : Nat.gcd ((c * r) % q) q = Nat.gcd (c * r) q := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hmod.trans hcr
  have hinj : Set.InjOn f (redRes q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    have hr₁_lt : r₁ < q := mem_range.mp (mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < q := mem_range.mp (mem_filter.mp hr₂).1
    have hmod : c * r₁ ≡ c * r₂ [MOD q] := hfeq
    have hcancel : r₁ ≡ r₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime hc.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hcancel
    exact hcancel
  have himg : (redRes q).image f = redRes q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      exact hmaps r hr
    · rw [card_image_of_injOn hinj]
  calc ∑ r ∈ redRes q, ePhase ((a * c ^ 2 : ℕ) * (r : ℝ) ^ 2 / (q : ℝ))
      = ∑ r ∈ redRes q, ePhase ((a : ℝ) * ((f r : ℕ) : ℝ) ^ 2 / (q : ℝ)) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hmod : (a * c ^ 2 * r ^ 2) % q = (a * f r ^ 2) % q := by
          dsimp only [f]
          have h1 : (c * r) ^ 2 % q = ((c * r) % q) ^ 2 % q := by
            rw [pow_two, pow_two, Nat.mul_mod]
          calc (a * c ^ 2 * r ^ 2) % q = (a * (c * r) ^ 2) % q := by ring_nf
            _ = (a % q * ((c * r) ^ 2 % q)) % q := Nat.mul_mod _ _ _
            _ = (a % q * (((c * r) % q) ^ 2 % q)) % q := by rw [h1]
            _ = (a * ((c * r) % q) ^ 2) % q := (Nat.mul_mod _ _ _).symm
        simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using
          ePhase_rat_mod q hq (a * c ^ 2 * r ^ 2) (a * f r ^ 2) hmod
    _ = ∑ y ∈ (redRes q).image f, ePhase ((a : ℝ) * (y : ℝ) ^ 2 / (q : ℝ)) :=
        (Finset.sum_image (f := fun y : ℕ => ePhase ((a : ℝ) * (y : ℝ) ^ 2 / (q : ℝ))) (g := f)
          (fun x hx y hy h => hinj hx hy h)).symm
    _ = ∑ y ∈ redRes q, ePhase ((a : ℝ) * (y : ℝ) ^ 2 / (q : ℝ)) := by rw [himg]

private lemma redRes_crt_bij (q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    let f : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
    Set.InjOn f ((redRes q₁ ×ˢ redRes q₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
      (redRes q₁ ×ˢ redRes q₂).image f = redRes (q₁ * q₂) := by
  intro f
  have hq : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hmaps : ∀ p ∈ redRes q₁ ×ˢ redRes q₂, f p ∈ redRes (q₁ * q₂) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have hc1 : Nat.Coprime p.1 q₁ := (mem_filter.mp h1).2
    have hc2 : Nat.Coprime p.2 q₂ := (mem_filter.mp h2).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hc_sum1 : Nat.Coprime (p.1 * q₂ + p.2 * q₁) q₁ := by
      have hprod : Nat.Coprime (p.1 * q₂) q₁ := hc1.mul_left hcop.symm
      rw [Nat.coprime_comm]
      have : (p.1 * q₂ + p.2 * q₁) % q₁ = (p.1 * q₂) % q₁ := by
        rw [Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm]
      exact (Nat.Coprime.coprime_dvd_left (dvd_refl _) hprod) |> fun _ => by
        have hmod : Nat.gcd (p.1 * q₂ + p.2 * q₁) q₁ = Nat.gcd (p.1 * q₂) q₁ := by
          rw [Nat.gcd_comm, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hmod.trans hprod
    have hc_sum2 : Nat.Coprime (p.1 * q₂ + p.2 * q₁) q₂ := by
      have hprod : Nat.Coprime (p.2 * q₁) q₂ := hc2.mul_left hcop
      have : (p.1 * q₂ + p.2 * q₁) % q₂ = (p.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      have hmod : Nat.gcd (p.1 * q₂ + p.2 * q₁) q₂ = Nat.gcd (p.2 * q₁) q₂ := by
        rw [Nat.gcd_comm, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hmod.trans hprod
    have hcsum : Nat.Coprime (p.1 * q₂ + p.2 * q₁) (q₁ * q₂) := hc_sum1.mul_right hc_sum2
    have hmod : Nat.gcd ((p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)) (q₁ * q₂) =
        Nat.gcd (p.1 * q₂ + p.2 * q₁) (q₁ * q₂) := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hmod.trans hcsum
  have hinj : Set.InjOn f ((redRes q₁ ×ˢ redRes q₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp r hr hfeq
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    obtain ⟨hr1, hr2⟩ := mem_product.mp hr
    have hp1_lt : p.1 < q₁ := mem_range.mp (mem_filter.mp hp1).1
    have hp2_lt : p.2 < q₂ := mem_range.mp (mem_filter.mp hp2).1
    have hr1_lt : r.1 < q₁ := mem_range.mp (mem_filter.mp hr1).1
    have hr2_lt : r.2 < q₂ := mem_range.mp (mem_filter.mp hr2).1
    have hmod_all : p.1 * q₂ + p.2 * q₁ ≡ r.1 * q₂ + r.2 * q₁ [MOD q₁ * q₂] := hfeq
    have hmod1 : p.1 * q₂ + p.2 * q₁ ≡ r.1 * q₂ + r.2 * q₁ [MOD q₁] :=
      hmod_all.of_dvd (dvd_mul_right q₁ q₂)
    have hmod2 : p.1 * q₂ + p.2 * q₁ ≡ r.1 * q₂ + r.2 * q₁ [MOD q₂] :=
      hmod_all.of_dvd (dvd_mul_left q₂ q₁)
    have h1 : p.1 * q₂ ≡ r.1 * q₂ [MOD q₁] := by
      change (p.1 * q₂) % q₁ = (r.1 * q₂) % q₁
      have e1 : (p.1 * q₂ + p.2 * q₁) % q₁ = (p.1 * q₂) % q₁ := Nat.add_mul_mod_self_right _ _ _
      have e2 : (r.1 * q₂ + r.2 * q₁) % q₁ = (r.1 * q₂) % q₁ := Nat.add_mul_mod_self_right _ _ _
      exact e1.symm.trans (hmod1.trans e2)
    have h2 : p.2 * q₁ ≡ r.2 * q₁ [MOD q₂] := by
      change (p.2 * q₁) % q₂ = (r.2 * q₁) % q₂
      have e1 : (p.1 * q₂ + p.2 * q₁) % q₂ = (p.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      have e2 : (r.1 * q₂ + r.2 * q₁) % q₂ = (r.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      exact e1.symm.trans (hmod2.trans e2)
    have hp1_eq : p.1 = r.1 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp1_lt, Nat.mod_eq_of_lt hr1_lt] at hc
      exact hc
    have hp2_eq : p.2 = r.2 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp2_lt, Nat.mod_eq_of_lt hr2_lt] at hc
      exact hc
    exact Prod.ext hp1_eq hp2_eq
  refine ⟨hinj, ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact hmaps p hp
  · rw [card_image_of_injOn hinj, card_product, card_redRes, card_redRes, card_redRes,
      Nat.totient_mul hcop]

lemma G_gauss_mul (q₁ q₂ a : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    G_gauss (q₁ * q₂) a = G_gauss q₁ (a * q₂) * G_gauss q₂ (a * q₁) := by
  have hbij := redRes_crt_bij q₁ q₂ hq₁ hq₂ hcop
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hq : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hq₂R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂.ne'
  simp only [G_gauss_eq_sum_redRes]
  rw [← hbij.2, Finset.sum_image (fun x hx y hy h => hbij.1 hx hy h), Finset.sum_product]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl (fun r₂ _ => ?_))
  have hmod : (a * (f (r₁, r₂)) ^ 2) % (q₁ * q₂) = (a * (r₁ * q₂ + r₂ * q₁) ^ 2) % (q₁ * q₂) := by
    dsimp only [f]
    have hsq : ((r₁ * q₂ + r₂ * q₁) % (q₁ * q₂)) ^ 2 % (q₁ * q₂) =
        (r₁ * q₂ + r₂ * q₁) ^ 2 % (q₁ * q₂) := by
      rw [pow_two, pow_two, ← Nat.mul_mod]
    rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
  have hstep1 : ePhase ((a : ℝ) * ((f (r₁, r₂) : ℕ) : ℝ) ^ 2 / ((q₁ * q₂ : ℕ) : ℝ)) =
      ePhase ((a : ℝ) * ((r₁ * q₂ + r₂ * q₁ : ℕ) : ℝ) ^ 2 / ((q₁ * q₂ : ℕ) : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using
      ePhase_rat_mod (q₁ * q₂) hq (a * f (r₁, r₂) ^ 2) (a * (r₁ * q₂ + r₂ * q₁) ^ 2) hmod
  rw [hstep1, ← ePhase_add]
  have halg : (a : ℝ) * ((r₁ * q₂ + r₂ * q₁ : ℕ) : ℝ) ^ 2 / ((q₁ * q₂ : ℕ) : ℝ) =
      (((a * q₂ : ℕ) : ℝ) * (r₁ : ℝ) ^ 2 / (q₁ : ℝ) +
        ((a * q₁ : ℕ) : ℝ) * (r₂ : ℝ) ^ 2 / (q₂ : ℝ)) + ((2 * a * r₁ * r₂ : ℕ) : ℝ) := by
    push_cast
    field_simp [hq₁R, hq₂R]
    ring
  rw [halg, ePhase_add, ePhase_nat, mul_one]

theorem A_sing_mul (q₁ q₂ N : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    A_sing (q₁ * q₂) N = A_sing q₁ N * A_sing q₂ N := by
  have hbij := redRes_crt_bij q₁ q₂ hq₁ hq₂ hcop
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hq : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hq₂R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂.ne'
  unfold A_sing
  change (((Nat.totient (q₁ * q₂) : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a ∈ redRes (q₁ * q₂), G_gauss (q₁ * q₂) a ^ 5 *
        ePhase (-((a : ℝ) * (N : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
    ((((Nat.totient q₁ : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a₁ ∈ redRes q₁, G_gauss q₁ a₁ ^ 5 * ePhase (-((a₁ : ℝ) * (N : ℝ) / (q₁ : ℝ)))) *
    ((((Nat.totient q₂ : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a₂ ∈ redRes q₂, G_gauss q₂ a₂ ^ 5 * ePhase (-((a₂ : ℝ) * (N : ℝ) / (q₂ : ℝ))))
  rw [Nat.totient_mul hcop, Nat.cast_mul, mul_pow, Complex.ofReal_mul, mul_inv]
  have hsum : ∑ a ∈ redRes (q₁ * q₂), G_gauss (q₁ * q₂) a ^ 5 *
        ePhase (-((a : ℝ) * (N : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
      (∑ a₁ ∈ redRes q₁, G_gauss q₁ a₁ ^ 5 * ePhase (-((a₁ : ℝ) * (N : ℝ) / (q₁ : ℝ)))) *
      (∑ a₂ ∈ redRes q₂, G_gauss q₂ a₂ ^ 5 * ePhase (-((a₂ : ℝ) * (N : ℝ) / (q₂ : ℝ)))) := by
    rw [← hbij.2, Finset.sum_image (fun x hx y hy h => hbij.1 hx hy h), Finset.sum_product,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun a₂ _ => ?_))
    rw [G_gauss_mul q₁ q₂ (f (a₁, a₂)) hq₁ hq₂ hcop, mul_pow]
    have hG1 : G_gauss q₁ (f (a₁, a₂) * q₂) = G_gauss q₁ a₁ := by
      have hm : (f (a₁, a₂) * q₂) % q₁ = (a₁ * q₂ ^ 2) % q₁ := by
        dsimp only [f]
        have hdv : q₁ ∣ q₁ * q₂ := dvd_mul_right q₁ q₂
        have h1 : (a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) % q₁ = (a₁ * q₂ + a₂ * q₁) % q₁ :=
          Nat.mod_mod_of_dvd _ hdv
        calc ((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) * q₂) % q₁
            = (((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) % q₁) * (q₂ % q₁)) % q₁ := Nat.mul_mod _ _ _
          _ = (((a₁ * q₂ + a₂ * q₁) % q₁) * (q₂ % q₁)) % q₁ := by rw [h1]
          _ = (((a₁ * q₂) % q₁) * (q₂ % q₁)) % q₁ := by rw [Nat.add_mul_mod_self_right]
          _ = (a₁ * q₂ * q₂) % q₁ := (Nat.mul_mod _ _ _).symm
          _ = (a₁ * q₂ ^ 2) % q₁ := by ring_nf
      rw [G_gauss_mod q₁ _ _ hq₁ hm, G_gauss_mul_sq q₁ a₁ q₂ hq₁ hcop.symm]
    have hG2 : G_gauss q₂ (f (a₁, a₂) * q₁) = G_gauss q₂ a₂ := by
      have hm : (f (a₁, a₂) * q₁) % q₂ = (a₂ * q₁ ^ 2) % q₂ := by
        dsimp only [f]
        have hdv : q₂ ∣ q₁ * q₂ := dvd_mul_left q₂ q₁
        have h1 : (a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) % q₂ = (a₁ * q₂ + a₂ * q₁) % q₂ :=
          Nat.mod_mod_of_dvd _ hdv
        calc ((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) * q₁) % q₂
            = (((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) % q₂) * (q₁ % q₂)) % q₂ := Nat.mul_mod _ _ _
          _ = (((a₁ * q₂ + a₂ * q₁) % q₂) * (q₁ % q₂)) % q₂ := by rw [h1]
          _ = (((a₂ * q₁) % q₂) * (q₁ % q₂)) % q₂ := by
                rw [add_comm (a₁ * q₂), Nat.add_mul_mod_self_right]
          _ = (a₂ * q₁ * q₁) % q₂ := (Nat.mul_mod _ _ _).symm
          _ = (a₂ * q₁ ^ 2) % q₂ := by ring_nf
      rw [G_gauss_mod q₂ _ _ hq₂ hm, G_gauss_mul_sq q₂ a₂ q₁ hq₂ hcop]
    have hph : ePhase (-(((f (a₁, a₂) : ℕ) : ℝ) * (N : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
        ePhase (-((a₁ : ℝ) * (N : ℝ) / (q₁ : ℝ))) * ePhase (-((a₂ : ℝ) * (N : ℝ) / (q₂ : ℝ))) := by
      have hmod : (f (a₁, a₂) * N) % (q₁ * q₂) = ((a₁ * q₂ + a₂ * q₁) * N) % (q₁ * q₂) := by
        dsimp only [f]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hstep := ePhase_neg_rat_mod (q₁ * q₂) hq (f (a₁, a₂) * N) ((a₁ * q₂ + a₂ * q₁) * N) hmod
      have heq : -((((a₁ * q₂ + a₂ * q₁) * N : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
          -((a₁ : ℝ) * (N : ℝ) / (q₁ : ℝ)) + -((a₂ : ℝ) * (N : ℝ) / (q₂ : ℝ)) := by
        push_cast
        field_simp [hq₁R, hq₂R]
        ring
      have hlhs : -(((f (a₁, a₂) * N : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
          -(((f (a₁, a₂) : ℕ) : ℝ) * (N : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by push_cast; rfl
      rw [← hlhs, hstep, heq, ePhase_add]
    rw [hG1, hG2, hph]
    ring
  rw [hsum]
  ring

lemma A_sing_one (N : ℕ) : A_sing 1 N = 1 := by
  unfold A_sing G_gauss
  have hr : (range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  rw [hr]
  simp [ePhase_zero]

lemma A_sing_im_eq_zero (q N : ℕ) : (A_sing q N).im = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp [A_sing]
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [← Complex.conj_eq_iff_im]
  unfold A_sing
  change conj ((((Nat.totient q : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a ∈ redRes q, G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))) =
    (((Nat.totient q : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a ∈ redRes q, G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))
  rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  let inv : ℕ → ℕ := fun a => (q - a) % q
  have hinv_maps : ∀ a ∈ redRes q, inv a ∈ redRes q := by
    intro a ha
    have ha_lt : a < q := mem_range.mp (mem_filter.mp ha).1
    have ha_cop : Nat.Coprime a q := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq0), ?_⟩
    by_cases ha0 : a = 0
    · subst ha0
      simpa [inv] using ha_cop
    · have hsub_lt : q - a < q := by omega
      have hinv_eq : inv a = q - a := Nat.mod_eq_of_lt hsub_lt
      rw [hinv_eq]
      exact (Nat.coprime_self_sub_left ha_lt.le).mpr ha_cop
  have hinv_invol : ∀ a ∈ redRes q, inv (inv a) = a := by
    intro a ha
    have ha_lt : a < q := mem_range.mp (mem_filter.mp ha).1
    by_cases ha0 : a = 0
    · subst ha0
      simp [inv]
    · have h1 : inv a = q - a := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      dsimp only [inv]
      have h2 : q - (q - a) = a := by omega
      rw [h2]
      exact Nat.mod_eq_of_lt ha_lt
  refine Finset.sum_nbij inv hinv_maps
    (fun a ha b hb h => by
      have h1 := congrArg inv h
      rwa [hinv_invol a ha, hinv_invol b hb] at h1)
    (fun b hb => ⟨inv b, hinv_maps b hb, hinv_invol b hb⟩) ?_
  intro a ha
  have ha_lt : a < q := mem_range.mp (mem_filter.mp ha).1
  rw [map_mul, map_pow, star_ePhase]
  have hG : conj (G_gauss q a) = G_gauss q (inv a) := by
    simp only [G_gauss_eq_sum_redRes, map_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [star_ePhase]
    by_cases ha0 : a = 0
    · subst ha0
      simp [inv, ePhase_zero]
    · have h1 : inv a = q - a := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have heq : -((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) + ((r ^ 2 : ℕ) : ℝ) =
          (((q - a : ℕ) : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) := by
        rw [Nat.cast_sub ha_lt.le]
        push_cast
        field_simp [hqR]
        ring
      rw [← heq]
      have hcast : ((r ^ 2 : ℕ) : ℝ) = (((r ^ 2 : ℕ) : ℤ) : ℝ) := by norm_cast
      rw [hcast, ePhase_add_int]
  have hph : ePhase (- -((a : ℝ) * (N : ℝ) / (q : ℝ))) =
      ePhase (-(((inv a : ℕ) : ℝ) * (N : ℝ) / (q : ℝ))) := by
    rw [neg_neg]
    by_cases ha0 : a = 0
    · subst ha0
      simp [inv, ePhase_zero]
    · have h1 : inv a = q - a := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have heq : (a : ℝ) * (N : ℝ) / (q : ℝ) + ((-(N : ℤ) : ℤ) : ℝ) =
          -(((q - a : ℕ) : ℝ) * (N : ℝ) / (q : ℝ)) := by
        rw [Nat.cast_sub ha_lt.le]
        push_cast
        field_simp [hqR]
        ring
      rw [← ePhase_add_int _ (-(N : ℤ))]
      congr 1
  rw [hG, hph]

/-! ## Vanishing of Higher Prime-Power Gauss Sums -/

private lemma geom_sum_ePhase_prime_eq_zero (p m : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ m) :
    (∑ v ∈ range p, ePhase ((m : ℝ) * (v : ℝ) / (p : ℝ))) = 0 := by
  let z : ℂ := ePhase ((m : ℝ) / (p : ℝ))
  have hz_pow : ∀ v : ℕ, ePhase ((m : ℝ) * (v : ℝ) / (p : ℝ)) = z ^ v := by
    intro v
    induction v with
    | zero => simp [ePhase_zero]
    | succ k ih =>
      rw [pow_succ, ← ih, ← ePhase_add]
      congr 1
      push_cast
      ring
  have hz_ne : z ≠ 1 := by
    intro h1
    unfold z ePhase at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hmul : ((m : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      apply mul_left_cancel₀ h2pi
      have hk' : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        ring
      rw [hk']
      simpa [mul_assoc] using hk
    have hR : (m : ℝ) / (p : ℝ) = (k : ℝ) := by
      have := congrArg Complex.re hmul
      simpa using this
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmk : (m : ℝ) = (k : ℝ) * (p : ℝ) := (div_eq_iff hpR).mp hR
    have hmkZ : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hmk
    have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
    exact hnd (Int.natCast_dvd_natCast.mp hdvdZ)
  have hzp : z ^ p = 1 := by
    rw [← hz_pow p]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have harg : (m : ℝ) * (p : ℝ) / (p : ℝ) = (m : ℝ) := mul_div_cancel_right₀ _ hpR
    rw [harg, ePhase_nat]
  calc ∑ v ∈ range p, ePhase ((m : ℝ) * (v : ℝ) / (p : ℝ))
      = ∑ v ∈ range p, z ^ v := Finset.sum_congr rfl (fun v _ => hz_pow v)
    _ = (z ^ p - 1) / (z - 1) := geom_sum_eq hz_ne p
    _ = 0 := by rw [hzp, sub_self, zero_div]

theorem G_gauss_odd_prime_pow_eq_zero (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ≤ k) (ha : Nat.Coprime a p) : G_gauss (p ^ k) a = 0 := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hpk : p ^ k = p ^ (k - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp.pos (k - 1)
  let f : ℕ × ℕ → ℕ := fun uv => uv.1 + uv.2 * p ^ (k - 1)
  have hmaps : ∀ uv ∈ redRes (p ^ (k - 1)) ×ˢ range p, f uv ∈ redRes (p ^ k) := by
    intro uv huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hu_lt : uv.1 < p ^ (k - 1) := mem_range.mp (mem_filter.mp hu).1
    have hu_cop : Nat.Coprime uv.1 (p ^ (k - 1)) := (mem_filter.mp hu).2
    have hv_lt : uv.2 < p := mem_range.mp hv
    have hlt : f uv < p ^ k := by
      dsimp only [f]
      rw [hpk]
      calc uv.1 + uv.2 * p ^ (k - 1) < p ^ (k - 1) + uv.2 * p ^ (k - 1) := Nat.add_lt_add_right hu_lt _
        _ = (uv.2 + 1) * p ^ (k - 1) := by ring
        _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ hv_lt
        _ = p ^ (k - 1) * p := mul_comm _ _
    have hcop_p : Nat.Coprime (f uv) p := by
      have hu_p : Nat.Coprime uv.1 p :=
        hu_cop.coprime_dvd_right (dvd_pow_self p (by omega : k - 1 ≠ 0))
      have hdvd : p ∣ uv.2 * p ^ (k - 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega : k - 1 ≠ 0)) _
      obtain ⟨t, ht⟩ := hdvd
      dsimp only [f]
      rw [ht]
      have hmod : (uv.1 + p * t) % p = uv.1 % p := by
        rw [mul_comm, Nat.add_mul_mod_self_right]
      have hgcd : Nat.gcd (uv.1 + p * t) p = Nat.gcd uv.1 p := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hgcd.trans hu_p
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hcop_p.pow_right k⟩
  have hinj : Set.InjOn f ((redRes (p ^ (k - 1)) ×ˢ range p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro uv huv xy hxy hfeq
    have hu_lt : uv.1 < p ^ (k - 1) := mem_range.mp (mem_filter.mp (mem_product.mp huv).1).1
    have hx_lt : xy.1 < p ^ (k - 1) := mem_range.mp (mem_filter.mp (mem_product.mp hxy).1).1
    have h1 : uv.1 = xy.1 := by
      have hm := congrArg (fun n => n % p ^ (k - 1)) hfeq
      dsimp only [f] at hm
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hx_lt] at hm
      exact hm
    have h2 : uv.2 = xy.2 := by
      dsimp only [f] at hfeq
      rw [h1] at hfeq
      have hmul := Nat.add_left_cancel hfeq
      exact Nat.eq_of_mul_eq_mul_right hpk1_pos hmul
    exact Prod.ext h1 h2
  have himg : (redRes (p ^ (k - 1)) ×ˢ range p).image f = redRes (p ^ k) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨uv, huv, rfl⟩ := mem_image.mp hx
      exact hmaps uv huv
    · rw [card_image_of_injOn hinj, card_product, card_redRes, card_redRes, card_range,
        Nat.totient_prime_pow hp (by omega : 0 < k - 1),
        Nat.totient_prime_pow hp (by omega : 0 < k)]
      have hpow : p ^ (k - 1 - 1) * (p - 1) * p = p ^ (k - 1) * (p - 1) := by
        have hstep : p ^ (k - 1 - 1) * p = p ^ (k - 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        calc p ^ (k - 1 - 1) * (p - 1) * p = (p ^ (k - 1 - 1) * p) * (p - 1) := by ring
          _ = p ^ (k - 1) * (p - 1) := by rw [hstep]
      exact hpow.ge
  simp only [G_gauss_eq_sum_redRes]
  rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
  refine Finset.sum_eq_zero (fun u hu => ?_)
  have hu_p : Nat.Coprime u p :=
    (mem_filter.mp hu).2.coprime_dvd_right (dvd_pow_self p (by omega : k - 1 ≠ 0))
  have hterm : ∀ v : ℕ,
      ePhase ((a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ)) =
        ePhase ((a : ℝ) * (u : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ)) *
          ePhase (((2 * a * u : ℕ) : ℝ) * (v : ℝ) / (p : ℝ)) := by
    intro v
    have h2k : k ≤ 2 * (k - 1) := by omega
    have hpow_dvd : p ^ k ∣ (p ^ (k - 1)) ^ 2 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    obtain ⟨t, ht⟩ := hpow_dvd
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpkR : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpk_pos.ne'
    have hpk1R : ((p ^ (k - 1) : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) / (p : ℝ) := by
      rw [hpk, Nat.cast_mul, mul_div_cancel_right₀ _ hpR]
    have hsq : (f (u, v) : ℝ) ^ 2 = (u : ℝ) ^ 2 + 2 * (u : ℝ) * (v : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) +
        (v : ℝ) ^ 2 * ((p ^ k : ℕ) : ℝ) * (t : ℝ) := by
      dsimp only [f]
      have htR : ((p ^ (k - 1) : ℕ) : ℝ) ^ 2 = ((p ^ k : ℕ) : ℝ) * (t : ℝ) := by
        exact_mod_cast ht
      push_cast at htR ⊢
      linear_combination (v : ℝ) ^ 2 * htR
    have halg : (a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) =
        ((a : ℝ) * (u : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) +
          ((2 * a * u : ℕ) : ℝ) * (v : ℝ) / (p : ℝ)) + ((a * v ^ 2 * t : ℕ) : ℝ) := by
      rw [hsq, hpk1R]
      push_cast
      field_simp [hpR, hpkR]
    rw [halg, ePhase_add, ePhase_nat, mul_one, ePhase_add]
  have hsum_eq : (∑ v ∈ range p, ePhase ((a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ))) =
      ePhase ((a : ℝ) * (u : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ)) *
        ∑ v ∈ range p, ePhase (((2 * a * u : ℕ) : ℝ) * (v : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hterm v)
  rw [hsum_eq]
  have hnd : ¬ p ∣ 2 * a * u := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2a | hu_dvd
    · rcases hp.dvd_mul.mp h2a with h2 | ha_dvd
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd ha_dvd (dvd_refl p))
    · exact hp.not_dvd_one (hu_p.gcd_eq_one ▸ Nat.dvd_gcd hu_dvd (dvd_refl p))
  rw [geom_sum_ePhase_prime_eq_zero p (2 * a * u) hp hnd, mul_zero]

theorem A_sing_odd_prime_pow_eq_zero (p k N : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k) :
    A_sing (p ^ k) N = 0 := by
  unfold A_sing
  have hzero : ∑ a ∈ (range (p ^ k)).filter (fun a => Nat.Coprime a (p ^ k)),
      G_gauss (p ^ k) a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / ((p ^ k : ℕ) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero (fun a ha => ?_)
    have ha_p : Nat.Coprime a p :=
      (mem_filter.mp ha).2.coprime_dvd_right (dvd_pow_self p (by omega : k ≠ 0))
    rw [G_gauss_odd_prime_pow_eq_zero p k a hp hp2 hk ha_p]
    simp
  rw [hzero, mul_zero]

theorem G_gauss_two_pow_eq_zero (k a : ℕ) (hk : 4 ≤ k) (ha : Nat.Coprime a (2 ^ k)) :
    G_gauss (2 ^ k) a = 0 := by
  have hk2 : 2 ≤ k - 2 := by omega
  have h2k : 2 ^ k = 2 ^ (k - 2) * 4 := by
    have : 2 ^ k = 2 ^ (k - 2) * 2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simpa using this
  have h2k_pos : 0 < 2 ^ k := by positivity
  have h2k2_pos : 0 < 2 ^ (k - 2) := by positivity
  let f : ℕ × ℕ → ℕ := fun uv => uv.1 + uv.2 * 2 ^ (k - 2)
  have hmaps : ∀ uv ∈ redRes (2 ^ (k - 2)) ×ˢ range 4, f uv ∈ redRes (2 ^ k) := by
    intro uv huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hu_lt : uv.1 < 2 ^ (k - 2) := mem_range.mp (mem_filter.mp hu).1
    have hu_cop : Nat.Coprime uv.1 (2 ^ (k - 2)) := (mem_filter.mp hu).2
    have hv_lt : uv.2 < 4 := mem_range.mp hv
    have hlt : f uv < 2 ^ k := by
      dsimp only [f]
      rw [h2k]
      calc uv.1 + uv.2 * 2 ^ (k - 2) < 2 ^ (k - 2) + uv.2 * 2 ^ (k - 2) := Nat.add_lt_add_right hu_lt _
        _ = (uv.2 + 1) * 2 ^ (k - 2) := by ring
        _ ≤ 4 * 2 ^ (k - 2) := Nat.mul_le_mul_right _ hv_lt
        _ = 2 ^ (k - 2) * 4 := mul_comm _ _
    have hcop2 : Nat.Coprime (f uv) 2 := by
      have hu2 : Nat.Coprime uv.1 2 :=
        hu_cop.coprime_dvd_right (dvd_pow_self 2 (by omega : k - 2 ≠ 0))
      have hdvd : 2 ∣ uv.2 * 2 ^ (k - 2) :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : k - 2 ≠ 0)) _
      obtain ⟨t, ht⟩ := hdvd
      dsimp only [f]
      rw [ht]
      have hmod : (uv.1 + 2 * t) % 2 = uv.1 % 2 := by
        rw [mul_comm, Nat.add_mul_mod_self_right]
      have hgcd : Nat.gcd (uv.1 + 2 * t) 2 = Nat.gcd uv.1 2 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hgcd.trans hu2
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hcop2.pow_right k⟩
  have hinj : Set.InjOn f ((redRes (2 ^ (k - 2)) ×ˢ range 4 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro uv huv xy hxy hfeq
    have hu_lt : uv.1 < 2 ^ (k - 2) := mem_range.mp (mem_filter.mp (mem_product.mp huv).1).1
    have hx_lt : xy.1 < 2 ^ (k - 2) := mem_range.mp (mem_filter.mp (mem_product.mp hxy).1).1
    have h1 : uv.1 = xy.1 := by
      have hm := congrArg (fun n => n % 2 ^ (k - 2)) hfeq
      dsimp only [f] at hm
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hx_lt] at hm
      exact hm
    have h2 : uv.2 = xy.2 := by
      dsimp only [f] at hfeq
      rw [h1] at hfeq
      exact Nat.eq_of_mul_eq_mul_right h2k2_pos (Nat.add_left_cancel hfeq)
    exact Prod.ext h1 h2
  have himg : (redRes (2 ^ (k - 2)) ×ˢ range 4).image f = redRes (2 ^ k) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨uv, huv, rfl⟩ := mem_image.mp hx
      exact hmaps uv huv
    · rw [card_image_of_injOn hinj, card_product, card_redRes, card_redRes, card_range,
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k - 2),
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
      have hpow : 2 ^ (k - 2 - 1) * (2 - 1) * 4 = 2 ^ (k - 1) * (2 - 1) := by
        have hstep : 2 ^ (k - 2 - 1) * 2 ^ 2 = 2 ^ (k - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc 2 ^ (k - 2 - 1) * (2 - 1) * 4 = (2 ^ (k - 2 - 1) * 2 ^ 2) * (2 - 1) := by ring
          _ = 2 ^ (k - 1) * (2 - 1) := by rw [hstep]
      exact hpow.ge
  simp only [G_gauss_eq_sum_redRes]
  rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
  refine Finset.sum_eq_zero (fun u hu => ?_)
  have ha2 : Nat.Coprime a 2 := ha.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))
  have hu2 : Nat.Coprime u 2 :=
    (mem_filter.mp hu).2.coprime_dvd_right (dvd_pow_self 2 (by omega : k - 2 ≠ 0))
  have hau_odd : (a * u) % 2 = 1 := by
    have hcop := ha2.mul_left hu2
    have hnd : ¬ 2 ∣ a * u := fun hd =>
      Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl 2))
    omega
  have hterm : ∀ v : ℕ,
      ePhase ((a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) =
        ePhase ((a : ℝ) * (u : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) *
          ePhase (((a * u : ℕ) : ℝ) * (v : ℝ) / 2) := by
    intro v
    have hpow_dvd : 2 ^ k ∣ (2 ^ (k - 2)) ^ 2 := by
      rw [← pow_mul]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨t, ht⟩ := hpow_dvd
    have h2kR : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2k_pos.ne'
    have h2k2R : ((2 ^ (k - 2) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) / 4 := by
      rw [h2k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hsq : (f (u, v) : ℝ) ^ 2 = (u : ℝ) ^ 2 + 2 * (u : ℝ) * (v : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ) +
        (v : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) * (t : ℝ) := by
      dsimp only [f]
      have htR : ((2 ^ (k - 2) : ℕ) : ℝ) ^ 2 = ((2 ^ k : ℕ) : ℝ) * (t : ℝ) := by
        exact_mod_cast ht
      push_cast at htR ⊢
      linear_combination (v : ℝ) ^ 2 * htR
    have halg : (a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) =
        ((a : ℝ) * (u : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) +
          ((a * u : ℕ) : ℝ) * (v : ℝ) / 2) + ((a * v ^ 2 * t : ℕ) : ℝ) := by
      rw [hsq, h2k2R]
      push_cast
      field_simp [h2kR]
      ring
    rw [halg, ePhase_add, ePhase_nat, mul_one, ePhase_add]
  have hsum_eq : (∑ v ∈ range 4, ePhase ((a : ℝ) * ((f (u, v) : ℕ) : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ))) =
      ePhase ((a : ℝ) * (u : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) *
        ∑ v ∈ range 4, ePhase (((a * u : ℕ) : ℝ) * (v : ℝ) / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hterm v)
  rw [hsum_eq]
  have hhalf : ePhase (((a * u : ℕ) : ℝ) / 2) = -1 := by
    have hm : (a * u) % 2 = 1 % 2 := by omega
    have h1 := ePhase_rat_mod 2 (by norm_num) (a * u) 1 hm
    rw [Nat.cast_one, Nat.cast_ofNat] at h1
    rw [h1]
    unfold ePhase
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) / 2 : ℝ) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have h4zero : (∑ v ∈ range 4, ePhase (((a * u : ℕ) : ℝ) * (v : ℝ) / 2)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ePhase (((a * u : ℕ) : ℝ) * ((0 : ℕ) : ℝ) / 2) = 1 := by simp [ePhase_zero]
    have h1 : ePhase (((a * u : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2) = -1 := by simpa using hhalf
    have h2 : ePhase (((a * u : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2) = 1 := by
      have : ((a * u : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 = ((a * u : ℕ) : ℝ) := by push_cast; ring
      rw [this, ePhase_nat]
    have h3 : ePhase (((a * u : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / 2) = -1 := by
      have : ((a * u : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / 2 = ((a * u : ℕ) : ℝ) / 2 + ((a * u : ℕ) : ℝ) := by
        push_cast
        ring
      rw [this, ePhase_add, ePhase_nat, mul_one, hhalf]
    rw [h0, h1, h2, h3]
    ring
  rw [h4zero, mul_zero]

theorem A_sing_two_pow_eq_zero (k N : ℕ) (hk : 4 ≤ k) : A_sing (2 ^ k) N = 0 := by
  unfold A_sing
  have hzero : ∑ a ∈ (range (2 ^ k)).filter (fun a => Nat.Coprime a (2 ^ k)),
      G_gauss (2 ^ k) a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / ((2 ^ k : ℕ) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero (fun a ha => ?_)
    rw [G_gauss_two_pow_eq_zero k a hk (mem_filter.mp ha).2]
    simp
  rw [hzero, mul_zero]

/-! ## Explicit Local Factors for p = 2, 3, 5 -/

lemma A_sing_two_eq (N : ℕ) (hN : N % 24 = 5) : A_sing 2 N = 1 := by
  unfold A_sing G_gauss
  have hred : (range 2).filter (fun a => Nat.Coprime a 2) = {1} := by decide
  rw [hred]
  simp only [Finset.sum_singleton, Nat.totient_two]
  have h1 : ePhase ((1 : ℝ) * (1 : ℝ) ^ 2 / 2) ^ 5 * ePhase (-((1 : ℝ) * (N : ℝ) / 2)) =
      ePhase (((5 : ℝ) - (N : ℝ)) / 2) := by
    have hpow : ePhase ((1 : ℝ) * (1 : ℝ) ^ 2 / 2) ^ 5 = ePhase ((5 : ℝ) / 2) := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      ring
    rw [hpow, ← ePhase_add]
    congr 1
    ring
  have hdiv : ((5 : ℝ) - (N : ℝ)) / 2 = ((((5 : ℤ) - (N : ℤ)) / 2 : ℤ) : ℝ) := by
    have h2 : (2 : ℤ) ∣ (5 : ℤ) - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := h2
    have hdivZ : ((5 : ℤ) - (N : ℤ)) / 2 = k := by omega
    rw [hdivZ]
    have hkR : (5 : ℝ) - (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    linarith
  have hph1 : ePhase (((5 : ℝ) - (N : ℝ)) / 2) = 1 := by
    rw [hdiv, ePhase_int]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_pow, Complex.ofReal_one, inv_one, one_mul]
  simpa only [one_mul, one_pow] using h1.trans hph1

lemma A_sing_four_eq (N : ℕ) (hN : N % 24 = 5) : A_sing 4 N = 2 := by
  unfold A_sing G_gauss
  have hred : (range 4).filter (fun a => Nat.Coprime a 4) = {1, 3} := by decide
  have htot : Nat.totient 4 = 2 := by decide
  rw [hred, htot]
  have hG : ∀ a : ℕ, (∑ r ∈ ({1, 3} : Finset ℕ), ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 4)) =
      2 * ePhase ((a : ℝ) / 4) := by
    intro a
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    have h9 : ePhase ((a : ℝ) * ((3 : ℕ) : ℝ) ^ 2 / 4) = ePhase ((a : ℝ) / 4) := by
      have : (a : ℝ) * ((3 : ℕ) : ℝ) ^ 2 / 4 = (a : ℝ) / 4 + ((2 * a : ℕ) : ℝ) := by
        push_cast
        ring
      rw [this, ePhase_add, ePhase_nat, mul_one]
    rw [h9]
    have h1 : (a : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / 4 = (a : ℝ) / 4 := by push_cast; ring
    rw [h1]
    ring
  have hterm : ∀ a : ℕ,
      (2 * ePhase ((a : ℝ) / 4)) ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 4)) = 32 := by
    intro a
    have hpow : ePhase ((a : ℝ) / 4) ^ 5 = ePhase ((5 * (a : ℝ)) / 4) := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      ring
    rw [mul_pow, hpow, mul_assoc, ← ePhase_add]
    have h4 : (4 : ℤ) ∣ (5 : ℤ) - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := h4
    have harg : 5 * (a : ℝ) / 4 + -((a : ℝ) * (N : ℝ) / 4) = (((a : ℤ) * k : ℤ) : ℝ) := by
      have hkR : (5 : ℝ) - (N : ℝ) = 4 * (k : ℝ) := by exact_mod_cast hk
      push_cast
      linear_combination (a : ℝ) / 4 * hkR
    rw [harg, ePhase_int, mul_one]
    norm_num
  simp only [Nat.cast_ofNat]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), hG 1, hG 3, hterm 1, hterm 3]
  norm_num

lemma A_sing_eight_eq (N : ℕ) (hN : N % 24 = 5) : A_sing 8 N = 4 := by
  unfold A_sing G_gauss
  have hred : (range 8).filter (fun a => Nat.Coprime a 8) = {1, 3, 5, 7} := by decide
  have htot : Nat.totient 8 = 4 := by decide
  rw [hred, htot]
  have hG : ∀ a : ℕ, (∑ r ∈ ({1, 3, 5, 7} : Finset ℕ), ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 8)) =
      4 * ePhase ((a : ℝ) / 8) := by
    intro a
    have hsq : ∀ r ∈ ({1, 3, 5, 7} : Finset ℕ),
        ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 8) = ePhase ((a : ℝ) / 8) := by
      intro r hr
      have hm : (a * r ^ 2) % 8 = a % 8 := by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      have h := ePhase_rat_mod 8 (by norm_num) (a * r ^ 2) a hm
      simpa [Nat.cast_mul, Nat.cast_pow] using h
    rw [Finset.sum_congr rfl hsq, Finset.sum_const]
    have hc : ({1, 3, 5, 7} : Finset ℕ).card = 4 := by decide
    rw [hc]
    norm_num
  have hterm : ∀ a : ℕ,
      (4 * ePhase ((a : ℝ) / 8)) ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 8)) = 1024 := by
    intro a
    have hpow : ePhase ((a : ℝ) / 8) ^ 5 = ePhase ((5 * (a : ℝ)) / 8) := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      ring
    rw [mul_pow, hpow, mul_assoc, ← ePhase_add]
    have h8 : (8 : ℤ) ∣ (5 : ℤ) - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := h8
    have harg : 5 * (a : ℝ) / 8 + -((a : ℝ) * (N : ℝ) / 8) = (((a : ℤ) * k : ℤ) : ℝ) := by
      have hkR : (5 : ℝ) - (N : ℝ) = 8 * (k : ℝ) := by exact_mod_cast hk
      push_cast
      linear_combination (a : ℝ) / 8 * hkR
    rw [harg, ePhase_int, mul_one]
    norm_num
  have hsum : ∑ a ∈ ({1, 3, 5, 7} : Finset ℕ),
      (∑ r ∈ ({1, 3, 5, 7} : Finset ℕ), ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 8)) ^ 5 *
        ePhase (-((a : ℝ) * (N : ℝ) / 8)) = 4 * 1024 := by
    have hcongr : ∀ a ∈ ({1, 3, 5, 7} : Finset ℕ),
        (∑ r ∈ ({1, 3, 5, 7} : Finset ℕ), ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 8)) ^ 5 *
          ePhase (-((a : ℝ) * (N : ℝ) / 8)) = (1024 : ℂ) := by
      intro a _
      rw [hG a, hterm a]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
    have hc : ({1, 3, 5, 7} : Finset ℕ).card = 4 := by decide
    rw [hc]
    norm_num
  simp only [Nat.cast_ofNat]
  rw [hsum]
  norm_num

lemma A_sing_three_eq (N : ℕ) (hN : N % 24 = 5) : A_sing 3 N = 2 := by
  unfold A_sing G_gauss
  have hred : (range 3).filter (fun a => Nat.Coprime a 3) = {1, 2} := by decide
  have htot : Nat.totient 3 = 2 := by decide
  rw [hred, htot]
  have hG : ∀ a : ℕ, (∑ r ∈ ({1, 2} : Finset ℕ), ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 3)) =
      2 * ePhase ((a : ℝ) / 3) := by
    intro a
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h4 : ePhase ((a : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / 3) = ePhase ((a : ℝ) / 3) := by
      have : (a : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / 3 = (a : ℝ) / 3 + (a : ℝ) := by push_cast; ring
      rw [this, ePhase_add, ePhase_nat, mul_one]
    have h1 : (a : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / 3 = (a : ℝ) / 3 := by push_cast; ring
    rw [h4, h1]
    ring
  have hterm : ∀ a : ℕ,
      (2 * ePhase ((a : ℝ) / 3)) ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 3)) = 32 := by
    intro a
    have hpow : ePhase ((a : ℝ) / 3) ^ 5 = ePhase ((5 * (a : ℝ)) / 3) := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      ring
    rw [mul_pow, hpow, mul_assoc, ← ePhase_add]
    have h3 : (3 : ℤ) ∣ (5 : ℤ) - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := h3
    have harg : 5 * (a : ℝ) / 3 + -((a : ℝ) * (N : ℝ) / 3) = (((a : ℤ) * k : ℤ) : ℝ) := by
      have hkR : (5 : ℝ) - (N : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
      push_cast
      linear_combination (a : ℝ) / 3 * hkR
    rw [harg, ePhase_int, mul_one]
    norm_num
  simp only [Nat.cast_ofNat]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hG 1, hG 2, hterm 1, hterm 2]
  norm_num

private lemma finset_sum_pow_five {ι : Type*} (R : Finset ι) (f : ι → ℂ) :
    (∑ r ∈ R, f r) ^ 5 =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
        f r₁ * f r₂ * f r₃ * f r₄ * f r₅ := by
  have hpow : (∑ r ∈ R, f r) ^ 5 =
      (∑ r₁ ∈ R, f r₁) * ((∑ r₂ ∈ R, f r₂) * ((∑ r₃ ∈ R, f r₃) *
        ((∑ r₄ ∈ R, f r₄) * (∑ r₅ ∈ R, f r₅)))) := by ring
  rw [hpow, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r₁ _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r₂ _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r₃ _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r₄ _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r₅ _ => by ring)

private lemma mod5_orth (N m : ℕ) :
    (∑ a ∈ range 5, ePhase (((m : ℝ) - (N : ℝ)) * (a : ℝ) / 5)) =
      if m % 5 = N % 5 then (5 : ℂ) else 0 := by
  by_cases hmod : m % 5 = N % 5
  · rw [if_pos hmod]
    have h5 : (5 : ℤ) ∣ (m : ℤ) - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := h5
    have hterm : ∀ a ∈ range 5, ePhase (((m : ℝ) - (N : ℝ)) * (a : ℝ) / 5) = 1 := by
      intro a _
      have hkR : (m : ℝ) - (N : ℝ) = 5 * (k : ℝ) := by exact_mod_cast hk
      have harg : ((m : ℝ) - (N : ℝ)) * (a : ℝ) / 5 = ((k * (a : ℤ) : ℤ) : ℝ) := by
        rw [hkR]
        push_cast
        ring
      rw [harg, ePhase_int]
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [if_neg hmod]
    have hd_ne : ¬ 5 ∣ ((m + 4 * N) : ℕ) := by omega
    have heq : ∀ a ∈ range 5,
        ePhase (((m : ℝ) - (N : ℝ)) * (a : ℝ) / 5) =
          ePhase (((m + 4 * N : ℕ) : ℝ) * (a : ℝ) / 5) := by
      intro a _
      have harg : ((m + 4 * N : ℕ) : ℝ) * (a : ℝ) / 5 =
          ((m : ℝ) - (N : ℝ)) * (a : ℝ) / 5 + ((N * a : ℕ) : ℝ) := by
        push_cast
        ring
      rw [harg, ePhase_add, ePhase_nat, mul_one]
    rw [Finset.sum_congr rfl heq]
    exact geom_sum_ePhase_prime_eq_zero 5 (m + 4 * N) (by decide) hd_ne

private lemma one_add_A_sing_five_expand (N : ℕ) :
    ∑ a ∈ range 5, G_gauss 5 a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 5)) =
      ∑ r₁ ∈ redRes 5, ∑ r₂ ∈ redRes 5, ∑ r₃ ∈ redRes 5, ∑ r₄ ∈ redRes 5, ∑ r₅ ∈ redRes 5,
        if (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℂ) else 0 := by
  let R := redRes 5
  have hinner : ∀ a ∈ range 5,
      G_gauss 5 a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 5)) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
          ePhase ((((r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) * (a : ℝ) / 5) := by
    intro a _
    rw [G_gauss_eq_sum_redRes]
    change (∑ r ∈ R, ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 5)) ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 5)) = _
    rw [finset_sum_pow_five R (fun r => ePhase ((a : ℝ) * (r : ℝ) ^ 2 / 5))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r₁ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r₂ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r₃ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r₄ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r₅ _ => ?_)
    rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r₂ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r₃ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r₄ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r₅ _ => mod5_orth N (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2))

lemma one_add_A_sing_five_re_ge (N : ℕ) : (5 : ℝ) / 1024 ≤ (1 + A_sing 5 N).re := by
  have hred : redRes 5 = {1, 2, 3, 4} := by decide
  have htot : Nat.totient 5 = 4 := by decide
  have hG0 : G_gauss 5 0 = 4 := by
    rw [G_gauss_eq_sum_redRes, hred]
    simp [ePhase_zero]
  have hrange : range 5 = insert 0 (redRes 5) := by
    rw [hred]
    decide
  have hsum_full : (1 : ℂ) + A_sing 5 N =
      (1024 : ℂ)⁻¹ * ∑ a ∈ range 5, G_gauss 5 a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 5)) := by
    rw [hrange, Finset.sum_insert (by rw [hred]; decide), hG0]
    unfold A_sing
    change (1 : ℂ) + (((Nat.totient 5 : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
        ∑ a ∈ redRes 5, G_gauss 5 a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / 5)) = _
    rw [htot]
    have h0 : ePhase (-((0 : ℕ) * (N : ℝ) / 5)) = 1 := by simp [ePhase_zero]
    rw [h0, mul_one]
    have hcoef : ((((4 : ℕ) : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ = (1024 : ℂ)⁻¹ := by norm_num
    rw [hcoef]
    ring
  let R := redRes 5
  have hre : (1 + A_sing 5 N).re =
      (1 / 1024 : ℝ) * ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
        if (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 := by
    rw [hsum_full, one_add_A_sing_five_expand N]
    have hinv : ((1024 : ℂ)⁻¹) = (((1 / 1024 : ℝ) : ℂ)) := by norm_num
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine congrArg ((1 / 1024 : ℝ) * ·) ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r₁ _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r₂ _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r₃ _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r₄ _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r₅ _ => ?_)
    split_ifs <;> simp
  rw [hre]
  have hwit : ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ r₃ ∈ R, ∃ r₄ ∈ R, ∃ r₅ ∈ R,
      (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 := by
    have hlt : N % 5 < 5 := Nat.mod_lt N (by decide)
    have h1R : 1 ∈ R := by dsimp only [R]; rw [hred]; decide
    have h2R : 2 ∈ R := by dsimp only [R]; rw [hred]; decide
    interval_cases hmod : N % 5
    · exact ⟨1, h1R, 1, h1R, 1, h1R, 1, h1R, 1, h1R, by decide⟩
    · exact ⟨2, h2R, 2, h2R, 1, h1R, 1, h1R, 1, h1R, by decide⟩
    · exact ⟨2, h2R, 2, h2R, 2, h2R, 2, h2R, 1, h1R, by decide⟩
    · exact ⟨2, h2R, 1, h1R, 1, h1R, 1, h1R, 1, h1R, by decide⟩
    · exact ⟨2, h2R, 2, h2R, 2, h2R, 1, h1R, 1, h1R, by decide⟩
  obtain ⟨w₁, hw1, w₂, hw2, w₃, hw3, w₄, hw4, w₅, hw5, hweq⟩ := hwit
  have h5_le : (5 : ℝ) ≤
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
        if (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 := by
    have hnn : ∀ r₁ r₂ r₃ r₄ r₅ : ℕ,
        0 ≤ (if (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0) := by
      intro r₁ r₂ r₃ r₄ r₅; split_ifs <;> norm_num
    calc (5 : ℝ)
        = (if (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 + w₄ ^ 2 + w₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0) := by
          rw [if_pos hweq]
      _ ≤ ∑ r₅ ∈ R, if (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 + w₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 :=
          Finset.single_le_sum (fun r₅ _ => hnn w₁ w₂ w₃ w₄ r₅) hw5
      _ ≤ ∑ r₄ ∈ R, ∑ r₅ ∈ R,
            if (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 :=
          Finset.single_le_sum (fun r₄ _ => Finset.sum_nonneg (fun r₅ _ => hnn w₁ w₂ w₃ r₄ r₅)) hw4
      _ ≤ ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
            if (w₁ ^ 2 + w₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 :=
          Finset.single_le_sum (fun r₃ _ => Finset.sum_nonneg (fun r₄ _ =>
            Finset.sum_nonneg (fun r₅ _ => hnn w₁ w₂ r₃ r₄ r₅))) hw3
      _ ≤ ∑ r₂ ∈ R, ∑ r₃ ∈ R, ∑ r₄ ∈ R, ∑ r₅ ∈ R,
            if (w₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2) % 5 = N % 5 then (5 : ℝ) else 0 :=
          Finset.single_le_sum (fun r₂ _ => Finset.sum_nonneg (fun r₃ _ =>
            Finset.sum_nonneg (fun r₄ _ => Finset.sum_nonneg (fun r₅ _ => hnn w₁ r₂ r₃ r₄ r₅)))) hw2
      _ ≤ _ :=
          Finset.single_le_sum (fun r₁ _ => Finset.sum_nonneg (fun r₂ _ =>
            Finset.sum_nonneg (fun r₃ _ => Finset.sum_nonneg (fun r₄ _ =>
              Finset.sum_nonneg (fun r₅ _ => hnn r₁ r₂ r₃ r₄ r₅))))) hw1
  linarith

/-! ## Odd Prime Gauss-Sum Bound and Local Decay -/

theorem norm_G_gauss_prime_le (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : Nat.Coprime a p) :
    ‖G_gauss p a‖ ≤ Real.sqrt (p : ℝ) + 1 := by
  let S : ℂ := ∑ r ∈ range p, ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (p : ℝ))
  have hrange : range p = insert 0 (redRes p) := by
    ext r
    simp only [mem_range, mem_insert, redRes, mem_filter]
    constructor
    · intro hr
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · refine Or.inr ⟨hr, ?_⟩
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd
        omega
    · rintro (rfl | ⟨hr, _⟩)
      · exact hp.pos
      · exact hr
  have hS_eq : S = 1 + G_gauss p a := by
    dsimp only [S]
    rw [hrange, Finset.sum_insert (by simp [redRes, hp.ne_one]), G_gauss_eq_sum_redRes]
    simp [ePhase_zero]
  have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul_sum]
    have hshift : ∀ r ∈ range p,
        (∑ s ∈ range p, conj (ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (p : ℝ))) *
          ePhase ((a : ℝ) * (s : ℝ) ^ 2 / (p : ℝ))) =
        ∑ h ∈ range p, ePhase ((a : ℝ) * (h : ℝ) ^ 2 / (p : ℝ)) *
          ePhase (((2 * a * h : ℕ) : ℝ) * (r : ℝ) / (p : ℝ)) := by
      intro r hr
      have hr_lt : r < p := mem_range.mp hr
      let g : ℕ → ℕ := fun h => (r + h) % p
      have hmaps : ∀ h ∈ range p, g h ∈ range p := fun h _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
      have hinj : Set.InjOn g (range p : Set ℕ) := by
        intro h₁ hh₁ h₂ hh₂ hgeq
        have h1 : h₁ < p := mem_range.mp hh₁
        have h2 : h₂ < p := mem_range.mp hh₂
        have hm : r + h₁ ≡ r + h₂ [MOD p] := hgeq
        have hc := Nat.ModEq.add_left_cancel' r hm
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hc
        exact hc
      have himg : (range p).image g = range p :=
        Finset.eq_of_subset_of_card_le
          (fun x hx => by obtain ⟨h, hh, rfl⟩ := mem_image.mp hx; exact hmaps h hh)
          (by rw [card_image_of_injOn hinj])
      conv_lhs => rw [← himg]
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [star_ePhase]
      have hsq_mod : (a * g h ^ 2) % p = (a * (r + h) ^ 2) % p := by
        dsimp only [g]
        have h1 : ((r + h) % p) ^ 2 % p = (r + h) ^ 2 % p := by
          rw [pow_two, pow_two, ← Nat.mul_mod]
        rw [Nat.mul_mod, h1, ← Nat.mul_mod]
      have hstep : ePhase ((a : ℝ) * ((g h : ℕ) : ℝ) ^ 2 / (p : ℝ)) =
          ePhase ((a : ℝ) * ((r + h : ℕ) : ℝ) ^ 2 / (p : ℝ)) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using
          ePhase_rat_mod p hp.pos (a * g h ^ 2) (a * (r + h) ^ 2) hsq_mod
      rw [hstep, ← ePhase_add, ← ePhase_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
    have hsplit : (∑ h ∈ range p, ∑ r ∈ range p,
        ePhase ((a : ℝ) * (h : ℝ) ^ 2 / (p : ℝ)) *
          ePhase (((2 * a * h : ℕ) : ℝ) * (r : ℝ) / (p : ℝ))) =
        ∑ h ∈ range p, if h = 0 then (p : ℂ) else 0 := by
      refine Finset.sum_congr rfl (fun h hh => ?_)
      rw [← Finset.mul_sum]
      by_cases hh0 : h = 0
      · subst hh0
        simp [ePhase_zero]
      · rw [if_neg hh0]
        have hh_lt : h < p := mem_range.mp hh
        have hnd : ¬ p ∣ 2 * a * h := by
          intro hdvd
          rcases hp.dvd_mul.mp hdvd with h2a | hh_dvd
          · rcases hp.dvd_mul.mp h2a with h2 | ha_dvd
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
            · exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd ha_dvd (dvd_refl p))
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) hh_dvd
            omega
        rw [geom_sum_ePhase_prime_eq_zero p (2 * a * h) hp hnd, mul_zero]
    rw [hsplit]
    simp [hp.pos]
  have hS_norm : ‖S‖ = Real.sqrt (p : ℝ) := by
    have hR : ‖S‖ ^ 2 = (p : ℝ) := by
      have := congrArg Complex.re hS_sq
      simpa [← Complex.ofReal_pow] using this
    rw [← Real.sqrt_sq (norm_nonneg S), hR]
  have hG_eq : G_gauss p a = S - 1 := by rw [hS_eq]; ring
  rw [hG_eq]
  calc ‖S - 1‖ ≤ ‖S‖ + ‖(1 : ℂ)‖ := norm_sub_le S 1
    _ = Real.sqrt (p : ℝ) + 1 := by rw [hS_norm, norm_one]

lemma norm_A_sing_prime_le (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ‖A_sing p N‖ ≤ 1 / 2 ∧ ‖A_sing p N‖ ≤ 15 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hp2 : p ≠ 2 := by omega
  have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have htot : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hA_bound : ‖A_sing p N‖ ≤ (Real.sqrt (p : ℝ) + 1) ^ 5 / ((p : ℝ) - 1) ^ 4 := by
    unfold A_sing
    change ‖(((Nat.totient p : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a ∈ redRes p, G_gauss p a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (p : ℝ)))‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hsum_le : ‖∑ a ∈ redRes p, G_gauss p a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (p : ℝ)))‖ ≤
        ((Nat.totient p : ℝ)) * (Real.sqrt (p : ℝ) + 1) ^ 5 := by
      calc _ ≤ ∑ a ∈ redRes p, ‖G_gauss p a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (p : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ redRes p, (Real.sqrt (p : ℝ) + 1) ^ 5 := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rw [norm_mul, norm_ePhase, mul_one, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_G_gauss_prime_le p a hp hp2 (mem_filter.mp ha).2) 5
        _ = (redRes p).card * (Real.sqrt (p : ℝ) + 1) ^ 5 := by simp
        _ = (Nat.totient p : ℝ) * (Real.sqrt (p : ℝ) + 1) ^ 5 := by rw [card_redRes]
    have htotR : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
      rw [htot, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    calc ((Nat.totient p : ℝ) ^ 5)⁻¹ *
          ‖∑ a ∈ redRes p, G_gauss p a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (p : ℝ)))‖
        ≤ ((Nat.totient p : ℝ) ^ 5)⁻¹ * ((Nat.totient p : ℝ) * (Real.sqrt (p : ℝ) + 1) ^ 5) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.sqrt (p : ℝ) + 1) ^ 5 / ((p : ℝ) - 1) ^ 4 := by
          rw [htotR]
          field_simp [hpm1_pos.ne']
  have h15 : (Real.sqrt (p : ℝ) + 1) ^ 5 / ((p : ℝ) - 1) ^ 4 ≤ 15 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
    have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hp_pos.le]
      linarith
    have hnum : Real.sqrt (p : ℝ) + 1 ≤ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) := by linarith
    have hden : (6 / 7 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hnum5 : (Real.sqrt (p : ℝ) + 1) ^ 5 ≤ ((3 / 2 : ℝ) * Real.sqrt (p : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hnum 5
    have hden4 : ((6 / 7 : ℝ) * (p : ℝ)) ^ 4 ≤ ((p : ℝ) - 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hden 4
    have hquot : (Real.sqrt (p : ℝ) + 1) ^ 5 / ((p : ℝ) - 1) ^ 4 ≤
        ((3 / 2 : ℝ) * Real.sqrt (p : ℝ)) ^ 5 / ((6 / 7 : ℝ) * (p : ℝ)) ^ 4 := by
      exact div_le_div₀ (by positivity) hnum5 (by positivity) hden4
    have hpow_id : (Real.sqrt (p : ℝ)) ^ 5 / (p : ℝ) ^ 4 = (p : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 2)) 5,
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_sub hp_pos]
      congr 1
      norm_num
    refine hquot.trans ?_
    have hrew : ((3 / 2 : ℝ) * Real.sqrt (p : ℝ)) ^ 5 / ((6 / 7 : ℝ) * (p : ℝ)) ^ 4 =
        ((3 / 2 : ℝ) ^ 5 / (6 / 7 : ℝ) ^ 4) * ((Real.sqrt (p : ℝ)) ^ 5 / (p : ℝ) ^ 4) := by
      rw [mul_pow, mul_pow]
      ring
    rw [hrew, hpow_id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp_pos.le _)
    norm_num
  have hhalf : (Real.sqrt (p : ℝ) + 1) ^ 5 / ((p : ℝ) - 1) ^ 4 ≤ 1 / 2 := by
    by_cases hp11 : 11 ≤ p
    · refine h15.trans ?_
      have hp11R : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      have h30 : (30 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq : (30 : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
          calc (30 : ℝ) ^ 2 ≤ (11 : ℝ) ^ 3 := by norm_num
            _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp11R 3
        have hrew : (p : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt ((p : ℝ) ^ 3) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_pos.le]
          congr 1; norm_num
        rw [hrew, Real.le_sqrt (by norm_num) (by positivity)]
        exact hsq
      have hneg : (p : ℝ) ^ (-(3 : ℝ) / 2) = ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hp_pos.le]
      rw [hneg]
      have hpos32 : 0 < (p : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos32]
      linarith
    · have hp_eq7 : p = 7 := by
        interval_cases p
        · rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      subst hp_eq7
      have hsq7 : Real.sqrt (7 : ℝ) ≤ 2.65 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hpow5 : (Real.sqrt (7 : ℝ) + 1) ^ 5 ≤ (3.65 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      calc (Real.sqrt (7 : ℝ) + 1) ^ 5 / ((7 : ℝ) - 1) ^ 4
          ≤ (3.65 : ℝ) ^ 5 / ((7 : ℝ) - 1) ^ 4 := div_le_div_of_nonneg_right hpow5 (by norm_num)
        _ ≤ 1 / 2 := by norm_num
  exact ⟨hA_bound.trans hhalf, hA_bound.trans h15⟩

/-! ## Finite-Product Positivity and Rankin Tail Bound for S_sing -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hpoly : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 2 * x) (by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hprod : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    have h1 : 1 ≤ (1 + 2 * x + 2 * x ^ 2) * (1 - x) := by
      have : (1 + 2 * x + 2 * x ^ 2) * (1 - x) - 1 = x * (1 - 2 * x ^ 2) := by ring
      have hx2 : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hpoly (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  have h := (inv_mul_le_iff₀ hpos).mpr hprod
  rwa [mul_one] at h

/-- Set of integers `2^e * prod_{p in S} p` with `e in {0,1,2,3}` and `S` odd primes `<= M`. -/
private def goodSet (M : ℕ) : Finset ℕ :=
  (({0, 1, 2, 3} : Finset ℕ) ×ˢ (((Icc 3 M).filter Nat.Prime).powerset)).image
    (fun p => 2 ^ p.1 * ∏ r ∈ p.2, r)

private lemma goodSet_inj (M : ℕ) :
    Set.InjOn (fun p : ℕ × Finset ℕ => 2 ^ p.1 * ∏ r ∈ p.2, r)
      ((({0, 1, 2, 3} : Finset ℕ) ×ˢ (((Icc 3 M).filter Nat.Prime).powerset) :
        Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
  intro a ha b hb heq
  obtain ⟨ha1, ha2⟩ := mem_product.mp ha
  obtain ⟨hb1, hb2⟩ := mem_product.mp hb
  have ha_sub := mem_powerset.mp ha2
  have hb_sub := mem_powerset.mp hb2
  have ha_odd : ∀ r ∈ a.2, r.Prime ∧ r ≠ 2 := by
    intro r hr
    have h := mem_filter.mp (ha_sub hr)
    exact ⟨h.2, by have := (mem_Icc.mp h.1).1; omega⟩
  have hb_odd : ∀ r ∈ b.2, r.Prime ∧ r ≠ 2 := by
    intro r hr
    have h := mem_filter.mp (hb_sub hr)
    exact ⟨h.2, by have := (mem_Icc.mp h.1).1; omega⟩
  have hprod_pos : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ≠ 2) → 0 < ∏ r ∈ s, r :=
    fun s hs => Finset.prod_pos (fun r hr => (hs r hr).1.pos)
  have hprime_dvd_prod : ∀ {p : ℕ} (hp : p.Prime) (s : Finset ℕ),
      p ∣ ∏ r ∈ s, r → ∃ r ∈ s, p ∣ r := by
    intro p hp s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro hd
      exact absurd hd hp.not_dvd_one
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      intro hd
      rcases hp.dvd_mul.mp hd with hpx | hps
      · exact ⟨x, mem_insert_self x s, hpx⟩
      · obtain ⟨r, hr, hpr⟩ := ih hps
        exact ⟨r, mem_insert_of_mem hr, hpr⟩
  have hprod_nd2 : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ≠ 2) → ¬ 2 ∣ ∏ r ∈ s, r := by
    intro s hs hdvd
    obtain ⟨r, hr, h2r⟩ := hprime_dvd_prod Nat.prime_two s hdvd
    exact (hs r hr).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs r hr).1).mp h2r).symm
  have hfac2 : ∀ (e : ℕ) (s : Finset ℕ), (∀ r ∈ s, r.Prime ∧ r ≠ 2) →
      (2 ^ e * ∏ r ∈ s, r).factorization 2 = e := by
    intro e s hs
    have hne1 : 2 ^ e ≠ 0 := by positivity
    have hne2 : (∏ r ∈ s, r) ≠ 0 := (hprod_pos s hs).ne'
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (hprod_nd2 s hs), add_zero]
  have he : a.1 = b.1 := by
    have := congrArg (fun n => n.factorization 2) heq
    rwa [hfac2 a.1 a.2 ha_odd, hfac2 b.1 b.2 hb_odd] at this
  have hprod_eq : (∏ r ∈ a.2, r) = ∏ r ∈ b.2, r := by
    dsimp only at heq
    rw [he] at heq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ b.1) heq
  have hset_eq : a.2 = b.2 := by
    ext p
    constructor
    · intro hp
      have hpp := (ha_odd p hp).1
      have hdvd : p ∣ ∏ r ∈ b.2, r := hprod_eq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨r, hr, hpr⟩ := hprime_dvd_prod hpp b.2 hdvd
      have heqr := (Nat.prime_dvd_prime_iff_eq hpp (hb_odd r hr).1).mp hpr
      rwa [heqr]
    · intro hp
      have hpp := (hb_odd p hp).1
      have hdvd : p ∣ ∏ r ∈ a.2, r := hprod_eq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨r, hr, hpr⟩ := hprime_dvd_prod hpp a.2 hdvd
      have heqr := (Nat.prime_dvd_prime_iff_eq hpp (ha_odd r hr).1).mp hpr
      rwa [heqr]
  exact Prod.ext he hset_eq

private lemma A_sing_mul_prod_primes (N : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    A_sing (∏ r ∈ S, r) N = ∏ r ∈ S, A_sing r N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [A_sing_one]
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hr_prime : r.Prime := hs_prime r hr
      have hne : p ≠ r := fun h => hp (h ▸ hr)
      exact (Nat.coprime_primes hp_prime hr_prime).mpr hne
    have hs_pos : 0 < ∏ r ∈ s, r := Finset.prod_pos (fun r hr => (hs_prime r hr).pos)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      A_sing_mul p (∏ r ∈ s, r) N hp_prime.pos hs_pos hcop, ih hs_prime]

private lemma A_sing_good_factor (N e : ℕ) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2) :
    A_sing (2 ^ e * ∏ r ∈ S, r) N = A_sing (2 ^ e) N * ∏ r ∈ S, A_sing r N := by
  have hcop : Nat.Coprime (2 ^ e) (∏ r ∈ S, r) := by
    refine Nat.Coprime.pow_left e (Nat.Coprime.prod_right (fun r hr => ?_))
    exact (Nat.coprime_primes Nat.prime_two (hS r hr).1).mpr (hS r hr).2.symm
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r hr => (hS r hr).1.pos)
  rw [A_sing_mul (2 ^ e) (∏ r ∈ S, r) N (by positivity) hpos hcop,
    A_sing_mul_prod_primes N S (fun r hr => (hS r hr).1)]

private lemma mem_goodSet_of_A_sing_ne_zero {Q q N : ℕ} (hq : q ∈ Icc 1 Q)
    (hne : A_sing q N ≠ 0) : q ∈ goodSet Q := by
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (mem_Icc.mp hq).2
  have hq0 : q ≠ 0 := by omega
  let e : ℕ := q.factorization 2
  let m : ℕ := q / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hqm : q = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    rw [hm0, mul_zero] at hqm
    exact hq0 hqm
  have hm_nd2 : ¬ 2 ∣ m := by
    intro h2m
    have hmul : 2 ^ (e + 1) ∣ q := by
      rw [hqm, pow_succ]
      obtain ⟨t, ht⟩ := h2m
      exact ⟨t, by rw [ht]; ring⟩
    have hle : e + 1 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hmul
    omega
  have hcop2m : Nat.Coprime (2 ^ e) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_nd2).pow_left e
  have hAmul : A_sing q N = A_sing (2 ^ e) N * A_sing m N := by
    rw [hqm]
    exact A_sing_mul (2 ^ e) m N (by positivity) hm_pos hcop2m
  have he_le3 : e ≤ 3 := by
    by_contra hgt
    have he4 : 4 ≤ e := by omega
    rw [A_sing_two_pow_eq_zero e N he4, zero_mul] at hAmul
    exact hne hAmul
  have hAm_ne : A_sing m N ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hAmul
    exact hne hAmul
  have hm_sqfree : ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => hm_nd2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hk_pos : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hm_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne1
    have hk2 : 2 ≤ m.factorization p := by omega
    let k := m.factorization p
    let r := m / p ^ k
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    have hmr : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
    have hr_pos : 0 < r := by
      by_contra h
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
      rw [hr0, mul_zero] at hmr
      exact hm_pos.ne' hmr
    have hr_ndp : ¬ p ∣ r := by
      intro hpr
      have hmul : p ^ (k + 1) ∣ m := by
        rw [hmr, pow_succ]
        obtain ⟨t, ht⟩ := hpr
        exact ⟨t, by rw [ht]; ring⟩
      have hle : k + 1 ≤ k := (Nat.Prime.pow_dvd_iff_le_factorization hpp hm_pos.ne').mp hmul
      omega
    have hcop_pr : Nat.Coprime (p ^ k) r := (hpp.coprime_iff_not_dvd.mpr hr_ndp).pow_left k
    have hAm : A_sing m N = A_sing (p ^ k) N * A_sing r N := by
      rw [hmr]
      exact A_sing_mul (p ^ k) r N (pow_pos hpp.pos k) hr_pos hcop_pr
    rw [A_sing_odd_prime_pow_eq_zero p k N hpp hp2 hk2, zero_mul] at hAm
    exact hAm_ne hAm
  have hm_prod : m = ∏ p ∈ m.primeFactors, p := by
    have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hm_pos.ne'
    conv_lhs => rw [← hprod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [hm_sqfree p hp, pow_one]
  unfold goodSet
  refine mem_image.mpr ⟨(e, m.primeFactors), mem_product.mpr ⟨?_, mem_powerset.mpr ?_⟩, ?_⟩
  · change e ∈ ({0, 1, 2, 3} : Finset ℕ)
    interval_cases e <;> decide
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => hm_nd2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp_le_m : p ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)
    have hm_le_q : m ≤ q := Nat.div_le_self q (2 ^ e)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hpp.two_le; omega, hp_le_m.trans (hm_le_q.trans hqQ)⟩, hpp⟩
  · rw [← hm_prod, ← hqm]

theorem S_sing_bounds :
    ∃ c₀ C_s : ℝ, 0 < c₀ ∧ 0 < C_s ∧ ∀ Q N : ℕ, 1 ≤ Q → N % 24 = 5 →
      (S_sing Q N).im = 0 ∧
      c₀ - C_s * (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ (S_sing Q N).re ∧
      ‖S_sing Q N‖ ≤ C_s := by
  have hsum32 : Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr (fun n => ?_)
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
    push_cast
    rfl
  have hsum54 : Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-(5 : ℝ) / 4)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 4 by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr (fun n => ?_)
    rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg (by positivity)]
    push_cast
    rfl
  let S32 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-(3 : ℝ) / 2)
  let S54 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-(5 : ℝ) / 4)
  have hS32_nn : 0 ≤ S32 := tsum_nonneg (fun n => by positivity)
  have hS54_nn : 0 ≤ S54 := tsum_nonneg (fun n => by positivity)
  let c₀ : ℝ := (15 / 128 : ℝ) * Real.exp (-30 * S32)
  let C_rankin : ℝ := 1500 * Real.exp (15 * S54)
  let C_s : ℝ := max C_rankin (2 * (c₀ + 30))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hCr_pos : 0 < C_rankin := by dsimp only [C_rankin]; positivity
  have hCs_pos : 0 < C_s := lt_of_lt_of_le hCr_pos (le_max_left _ _)
  refine ⟨c₀, C_s, hc₀_pos, hCs_pos, ?_⟩
  intro Q N hQ1 hN
  have hIm : (S_sing Q N).im = 0 := by
    unfold S_sing
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero (fun q _ => A_sing_im_eq_zero q N)
  have hnorm_G_triv : ∀ q a : ℕ, ‖G_gauss q a‖ ≤ (Nat.totient q : ℝ) := by
    intro q a
    rw [G_gauss_eq_sum_redRes]
    calc ‖∑ r ∈ redRes q, ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ))‖
        ≤ ∑ r ∈ redRes q, ‖ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ))‖ := norm_sum_le _ _
      _ = (redRes q).card := by simp [norm_ePhase]
      _ = (Nat.totient q : ℝ) := by rw [card_redRes]
  have hnorm_A_triv : ∀ q : ℕ, 1 ≤ q → ‖A_sing q N‖ ≤ (Nat.totient q : ℝ) := by
    intro q hq1
    unfold A_sing
    change ‖(((Nat.totient q : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
      ∑ a ∈ redRes q, G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖ ≤ _
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : ‖∑ a ∈ redRes q, G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖ ≤
        (Nat.totient q : ℝ) * (Nat.totient q : ℝ) ^ 5 := by
      calc _ ≤ ∑ a ∈ redRes q, ‖G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ redRes q, (Nat.totient q : ℝ) ^ 5 := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            rw [norm_mul, norm_ePhase, mul_one, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_G_triv q a) 5
        _ = (Nat.totient q : ℝ) * (Nat.totient q : ℝ) ^ 5 := by simp [card_redRes]
    calc ((Nat.totient q : ℝ) ^ 5)⁻¹ *
          ‖∑ a ∈ redRes q, G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖
        ≤ ((Nat.totient q : ℝ) ^ 5)⁻¹ * ((Nat.totient q : ℝ) * (Nat.totient q : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (Nat.totient q : ℝ) := by field_simp [htot_pos.ne']
  by_cases hQ5 : Q < 5
  · have hSnorm : ‖S_sing Q N‖ ≤ 10 := by
      unfold S_sing
      calc ‖∑ q ∈ Icc 1 Q, A_sing q N‖
          ≤ ∑ q ∈ Icc 1 Q, ‖A_sing q N‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            exact (hnorm_A_triv q (mem_Icc.mp hq).1).trans (by exact_mod_cast Nat.totient_le q)
        _ ≤ ∑ q ∈ (Icc 1 4 : Finset ℕ), (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = 10 := by
            have h10 : (∑ q ∈ Icc 1 4, q) = 10 := by decide
            rw [← Nat.cast_sum]
            exact_mod_cast h10
    have hQ4_ge : (1 / 2 : ℝ) ≤ (Q : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hQle4 : (Q : ℝ) ≤ 4 := by exact_mod_cast (show Q ≤ 4 by omega)
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      have h1 : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hQpos.le (by linarith) (by norm_num)
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h16] at h1
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hQpos.le]
      have hp : 0 < (Q : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hQpos _
      exact (le_inv_comm₀ (by norm_num) hp).mpr (by simpa using h1)
    have hCs_ge : 2 * (c₀ + 30) ≤ C_s := le_max_right _ _
    have hre_ge : -10 ≤ (S_sing Q N).re := by
      have h1 : |(S_sing Q N).re| ≤ ‖S_sing Q N‖ := Complex.abs_re_le_norm _
      linarith [(abs_le.mp h1).1]
    refine ⟨hIm, ?_, hSnorm.trans (by linarith)⟩
    have hsub : c₀ + 30 ≤ C_s * (Q : ℝ) ^ (-(1 : ℝ) / 4) := by nlinarith
    linarith
  · have hQge5 : 5 ≤ Q := not_lt.mp hQ5
    let PQ := (Icc 3 Q).filter Nat.Prime
    have hPQ_odd : ∀ r ∈ PQ, r.Prime ∧ r ≠ 2 := by
      intro r hr
      exact ⟨(mem_filter.mp hr).2, by have := (mem_Icc.mp (mem_filter.mp hr).1).1; omega⟩
    -- 1. Product evaluation of ∑ q ∈ goodSet Q, A_sing q N
    have hgood_sum : (∑ q ∈ goodSet Q, A_sing q N) =
        8 * ∏ r ∈ PQ, (1 + A_sing r N) := by
      unfold goodSet
      rw [Finset.sum_image (fun x hx y hy h => goodSet_inj Q hx hy h), Finset.sum_product]
      have hrew : ∀ e ∈ ({0, 1, 2, 3} : Finset ℕ),
          (∑ S ∈ PQ.powerset, A_sing (2 ^ e * ∏ r ∈ S, r) N) =
            A_sing (2 ^ e) N * ∏ r ∈ PQ, (1 + A_sing r N) := by
        intro e _
        rw [Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        exact A_sing_good_factor N e S (fun r hr => hPQ_odd r (mem_powerset.mp hS hr))
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
      have h2sum : (∑ e ∈ ({0, 1, 2, 3} : Finset ℕ), A_sing (2 ^ e) N) = 8 := by
        have hpair : ({0, 1, 2, 3} : Finset ℕ) = insert 0 (insert 1 (insert 2 {3})) := rfl
        rw [hpair, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [A_sing_one, A_sing_two_eq N hN, A_sing_four_eq N hN, A_sing_eight_eq N hN]
      rw [h2sum]
    -- 2. Lower bound on (∑ q ∈ goodSet Q, A_sing q N).re
    have hgood_re : c₀ ≤ (∑ q ∈ goodSet Q, A_sing q N).re := by
      rw [hgood_sum]
      have hre_prod : ∀ S : Finset ℕ,
          (∏ r ∈ S, (1 + A_sing r N)).re = ∏ r ∈ S, (1 + A_sing r N).re := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp, Complex.mul_re]
          have himp : (1 + A_sing p N).im = 0 := by simp [A_sing_im_eq_zero]
          rw [himp, zero_mul, sub_zero, ih]
      rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre_prod]
      have h3in : 3 ∈ PQ := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
      have h5in : 5 ∈ PQ := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hQge5⟩, by decide⟩
      let PQ7 := (PQ.erase 3).erase 5
      have hPQ_eq : PQ = insert 3 (insert 5 PQ7) := by
        have h1 : insert 5 PQ7 = PQ.erase 3 := Finset.insert_erase (mem_erase.mpr ⟨by decide, h5in⟩)
        rw [h1, Finset.insert_erase h3in]
      have h3not : 3 ∉ insert 5 PQ7 := by
        rw [Finset.insert_erase (mem_erase.mpr ⟨by decide, h5in⟩)]
        exact Finset.notMem_erase 3 PQ
      have h5not : 5 ∉ PQ7 := Finset.notMem_erase 5 (PQ.erase 3)
      rw [hPQ_eq, Finset.prod_insert h3not, Finset.prod_insert h5not]
      have h3val : (1 + A_sing 3 N).re = 3 := by
        rw [A_sing_three_eq N hN]
        norm_num
      have h5val : (5 : ℝ) / 1024 ≤ (1 + A_sing 5 N).re := one_add_A_sing_five_re_ge N
      have h7prod : Real.exp (-30 * S32) ≤ ∏ r ∈ PQ7, (1 + A_sing r N).re := by
        have hterm : ∀ r ∈ PQ7,
            Real.exp (-30 * (r : ℝ) ^ (-(3 : ℝ) / 2)) ≤ (1 + A_sing r N).re := by
          intro r hr
          have hrPQ : r ∈ PQ := mem_of_mem_erase (mem_of_mem_erase hr)
          have hrP : r.Prime := (mem_filter.mp hrPQ).2
          have hr3 : 3 ≤ r := (mem_Icc.mp (mem_filter.mp hrPQ).1).1
          have hr_ne3 : r ≠ 3 := (mem_erase.mp (mem_of_mem_erase hr)).1
          have hr_ne5 : r ≠ 5 := (mem_erase.mp hr).1
          have hr7 : 7 ≤ r := by
            have : r ≠ 4 := fun h => by rw [h] at hrP; exact absurd hrP (by decide)
            have : r ≠ 6 := fun h => by rw [h] at hrP; exact absurd hrP (by decide)
            omega
          have hbd := norm_A_sing_prime_le r N hrP hr7
          have hre_ge : 1 - ‖A_sing r N‖ ≤ (1 + A_sing r N).re := by
            simp only [Complex.add_re, Complex.one_re]
            have h1 := (abs_le.mp (Complex.abs_re_le_norm (A_sing r N))).1
            linarith
          have hexp1 : Real.exp (-2 * ‖A_sing r N‖) ≤ 1 - ‖A_sing r N‖ :=
            exp_neg_two_mul_le_one_sub (norm_nonneg _) hbd.1
          have hexp2 : Real.exp (-30 * (r : ℝ) ^ (-(3 : ℝ) / 2)) ≤ Real.exp (-2 * ‖A_sing r N‖) := by
            apply Real.exp_le_exp.mpr
            linarith [hbd.2]
          exact hexp2.trans (hexp1.trans hre_ge)
        have hprod_exp : (∏ r ∈ PQ7, Real.exp (-30 * (r : ℝ) ^ (-(3 : ℝ) / 2))) ≤
            ∏ r ∈ PQ7, (1 + A_sing r N).re := by
          refine Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le) hterm
        rw [← Real.exp_sum] at hprod_exp
        refine le_trans ?_ hprod_exp
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hsum_le : (∑ r ∈ PQ7, (r : ℝ) ^ (-(3 : ℝ) / 2)) ≤ S32 := by
          let f : ℕ → ℝ := fun n => ((n + 1 : ℝ)) ^ (-(3 : ℝ) / 2)
          have hsum_img : (∑ r ∈ PQ7, (r : ℝ) ^ (-(3 : ℝ) / 2)) =
              ∑ k ∈ PQ7.image (fun r => r - 1), f k := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun r hr => ?_)
              have hrPQ : r ∈ PQ := mem_of_mem_erase (mem_of_mem_erase hr)
              have hr1 : 1 ≤ r := by have := (mem_Icc.mp (mem_filter.mp hrPQ).1).1; omega
              dsimp only [f]
              rw [Nat.cast_sub hr1, Nat.cast_one, sub_add_cancel]
            · intro a ha b hb hab
              have ha1 : 1 ≤ a := by
                have := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase ha))).1).1
                omega
              have hb1 : 1 ≤ b := by
                have := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hb))).1).1
                omega
              dsimp only at hab
              omega
          rw [hsum_img]
          exact hsum32.sum_le_tsum _ (fun n _ => by dsimp only [f]; positivity)
        linarith
      rw [h3val]
      have h1 : (15 / 128 : ℝ) * Real.exp (-30 * S32) = 8 * (3 * ((5 / 1024 : ℝ) * Real.exp (-30 * S32))) := by
        ring
      rw [show c₀ = (15 / 128 : ℝ) * Real.exp (-30 * S32) from rfl, h1]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul h5val h7prod (Real.exp_pos _).le (by linarith)
    -- 3. Rankin weighted norm bound on goodSet Q
    have hrankin : (∑ q ∈ goodSet Q, (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖) ≤ C_rankin := by
      unfold goodSet
      rw [Finset.sum_image (fun x hx y hy h => goodSet_inj Q hx hy h), Finset.sum_product]
      have hfac : ∀ e ∈ ({0, 1, 2, 3} : Finset ℕ),
          (∑ S ∈ PQ.powerset,
            ((2 ^ e * ∏ r ∈ S, r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ e * ∏ r ∈ S, r) N‖) =
          (((2 ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ e) N‖) *
            ∏ r ∈ PQ, (1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖) := by
        intro e _
        rw [Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hprod_rpow : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ T, 0 ≤ f x) →
            (∏ x ∈ T, f x) ^ ((1 : ℝ) / 4) = ∏ x ∈ T, (f x) ^ ((1 : ℝ) / 4) := by
          intro T f hf
          induction T using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.prod_insert hx,
              Real.mul_rpow (hf x (mem_insert_self x s))
                (Finset.prod_nonneg (fun y hy => hf y (mem_insert_of_mem hy))),
              ih (fun y hy => hf y (mem_insert_of_mem hy))]
        rw [A_sing_good_factor N e S (fun r hr => hPQ_odd r (mem_powerset.mp hS hr)),
          norm_mul, norm_prod, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
          Nat.cast_prod, hprod_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
          Finset.prod_mul_distrib]
        ring
      rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]
      have h2part : (∑ e ∈ ({0, 1, 2, 3} : Finset ℕ),
          ((2 ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ e) N‖) ≤ 15 := by
        have hpair : ({0, 1, 2, 3} : Finset ℕ) = insert 0 (insert 1 (insert 2 {3})) := rfl
        rw [hpair, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have hle2 : ∀ e ∈ ({0, 1, 2, 3} : Finset ℕ), ((2 ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
          intro e he
          have h16 : ((2 ^ e : ℕ) : ℝ) ≤ 16 := by
            simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl <;> norm_num
          calc ((2 ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) h16 (by norm_num)
            _ = 2 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
                  ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
                norm_num
        have b0 : ((2 ^ 0 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ 0) N‖ = 1 := by
          simp [A_sing_one]
        have b1 : ((2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ 1) N‖ ≤ 2 := by
          rw [pow_one, A_sing_two_eq N hN, norm_one, mul_one]
          exact hle2 1 (by decide)
        have b2 : ((2 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ 2) N‖ ≤ 4 := by
          have : 2 ^ 2 = 4 := by norm_num
          rw [this, A_sing_four_eq N hN, show ‖(2 : ℂ)‖ = 2 by norm_num]
          linarith [hle2 2 (by decide)]
        have b3 : ((2 ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ 3) N‖ ≤ 8 := by
          have : 2 ^ 3 = 8 := by norm_num
          rw [this, A_sing_eight_eq N hN, show ‖(4 : ℂ)‖ = 4 by norm_num]
          linarith [hle2 3 (by decide)]
        linarith
      have h3in : 3 ∈ PQ := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
      have h5in : 5 ∈ PQ := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hQge5⟩, by decide⟩
      let PQ7 := (PQ.erase 3).erase 5
      have hPQ_eq : PQ = insert 3 (insert 5 PQ7) := by
        rw [Finset.insert_erase (mem_erase.mpr ⟨by decide, h5in⟩), Finset.insert_erase h3in]
      have h3not : 3 ∉ insert 5 PQ7 := by
        rw [Finset.insert_erase (mem_erase.mpr ⟨by decide, h5in⟩)]
        exact Finset.notMem_erase 3 PQ
      have h5not : 5 ∉ PQ7 := Finset.notMem_erase 5 (PQ.erase 3)
      have hPpart : (∏ r ∈ PQ, (1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖)) ≤
          100 * Real.exp (15 * S54) := by
        rw [hPQ_eq, Finset.prod_insert h3not, Finset.prod_insert h5not]
        have h3bd : 1 + (3 : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing 3 N‖ ≤ 5 := by
          rw [A_sing_three_eq N hN, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have h3le : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            calc (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
                    ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
                  norm_num
          linarith
        have h5bd : 1 + (5 : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing 5 N‖ ≤ 20 := by
          have h5A : ‖A_sing 5 N‖ ≤ 4 := by
            have := hnorm_A_triv 5 (by omega)
            have ht : Nat.totient 5 = 4 := by decide
            rw [ht] at this
            simpa using this
          have h5le : (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            calc (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
                    ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
                  norm_num
          nlinarith [norm_nonneg (A_sing 5 N)]
        have h7bd : (∏ r ∈ PQ7, (1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖)) ≤
            Real.exp (15 * S54) := by
          have hterm : ∀ r ∈ PQ7,
              1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖ ≤
                Real.exp (15 * (r : ℝ) ^ (-(5 : ℝ) / 4)) := by
            intro r hr
            have hrPQ : r ∈ PQ := mem_of_mem_erase (mem_of_mem_erase hr)
            have hrP : r.Prime := (mem_filter.mp hrPQ).2
            have hr3 : 3 ≤ r := (mem_Icc.mp (mem_filter.mp hrPQ).1).1
            have hr_ne3 : r ≠ 3 := (mem_erase.mp (mem_of_mem_erase hr)).1
            have hr_ne5 : r ≠ 5 := (mem_erase.mp hr).1
            have hr7 : 7 ≤ r := by
              have : r ≠ 4 := fun h => by rw [h] at hrP; exact absurd hrP (by decide)
              have : r ≠ 6 := fun h => by rw [h] at hrP; exact absurd hrP (by decide)
              omega
            have hbd := (norm_A_sing_prime_le r N hrP hr7).2
            have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrP.pos
            have hmul : (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖ ≤ 15 * (r : ℝ) ^ (-(5 : ℝ) / 4) := by
              calc (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖
                  ≤ (r : ℝ) ^ ((1 : ℝ) / 4) * (15 * (r : ℝ) ^ (-(3 : ℝ) / 2)) :=
                    mul_le_mul_of_nonneg_left hbd (by positivity)
                _ = 15 * ((r : ℝ) ^ ((1 : ℝ) / 4) * (r : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
                _ = 15 * (r : ℝ) ^ (-(5 : ℝ) / 4) := by
                    rw [← Real.rpow_add hrpos]
                    congr 2; norm_num
            exact (by linarith : 1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖ ≤
              15 * (r : ℝ) ^ (-(5 : ℝ) / 4) + 1).trans (Real.add_one_le_exp _)
          calc _ ≤ ∏ r ∈ PQ7, Real.exp (15 * (r : ℝ) ^ (-(5 : ℝ) / 4)) :=
                Finset.prod_le_prod₀ (fun r _ => by positivity) hterm
            _ = Real.exp (15 * ∑ r ∈ PQ7, (r : ℝ) ^ (-(5 : ℝ) / 4)) := by
                rw [← Real.exp_sum, ← Finset.mul_sum]
            _ ≤ Real.exp (15 * S54) := by
                apply Real.exp_le_exp.mpr
                have hsum_le : (∑ r ∈ PQ7, (r : ℝ) ^ (-(5 : ℝ) / 4)) ≤ S54 := by
                  let f : ℕ → ℝ := fun n => ((n + 1 : ℝ)) ^ (-(5 : ℝ) / 4)
                  have hsum_img : (∑ r ∈ PQ7, (r : ℝ) ^ (-(5 : ℝ) / 4)) =
                      ∑ k ∈ PQ7.image (fun r => r - 1), f k := by
                    rw [Finset.sum_image]
                    · refine Finset.sum_congr rfl (fun r hr => ?_)
                      have hr1 : 1 ≤ r := by
                        have := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hr))).1).1
                        omega
                      dsimp only [f]
                      rw [Nat.cast_sub hr1, Nat.cast_one, sub_add_cancel]
                    · intro a ha b hb hab
                      have ha1 : 1 ≤ a := by
                        have := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase ha))).1).1
                        omega
                      have hb1 : 1 ≤ b := by
                        have := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hb))).1).1
                        omega
                      dsimp only at hab
                      omega
                  rw [hsum_img]
                  exact hsum54.sum_le_tsum _ (fun n _ => by dsimp only [f]; positivity)
                linarith
        have h1 : (1 + (3 : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing 3 N‖) *
            ((1 + (5 : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing 5 N‖) *
              ∏ r ∈ PQ7, (1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖)) ≤
            5 * (20 * Real.exp (15 * S54)) := by
          refine mul_le_mul h3bd (mul_le_mul h5bd h7bd (Finset.prod_nonneg (fun _ _ => by positivity))
            (by norm_num)) (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity)))
            (by norm_num)
        linarith
      calc (∑ e ∈ ({0, 1, 2, 3} : Finset ℕ), ((2 ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing (2 ^ e) N‖) *
            (∏ r ∈ PQ, (1 + (r : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing r N‖))
          ≤ 15 * (100 * Real.exp (15 * S54)) :=
            mul_le_mul h2part hPpart (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
        _ = C_rankin := by dsimp only [C_rankin]; ring
    -- 4. Compare S_sing Q N with ∑ q ∈ goodSet Q, A_sing q N
    have hS_eq_filter : S_sing Q N = ∑ q ∈ (goodSet Q).filter (fun q => q ≤ Q), A_sing q N := by
      unfold S_sing
      have hsub1 : (Icc 1 Q).filter (fun q => A_sing q N ≠ 0) ⊆ (goodSet Q).filter (fun q => q ≤ Q) := by
        intro q hq
        obtain ⟨hI, hne⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_goodSet_of_A_sing_ne_zero hI hne, (mem_Icc.mp hI).2⟩
      have hsub2 : (goodSet Q).filter (fun q => q ≤ Q) ⊆ Icc 1 Q := by
        intro q hq
        obtain ⟨hg, hle⟩ := mem_filter.mp hq
        unfold goodSet at hg
        obtain ⟨⟨e, S⟩, hmem, rfl⟩ := mem_image.mp hg
        have hpos : 0 < 2 ^ e * ∏ r ∈ S, r :=
          Nat.mul_pos (by positivity)
            (Finset.prod_pos (fun r hr => (hPQ_odd r (mem_powerset.mp (mem_product.mp hmem).2 hr)).1.pos))
        exact mem_Icc.mpr ⟨hpos, hle⟩
      calc ∑ q ∈ Icc 1 Q, A_sing q N
          = ∑ q ∈ (Icc 1 Q).filter (fun q => A_sing q N ≠ 0), A_sing q N := by
              symm
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun q _ => ?_)
              by_cases h : A_sing q N = 0 <;> simp [h]
        _ = ∑ q ∈ (goodSet Q).filter (fun q => q ≤ Q), A_sing q N := by
              refine Finset.sum_subset hsub1 (fun q hq hnot => ?_)
              by_contra hne
              exact hnot (mem_filter.mpr ⟨hsub2 hq, hne⟩)
    have hdiff : (∑ q ∈ goodSet Q, A_sing q N) - S_sing Q N =
        ∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q), A_sing q N := by
      rw [hS_eq_filter]
      have hpart := Finset.sum_filter_add_sum_filter_not (goodSet Q) (fun q => q ≤ Q) (fun q => A_sing q N)
      exact (eq_sub_of_add_eq' hpart).symm
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have htail : ‖(∑ q ∈ goodSet Q, A_sing q N) - S_sing Q N‖ ≤
        C_rankin * (Q : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [hdiff]
      have h1 : ‖∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q), A_sing q N‖ ≤
          ∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q), ‖A_sing q N‖ := norm_sum_le _ _
      refine h1.trans ?_
      have h2 : (∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q), ‖A_sing q N‖) ≤
          (Q : ℝ) ^ (-(1 : ℝ) / 4) *
            ∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q), (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hgt : Q < q := not_le.mp (mem_filter.mp hq).2
        have hQle : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ (q : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hQpos.le (by exact_mod_cast hgt.le) (by norm_num)
        have hinv : (Q : ℝ) ^ (-(1 : ℝ) / 4) * (Q : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
          rw [← Real.rpow_add hQpos]
          norm_num
        calc ‖A_sing q N‖ = 1 * ‖A_sing q N‖ := (one_mul _).symm
          _ = ((Q : ℝ) ^ (-(1 : ℝ) / 4) * (Q : ℝ) ^ ((1 : ℝ) / 4)) * ‖A_sing q N‖ := by rw [hinv]
          _ ≤ ((Q : ℝ) ^ (-(1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4)) * ‖A_sing q N‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQle (Real.rpow_nonneg hQpos.le _)) (norm_nonneg _)
          _ = (Q : ℝ) ^ (-(1 : ℝ) / 4) * ((q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖) := by ring
      have h3 : (∑ q ∈ (goodSet Q).filter (fun q => ¬ q ≤ Q),
            (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖) ≤
          ∑ q ∈ goodSet Q, (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      calc _ ≤ (Q : ℝ) ^ (-(1 : ℝ) / 4) *
              ∑ q ∈ goodSet Q, (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖ :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hQpos.le _))
        _ ≤ (Q : ℝ) ^ (-(1 : ℝ) / 4) * C_rankin :=
            mul_le_mul_of_nonneg_left hrankin (Real.rpow_nonneg hQpos.le _)
        _ = C_rankin * (Q : ℝ) ^ (-(1 : ℝ) / 4) := mul_comm _ _
    have hnorm_S : ‖S_sing Q N‖ ≤ C_rankin := by
      rw [hS_eq_filter]
      calc ‖∑ q ∈ (goodSet Q).filter (fun q => q ≤ Q), A_sing q N‖
          ≤ ∑ q ∈ (goodSet Q).filter (fun q => q ≤ Q), ‖A_sing q N‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ (goodSet Q).filter (fun q => q ≤ Q), (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖ := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
              have hg := (mem_filter.mp hq).1
              unfold goodSet at hg
              obtain ⟨⟨e, S⟩, hmem, rfl⟩ := mem_image.mp hg
              have hpos : 0 < 2 ^ e * ∏ r ∈ S, r :=
                Nat.mul_pos (by positivity)
                  (Finset.prod_pos (fun r hr =>
                    (hPQ_odd r (mem_powerset.mp (mem_product.mp hmem).2 hr)).1.pos))
              exact_mod_cast hpos
            have h1le : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hq1 (by norm_num)
            nlinarith [norm_nonneg (A_sing q N)]
        _ ≤ ∑ q ∈ goodSet Q, (q : ℝ) ^ ((1 : ℝ) / 4) * ‖A_sing q N‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ C_rankin := hrankin
    have hCs_ge_Cr : C_rankin ≤ C_s := le_max_left _ _
    have hre_diff : (∑ q ∈ goodSet Q, A_sing q N).re - (S_sing Q N).re ≤
        C_rankin * (Q : ℝ) ^ (-(1 : ℝ) / 4) := by
      have h1 : |((∑ q ∈ goodSet Q, A_sing q N) - S_sing Q N).re| ≤
          ‖(∑ q ∈ goodSet Q, A_sing q N) - S_sing Q N‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).2]
    refine ⟨hIm, ?_, hnorm_S.trans hCs_ge_Cr⟩
    have hCr_mul : C_rankin * (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ C_s * (Q : ℝ) ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hCs_ge_Cr (Real.rpow_nonneg hQpos.le _)
    linarith

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
