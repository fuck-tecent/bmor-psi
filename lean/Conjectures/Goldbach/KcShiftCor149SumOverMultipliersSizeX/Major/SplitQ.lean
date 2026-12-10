import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Major.CharOrth

/-!
# Splitting modulus `q = qN * qC` for size-x major arcs

Factors `q = qN * qC` where every prime dividing `qN` divides `|N|` and `Nat.Coprime (|N| * qN) qC`.
Then `Phi N q j (u₁ * n - u₂ * s)` separates into:
- `Phi N qN j₁ (u₁ * n - u₂ * s)` expanded by `Phi_char_expand` over `Q₁ = |N| * qN` (where
  `u₁, u₂, n, s` are all coprime to `Q₁`), and
- `ee (c₂ * (u₁ * n - u₂ * s) / qC)` expanded over `ω₁, ω₂ : DirichletCharacter ℂ qC` with
  bounded coefficients `addCoeff qC c₂ n ω` (`‖addCoeff‖ <= 1`).
Also defines the CRT product character `mulCharProd : Char Q₁ → Char qC → Char (Q₁ * qC)`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShift148.Major

open KcShiftTII KcShiftTII.HB
open Classical

/-- Part of `q` supported on primes dividing `|N|`. -/
def qPartN (N : ℤ) (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ∣ N.natAbs), p ^ (q.factorization p)

/-- Part of `q` supported on primes not dividing `|N|`. -/
def qPartC (N : ℤ) (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ (p ∣ N.natAbs)), p ^ (q.factorization p)

lemma qPartN_mul_qPartC (N : ℤ) {q : ℕ} (hq : 0 < q) :
    qPartN N q * qPartC N q = q := by
  unfold qPartN qPartC
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hq.ne').symm

lemma qPartN_pos (N : ℤ) {q : ℕ} (hq : 0 < q) : 0 < qPartN N q := by
  have h := qPartN_mul_qPartC N hq
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; omega

lemma qPartC_pos (N : ℤ) {q : ℕ} (hq : 0 < q) : 0 < qPartC N q := by
  have h := qPartN_mul_qPartC N hq
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; omega

lemma qPartN_le (N : ℤ) {q : ℕ} (hq : 0 < q) : qPartN N q ≤ q := by
  have h := qPartN_mul_qPartC N hq
  have hc := qPartC_pos N hq
  calc qPartN N q ≤ qPartN N q * qPartC N q := Nat.le_mul_of_pos_right _ hc
    _ = q := h

lemma qPartC_le (N : ℤ) {q : ℕ} (hq : 0 < q) : qPartC N q ≤ q := by
  have h := qPartN_mul_qPartC N hq
  have hn := qPartN_pos N hq
  calc qPartC N q ≤ qPartN N q * qPartC N q := Nat.le_mul_of_pos_left _ hn
    _ = q := h

lemma prime_dvd_qPartN_dvd_N {N : ℤ} {q p : ℕ} (hp : p.Prime) (hd : p ∣ qPartN N q) :
    p ∣ N.natAbs := by
  unfold qPartN at hd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
  rw [Finset.mem_filter] at hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr.1
  have hpr' : p ∣ r := hp.prime.dvd_of_dvd_pow hpr
  have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr'
  exact hpeq ▸ hr.2

lemma prime_dvd_qPartC_not_dvd_N {N : ℤ} {q p : ℕ} (hp : p.Prime) (hd : p ∣ qPartC N q) :
    ¬ (p ∣ N.natAbs) := by
  unfold qPartC at hd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
  rw [Finset.mem_filter] at hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr.1
  have hpr' : p ∣ r := hp.prime.dvd_of_dvd_pow hpr
  have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr'
  exact hpeq ▸ hr.2

lemma coprime_Qmod_qPartN_qPartC (N : ℤ) (q : ℕ) :
    Nat.Coprime (Qmod N (qPartN N q)) (qPartC N q) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hnot := prime_dvd_qPartC_not_dvd_N hp h2
  rcases hp.dvd_mul.mp h1 with hN | hqN
  · exact hnot hN
  · exact hnot (prime_dvd_qPartN_dvd_N hp hqN)

lemma coprime_qPartN_qPartC (N : ℤ) (q : ℕ) :
    Nat.Coprime (qPartN N q) (qPartC N q) :=
  (coprime_Qmod_qPartN_qPartC N q).coprime_dvd_left (dvd_mul_left _ _)

lemma coprime_N_qPartC (N : ℤ) (q : ℕ) :
    Nat.Coprime N.natAbs (qPartC N q) :=
  (coprime_Qmod_qPartN_qPartC N q).coprime_dvd_left (dvd_mul_right _ _)

lemma coprime_Qmod_qPartN_of_coprime_N {N : ℤ} {q n : ℕ} (hn : Nat.Coprime n N.natAbs) :
    Nat.Coprime n (Qmod N (qPartN N q)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpQ
  have hpN : p ∣ N.natAbs := by
    rcases hp.dvd_mul.mp hpQ with h | h
    · exact h
    · exact prime_dvd_qPartN_dvd_N hp h
  exact hp.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd hpn hpN)

lemma Qmod_qPartN_mul_qPartC (N : ℤ) {q : ℕ} (hq : 0 < q) :
    Qmod N (qPartN N q) * qPartC N q = Qmod N q := by
  unfold Qmod
  rw [mul_assoc, qPartN_mul_qPartC N hq]

/-- Product of two Dirichlet characters on coprime moduli `Q₁, Q₂` lifted to `Q₁ * Q₂`. -/
def mulCharProd {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂] (hcop : Nat.Coprime Q₁ Q₂)
    (χ : DirichletCharacter ℂ Q₁) (ω : DirichletCharacter ℂ Q₂) :
    DirichletCharacter ℂ (Q₁ * Q₂) where
  toFun x :=
    χ (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x) *
      ω (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ring
  map_nonunit' x hx := by
    haveI : NeZero (Q₁ * Q₂) := ⟨Nat.mul_ne_zero (NeZero.ne Q₁) (NeZero.ne Q₂)⟩
    have hnotcop : ¬ Nat.Coprime x.val (Q₁ * Q₂) := by
      intro h
      have hu : IsUnit ((x.val : ℕ) : ZMod (Q₁ * Q₂)) := (ZMod.isUnit_iff_coprime x.val (Q₁ * Q₂)).mpr h
      rw [ZMod.natCast_zmod_val] at hu
      exact hx hu
    have hor : ¬ Nat.Coprime x.val Q₁ ∨ ¬ Nat.Coprime x.val Q₂ := by
      by_contra h
      push Not at h
      exact hnotcop (h.1.mul_right h.2)
    rcases hor with h1 | h2
    · have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x) := by
        intro hu
        have hcast : ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x = (x.val : ZMod Q₁) := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁)), ZMod.natCast_zmod_val]
        rw [hcast] at hu
        exact h1 ((ZMod.isUnit_iff_coprime x.val Q₁).mp hu)
      rw [MulChar.map_nonunit χ hnu, zero_mul]
    · have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x) := by
        intro hu
        have hcast : ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x = (x.val : ZMod Q₂) := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂)), ZMod.natCast_zmod_val]
        rw [hcast] at hu
        exact h2 ((ZMod.isUnit_iff_coprime x.val Q₂).mp hu)
      rw [MulChar.map_nonunit ω hnu, mul_zero]

lemma mulCharProd_natCast {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂] (hcop : Nat.Coprime Q₁ Q₂)
    (χ : DirichletCharacter ℂ Q₁) (ω : DirichletCharacter ℂ Q₂) (m : ℕ) :
    mulCharProd hcop χ ω (m : ZMod (Q₁ * Q₂)) = χ (m : ZMod Q₁) * ω (m : ZMod Q₂) := by
  simp [mulCharProd]

/-- Coefficient expanding `u ↦ ee (c * (u * n) / qC)` in multiplicative characters mod `qC`. -/
def addCoeff (qC : ℕ) [NeZero qC] (c : ℤ) (n : ℕ) (ω : DirichletCharacter ℂ qC) : ℂ :=
  ((qC.totient : ℂ)⁻¹) *
    ∑ u : (ZMod qC)ˣ, ω ((u : ZMod qC)⁻¹) *
      ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ))

lemma norm_addCoeff_le (qC : ℕ) [NeZero qC] (c : ℤ) (n : ℕ) (ω : DirichletCharacter ℂ qC) :
    ‖addCoeff qC c n ω‖ ≤ 1 := by
  have hφ : (0 : ℝ) < (qC.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos qC))
  unfold addCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ u : (ZMod qC)ˣ, ω ((u : ZMod qC)⁻¹) *
      ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ))‖ ≤
      (qC.totient : ℝ) := by
    calc _ ≤ ∑ u : (ZMod qC)ˣ, ‖ω ((u : ZMod qC)⁻¹) *
          ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _u : (ZMod qC)ˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, norm_ee, mul_one]
          exact DirichletCharacter.norm_le_one ω _
      _ = (qC.totient : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  calc (qC.totient : ℝ)⁻¹ * ‖_‖ ≤ (qC.totient : ℝ)⁻¹ * (qC.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hφ.ne'

lemma ee_mul_expand (qC : ℕ) [NeZero qC] (c : ℤ) {u : ℕ} (hu : Nat.Coprime u qC) (n : ℕ) :
    ee ((c : ℝ) * ((u * n : ℕ) : ℝ) / (qC : ℝ)) =
      ∑ ω : DirichletCharacter ℂ qC, ω (u : ZMod qC) * addCoeff qC c n ω := by
  have hqCpos : 0 < qC := NeZero.pos qC
  have hqCR : (qC : ℝ) ≠ 0 := by exact_mod_cast hqCpos.ne'
  have hφC : (qC.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hqCpos).ne'
  have huU : IsUnit (u : ZMod qC) := (ZMod.isUnit_iff_coprime u qC).mpr hu
  have hrhs : (∑ ω : DirichletCharacter ℂ qC, ω (u : ZMod qC) * addCoeff qC c n ω) =
      ((qC.totient : ℂ)⁻¹) *
        ∑ v : (ZMod qC)ˣ,
          ee ((c : ℝ) * ((((v : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) *
            (∑ ω : DirichletCharacter ℂ qC, ω ((v : ZMod qC)⁻¹) * ω (u : ZMod qC)) := by
    unfold addCoeff
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hrhs]
  have horth : ∀ v : (ZMod qC)ˣ,
      (∑ ω : DirichletCharacter ℂ qC, ω ((v : ZMod qC)⁻¹) * ω (u : ZMod qC)) =
        if (v : ZMod qC) = (u : ZMod qC) then (qC.totient : ℂ) else 0 :=
    fun v => DirichletCharacter.sum_char_inv_mul_char_eq (n := qC) ℂ v.isUnit (u : ZMod qC)
  simp_rw [horth]
  rw [Finset.sum_eq_single huU.unit]
  · simp only [IsUnit.unit_spec, ↓reduceIte]
    have hcancel : (qC.totient : ℂ)⁻¹ *
        (ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) *
          (qC.totient : ℂ)) =
        ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) := by
      field_simp [hφC]
    rw [hcancel]
    have hmod : ((u * n : ℕ) : ℤ) ≡ ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℤ) [ZMOD (qC : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have heq : (c : ℝ) * ((u * n : ℕ) : ℝ) / (qC : ℝ) =
        (c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ) + ((c * m : ℤ) : ℝ) := by
      have hmR : ((u * n : ℕ) : ℝ) -
          ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) = (qC : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      have hmR' : ((u * n : ℕ) : ℝ) =
          ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) + (qC : ℝ) * (m : ℝ) := by linarith
      rw [hmR']; push_cast; field_simp
    rw [heq, ee_add, ee_int, mul_one]
  · intro v _ hv
    have hne : (v : ZMod qC) ≠ (u : ZMod qC) := fun h =>
      hv (Units.ext (h.trans huU.unit_spec.symm))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma star_ee (r : ℝ) : star (ee r) = ee (-r) := by
  unfold ee
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Full split multiplicative expansion of `Phi N q j (u₁ * n - u₂ * s)` requiring only
`Nat.Coprime u₁ (|N|*q)`, `Nat.Coprime u₂ (|N|*q)`, `Nat.Coprime n |N|`, `Nat.Coprime s |N|`. -/
theorem Phi_split_expand {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) (j : ℤ) :
    ∃ (j₁ c₂ : ℤ) (_ : NeZero (Qmod N (qPartN N q))) (_ : NeZero (qPartN N q))
      (_ : NeZero (qPartC N q)),
      ∀ {u₁ u₂ n s : ℕ},
        Nat.Coprime u₁ (Qmod N q) → Nat.Coprime u₂ (Qmod N q) →
        Nat.Coprime n N.natAbs → Nat.Coprime s N.natAbs →
        Phi N q j (((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)) =
          ∑ ψ ∈ kerChars N (qPartN N q),
            ∑ ω₁ : DirichletCharacter ℂ (qPartC N q),
            ∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
            ∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
              phiCoeff N (qPartN N q) j₁ χ (χ * ψ) *
                (χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                  ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁) *
                star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))) *
                  ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂) := by
  have hqN : 0 < qPartN N q := qPartN_pos N hq
  have hqC : 0 < qPartC N q := qPartC_pos N hq
  have : NeZero (qPartN N q) := ⟨hqN.ne'⟩
  have : NeZero (qPartC N q) := ⟨hqC.ne'⟩
  have : NeZero (Qmod N (qPartN N q)) := ⟨(Qmod_pos hN hqN).ne'⟩
  -- Bezout: `a * qC + b * qN = 1`, so `j / q = (j * a) / qN + (j * b) / qC`.
  have hcopNC : Nat.Coprime (qPartN N q) (qPartC N q) := coprime_qPartN_qPartC N q
  have hbez : (qPartN N q : ℤ) * Nat.gcdA (qPartN N q) (qPartC N q) +
      (qPartC N q : ℤ) * Nat.gcdB (qPartN N q) (qPartC N q) = 1 := by
    have := Nat.gcd_eq_gcd_ab (qPartN N q) (qPartC N q)
    rw [hcopNC.gcd_eq_one, Nat.cast_one] at this
    linarith
  let j₁ : ℤ := j * Nat.gcdB (qPartN N q) (qPartC N q)
  let j₂ : ℤ := j * Nat.gcdA (qPartN N q) (qPartC N q)
  -- Inverse of `N` modulo `qC`.
  have hcopN : IsCoprime N (qPartC N q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd N.natAbs (qPartC N q) = 1
    exact (coprime_N_qPartC N q).gcd_eq_one
  obtain ⟨Ninv, kC, hNinv⟩ := hcopN
  let c₂ : ℤ := j₂ * Ninv
  refine ⟨j₁, c₂, inferInstance, inferInstance, inferInstance, ?_⟩
  intro u₁ u₂ n s hu₁ hu₂ hn hs
  have hqmul : qPartN N q * qPartC N q = q := qPartN_mul_qPartC N hq
  have hQmul : Qmod N (qPartN N q) * qPartC N q = Qmod N q := Qmod_qPartN_mul_qPartC N hq
  have hu₁' : Nat.Coprime u₁ (Qmod N (qPartN N q) * qPartC N q) := hQmul ▸ hu₁
  have hu₂' : Nat.Coprime u₂ (Qmod N (qPartN N q) * qPartC N q) := hQmul ▸ hu₂
  have hu₁Q1 : Nat.Coprime u₁ (Qmod N (qPartN N q)) := hu₁'.coprime_dvd_right (dvd_mul_right _ _)
  have hu₂Q1 : Nat.Coprime u₂ (Qmod N (qPartN N q)) := hu₂'.coprime_dvd_right (dvd_mul_right _ _)
  have hu₁C : Nat.Coprime u₁ (qPartC N q) := hu₁'.coprime_dvd_right (dvd_mul_left _ _)
  have hu₂C : Nat.Coprime u₂ (qPartC N q) := hu₂'.coprime_dvd_right (dvd_mul_left _ _)
  have hnQ1 : Nat.Coprime n (Qmod N (qPartN N q)) := coprime_Qmod_qPartN_of_coprime_N hn
  have hsQ1 : Nat.Coprime s (Qmod N (qPartN N q)) := coprime_Qmod_qPartN_of_coprime_N hs
  -- Step 1: factor `Phi N q j (t) = Phi N qN j₁ (t) * ee (c₂ * x₁ / qC) * star (ee (c₂ * y₁ / qC))`.
  have hsplit : Phi N q j (((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)) =
      Phi N (qPartN N q) j₁ (((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)) *
        ee ((c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ)) *
        star (ee ((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ))) := by
    set t : ℤ := ((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)
    unfold Phi
    by_cases ht : N ∣ t
    · simp only [ht, ↓reduceIte]
      obtain ⟨w, hw⟩ := ht
      have hdiv : t / N = w := by rw [hw, Int.mul_ediv_cancel_left _ hN]
      rw [hdiv, star_ee, ← ee_add, ← ee_add]
      have hqR : (q : ℝ) = (qPartN N q : ℝ) * (qPartC N q : ℝ) := by exact_mod_cast hqmul.symm
      have hqNR : (qPartN N q : ℝ) ≠ 0 := by exact_mod_cast hqN.ne'
      have hqCR : (qPartC N q : ℝ) ≠ 0 := by exact_mod_cast hqC.ne'
      have hbezR : (qPartN N q : ℝ) * (Nat.gcdA (qPartN N q) (qPartC N q) : ℝ) +
          (qPartC N q : ℝ) * (Nat.gcdB (qPartN N q) (qPartC N q) : ℝ) = 1 := by
        exact_mod_cast hbez
      have hNinvR : (Ninv : ℝ) * (N : ℝ) + (kC : ℝ) * (qPartC N q : ℝ) = 1 := by
        exact_mod_cast hNinv
      have htR : ((u₁ * n : ℕ) : ℝ) - ((u₂ * s : ℕ) : ℝ) = (N : ℝ) * (w : ℝ) := by
        have : t = N * w := hw
        have := congrArg (fun z : ℤ => (z : ℝ)) this
        simpa [t] using this
      have hdiff : (j : ℝ) * (w : ℝ) / (q : ℝ) =
          (j₁ : ℝ) * (w : ℝ) / (qPartN N q : ℝ) +
            ((c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
              -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ))) +
            ((j₂ * kC * w : ℤ) : ℝ) := by
        have hstep1 : (j : ℝ) * (w : ℝ) / (q : ℝ) =
            (j₁ : ℝ) * (w : ℝ) / (qPartN N q : ℝ) + (j₂ : ℝ) * (w : ℝ) / (qPartC N q : ℝ) := by
          rw [hqR]
          dsimp [j₁, j₂]
          push_cast
          field_simp [hqNR, hqCR]
          linear_combination (j : ℝ) * (w : ℝ) * hbezR.symm
        have hstep2 : (c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
            -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ)) =
            (j₂ : ℝ) * (w : ℝ) / (qPartC N q : ℝ) - ((j₂ * kC * w : ℤ) : ℝ) := by
          have : (c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
              -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ)) =
              (c₂ : ℝ) * (((u₁ * n : ℕ) : ℝ) - ((u₂ * s : ℕ) : ℝ)) / (qPartC N q : ℝ) := by ring
          rw [this, htR]
          dsimp [c₂]
          push_cast
          field_simp [hqCR]
          linear_combination (j₂ : ℝ) * (w : ℝ) * hNinvR
        linarith
      rw [hdiff, ee_add, ee_int, mul_one]
      congr 1; ring
    · simp only [ht, ↓reduceIte, zero_mul]
  rw [hsplit]
  rw [Phi_char_expand hN hqN j₁ (hu₁Q1.mul_left hnQ1) (hu₂Q1.mul_left hsQ1)]
  rw [ee_mul_expand (qPartC N q) c₂ hu₁C n, ee_mul_expand (qPartC N q) c₂ hu₂C s]
  rw [star_sum]
  symm
  trans ∑ ψ ∈ kerChars N (qPartN N q),
      (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
        phiCoeff N (qPartN N q) j₁ χ (χ * ψ) * χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
          star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))))) *
      (∑ ω₁ : DirichletCharacter ℂ (qPartC N q), ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁) *
      (∑ ω₂ : DirichletCharacter ℂ (qPartC N q), star (ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂))
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    calc ∑ ω₁ : DirichletCharacter ℂ (qPartC N q), ∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
          ∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
            phiCoeff N (qPartN N q) j₁ χ (χ * ψ) *
              (χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁) *
              star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))) *
                ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂)
        = ∑ ω₁ : DirichletCharacter ℂ (qPartC N q), ∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
            (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
              phiCoeff N (qPartN N q) j₁ χ (χ * ψ) *
                χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))))) *
            (ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁) *
            star (ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂) := by
          refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [star_mul, star_mul, star_mul]; ring
      _ = ∑ ω₁ : DirichletCharacter ℂ (qPartC N q),
            (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
              phiCoeff N (qPartN N q) j₁ χ (χ * ψ) *
                χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))))) *
            (ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁) *
            (∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
              star (ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂)) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ ω₁ : DirichletCharacter ℂ (qPartC N q),
            (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
              phiCoeff N (qPartN N q) j₁ χ (χ * ψ) *
                χ ((u₁ * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                star ((χ * ψ) ((u₂ * s : ℕ) : ZMod (Qmod N (qPartN N q))))) *
            (ω₁ (u₁ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ n ω₁)) *
            (∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
              star (ω₂ (u₂ : ZMod (qPartC N q)) * addCoeff (qPartC N q) c₂ s ω₂)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [← Finset.mul_sum]
  · rw [← Finset.sum_mul, ← Finset.sum_mul]

end KcShift148.Major
