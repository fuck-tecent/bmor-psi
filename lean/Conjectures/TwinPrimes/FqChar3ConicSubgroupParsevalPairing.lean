import Mathlib

-- Proposition 6.1 of nap, 429349613/fq-char3-two-point-chowla, 8d2c9e4.
-- The CRT section is from Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt,
-- cangeng (368e337aa). The pairing argument adapts irosphis (c4f1dd5d3),
-- Conjectures.TwinPrimes.F3ConicSubgroupParsevalPairing, to arbitrary K,
-- moving shifts, an unrestricted box centre, and an absolute rate.

-- Adapted from Conjectures.TwinPrimes.F3ConicCubicBoxPoissonCrt by seraphinaxaihi (e60940b16).

open scoped BigOperators Classical

namespace FqPairBox

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

private noncomputable def trK (x : K) : ZMod 3 :=
  @Algebra.trace (ZMod 3) K _ _ (ZMod.algebra K 3) x


private def poly (k : ℕ) (c : Fin k → K) : Polynomial K :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private def monicPoly (k : ℕ) (c : Fin k → K) : Polynomial K :=
  Polynomial.X ^ k + poly k c

private noncomputable def eChar (R f : Polynomial K) : ℂ :=
  if R.natDegree = 0 then 1
  else Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((trK ((f % R).coeff (R.natDegree - 1))).val : ℕ) : ℂ) / 3)

private noncomputable def countN (k₁ k₂ : ℕ) (Qstar U₀ b₀ M₀ M₁ : Polynomial K) : ℕ :=
  (@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
    (fun xy =>
      let U : Polynomial K :=
        U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)
      M₀ ∣ U ∧ M₁ ∣ (U + b₀))
    (Classical.decPred _) Finset.univ).card

/-! ### Basic properties of `poly` and `monicPoly` -/

private lemma poly_coeff (k : ℕ) (c : Fin k → K) (n : ℕ) :
    (poly k c).coeff n = if h : n < k then c ⟨n, h⟩ else 0 := by
  unfold poly
  change (Polynomial.lcoeff (K) n) (∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have hne : n ≠ (b : ℕ) := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : n ≠ (b : ℕ) := by omega
    simp [hne]

private lemma poly_zero (k : ℕ) : poly (K := K) k 0 = 0 := by
  ext n
  simp [poly_coeff]

private lemma poly_add (k : ℕ) (a b : Fin k → K) :
    poly k (a + b) = poly k a + poly k b := by
  ext n
  simp [poly_coeff, Pi.add_apply]
  split_ifs <;> simp

private lemma poly_neg (k : ℕ) (a : Fin k → K) :
    poly k (-a) = -poly k a := by
  ext n
  simp [poly_coeff, Pi.neg_apply]
  split_ifs <;> simp

private lemma poly_sub (k : ℕ) (a b : Fin k → K) :
    poly k (a - b) = poly k a - poly k b := by
  rw [sub_eq_add_neg, poly_add, poly_neg, ← sub_eq_add_neg]

private lemma poly_injective (k : ℕ) : Function.Injective (poly (K := K) k) := by
  intro a b hab
  funext i
  have h := congrArg (fun p => p.coeff i.1) hab
  simp [poly_coeff, i.2] at h
  exact h

private lemma poly_natDegree_lt {k : ℕ} (c : Fin k → K) (h : poly k c ≠ 0) :
    (poly k c).natDegree < k := by
  by_contra hge
  push Not at hge
  have hlc : (poly k c).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff, poly_coeff]
    have hlt : ¬ (poly k c).natDegree < k := by omega
    simp [hlt]
  exact h (Polynomial.leadingCoeff_eq_zero.mp hlc)

private lemma poly_eq_zero_or_natDegree_lt (k : ℕ) (c : Fin k → K) :
    poly k c = 0 ∨ (poly k c).natDegree < k := by
  by_cases h : poly k c = 0
  · exact Or.inl h
  · exact Or.inr (poly_natDegree_lt c h)

private lemma exists_poly_of_natDegree_lt {k : ℕ} {f : Polynomial K}
    (hf : f = 0 ∨ f.natDegree < k) :
    ∃ c : Fin k → K, poly k c = f := by
  refine ⟨fun i => f.coeff i.1, ?_⟩
  ext n
  rw [poly_coeff]
  split_ifs with hn
  · rfl
  · rcases hf with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma poly_single (k : ℕ) (i : Fin k) :
    poly (K := K) k (Pi.single i 1) = Polynomial.X ^ (i : ℕ) := by
  ext n
  rw [poly_coeff, Polynomial.coeff_X_pow]
  by_cases hn : n < k
  · simp only [hn, ↓reduceDIte]
    by_cases heq : n = (i : ℕ)
    · have hfin : (⟨n, hn⟩ : Fin k) = i := Fin.ext heq
      rw [hfin]
      simp [heq]
    · have hfin : (⟨n, hn⟩ : Fin k) ≠ i := fun h => heq (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h heq), Pi.single_eq_of_ne hfin]
  · simp only [hn, ↓reduceDIte]
    have hne : n ≠ (i : ℕ) := fun h => hn (h ▸ i.2)
    simp [hne]

private lemma monicPoly_monic (k : ℕ) (c : Fin k → K) :
    (monicPoly k c).Monic := by
  unfold monicPoly
  by_cases h : poly k c = 0
  · rw [h, add_zero]
    exact Polynomial.monic_X_pow k
  · refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow k) ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree h]
    exact WithBot.coe_lt_coe.mpr (poly_natDegree_lt c h)

private lemma monicPoly_natDegree (k : ℕ) (c : Fin k → K) :
    (monicPoly k c).natDegree = k := by
  unfold monicPoly
  by_cases h : poly k c = 0
  · simp [h]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using poly_natDegree_lt c h

private lemma monicPoly_injective (k : ℕ) : Function.Injective (monicPoly (K := K) k) := by
  intro a b hab
  unfold monicPoly at hab
  exact poly_injective k (add_left_cancel hab)

/-! ### Polynomial division and characteristic 3 identities -/

private lemma three_eq_zero_poly : (3 : Polynomial K) = 0 := by
  have h : ((3 : ℕ) : Polynomial K) = 0 := by
    rw [← Polynomial.C_eq_natCast]
    have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
    rw [h3, map_zero]
  simpa using h

private lemma add_cube (f g : Polynomial K) : (f + g) ^ 3 = f ^ 3 + g ^ 3 := by
  have h3 : (3 : Polynomial K) = 0 := three_eq_zero_poly
  calc (f + g) ^ 3 = f ^ 3 + 3 * (f ^ 2 * g + f * g ^ 2) + g ^ 3 := by ring
    _ = f ^ 3 + g ^ 3 := by rw [h3]; ring

private lemma sub_cube (f g : Polynomial K) : (f - g) ^ 3 = f ^ 3 - g ^ 3 := by
  have h3 : (3 : Polynomial K) = 0 := three_eq_zero_poly
  calc (f - g) ^ 3 = f ^ 3 - 3 * (f ^ 2 * g - f * g ^ 2) - g ^ 3 := by ring
    _ = f ^ 3 - g ^ 3 := by rw [h3]; ring

private lemma poly_mod_unique {R f r : Polynomial K} (hR : R.Monic)
    (hdvd : R ∣ (f - r)) (hr : r = 0 ∨ r.natDegree < R.natDegree) :
    f % R = r := by
  have hR0 : R ≠ 0 := hR.ne_zero
  have hmod_dvd : R ∣ (f % R - r) := by
    have h1 : f % R - r = (f - r) - R * (f / R) := by
      have hdiv := EuclideanDomain.div_add_mod f R
      linear_combination hdiv
    rw [h1]
    exact dvd_sub hdvd (dvd_mul_right R _)
  by_contra hne
  have hsub0 : f % R - r ≠ 0 := sub_ne_zero.mpr hne
  have hle : R.natDegree ≤ (f % R - r).natDegree :=
    Polynomial.natDegree_le_of_dvd hmod_dvd hsub0
  have hlt_mod : f % R = 0 ∨ (f % R).natDegree < R.natDegree := by
    by_cases hm : f % R = 0
    · exact Or.inl hm
    · right
      have hdeg := Polynomial.degree_mod_lt f hR0
      rwa [Polynomial.degree_eq_natDegree hm, Polynomial.degree_eq_natDegree hR0,
        Nat.cast_lt] at hdeg
  have hlt_sub : (f % R - r).natDegree < R.natDegree := by
    rcases hlt_mod with hm | hm
    · rcases hr with hr0 | hrlt
      · exfalso; exact hsub0 (by simp [hm, hr0])
      · simpa [hm] using hrlt
    · rcases hr with hr0 | hrlt
      · simpa [hr0] using hm
      · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hm hrlt)
  omega

private lemma poly_mod_eq_zero_or_lt {R : Polynomial K} (hR : R.Monic)
    (f : Polynomial K) :
    f % R = 0 ∨ (f % R).natDegree < R.natDegree := by
  by_cases hm : f % R = 0
  · exact Or.inl hm
  · right
    have hdeg := Polynomial.degree_mod_lt f hR.ne_zero
    rwa [Polynomial.degree_eq_natDegree hm, Polynomial.degree_eq_natDegree hR.ne_zero,
      Nat.cast_lt] at hdeg

private lemma poly_mod_add {R : Polynomial K} (hR : R.Monic)
    (f g : Polynomial K) :
    (f + g) % R = f % R + g % R := by
  refine poly_mod_unique hR ?_ ?_
  · have h1 : f + g - (f % R + g % R) = R * (f / R + g / R) := by
      have hf := EuclideanDomain.div_add_mod f R
      have hg := EuclideanDomain.div_add_mod g R
      linear_combination -hf - hg
    rw [h1]
    exact dvd_mul_right R _
  · rcases poly_mod_eq_zero_or_lt hR f with hf | hf <;>
    rcases poly_mod_eq_zero_or_lt hR g with hg | hg
    · left; simp [hf, hg]
    · right; simpa [hf] using hg
    · right; simpa [hg] using hf
    · right; exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hf hg)

private lemma poly_mod_neg {R : Polynomial K} (hR : R.Monic)
    (f : Polynomial K) :
    (-f) % R = -(f % R) := by
  refine poly_mod_unique hR ?_ ?_
  · have h1 : -f - -(f % R) = R * (-(f / R)) := by
      have hf := EuclideanDomain.div_add_mod f R
      linear_combination hf
    rw [h1]
    exact dvd_mul_right R _
  · rcases poly_mod_eq_zero_or_lt hR f with hf | hf
    · left; simp [hf]
    · right; simpa using hf

private lemma poly_mod_self_of_lt {R f : Polynomial K} (hR : R.Monic)
    (hf : f = 0 ∨ f.natDegree < R.natDegree) :
    f % R = f :=
  poly_mod_unique hR (by simp) hf

private lemma poly_mod_eq_of_dvd_sub {R f g : Polynomial K} (hR : R.Monic)
    (h : R ∣ (f - g)) : f % R = g % R := by
  refine poly_mod_unique hR ?_ (poly_mod_eq_zero_or_lt hR g)
  have h1 : f - g % R = (f - g) + R * (g / R) := by
    have hg := EuclideanDomain.div_add_mod g R
    linear_combination -hg
  rw [h1]
  exact dvd_add h (dvd_mul_right R _)

private lemma poly_mod_mul_left {R f g : Polynomial K} (hR : R.Monic) :
    ((f % R) * g) % R = (f * g) % R := by
  refine poly_mod_eq_of_dvd_sub hR ?_
  have h1 : (f % R) * g - f * g = R * (-(f / R) * g) := by
    have hf := EuclideanDomain.div_add_mod f R
    linear_combination hf * g
  rw [h1]
  exact dvd_mul_right R _

private lemma dvd_of_squarefree_dvd_cube {R f : Polynomial K}
    (hsq : Squarefree R) (hdvd : R ∣ f ^ 3) : R ∣ f := by
  by_cases hR0 : R = 0
  · subst hR0
    rw [zero_dvd_iff] at hdvd ⊢
    exact eq_zero_of_pow_eq_zero hdvd
  set g := EuclideanDomain.gcd R f
  have hgR : g ∣ R := EuclideanDomain.gcd_dvd_left R f
  have hgf : g ∣ f := EuclideanDomain.gcd_dvd_right R f
  rcases hgR with ⟨h, hRgh⟩
  have hh_unit : IsUnit h := by
    by_contra hnu
    have hh0 : h ≠ 0 := by
      intro hh0
      apply hR0
      rw [hRgh, hh0, mul_zero]
    obtain ⟨p, hp_irr, hp_dvd_h⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh0
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp_dvd_R : p ∣ R := by
      rw [hRgh]
      exact dvd_mul_of_dvd_right hp_dvd_h g
    have hp_dvd_f3 : p ∣ f ^ 3 := dvd_trans hp_dvd_R hdvd
    have hp_dvd_f : p ∣ f := hp_prime.dvd_of_dvd_pow hp_dvd_f3
    have hp_dvd_g : p ∣ g := EuclideanDomain.dvd_gcd hp_dvd_R hp_dvd_f
    have hpp_dvd_R : p * p ∣ R := by
      rw [hRgh]
      exact mul_dvd_mul hp_dvd_g hp_dvd_h
    exact hp_irr.not_isUnit (hsq p hpp_dvd_R)
  have hR_dvd_g : R ∣ g := by
    rcases hh_unit.exists_right_inv with ⟨hinv, hhinv⟩
    refine ⟨hinv, ?_⟩
    calc g = g * (h * hinv) := by rw [hhinv, mul_one]
      _ = (g * h) * hinv := by ring
      _ = R * hinv := by rw [← hRgh]
  exact dvd_trans hR_dvd_g hgf

private lemma exists_cube_mod {R : Polynomial K} (hR : R.Monic) (hsq : Squarefree R)
    (h : Polynomial K) :
    ∃ w : Polynomial K, R ∣ (w ^ 3 - h) := by
  set d := R.natDegree
  let Φ : (Fin d → K) → (Fin d → K) :=
    fun a i => ((poly d a) ^ 3 % R).coeff i.1
  have hΦ_poly : ∀ a, poly d (Φ a) = (poly d a) ^ 3 % R := by
    intro a
    ext n
    rw [poly_coeff]
    split_ifs with hn
    · rfl
    · rcases poly_mod_eq_zero_or_lt hR ((poly d a) ^ 3) with hm | hm
      · simp [hm]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hmod : (poly d a) ^ 3 % R = (poly d b) ^ 3 % R := by
      rw [← hΦ_poly a, ← hΦ_poly b, hab]
    have hdvd3 : R ∣ (poly d a - poly d b) ^ 3 := by
      rw [sub_cube]
      have h1 : (poly d a) ^ 3 - (poly d b) ^ 3 =
          R * ((poly d a) ^ 3 / R - (poly d b) ^ 3 / R) := by
        have ha := EuclideanDomain.div_add_mod ((poly d a) ^ 3) R
        have hb := EuclideanDomain.div_add_mod ((poly d b) ^ 3) R
        linear_combination -ha + hb + hmod
      rw [h1]
      exact dvd_mul_right R _
    have hdvd1 : R ∣ (poly d a - poly d b) := dvd_of_squarefree_dvd_cube hsq hdvd3
    by_contra hne
    have hsub0 : poly d a - poly d b ≠ 0 := by
      intro h0
      exact hne (poly_injective d (sub_eq_zero.mp h0))
    have hle : d ≤ (poly d a - poly d b).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd1 hsub0
    have hlt : (poly d a - poly d b).natDegree < d := by
      rw [← poly_sub]
      exact poly_natDegree_lt (a - b) (by rwa [poly_sub])
    omega
  have hΦ_surj : Function.Surjective Φ := Finite.injective_iff_surjective.mp hΦ_inj
  obtain ⟨a, ha⟩ := hΦ_surj (fun i => (h % R).coeff i.1)
  refine ⟨poly d a, ?_⟩
  have hmod : (poly d a) ^ 3 % R = h % R := by
    rw [← hΦ_poly a, ha]
    ext n
    rw [poly_coeff]
    split_ifs with hn
    · rfl
    · rcases poly_mod_eq_zero_or_lt hR h with hm | hm
      · simp [hm]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have h1 : (poly d a) ^ 3 - h = R * ((poly d a) ^ 3 / R - h / R) := by
    have ha' := EuclideanDomain.div_add_mod ((poly d a) ^ 3) R
    have hh' := EuclideanDomain.div_add_mod h R
    linear_combination -ha' + hh' + hmod
  rw [h1]
  exact dvd_mul_right R _

/-! ### Additive character `eChar` and orthogonality -/

private noncomputable def psi (a : ZMod 3) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / 3)

private lemma psi_zero : psi 0 = 1 := by
  simp [psi]

private lemma psi_add (a b : ZMod 3) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(((a.val + b.val) / 3 : ℕ) : ℤ), ?_⟩
  have hnat : (a + b).val + 3 * ((a.val + b.val) / 3) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) 3
  have hC : (((a + b).val : ℕ) : ℂ) + 3 * (((a.val + b.val) / 3 : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  rw [Int.cast_neg, Int.cast_natCast]
  linear_combination (2 * (Real.pi : ℂ) * Complex.I / 3) * hC

private lemma psi_ne_one {a : ZMod 3} (ha : a ≠ 0) : psi a ≠ 1 := by
  unfold psi
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (((a.val : ℕ) : ℂ) / 3) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hn
  have hval3 : ((a.val : ℕ) : ℂ) = 3 * (n : ℂ) := by
    linear_combination 3 * hval
  have hint : ((a.val : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by
    push_cast
    exact hval3
  have hint' : (a.val : ℤ) = 3 * n := Int.cast_injective hint
  fin_cases a
  · exact ha rfl
  · change (1 : ℤ) = 3 * n at hint'; omega
  · change (2 : ℤ) = 3 * n at hint'; omega

private lemma norm_psi (a : ZMod 3) : ‖psi a‖ = 1 := by
  unfold psi
  have heq : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / 3 =
      ((2 * Real.pi * ((a.val : ℕ) : ℝ) / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma trK_add (a b : K) : trK (a + b) = trK a + trK b := by
  unfold trK
  exact map_add _ _ _

private lemma trK_zero : trK (0 : K) = 0 := by
  unfold trK
  exact map_zero _

private lemma trK_detect {a : K} (ha : a ≠ 0) : ∃ b : K, trK (b * a) ≠ 0 := by
  letI : Algebra (ZMod 3) K := ZMod.algebra K 3
  have htr := (traceForm_nondegenerate (ZMod 3) K).1 a
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra! hall
  apply ha
  apply htr
  intro b
  rw [mul_comm]
  exact hall b

private lemma poly_scale {k : ℕ} (x : Fin k → K) (b : K) :
    poly k (fun i => b * x i) = Polynomial.C b * poly k x := by
  ext n
  rw [Polynomial.coeff_C_mul, poly_coeff, poly_coeff]
  split <;> simp

private lemma eChar_eq_psi {R : Polynomial K} (hd : R.natDegree ≠ 0)
    (f : Polynomial K) :
    eChar R f = psi (trK ((f % R).coeff (R.natDegree - 1))) := by
  simp [eChar, psi, hd]

private lemma eChar_zero (R : Polynomial K) : eChar R 0 = 1 := by
  unfold eChar
  split_ifs
  · rfl
  · simp [trK_zero]

private lemma eChar_add {R : Polynomial K} (hR : R.Monic)
    (f g : Polynomial K) :
    eChar R (f + g) = eChar R f * eChar R g := by
  by_cases hd : R.natDegree = 0
  · simp [eChar, hd]
  · simp only [eChar_eq_psi hd, poly_mod_add hR, Polynomial.coeff_add, trK_add, psi_add]

private lemma eChar_congr {R : Polynomial K} (hR : R.Monic)
    {f g : Polynomial K} (h : R ∣ (f - g)) :
    eChar R f = eChar R g := by
  by_cases hd : R.natDegree = 0
  · simp [eChar, hd]
  · simp only [eChar_eq_psi hd, poly_mod_eq_of_dvd_sub hR h]

private lemma eChar_mod {R : Polynomial K} (hR : R.Monic)
    (f : Polynomial K) :
    eChar R (f % R) = eChar R f := by
  refine eChar_congr hR ?_
  have hf := EuclideanDomain.div_add_mod f R
  have h1 : f % R - f = R * (-(f / R)) := by linear_combination hf
  rw [h1]
  exact dvd_mul_right R _

private lemma norm_eChar (R f : Polynomial K) : ‖eChar R f‖ = 1 := by
  by_cases hd : R.natDegree = 0
  · simp [eChar, hd]
  · rw [eChar_eq_psi hd]
    exact norm_psi _

-- A nonzero top coefficient may have zero trace. Vary its scalar in the entire field.
private lemma detect_top {R f : Polynomial K} (hR : R.Monic) (hd : R.natDegree ≠ 0)
    (hne : (f % R).coeff (R.natDegree - 1) ≠ 0)
    (hall : ∀ b : K, eChar R (Polynomial.C b * f) = 1) : False := by
  obtain ⟨b, hb⟩ := trK_detect hne
  have heq : (Polynomial.C b * f) % R = Polynomial.C b * (f % R) := by
    refine poly_mod_unique hR ?_ ?_
    · rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      have he := EuclideanDomain.div_add_mod f R
      exact ⟨f / R, by linear_combination -he⟩
    · rcases poly_mod_eq_zero_or_lt hR f with hf | hf
      · left; rw [hf, mul_zero]
      · right
        apply lt_of_le_of_lt (Polynomial.natDegree_mul_le ..)
        simpa using hf
  have ht := hall b
  rw [eChar_eq_psi hd, heq, Polynomial.coeff_C_mul] at ht
  exact psi_ne_one hb ht

private lemma sum_char_eq {k : ℕ} (φ : (Fin k → K) → ℂ)
    (hadd : ∀ a b, φ (a + b) = φ a * φ b) :
    (∑ a : Fin k → K, φ a) =
      if ∀ a, φ a = 1 then (Fintype.card K : ℂ) ^ k else 0 := by
  split_ifs with hall
  · calc (∑ a : Fin k → K, φ a)
        = ∑ _a : Fin k → K, (1 : ℂ) := Finset.sum_congr rfl fun a _ => hall a
      _ = ((Fintype.card (Fin k → K) : ℕ) : ℂ) := by simp
      _ = (Fintype.card K : ℂ) ^ k := by simp
  · push Not at hall
    rcases hall with ⟨a₀, ha₀⟩
    set S := ∑ a : Fin k → K, φ a
    have hshift : φ a₀ * S = S := by
      rw [Finset.mul_sum]
      calc ∑ a : Fin k → K, φ a₀ * φ a
          = ∑ a : Fin k → K, φ (a₀ + a) := Finset.sum_congr rfl fun a _ => (hadd a₀ a).symm
        _ = ∑ a : Fin k → K, φ a :=
            Fintype.sum_equiv (Equiv.addLeft a₀) _ _ (fun _ => rfl)
    have hmul : (φ a₀ - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha₀)

private lemma sum_eChar_ortho {R : Polynomial K} (hR : R.Monic)
    (h : Polynomial K) :
    (∑ u : Fin R.natDegree → K, eChar R (poly R.natDegree u * h)) =
      if R ∣ h then (Fintype.card K : ℂ) ^ R.natDegree else 0 := by
  have hadd : ∀ a b : Fin R.natDegree → K,
      eChar R (poly R.natDegree (a + b) * h) =
        eChar R (poly R.natDegree a * h) * eChar R (poly R.natDegree b * h) := by
    intro a b
    rw [poly_add, add_mul, eChar_add hR]
  rw [sum_char_eq _ hadd]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro hall
    by_contra hndvd
    have hmod0 : h % R ≠ 0 := by
      intro hz
      apply hndvd
      have hdiv := EuclideanDomain.div_add_mod h R
      rw [hz, add_zero] at hdiv
      exact ⟨h / R, hdiv.symm⟩
    have hmod_lt : (h % R).natDegree < R.natDegree :=
      (poly_mod_eq_zero_or_lt hR h).resolve_left hmod0
    have hd0 : R.natDegree ≠ 0 := by omega
    set m := (h % R).natDegree
    have hi : R.natDegree - 1 - m < R.natDegree := by omega
    let u₀ : Fin R.natDegree → K := Pi.single ⟨R.natDegree - 1 - m, hi⟩ 1
    have hu₀ : poly R.natDegree u₀ = Polynomial.X ^ (R.natDegree - 1 - m) :=
      poly_single R.natDegree ⟨R.natDegree - 1 - m, hi⟩
    have hprod_lt : (Polynomial.X ^ (R.natDegree - 1 - m) * (h % R)).natDegree < R.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hmod0,
        Polynomial.natDegree_X_pow]
      omega
    have hmod_prod : (poly R.natDegree u₀ * h) % R =
        Polynomial.X ^ (R.natDegree - 1 - m) * (h % R) := by
      rw [hu₀, ← poly_mod_mul_left hR]
      have h1 : (Polynomial.X ^ (R.natDegree - 1 - m) % R) * h -
          Polynomial.X ^ (R.natDegree - 1 - m) * (h % R) =
          R * (-(Polynomial.X ^ (R.natDegree - 1 - m) / R) * h +
            Polynomial.X ^ (R.natDegree - 1 - m) * (h / R)) := by
        have hx := EuclideanDomain.div_add_mod (Polynomial.X ^ (R.natDegree - 1 - m)) R
        have hh := EuclideanDomain.div_add_mod h R
        linear_combination hx * h - Polynomial.X ^ (R.natDegree - 1 - m) * hh
      refine poly_mod_unique hR ?_ (Or.inr hprod_lt)
      rw [h1]
      exact dvd_mul_right R _
    have hcoeff : ((poly R.natDegree u₀ * h) % R).coeff (R.natDegree - 1) =
        (h % R).leadingCoeff := by
      rw [hmod_prod, Polynomial.coeff_X_pow_mul']
      have hle : R.natDegree - 1 - m ≤ R.natDegree - 1 := by omega
      simp only [hle, ↓reduceIte]
      have hsub : R.natDegree - 1 - (R.natDegree - 1 - m) = m := by omega
      rw [hsub, Polynomial.leadingCoeff]
    have hne0 : ((poly R.natDegree u₀ * h) % R).coeff (R.natDegree - 1) ≠ 0 := by
      rw [hcoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hmod0
    refine detect_top hR hd0 hne0 fun b => ?_
    rw [← mul_assoc, ← poly_scale]
    exact hall _
  · intro hdvd u
    have h0 : R ∣ (poly R.natDegree u * h - 0) := by
      rw [sub_zero]
      exact dvd_mul_of_dvd_right hdvd _
    rw [eChar_congr hR h0, eChar_zero]

private lemma sum_eChar_box {R : Polynomial K} (hR : R.Monic)
    (k : ℕ) (u : Polynomial K) :
    (∑ x : Fin k → K, eChar R (u * poly k x)) =
      if (u % R = 0 ∨ (u % R).natDegree < R.natDegree - k) then (Fintype.card K : ℂ) ^ k else 0 := by
  have hadd : ∀ a b : Fin k → K,
      eChar R (u * poly k (a + b)) = eChar R (u * poly k a) * eChar R (u * poly k b) := by
    intro a b
    rw [poly_add, mul_add, eChar_add hR]
  rw [sum_char_eq _ hadd]
  congr 1
  rw [eq_iff_iff]
  set r := u % R
  have hmod_eq : ∀ x : Fin k → K, eChar R (u * poly k x) = eChar R (r * poly k x) := by
    intro x
    refine eChar_congr hR ?_
    have hu := EuclideanDomain.div_add_mod u R
    have h1 : u * poly k x - r * poly k x = R * ((u / R) * poly k x) := by
      linear_combination -hu * poly k x
    rw [h1]
    exact dvd_mul_right R _
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hr0, hge⟩
    have hr_lt : r.natDegree < R.natDegree := (poly_mod_eq_zero_or_lt hR u).resolve_left hr0
    have hd0 : R.natDegree ≠ 0 := by omega
    set m := r.natDegree
    have hi : R.natDegree - 1 - m < k := by omega
    let x₀ : Fin k → K := Pi.single ⟨R.natDegree - 1 - m, hi⟩ 1
    have hx₀ : poly k x₀ = Polynomial.X ^ (R.natDegree - 1 - m) :=
      poly_single k ⟨R.natDegree - 1 - m, hi⟩
    have hprod_lt : (r * Polynomial.X ^ (R.natDegree - 1 - m)).natDegree < R.natDegree := by
      rw [Polynomial.natDegree_mul hr0 (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      omega
    have hmod_prod : (r * poly k x₀) % R = r * Polynomial.X ^ (R.natDegree - 1 - m) := by
      rw [hx₀]
      exact poly_mod_self_of_lt hR (Or.inr hprod_lt)
    have hcoeff : ((r * poly k x₀) % R).coeff (R.natDegree - 1) = r.leadingCoeff := by
      rw [hmod_prod, mul_comm, Polynomial.coeff_X_pow_mul']
      have hle : R.natDegree - 1 - m ≤ R.natDegree - 1 := by omega
      simp only [hle, ↓reduceIte]
      have hsub : R.natDegree - 1 - (R.natDegree - 1 - m) = m := by omega
      rw [hsub, Polynomial.leadingCoeff]
    have hne0 : ((r * poly k x₀) % R).coeff (R.natDegree - 1) ≠ 0 := by
      rw [hcoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hr0
    refine detect_top hR hd0 hne0 fun b => ?_
    rw [mul_left_comm, ← poly_scale, ← hmod_eq]
    exact hall _
  · intro hrcond x
    rw [hmod_eq x]
    by_cases hd0 : R.natDegree = 0
    · simp [eChar, hd0]
    · rw [eChar_eq_psi hd0]
      rcases hrcond with hr0 | hrlt
      · simp [hr0, trK_zero, psi_zero]
      · by_cases hx0 : poly k x = 0
        · simp [hx0, trK_zero, psi_zero]
        · have hxlt : (poly k x).natDegree < k := poly_natDegree_lt x hx0
          have hr0' : r = 0 ∨ r ≠ 0 := eq_or_ne r 0
          rcases hr0' with hr0 | hrne
          · simp [hr0, trK_zero, psi_zero]
          · have hdeg : (r * poly k x).natDegree < R.natDegree - 1 := by
              rw [Polynomial.natDegree_mul hrne hx0]
              omega
            have hmod_self : (r * poly k x) % R = r * poly k x :=
              poly_mod_self_of_lt hR (Or.inr (by omega))
            rw [hmod_self, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, trK_zero, psi_zero]

/-! ### Part (1): Linearization and exact finite-group Poisson identity -/

set_option maxHeartbeats 4000000 in
private lemma part1 (k₁ k₂ : ℕ) (Qstar U₀ b₀ M₀ M₁ : Polynomial K)
    (hM₀ : M₀.Monic) (hM₁ : M₁.Monic) (hsq : Squarefree (M₀ * M₁))
    (hcopM : IsCoprime M₀ M₁) (hcopQ : IsCoprime (M₀ * M₁) Qstar) :
    let R : Polynomial K := M₀ * M₁
    let d : ℕ := R.natDegree
    ∃ (γ c : Polynomial K),
      R ∣ (γ ^ 3 - Polynomial.X) ∧
      (Polynomial.X ∣ R → Polynomial.X ∣ γ) ∧
      M₀ ∣ (U₀ + Qstar ^ 3 * c ^ 3) ∧
      M₁ ∣ (U₀ + b₀ + Qstar ^ 3 * c ^ 3) ∧
      (∀ (X : Fin k₁ → K) (Y : Fin k₂ → K),
        let U : Polynomial K :=
          U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)
        (M₀ ∣ U ∧ M₁ ∣ (U + b₀)) ↔ R ∣ (poly k₁ X - γ * poly k₂ Y - c)) ∧
      ((countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℂ) =
        (Fintype.card K : ℂ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - (d : ℤ)) *
          ∑ u ∈ @Finset.filter (Fin (d - k₁) → K)
            (fun u =>
              let v : Polynomial K := (γ * poly (d - k₁) u) % R
              v = 0 ∨ v.natDegree < d - k₂)
            (Classical.decPred _) Finset.univ,
            eChar R (-(poly (d - k₁) u * c))) := by
  intro R d
  have hR : R.Monic := hM₀.mul hM₁
  obtain ⟨γ, hγ⟩ := exists_cube_mod hR hsq Polynomial.X
  obtain ⟨s₀, s₁, hs⟩ := hcopM
  let W : Polynomial K := -U₀ - b₀ * (s₀ * M₀)
  have hW₀ : M₀ ∣ (U₀ + W) := by
    refine ⟨-(b₀ * s₀), ?_⟩
    simp only [W]; ring
  have hW₁ : M₁ ∣ (U₀ + b₀ + W) := by
    refine ⟨b₀ * s₁, ?_⟩
    simp only [W]
    linear_combination -b₀ * hs
  have hcopQ3 : IsCoprime R (Qstar ^ 3) := hcopQ.pow_right
  obtain ⟨tR, tQ, ht⟩ := hcopQ3
  obtain ⟨c, hc⟩ := exists_cube_mod hR hsq (tQ * W)
  have hQc : R ∣ (Qstar ^ 3 * c ^ 3 - W) := by
    have h1 : Qstar ^ 3 * c ^ 3 - W = Qstar ^ 3 * (c ^ 3 - tQ * W) - R * (tR * W) := by
      linear_combination W * ht
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_right R _)
  have hc₀ : M₀ ∣ (U₀ + Qstar ^ 3 * c ^ 3) := by
    have h1 : U₀ + Qstar ^ 3 * c ^ 3 = (U₀ + W) + (Qstar ^ 3 * c ^ 3 - W) := by ring
    rw [h1]
    exact dvd_add hW₀ (dvd_trans (dvd_mul_right M₀ M₁) hQc)
  have hc₁ : M₁ ∣ (U₀ + b₀ + Qstar ^ 3 * c ^ 3) := by
    have h1 : U₀ + b₀ + Qstar ^ 3 * c ^ 3 = (U₀ + b₀ + W) + (Qstar ^ 3 * c ^ 3 - W) := by ring
    rw [h1]
    exact dvd_add hW₁ (dvd_trans (dvd_mul_left M₁ M₀) hQc)
  have hlin : ∀ (X : Fin k₁ → K) (Y : Fin k₂ → K),
      let U : Polynomial K :=
        U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)
      (M₀ ∣ U ∧ M₁ ∣ (U + b₀)) ↔ R ∣ (poly k₁ X - γ * poly k₂ Y - c) := by
    intro X Y U
    let D : Polynomial K := poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3 - c ^ 3
    have hU₀ : U = (U₀ + Qstar ^ 3 * c ^ 3) + Qstar ^ 3 * D := by simp only [U, D]; ring
    have hU₁ : U + b₀ = (U₀ + b₀ + Qstar ^ 3 * c ^ 3) + Qstar ^ 3 * D := by simp only [U, D]; ring
    have hM₀_iff : M₀ ∣ U ↔ M₀ ∣ (Qstar ^ 3 * D) := by
      rw [hU₀]
      exact dvd_add_right hc₀
    have hM₁_iff : M₁ ∣ (U + b₀) ↔ M₁ ∣ (Qstar ^ 3 * D) := by
      rw [hU₁]
      exact dvd_add_right hc₁
    have hR_iff : (M₀ ∣ (Qstar ^ 3 * D) ∧ M₁ ∣ (Qstar ^ 3 * D)) ↔ R ∣ (Qstar ^ 3 * D) :=
      ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨s₀ * b + s₁ * a, by
          show Qstar ^ 3 * D = (M₀ * M₁) * (s₀ * b + s₁ * a)
          linear_combination -(Qstar ^ 3 * D) * hs + s₀ * M₀ * hb + s₁ * M₁ * ha⟩,
       fun h => ⟨dvd_trans (dvd_mul_right M₀ M₁) h, dvd_trans (dvd_mul_left M₁ M₀) h⟩⟩
    have hQ_iff : R ∣ (Qstar ^ 3 * D) ↔ R ∣ D :=
      ⟨fun ⟨k, hk⟩ => ⟨tR * D + tQ * k, by linear_combination -D * ht + tQ * hk⟩,
       fun h => dvd_mul_of_dvd_right h _⟩
    have hD_eq : D = (poly k₁ X - γ * poly k₂ Y - c) ^ 3 + (γ ^ 3 - Polynomial.X) * poly k₂ Y ^ 3 := by
      have hcube : (poly k₁ X - γ * poly k₂ Y - c) ^ 3 =
          poly k₁ X ^ 3 - γ ^ 3 * poly k₂ Y ^ 3 - c ^ 3 := by
        rw [sub_cube, sub_cube, mul_pow]
      rw [hcube]
      simp only [D]
      ring
    have hD_iff : R ∣ D ↔ R ∣ (poly k₁ X - γ * poly k₂ Y - c) ^ 3 := by
      rw [hD_eq]
      exact dvd_add_left (dvd_mul_of_dvd_left hγ _)
    have hcube_iff : R ∣ (poly k₁ X - γ * poly k₂ Y - c) ^ 3 ↔ R ∣ (poly k₁ X - γ * poly k₂ Y - c) :=
      ⟨dvd_of_squarefree_dvd_cube hsq, fun h => dvd_trans h (dvd_pow_self _ (by norm_num))⟩
    rw [hM₀_iff, hM₁_iff, hR_iff, hQ_iff, hD_iff, hcube_iff]
  have hX : Polynomial.X ∣ R → Polynomial.X ∣ γ := by
    intro hx
    have hpow : Polynomial.X ∣ γ ^ 3 := by
      simpa using dvd_add (dvd_trans hx hγ) (dvd_refl Polynomial.X)
    exact Polynomial.prime_X.dvd_of_dvd_pow hpow
  refine ⟨γ, c, hγ, hX, hc₀, hc₁, hlin, ?_⟩
  -- Now prove the exact finite-group Poisson identity
  have h3ne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcount_eq : (countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℂ) =
      ∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
        if R ∣ (poly k₁ xy.1 - γ * poly k₂ xy.2 - c) then (1 : ℂ) else 0 := by
    unfold countN
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hiff := hlin xy.1 xy.2
    by_cases hcond : R ∣ (poly k₁ xy.1 - γ * poly k₂ xy.2 - c)
    · have hcond' : M₀ ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)) ∧
          M₁ ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3) + b₀) :=
        hiff.mpr hcond
      simp [hcond, hcond']
    · have hcond' : ¬ (M₀ ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)) ∧
          M₁ ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3) + b₀)) :=
        fun h => hcond (hiff.mp h)
      simp [hcond, hcond']
  have hstep1 : (countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℂ) =
      (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
        ∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
          ∑ u : Fin d → K,
            eChar R (poly d u * (poly k₁ xy.1 - γ * poly k₂ xy.2 - c)) := by
    rw [hcount_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [sum_eChar_ortho hR]
    split_ifs
    · change (1 : ℂ) = (Fintype.card K : ℂ) ^ (-(d : ℤ)) * (Fintype.card K : ℂ) ^ d
      rw [← zpow_natCast, ← zpow_add₀ h3ne, neg_add_cancel, zpow_zero]
    · simp
  have hstep2 :
      (∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
        ∑ u : Fin d → K,
          eChar R (poly d u * (poly k₁ xy.1 - γ * poly k₂ xy.2 - c))) =
      ∑ u : Fin d → K,
        eChar R (-(poly d u * c)) *
          (∑ x : Fin k₁ → K, eChar R (poly d u * poly k₁ x)) *
          (∑ y : Fin k₂ → K, eChar R ((-(γ * poly d u)) * poly k₂ y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (x : Fin k₁ → K) (y : Fin k₂ → K),
        eChar R (poly d u * (poly k₁ x - γ * poly k₂ y - c)) =
          eChar R (-(poly d u * c)) *
            eChar R (poly d u * poly k₁ x) *
            eChar R ((-(γ * poly d u)) * poly k₂ y) := by
      intro x y
      have hpoly : poly d u * (poly k₁ x - γ * poly k₂ y - c) =
          (-(poly d u * c) + poly d u * poly k₁ x) + (-(γ * poly d u)) * poly k₂ y := by ring
      rw [hpoly, eChar_add hR, eChar_add hR]
    simp_rw [hsplit]
    calc ∑ x : Fin k₁ → K, ∑ y : Fin k₂ → K,
            eChar R (-(poly d u * c)) * eChar R (poly d u * poly k₁ x) *
              eChar R ((-(γ * poly d u)) * poly k₂ y)
        = ∑ x : Fin k₁ → K,
            (eChar R (-(poly d u * c)) * eChar R (poly d u * poly k₁ x)) *
              ∑ y : Fin k₂ → K, eChar R ((-(γ * poly d u)) * poly k₂ y) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ x : Fin k₁ → K, eChar R (-(poly d u * c)) * eChar R (poly d u * poly k₁ x)) *
            ∑ y : Fin k₂ → K, eChar R ((-(γ * poly d u)) * poly k₂ y) := by
          rw [← Finset.sum_mul]
      _ = eChar R (-(poly d u * c)) *
            (∑ x : Fin k₁ → K, eChar R (poly d u * poly k₁ x)) *
            (∑ y : Fin k₂ → K, eChar R ((-(γ * poly d u)) * poly k₂ y)) := by
          rw [← Finset.mul_sum]
  have hstep3 :
      (∑ u : Fin d → K,
        eChar R (-(poly d u * c)) *
          (∑ x : Fin k₁ → K, eChar R (poly d u * poly k₁ x)) *
          (∑ y : Fin k₂ → K, eChar R ((-(γ * poly d u)) * poly k₂ y))) =
      (Fintype.card K : ℂ) ^ k₁ * (Fintype.card K : ℂ) ^ k₂ *
        ∑ u ∈ @Finset.filter (Fin (d - k₁) → K)
          (fun u =>
            let v : Polynomial K := (γ * poly (d - k₁) u) % R
            v = 0 ∨ v.natDegree < d - k₂)
          (Classical.decPred _) Finset.univ,
          eChar R (-(poly (d - k₁) u * c)) := by
    simp_rw [sum_eChar_box hR]
    have hmod_u : ∀ u : Fin d → K, (poly d u) % R = poly d u := fun u =>
      poly_mod_self_of_lt hR (poly_eq_zero_or_natDegree_lt d u)
    have hmod_neg_v : ∀ u : Fin d → K,
        ((-(γ * poly d u)) % R = 0 ∨ ((-(γ * poly d u)) % R).natDegree < d - k₂) ↔
        ((γ * poly d u) % R = 0 ∨ ((γ * poly d u) % R).natDegree < d - k₂) := by
      intro u
      rw [poly_mod_neg hR]
      simp
    have hterm : ∀ u : Fin d → K,
        eChar R (-(poly d u * c)) *
          (if (poly d u) % R = 0 ∨ ((poly d u) % R).natDegree < R.natDegree - k₁
            then (Fintype.card K : ℂ) ^ k₁ else 0) *
          (if (-(γ * poly d u)) % R = 0 ∨ ((-(γ * poly d u)) % R).natDegree < R.natDegree - k₂
            then (Fintype.card K : ℂ) ^ k₂ else 0) =
        (Fintype.card K : ℂ) ^ k₁ * (Fintype.card K : ℂ) ^ k₂ *
          (if (poly d u = 0 ∨ (poly d u).natDegree < d - k₁) ∧
              ((γ * poly d u) % R = 0 ∨ ((γ * poly d u) % R).natDegree < d - k₂)
            then eChar R (-(poly d u * c)) else 0) := by
      intro u
      change eChar R (-(poly d u * c)) *
          (if (poly d u) % R = 0 ∨ ((poly d u) % R).natDegree < d - k₁
            then (Fintype.card K : ℂ) ^ k₁ else 0) *
          (if (-(γ * poly d u)) % R = 0 ∨ ((-(γ * poly d u)) % R).natDegree < d - k₂
            then (Fintype.card K : ℂ) ^ k₂ else 0) = _
      simp only [hmod_u u, hmod_neg_v u]
      by_cases h1 : poly d u = 0 ∨ (poly d u).natDegree < d - k₁ <;>
      by_cases h2 : (γ * poly d u) % R = 0 ∨ ((γ * poly d u) % R).natDegree < d - k₂ <;>
      simp [h1, h2] <;>
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun (u : Fin (d - k₁) → K) _ =>
        fun (j : Fin d) => if h : j.1 < d - k₁ then u ⟨j.1, h⟩ else 0)
      ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hpeq : poly d (fun j : Fin d => if h : j.1 < d - k₁ then u ⟨j.1, h⟩ else 0) =
          poly (d - k₁) u := by
        ext n
        rw [poly_coeff, poly_coeff]
        split_ifs with h1 h2
        · rfl
        · rfl
        · omega
        · rfl
      rw [hpeq]
      exact ⟨poly_eq_zero_or_natDegree_lt (d - k₁) u, hu⟩
    · intro u₁ _ u₂ _ heq
      funext i
      have h := congrFun heq ⟨i.1, by omega⟩
      simp [i.2] at h
      exact h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hu1, hu2⟩
      let u' : Fin (d - k₁) → K := fun i => u ⟨i.1, by omega⟩
      have hu_eq : (fun j : Fin d => if h : j.1 < d - k₁ then u' ⟨j.1, h⟩ else 0) = u := by
        funext j
        split_ifs with hj
        · rfl
        · have hc0 : (poly d u).coeff j.1 = 0 := by
            rcases hu1 with h0 | hlt
            · simp [h0]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [poly_coeff] at hc0
          simp [j.2] at hc0
          exact hc0.symm
      have hpeq : poly (d - k₁) u' = poly d u := by
        rw [← hu_eq]
        ext n
        rw [poly_coeff, poly_coeff]
        split_ifs with h1 h2
        · rfl
        · omega
        · rfl
        · rfl
      refine ⟨u', ?_, hu_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hpeq]
    · intro u _
      have hpeq : poly d (fun j : Fin d => if h : j.1 < d - k₁ then u ⟨j.1, h⟩ else 0) =
          poly (d - k₁) u := by
        ext n
        rw [poly_coeff, poly_coeff]
        split_ifs with h1 h2
        · rfl
        · rfl
        · omega
        · rfl
      rw [hpeq]
  rw [hstep1, hstep2, hstep3, ← mul_assoc]
  congr 1
  rw [← zpow_natCast (Fintype.card K : ℂ) k₁, ← zpow_natCast (Fintype.card K : ℂ) k₂,
    ← zpow_add₀ h3ne, ← zpow_add₀ h3ne]
  congr 1
  ring

/-! ### Helper lemma for `v^3 - X * u^3` -/

private lemma cubic_diff_ne_zero {u v : Polynomial K} (hu : u ≠ 0) :
    v ^ 3 - Polynomial.X * u ^ 3 ≠ 0 := by
  intro heq
  have h1 : v ^ 3 = Polynomial.X * u ^ 3 := sub_eq_zero.mp heq
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0] at h1
    simp only [zero_pow (by norm_num : 3 ≠ 0)] at h1
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 hu) h1.symm
  have hdeg : (v ^ 3).natDegree = (Polynomial.X * u ^ 3).natDegree := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hu),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private lemma dvd_cubic_diff {R γ u : Polynomial K}
    (hγ : R ∣ (γ ^ 3 - Polynomial.X)) :
    R ∣ (((γ * u) % R) ^ 3 - Polynomial.X * u ^ 3) := by
  have hmod : R ∣ ((γ * u) % R - γ * u) := by
    have hdiv := EuclideanDomain.div_add_mod (γ * u) R
    have h1 : (γ * u) % R - γ * u = R * (-((γ * u) / R)) := by linear_combination hdiv
    rw [h1]
    exact dvd_mul_right R _
  have hcube : R ∣ (((γ * u) % R) ^ 3 - (γ * u) ^ 3) := by
    rw [← sub_cube]
    exact dvd_trans hmod (dvd_pow_self _ (by norm_num))
  have h2 : ((γ * u) % R) ^ 3 - Polynomial.X * u ^ 3 =
      (((γ * u) % R) ^ 3 - (γ * u) ^ 3) + (γ ^ 3 - Polynomial.X) * u ^ 3 := by ring
  rw [h2]
  exact dvd_add hcube (dvd_mul_of_dvd_left hγ _)

/-! ### Part (2): Exact vanishing-error regime -/

private lemma part2 (k₁ k₂ : ℕ) (Qstar U₀ b₀ M₀ M₁ : Polynomial K)
    (hM₀ : M₀.Monic) (hM₁ : M₁.Monic) (hsq : Squarefree (M₀ * M₁))
    (hcopM : IsCoprime M₀ M₁) (hcopQ : IsCoprime (M₀ * M₁) Qstar)
    (hreg : 2 * (M₀ * M₁).natDegree + 2 < 3 * min k₁ k₂) :
    (countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℝ) =
      (Fintype.card K : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - ((M₀ * M₁).natDegree : ℤ)) := by
  set R := M₀ * M₁
  set d := R.natDegree
  obtain ⟨γ, c, hγ, _, _, _, _, hpoisson⟩ := part1 k₁ k₂ Qstar U₀ b₀ M₀ M₁ hM₀ hM₁ hsq hcopM hcopQ
  let S := @Finset.filter (Fin (d - k₁) → K)
    (fun u =>
      let v : Polynomial K := (γ * poly (d - k₁) u) % R
      v = 0 ∨ v.natDegree < d - k₂)
    (Classical.decPred _) Finset.univ
  have hS : S = {0} := by
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hu0
      have hU0 : poly (d - k₁) u ≠ 0 := fun hz =>
        hu0 (poly_injective (d - k₁) (by rw [hz, poly_zero]))
      have hU_lt : (poly (d - k₁) u).natDegree < d - k₁ := poly_natDegree_lt u hU0
      set U := poly (d - k₁) u
      set V := (γ * U) % R
      have hF0 : V ^ 3 - Polynomial.X * U ^ 3 ≠ 0 := cubic_diff_ne_zero hU0
      have hRdvd : R ∣ (V ^ 3 - Polynomial.X * U ^ 3) := dvd_cubic_diff hγ
      have hle : d ≤ (V ^ 3 - Polynomial.X * U ^ 3).natDegree :=
        Polynomial.natDegree_le_of_dvd hRdvd hF0
      have hdeg_XU : (Polynomial.X * U ^ 3).natDegree < d := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hU0),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]
        omega
      have hdeg_F : (V ^ 3 - Polynomial.X * U ^ 3).natDegree < d := by
        rcases hv with hV0 | hVlt
        · simp only [hV0, zero_pow (by norm_num : 3 ≠ 0), zero_sub, Polynomial.natDegree_neg]
          exact hdeg_XU
        · refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ hdeg_XU)
          rw [Polynomial.natDegree_pow]
          omega
      omega
    · intro hu
      subst hu
      simp [poly_zero]
  have hC : (countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℂ) =
      ((Fintype.card K : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - (d : ℤ)) : ℂ) := by
    rw [hpoisson]
    change (Fintype.card K : ℂ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - (d : ℤ)) *
        ∑ u ∈ S, eChar R (-(poly (d - k₁) u * c)) = _
    rw [hS, Finset.sum_singleton, poly_zero, zero_mul, neg_zero, eChar_zero, mul_one]
    push_cast
    rfl
  exact Complex.ofReal_injective (by simpa using hC)

/-! ### Part (3): Divisor bound and uniform average CRT error bound -/

private lemma eq_of_associated_monic {p q : Polynomial K}
    (hp : p.Monic) (hq : q.Monic) (h : Associated p q) : p = q := by
  rcases h with ⟨u, rfl⟩
  have hu_deg : (u : Polynomial K).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hlc : (p * (u : Polynomial K)).leadingCoeff =
      p.leadingCoeff * (u : Polynomial K).leadingCoeff :=
    Polynomial.leadingCoeff_mul p u
  rw [hq.leadingCoeff, hp.leadingCoeff, one_mul] at hlc
  have hu_eq : (u : Polynomial K) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
    have hc0 : (u : Polynomial K).coeff 0 = 1 := by
      rw [← hu_deg]
      exact hlc.symm
    rw [hc0, map_one]
  rw [hu_eq, mul_one]

private lemma isCoprime_of_monic_irreducible_ne {q₁ q₂ : Polynomial K}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic) (hi₁ : Irreducible q₁) (hi₂ : Irreducible q₂)
    (hne : q₁ ≠ q₂) : IsCoprime q₁ q₂ := by
  have hndvd : ¬ q₁ ∣ q₂ := fun hdvd =>
    hne (eq_of_associated_monic hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hdvd))
  exact EuclideanDomain.isCoprime_of_dvd (fun h0 => hi₁.ne_zero h0.1) fun p hp _ hp1 hp2 => by
    rcases hp1 with ⟨c, hc⟩
    have hc_unit : IsUnit c := (hi₁.isUnit_or_isUnit hc).resolve_left hp
    have hq₁_dvd_p : q₁ ∣ p := by
      rcases hc_unit.exists_right_inv with ⟨cinv, hcinv⟩
      exact ⟨cinv, by calc p = p * (c * cinv) := by rw [hcinv, mul_one]
        _ = (p * c) * cinv := by ring
        _ = q₁ * cinv := by rw [← hc]⟩
    exact hndvd (dvd_trans hq₁_dvd_p hp2)

private lemma squarefree_monic_eq_prod_factors {M F : Polynomial K}
    (hM : M.Monic) (hsq : Squarefree M) (hMF : M ∣ F) (hF0 : F ≠ 0) :
    let P := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
    M = ∏ q ∈ P.filter (fun q => q ∣ M), q := by
  intro P
  set S := P.filter (fun q => q ∣ M)
  have hq_irr : ∀ q ∈ S, Irreducible q := by
    intro q hq
    have hqP : q ∈ UniqueFactorizationMonoid.normalizedFactors F :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1
    exact UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqP
  have hq_monic : ∀ q ∈ S, q.Monic := by
    intro q hq
    have hqP : q ∈ UniqueFactorizationMonoid.normalizedFactors F :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1
    have hnorm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hqP
    have hne : q ≠ 0 := (hq_irr q hq).ne_zero
    rw [← hnorm]
    exact Polynomial.monic_normalize hne
  have hcop : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → IsCoprime q₁ q₂ :=
    fun q₁ h1 q₂ h2 hne =>
      isCoprime_of_monic_irreducible_ne (hq_monic q₁ h1) (hq_monic q₂ h2)
        (hq_irr q₁ h1) (hq_irr q₂ h2) hne
  have hprod_dvd : (∏ q ∈ S, q) ∣ M :=
    Finset.prod_dvd_of_coprime (fun q₁ h1 q₂ h2 hne => hcop q₁ h1 q₂ h2 hne)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  rcases hprod_dvd with ⟨H, hMH⟩
  have hH_unit : IsUnit H := by
    by_contra hnu
    have hH0 : H ≠ 0 := fun h0 => hM.ne_zero (by rw [hMH, h0, mul_zero])
    obtain ⟨p, hp_irr, hp_dvd_H⟩ := WfDvdMonoid.exists_irreducible_factor hnu hH0
    set q := normalize p
    have hq_ass : Associated q p := normalize_associated p
    have hq_irr' : Irreducible q := hq_ass.irreducible_iff.mpr hp_irr
    have hq_dvd_H : q ∣ H := hq_ass.dvd.trans hp_dvd_H
    have hq_dvd_M : q ∣ M := dvd_trans hq_dvd_H (by rw [hMH]; exact dvd_mul_left H _)
    have hq_dvd_F : q ∣ F := dvd_trans hq_dvd_M hMF
    have hq_mem_nf : q ∈ UniqueFactorizationMonoid.normalizedFactors F := by
      obtain ⟨r, hr_mem, hr_ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF0 hq_irr' hq_dvd_F
      have hr_norm : normalize r = r := UniqueFactorizationMonoid.normalize_normalized_factor r hr_mem
      have hr_irr : Irreducible r := UniqueFactorizationMonoid.irreducible_of_normalized_factor r hr_mem
      have hq_monic' : q.Monic := Polynomial.monic_normalize hp_irr.ne_zero
      have hr_monic' : r.Monic := by
        rw [← hr_norm]
        exact Polynomial.monic_normalize hr_irr.ne_zero
      have heq : q = r := eq_of_associated_monic hq_monic' hr_monic' hr_ass
      rwa [heq]
    have hq_mem_S : q ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq_mem_nf, hq_dvd_M⟩
    have hq_dvd_prod : q ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ hq_mem_S
    have hqq_dvd_M : q * q ∣ M := by
      rw [hMH]
      exact mul_dvd_mul hq_dvd_prod hq_dvd_H
    exact hq_irr'.not_isUnit (hsq q hqq_dvd_M)
  have hprod_monic : (∏ q ∈ S, q).Monic :=
    Polynomial.monic_prod_of_monic S _ hq_monic
  have hH_eq : H = 1 := by
    have hlc : M.leadingCoeff = (∏ q ∈ S, q).leadingCoeff * H.leadingCoeff := by
      rw [hMH, Polynomial.leadingCoeff_mul]
    rw [hM.leadingCoeff, hprod_monic.leadingCoeff, one_mul] at hlc
    have hdegH : H.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hH_unit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegH]
    have hc0 : H.coeff 0 = 1 := by
      rw [← hdegH]
      exact hlc.symm
    rw [hc0, map_one]
  rw [hMH, hH_eq, mul_one]

private lemma prod_normalizedFactors_toFinset_dvd {F : Polynomial K} :
    let P := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
    (∏ q ∈ P, q) ∣ F ∧ (∀ q ∈ P, q.Monic) := by
  intro P
  have hq_irr : ∀ q ∈ P, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
  have hq_monic : ∀ q ∈ P, q.Monic := fun q hq => by
    have hqP := Multiset.mem_toFinset.mp hq
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hqP]
    exact Polynomial.monic_normalize (hq_irr q hq).ne_zero
  refine ⟨?_, hq_monic⟩
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro q₁ h1 q₂ h2 hne
    exact isCoprime_of_monic_irreducible_ne (hq_monic q₁ h1) (hq_monic q₂ h2)
      (hq_irr q₁ h1) (hq_irr q₂ h2) hne
  · intro q hq
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq)

private lemma count_coprime_squarefree_pairs_le {d₀ d₁ : ℕ} {F : Polynomial K}
    (hF0 : F ≠ 0) :
    (@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
      (fun p =>
        let M₀ := monicPoly d₀ p.1
        let M₁ := monicPoly d₁ p.2
        Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ (M₀ * M₁) ∣ F)
      (Classical.decPred _) Finset.univ).card ≤
      3 ^ (UniqueFactorizationMonoid.normalizedFactors F).toFinset.card := by
  set P := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
  set A := @Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
    (fun p =>
      let M₀ := monicPoly d₀ p.1
      let M₁ := monicPoly d₁ p.2
      Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ (M₀ * M₁) ∣ F)
    (Classical.decPred _) Finset.univ
  let sig : ((Fin d₀ → K) × (Fin d₁ → K)) → (P → Fin 3) :=
    fun p q =>
      if q.1 ∣ monicPoly d₀ p.1 then 0
      else if q.1 ∣ monicPoly d₁ p.2 then 1
      else 2
  have hinj : Set.InjOn sig A := by
    intro p₁ hp₁ p₂ hp₂ hsig
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨hsq1, hcop1, hdvd1⟩
    rcases hp₂ with ⟨hsq2, hcop2, hdvd2⟩
    have hM₀_1 : monicPoly d₀ p₁.1 = ∏ q ∈ P.filter (fun q => q ∣ monicPoly d₀ p₁.1), q :=
      squarefree_monic_eq_prod_factors (monicPoly_monic d₀ p₁.1)
        (Squarefree.squarefree_of_dvd (dvd_mul_right _ _) hsq1)
        (dvd_trans (dvd_mul_right _ _) hdvd1) hF0
    have hM₀_2 : monicPoly d₀ p₂.1 = ∏ q ∈ P.filter (fun q => q ∣ monicPoly d₀ p₂.1), q :=
      squarefree_monic_eq_prod_factors (monicPoly_monic d₀ p₂.1)
        (Squarefree.squarefree_of_dvd (dvd_mul_right _ _) hsq2)
        (dvd_trans (dvd_mul_right _ _) hdvd2) hF0
    have hM₁_1 : monicPoly d₁ p₁.2 = ∏ q ∈ P.filter (fun q => q ∣ monicPoly d₁ p₁.2), q :=
      squarefree_monic_eq_prod_factors (monicPoly_monic d₁ p₁.2)
        (Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hsq1)
        (dvd_trans (dvd_mul_left _ _) hdvd1) hF0
    have hM₁_2 : monicPoly d₁ p₂.2 = ∏ q ∈ P.filter (fun q => q ∣ monicPoly d₁ p₂.2), q :=
      squarefree_monic_eq_prod_factors (monicPoly_monic d₁ p₂.2)
        (Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hsq2)
        (dvd_trans (dvd_mul_left _ _) hdvd2) hF0
    have hS₀ : P.filter (fun q => q ∣ monicPoly d₀ p₁.1) =
        P.filter (fun q => q ∣ monicPoly d₀ p₂.1) := by
      ext q
      simp only [Finset.mem_filter]
      refine and_congr_right fun hqP => ?_
      have h := congrFun hsig ⟨q, hqP⟩
      simp only [sig] at h
      by_cases h1 : q ∣ monicPoly d₀ p₁.1 <;> by_cases h2 : q ∣ monicPoly d₀ p₂.1
      · simp [h1, h2]
      · exfalso
        simp only [h1, h2, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      · exfalso
        simp only [h1, h2, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      · simp [h1, h2]
    have hS₁ : P.filter (fun q => q ∣ monicPoly d₁ p₁.2) =
        P.filter (fun q => q ∣ monicPoly d₁ p₂.2) := by
      ext q
      simp only [Finset.mem_filter]
      refine and_congr_right fun hqP => ?_
      have hq_irr : Irreducible q :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hqP)
      have hdisj1 : ¬ (q ∣ monicPoly d₀ p₁.1 ∧ q ∣ monicPoly d₁ p₁.2) := fun ⟨h0, h1⟩ =>
        hq_irr.not_isUnit (hcop1.isUnit_of_dvd' h0 h1)
      have hdisj2 : ¬ (q ∣ monicPoly d₀ p₂.1 ∧ q ∣ monicPoly d₁ p₂.2) := fun ⟨h0, h1⟩ =>
        hq_irr.not_isUnit (hcop2.isUnit_of_dvd' h0 h1)
      have h := congrFun hsig ⟨q, hqP⟩
      simp only [sig] at h
      by_cases h1 : q ∣ monicPoly d₁ p₁.2 <;> by_cases h2 : q ∣ monicPoly d₁ p₂.2
      · simp [h1, h2]
      · exfalso
        have hn1 : ¬ q ∣ monicPoly d₀ p₁.1 := fun h0 => hdisj1 ⟨h0, h1⟩
        simp only [hn1, h1, h2, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      · exfalso
        have hn2 : ¬ q ∣ monicPoly d₀ p₂.1 := fun h0 => hdisj2 ⟨h0, h2⟩
        simp only [hn2, h1, h2, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      · simp [h1, h2]
    have heq0 : p₁.1 = p₂.1 := monicPoly_injective d₀ (by rw [hM₀_1, hM₀_2, hS₀])
    have heq1 : p₁.2 = p₂.2 := monicPoly_injective d₁ (by rw [hM₁_1, hM₁_2, hS₁])
    exact Prod.ext heq0 heq1
  calc A.card = (A.image sig).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (P → Fin 3)).card := Finset.card_le_univ _
    _ = 3 ^ P.card := by simp

private lemma three_pow_omega_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
      ∀ (d : ℕ) (F : Polynomial K), F ≠ 0 → F.natDegree ≤ 3 * d →
        ((3 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).toFinset.card) ≤
          Cε * (Fintype.card K : ℝ) ^ (ε * (d : ℝ)) := by
  let L : ℕ := Nat.ceil (3 / ε) + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_ge : 3 / ε ≤ (L : ℝ) := by
    calc 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      _ ≤ (L : ℝ) := by simp only [L, Nat.cast_add, Nat.cast_one]; linarith
  have h3_le : 3 ≤ ε * (L : ℝ) := by
    have := (div_le_iff₀ hε).mp hL_ge
    linarith
  refine ⟨(3 : ℝ) ^ (Fintype.card K ^ L), by positivity, fun d F hF0 hFdeg => ?_⟩
  set P := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
  set Plo := P.filter (fun q => q.natDegree < L)
  set Phi := P.filter (fun q => ¬ q.natDegree < L)
  have hcard_split : P.card = Plo.card + Phi.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun q => q.natDegree < L)).symm
  -- Bound Plo.card ≤ Fintype.card K ^ L via injection into (Fin L → K)
  have hPlo_le : Plo.card ≤ Fintype.card K ^ L := by
    let coeffMap : Polynomial K → (Fin L → K) := fun q i => q.coeff i.1
    have hinj : Set.InjOn coeffMap Plo := by
      intro q₁ h1 q₂ h2 heq
      have hlt1 : q₁.natDegree < L := (Finset.mem_filter.mp h1).2
      have hlt2 : q₂.natDegree < L := (Finset.mem_filter.mp h2).2
      ext n
      by_cases hn : n < L
      · exact congrFun heq ⟨n, hn⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    calc Plo.card = (Plo.image coeffMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin L → K)).card := Finset.card_le_univ _
      _ = Fintype.card K ^ L := by simp
  -- Bound Phi.card * L ≤ F.natDegree ≤ 3 * d
  have hPhi_le : (Phi.card : ℝ) ≤ ε * (d : ℝ) := by
    obtain ⟨hprod_dvd, hq_monic⟩ := prod_normalizedFactors_toFinset_dvd (F := F)
    have hsum_deg : ∑ q ∈ P, q.natDegree ≤ F.natDegree := by
      have hdeg_prod : (∏ q ∈ P, q).natDegree = ∑ q ∈ P, q.natDegree :=
        Polynomial.natDegree_prod_of_monic P _ hq_monic
      rw [← hdeg_prod]
      exact Polynomial.natDegree_le_of_dvd hprod_dvd hF0
    have hL_mul : L * Phi.card ≤ F.natDegree := by
      calc L * Phi.card = ∑ _q ∈ Phi, L := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ Phi, q.natDegree := Finset.sum_le_sum fun q hq => by
            have := (Finset.mem_filter.mp hq).2; omega
        _ ≤ ∑ q ∈ P, q.natDegree :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
        _ ≤ F.natDegree := hsum_deg
    have hL_mul_r : (L : ℝ) * (Phi.card : ℝ) ≤ 3 * (d : ℝ) := by
      exact_mod_cast le_trans hL_mul hFdeg
    have hL_mul_r2 : (L : ℝ) * (Phi.card : ℝ) ≤ (L : ℝ) * (ε * (d : ℝ)) := by
      calc (L : ℝ) * (Phi.card : ℝ) ≤ 3 * (d : ℝ) := hL_mul_r
        _ ≤ (ε * (L : ℝ)) * (d : ℝ) := by nlinarith
        _ = (L : ℝ) * (ε * (d : ℝ)) := by ring
    exact le_of_mul_le_mul_left hL_mul_r2 hL_pos
  have h1 : ((3 : ℝ) ^ Plo.card) ≤ (3 : ℝ) ^ (Fintype.card K ^ L) :=
    pow_le_pow_right₀ (by norm_num) hPlo_le
  have hq : (3 : ℝ) ≤ (Fintype.card K : ℝ) := by
    letI : Algebra (ZMod 3) K := ZMod.algebra K 3
    have h := Fintype.card_le_of_injective (algebraMap (ZMod 3) K)
      (algebraMap (ZMod 3) K).injective
    rw [ZMod.card] at h
    exact_mod_cast h
  have h2 : ((3 : ℝ) ^ Phi.card) ≤ (Fintype.card K : ℝ) ^ (ε * (d : ℝ)) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hq Phi.card)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hPhi_le
  rw [hcard_split, pow_add]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
private lemma part3 (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
      ∀ (k₁ k₂ d₀ d₁ : ℕ) (Qstar U₀ b₀ : Polynomial K),
        let d : ℕ := d₀ + d₁
        (∑ p ∈ @Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
            (fun p =>
              let M₀ : Polynomial K := monicPoly d₀ p.1
              let M₁ : Polynomial K := monicPoly d₁ p.2
              Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ IsCoprime (M₀ * M₁) Qstar)
            (Classical.decPred _) Finset.univ,
          |((countN k₁ k₂ Qstar U₀ b₀ (monicPoly d₀ p.1) (monicPoly d₁ p.2) : ℝ) /
              (Fintype.card K : ℝ) ^ (k₁ + k₂)) - (Fintype.card K : ℝ) ^ (-(d : ℤ))|)
        ≤ Cε * (Fintype.card K : ℝ) ^ (((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ)) : ℝ) + ε * (d : ℝ)) := by
  obtain ⟨Cε, hCε_pos, hdiv_bound⟩ := three_pow_omega_bound (K := K) hε
  have hqNat : 0 < Fintype.card K := Fintype.card_pos
  refine ⟨Cε, hCε_pos, fun k₁ k₂ d₀ d₁ Qstar U₀ b₀ => ?_⟩
  intro d
  set Valid := @Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
    (fun p =>
      let M₀ : Polynomial K := monicPoly d₀ p.1
      let M₁ : Polynomial K := monicPoly d₁ p.2
      Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ IsCoprime (M₀ * M₁) Qstar)
    (Classical.decPred _) Finset.univ
  set Dual := @Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
    (fun uv => uv.1 ≠ 0) (Classical.decPred _) Finset.univ
  let F : ((Fin (d - k₁) → K) × (Fin (d - k₂) → K)) → Polynomial K :=
    fun uv => poly (d - k₂) uv.2 ^ 3 - Polynomial.X * poly (d - k₁) uv.1 ^ 3
  -- Pointwise error bound for each valid p
  have hpointwise : ∀ p ∈ Valid,
      |((countN k₁ k₂ Qstar U₀ b₀ (monicPoly d₀ p.1) (monicPoly d₁ p.2) : ℝ) /
          (Fintype.card K : ℝ) ^ (k₁ + k₂)) - (Fintype.card K : ℝ) ^ (-(d : ℤ))| ≤
      (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
        ((@Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
          (fun uv => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
          (Classical.decPred _) Dual).card : ℝ) := by
    intro p hp
    simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hsq, hcopM, hcopQ⟩
    set M₀ := monicPoly d₀ p.1
    set M₁ := monicPoly d₁ p.2
    set R := M₀ * M₁
    have hM₀ : M₀.Monic := monicPoly_monic d₀ p.1
    have hM₁ : M₁.Monic := monicPoly_monic d₁ p.2
    have hR : R.Monic := hM₀.mul hM₁
    have hRdeg : R.natDegree = d := by
      rw [Polynomial.natDegree_mul hM₀.ne_zero hM₁.ne_zero,
        monicPoly_natDegree, monicPoly_natDegree]
    obtain ⟨γ, c, hγ, _, _, _, _, hpoisson⟩ := part1 k₁ k₂ Qstar U₀ b₀ M₀ M₁ hM₀ hM₁ hsq hcopM hcopQ
    rw [hRdeg] at hpoisson
    set S := @Finset.filter (Fin (d - k₁) → K)
      (fun u =>
        let v : Polynomial K := (γ * poly (d - k₁) u) % R
        v = 0 ∨ v.natDegree < d - k₂)
      (Classical.decPred _) Finset.univ
    have h0S : (0 : Fin (d - k₁) → K) ∈ S := by
      simp [S, poly_zero]
    have h3neC : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hdiffC :
        ((((countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℝ) / (Fintype.card K : ℝ) ^ (k₁ + k₂)) -
            (Fintype.card K : ℝ) ^ (-(d : ℤ)) : ℝ) : ℂ) =
        (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
          ∑ u ∈ S.erase 0, eChar R (-(poly (d - k₁) u * c)) := by
      push_cast
      rw [hpoisson]
      have hpow : (Fintype.card K : ℂ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - (d : ℤ)) / (Fintype.card K : ℂ) ^ (k₁ + k₂) =
          (Fintype.card K : ℂ) ^ (-(d : ℤ)) := by
        rw [← zpow_natCast (Fintype.card K : ℂ) (k₁ + k₂), ← zpow_sub₀ h3neC]
        congr 1
        push_cast
        ring
      have hsum_split : (∑ u ∈ S, eChar R (-(poly (d - k₁) u * c))) =
          1 + ∑ u ∈ S.erase 0, eChar R (-(poly (d - k₁) u * c)) := by
        rw [← Finset.add_sum_erase S _ h0S, poly_zero, zero_mul, neg_zero, eChar_zero]
      rw [mul_div_right_comm, hpow, hsum_split]
      ring
    have hnorm : |((countN k₁ k₂ Qstar U₀ b₀ M₀ M₁ : ℝ) / (Fintype.card K : ℝ) ^ (k₁ + k₂)) -
          (Fintype.card K : ℝ) ^ (-(d : ℤ))| ≤
        (Fintype.card K : ℝ) ^ (-(d : ℤ)) * ((S.erase 0).card : ℝ) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC, norm_mul]
      have hnorm3 : ‖(Fintype.card K : ℂ) ^ (-(d : ℤ))‖ = (Fintype.card K : ℝ) ^ (-(d : ℤ)) := by
        rw [norm_zpow, Complex.norm_natCast]
      rw [hnorm3]
      gcongr
      calc ‖∑ u ∈ S.erase 0, eChar R (-(poly (d - k₁) u * c))‖
          ≤ ∑ u ∈ S.erase 0, ‖eChar R (-(poly (d - k₁) u * c))‖ := norm_sum_le _ _
        _ = ∑ _u ∈ S.erase 0, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _ _
        _ = ((S.erase 0).card : ℝ) := by simp
    -- Inject S.erase 0 into Dual.filter (R ∣ F uv)
    have hcard_le : (S.erase 0).card ≤
        (@Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
          (fun uv => R ∣ F uv) (Classical.decPred _) Dual).card := by
      let f : (Fin (d - k₁) → K) → (Fin (d - k₁) → K) × (Fin (d - k₂) → K) :=
        fun u => (u, fun i => ((γ * poly (d - k₁) u) % R).coeff i.1)
      have hf_inj : Set.InjOn f (S.erase 0) := fun u₁ _ u₂ _ h =>
        congrArg Prod.fst h
      have hf_maps : Finset.image f (S.erase 0) ⊆
          @Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
            (fun uv => R ∣ F uv) (Classical.decPred _) Dual := by
        intro uv huv
        rcases Finset.mem_image.mp huv with ⟨u, hu, rfl⟩
        rcases Finset.mem_erase.mp hu with ⟨hu0, huS⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
        simp only [Dual, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu0, ?_⟩
        have hv_eq : poly (d - k₂) (fun i => ((γ * poly (d - k₁) u) % R).coeff i.1) =
            (γ * poly (d - k₁) u) % R := by
          ext n
          rw [poly_coeff]
          split_ifs with hn
          · rfl
          · rcases huS with hz | hlt
            · simp [hz]
            · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        change R ∣ (poly (d - k₂) (fun i => ((γ * poly (d - k₁) u) % R).coeff i.1) ^ 3 -
          Polynomial.X * poly (d - k₁) u ^ 3)
        rw [hv_eq]
        exact dvd_cubic_diff hγ
      calc (S.erase 0).card = (Finset.image f (S.erase 0)).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ _ := Finset.card_le_card hf_maps
    exact le_trans hnorm (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (by positivity))
  -- Sum over Valid and swap summation order
  have hsum1 :
      (∑ p ∈ Valid,
        |((countN k₁ k₂ Qstar U₀ b₀ (monicPoly d₀ p.1) (monicPoly d₁ p.2) : ℝ) /
            (Fintype.card K : ℝ) ^ (k₁ + k₂)) - (Fintype.card K : ℝ) ^ (-(d : ℤ))|) ≤
      (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
        ∑ uv ∈ Dual,
          ((@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
            (fun p => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
            (Classical.decPred _) Valid).card : ℝ) := by
    calc (∑ p ∈ Valid, _)
        ≤ ∑ p ∈ Valid, (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
            ((@Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
              (fun uv => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
              (Classical.decPred _) Dual).card : ℝ) :=
          Finset.sum_le_sum hpointwise
      _ = (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
          ∑ p ∈ Valid,
            ((@Finset.filter ((Fin (d - k₁) → K) × (Fin (d - k₂) → K))
              (fun uv => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
              (Classical.decPred _) Dual).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
          ∑ uv ∈ Dual,
            ((@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
              (fun p => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
              (Classical.decPred _) Valid).card : ℝ) := by
          congr 1
          simp only [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
  -- Bound each inner sum over Valid by Cε * q^(ε * d)
  have hinner : ∀ uv ∈ Dual,
      ((@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
        (fun p => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
        (Classical.decPred _) Valid).card : ℝ) ≤
      Cε * (Fintype.card K : ℝ) ^ (ε * (d : ℝ)) := by
    intro uv huv
    simp only [Dual, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have hU0 : poly (d - k₁) uv.1 ≠ 0 := fun hz =>
      huv (poly_injective (d - k₁) (by rw [hz, poly_zero]))
    have hF0 : F uv ≠ 0 := cubic_diff_ne_zero hU0
    have hFdeg : (F uv).natDegree ≤ 3 * d := by
      have hU_lt : (poly (d - k₁) uv.1).natDegree < d - k₁ := poly_natDegree_lt uv.1 hU0
      have hXU : (Polynomial.X * poly (d - k₁) uv.1 ^ 3).natDegree ≤ 3 * d := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hU0),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]
        omega
      have hV3 : (poly (d - k₂) uv.2 ^ 3).natDegree ≤ 3 * d := by
        by_cases hV0 : poly (d - k₂) uv.2 = 0
        · simp [hV0]
        · have hV_lt : (poly (d - k₂) uv.2).natDegree < d - k₂ := poly_natDegree_lt uv.2 hV0
          rw [Polynomial.natDegree_pow]
          omega
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hV3 hXU)
    have hsub :
        (@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
          (fun p => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
          (Classical.decPred _) Valid) ⊆
        @Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
          (fun p =>
            let M₀ := monicPoly d₀ p.1
            let M₁ := monicPoly d₁ p.2
            Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ (M₀ * M₁) ∣ F uv)
          (Classical.decPred _) Finset.univ := by
      intro p hp
      simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
    have hcard :
        ((@Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
          (fun p => (monicPoly d₀ p.1 * monicPoly d₁ p.2) ∣ F uv)
          (Classical.decPred _) Valid).card : ℝ) ≤
        (3 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (F uv)).toFinset.card := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (count_coprime_squarefree_pairs_le hF0)
    exact le_trans hcard (hdiv_bound d (F uv) hF0 hFdeg)
  -- Final assembly
  have hDual_card : (Dual.card : ℝ) ≤ (Fintype.card K : ℝ) ^ (d - k₁) * (Fintype.card K : ℝ) ^ (d - k₂) := by
    have hle : Dual.card ≤ Fintype.card ((Fin (d - k₁) → K) × (Fin (d - k₂) → K)) :=
      Finset.card_le_univ Dual
    have hcard_eq : Fintype.card ((Fin (d - k₁) → K) × (Fin (d - k₂) → K)) =
        Fintype.card K ^ (d - k₁) * Fintype.card K ^ (d - k₂) := by
      simp [Fintype.card_prod]
    exact_mod_cast (hcard_eq ▸ hle)
  calc (∑ p ∈ Valid, _)
      ≤ (Fintype.card K : ℝ) ^ (-(d : ℤ)) * ∑ uv ∈ Dual, (Cε * (Fintype.card K : ℝ) ^ (ε * (d : ℝ))) :=
        le_trans hsum1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity))
    _ = (Fintype.card K : ℝ) ^ (-(d : ℤ)) * ((Dual.card : ℝ) * (Cε * (Fintype.card K : ℝ) ^ (ε * (d : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
        (((Fintype.card K : ℝ) ^ (d - k₁) * (Fintype.card K : ℝ) ^ (d - k₂)) * (Cε * (Fintype.card K : ℝ) ^ (ε * (d : ℝ)))) := by
        gcongr
    _ = Cε * (Fintype.card K : ℝ) ^ (((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ)) : ℝ) + ε * (d : ℝ)) := by
        have h3pos : (0 : ℝ) < Fintype.card K := by positivity
        rw [Real.rpow_add h3pos]
        have h1 : (Fintype.card K : ℝ) ^ ((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ) : ℤ) : ℝ) =
            (Fintype.card K : ℝ) ^ (-(d : ℤ)) * (Fintype.card K : ℝ) ^ (d - k₁) * (Fintype.card K : ℝ) ^ (d - k₂) := by
          rw [Real.rpow_intCast, zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0),
            zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
        have hcast : ((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ) : ℤ) : ℝ) =
            ((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ)) : ℝ) := by
          push_cast; ring
        rw [← hcast, h1]
        ring

end

end FqPairBox

namespace FqPairing
def G1 : Prop :=
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype H] (F₀ F₁ : G → ℝ),
    (∀ u : G, F₀ u = 0 ∨ F₀ u = 1) →
    let α : ℝ := (∑ u : G, F₀ u) / (Fintype.card G : ℝ);
    let Z : H → ℝ := fun w => (∑ u : G, F₀ u * F₁ (u + (w : G))) / (Fintype.card G : ℝ);
    let meanZ : ℝ := (∑ w : H, Z w) / (Fintype.card H : ℝ);
    let F₁hat0 : G → ℝ := fun c => (∑ y : H, F₁ (c + (y : G))) / (Fintype.card H : ℝ);
    ((meanZ - α) ^ 2 ≤ α * ((∑ c : G, (F₁hat0 c - 1) ^ 2) / (Fintype.card G : ℝ))) ∧
    (∀ (M : ℝ), 0 ≤ M →
      (∀ γ : H → ℂ, γ 0 = 1 → (∀ x y : H, γ (x + y) = γ x * γ y) → (∀ x : H, ‖γ x‖ = 1) →
        (∃ x : H, γ x ≠ 1) →
        ((∑ c : G, ‖((Fintype.card H : ℂ)⁻¹ * ∑ y : H, (F₁ (c + (y : G)) : ℂ) * star (γ y))‖ ^ 2) /
          (Fintype.card G : ℝ)) ≤ M) →
      ((∑ w : H, (Z w - meanZ) ^ 2) / (Fintype.card H : ℝ)) ≤ α * M))

end FqPairing

namespace FqPairing
open Finset
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]

private noncomputable def fhat (f : A → ℝ) (ψ : AddChar A ℂ) : ℂ :=
  𝔼 x, (f x : ℂ) * conj (ψ x)

omit [AddCommGroup A] in
private lemma conjAvg (f : A → ℂ) :
    conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

private lemma conjHat (f : A → ℝ) (ψ : AddChar A ℂ) :
    conj (fhat f ψ) = 𝔼 x, (f x : ℂ) * ψ x := by
  simp only [fhat, conjAvg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

private lemma synthHat (f : A → ℝ) (x : A) :
    ∑ ψ : AddChar A ℂ, fhat f ψ * ψ x = (f x : ℂ) := by
  classical
  have h (y : A) : ∑ ψ : AddChar A ℂ, conj (ψ y) * ψ x =
      if x = y then (Fintype.card A : ℂ) else 0 := by
    simp_rw [mul_comm (conj _), ← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv,
      ← AddChar.map_sub_eq_div, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [fhat, expect_mul, mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← mul_sum, h, mul_comm (↑(f _) : ℂ)]
  exact expect_boole_mul (fun y => (f y : ℂ)) x

private lemma parsevalHat (f : A → ℝ) :
    ∑ ψ : AddChar A ℂ, ‖fhat f ψ‖ ^ 2 = 𝔼 x, (f x) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow,
    ← Complex.mul_conj', conjHat, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (fhat f _) (↑(f x) : ℂ), ← mul_sum, synthHat, pow_two]

omit [AddCommGroup A] in
private lemma normCS (f g : A → ℂ) :
    ‖𝔼 x, conj (f x) * g x‖ ^ 2 ≤ (𝔼 x, ‖f x‖ ^ 2) * (𝔼 x, ‖g x‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g x‖)

private lemma shiftHat (f : A → ℝ) (y : A) (ψ : AddChar A ℂ) :
    fhat (fun x => f (y + x)) ψ = ψ y * fhat f ψ := by
  rw [fhat, fhat, mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  have hu : ψ y * conj (ψ y) = 1 := by
    rw [Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow]
  change (f (y+x) : ℂ) * conj (ψ x) = ψ y * ((f (y+x) : ℂ) * conj (ψ (y+x)))
  rw [AddChar.map_add_eq_mul, map_mul, mul_left_comm (ψ y), ← mul_assoc (ψ y), hu, one_mul]

private lemma centerHat (f : A → ℝ) (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
    fhat (fun w => f w - 𝔼 x, f x) ψ = fhat f ψ := by
  simp only [fhat, Complex.ofReal_sub, sub_mul, expect_sub_distrib, ← mul_expect,
    ← conjAvg, AddChar.expect_eq_zero_iff_ne_zero.mpr hψ, map_zero, mul_zero, sub_zero]

private lemma centerHatZero (f : A → ℝ) :
    fhat (fun w => f w - 𝔼 x, f x) 0 = 0 := by
  simp only [fhat, AddChar.zero_apply, map_one, mul_one, ← Complex.ofReal_expect,
    expect_sub_distrib, Fintype.expect_const, sub_self, Complex.ofReal_zero]

variable (H : AddSubgroup A) [Fintype H]

private noncomputable def sliceHat (f : A → ℝ) (ψ : AddChar H ℂ) (c : A) : ℂ :=
  fhat (fun x : H => f (c + x)) ψ

private noncomputable def pairAvg (f g : A → ℝ) (w : H) : ℝ :=
  𝔼 c, f c * g (c + w)

omit [Fintype A] in
private lemma sliceShift (g : A → ℝ) (ψ : AddChar H ℂ) (c : A) (y : H) :
    sliceHat H g ψ (c + y) = ψ y * sliceHat H g ψ c := by
  simp only [sliceHat, add_assoc]
  exact shiftHat (fun x : H => g (c + x)) y ψ

private lemma pairHat (f g : A → ℝ) (ψ : AddChar H ℂ) :
    fhat (pairAvg H f g) ψ = 𝔼 c, conj (sliceHat H f ψ c) * sliceHat H g ψ c := by
  have h : fhat (pairAvg H f g) ψ = 𝔼 c, (f c : ℂ) * sliceHat H g ψ c := by
    simp only [sliceHat, fhat, pairAvg, Complex.ofReal_expect, Complex.ofReal_mul,
      expect_mul, mul_assoc, mul_expect]
    rw [expect_comm]
  have hs (c : A) : conj (sliceHat H f ψ c) * sliceHat H g ψ c =
      𝔼 y : H, (f (c + y) : ℂ) * sliceHat H g ψ (c + y) := by
    rw [sliceHat, conjHat, expect_mul]
    simp only [mul_assoc, sliceShift]
  simp_rw [h, hs]
  rw [expect_comm univ univ (fun (c : A) (y : H) =>
    (f (c + y) : ℂ) * sliceHat H g ψ (c + y))]
  symm
  calc
    _ = 𝔼 _ : H, 𝔼 c, (f c : ℂ) * sliceHat H g ψ c := by
      refine expect_congr rfl fun y _ => ?_
      exact Fintype.expect_equiv (Equiv.addRight (y : A)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

omit [AddCommGroup A] [Fintype A] in
private lemma indicatorSq (f : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) (u : A) :
    f u ^ 2 = f u := by
  rcases hf u with h|h <;> rw [h] <;> norm_num

private lemma sliceEnergy (f : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) :
    (∑ ψ : AddChar H ℂ, 𝔼 c, ‖sliceHat H f ψ c‖ ^ 2) = 𝔼 c, f c := by
  rw [← expect_sum_comm]
  simp only [sliceHat, parsevalHat, indicatorSq f hf]
  rw [expect_comm]
  calc
    _ = 𝔼 _ : H, 𝔼 c, f c := by
      refine expect_congr rfl fun y _ => ?_
      exact Fintype.expect_equiv (Equiv.addRight (y : A)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

private lemma pairVariance (f g : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ ψ : AddChar H ℂ, ψ ≠ 0 → (𝔼 c, ‖sliceHat H g ψ c‖ ^ 2) ≤ M) :
    (𝔼 w, (pairAvg H f g w - 𝔼 x, pairAvg H f g x) ^ 2) ≤ (𝔼 c, f c) * M := by
  rw [← parsevalHat (fun w => pairAvg H f g w - 𝔼 x, pairAvg H f g x),
    ← sliceEnergy H f hf, sum_mul]
  refine sum_le_sum fun ψ _ => ?_
  have he : 0 ≤ 𝔼 c, ‖sliceHat H f ψ c‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  by_cases hψ : ψ = 0
  · rw [hψ, centerHatZero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    subst ψ
    exact mul_nonneg he hM
  · rw [centerHat _ ψ hψ, pairHat]
    exact (normCS _ _).trans (mul_le_mul_of_nonneg_left (hbound ψ hψ) he)

private lemma pairBias (f g : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) :
    ((𝔼 w, pairAvg H f g w) - 𝔼 c, f c) ^ 2 ≤
      (𝔼 c, f c) * (𝔼 c, ((𝔼 w : H, g (c + w)) - 1) ^ 2) := by
  have h : (𝔼 w, pairAvg H f g w) - 𝔼 c, f c =
      𝔼 c, f c * ((𝔼 w : H, g (c + w)) - 1) := by
    unfold pairAvg
    rw [expect_comm]
    simp only [mul_sub, mul_one, expect_sub_distrib, mul_expect]
  rw [h]
  simpa only [indicatorSq f hf] using
    expect_mul_sq_le_sq_mul_sq univ f (fun c => (𝔼 w : H, g (c + w)) - 1)

theorem g1 : G1 := by
  intro G _ _ _ H _ f g hf
  simp only [← Fintype.expect_eq_sum_div_card]
  refine ⟨pairBias H f g hf, ?_⟩
  intro M hM hm
  refine pairVariance H f g hf M hM fun ψ hψ => ?_
  have hx : ∃ x : H, ψ x ≠ 1 := by
    by_contra! h
    exact hψ (AddChar.ext _ _ h)
  simpa only [sliceHat, fhat, Complex.star_def, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul] using hm ψ ψ.map_zero_eq_one ψ.map_add_eq_mul ψ.norm_apply hx

end FqPairing


namespace FqPairing
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

abbrev Vec (K : Type) (k : ℕ) := Fin k → K

theorem qone : (1 : ℝ) < (Fintype.card K : ℝ) := by
  exact_mod_cast (Fintype.one_lt_card (α := K))

noncomputable def poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
noncomputable def monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c
def G2 : Prop :=
  (∀ (L_r : ℕ) (h : Polynomial K), h ≠ 0 →
    (Fintype.card K) ^ (L_r - (L_r + 2) / 3) ≤
      (@Finset.image (Fin L_r → K) (Polynomial K) (Classical.decEq _)
        (fun p => Polynomial.derivative (poly L_r p * h)) Finset.univ).card)

noncomputable def ir (d : ℕ) : Finset (Vec K d) :=
  @Finset.filter (Vec K d) (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ
noncomputable def sq (r : ℕ) : Finset (Vec K r) :=
  @Finset.filter (Vec K r) (fun c => Squarefree (monicPoly r c)) (Classical.decPred _) Finset.univ
noncomputable def wt (d : ℕ) : ℝ := ((ir (K := K) d).card : ℝ) * (Fintype.card K : ℝ) ^ (-(d : ℤ))
noncomputable def ct (d : ℕ) (v : K[X]) : ℝ :=
  ((@Finset.filter (Vec K d) (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v)
     (Classical.decPred _) Finset.univ).card : ℝ)
noncomputable def shift (r : ℕ) (h : K[X]) (p : Vec K r) : K[X] := derivative (monicPoly r p * h)
noncomputable def U (k l : ℕ) (Q W : K[X]) (x : Vec K k × Vec K l) : K[X] :=
  W + Q ^ 3 * (poly k x.1 ^ 3 - X * poly l x.2 ^ 3)
noncomputable def den (k l : ℕ) : ℝ := (Fintype.card K : ℝ)^(k+l)
noncomputable def band (D n N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun d =>
    (1/3 - 2*(1/(D:ℝ)))*(n:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ (1/3 - 1/(D:ℝ))*(n:ℝ))
noncomputable def mass (J : Finset ℕ) := ∑ d ∈ J, wt (K := K) d
noncomputable def row (J : Finset ℕ) (v : K[X]) := (1 / mass (K := K) J) * ∑ d ∈ J, ct d v

lemma shpoly_coeff (k : ℕ) (x : Vec K k) (i : ℕ) :
    (poly k x).coeff i = if h : i < k then x ⟨i,h⟩ else 0 := by
  let f : K[X] →+ K := ⟨⟨fun a => a.coeff i,coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
  change f (poly k x) = _
  unfold poly
  rw [map_sum]
  change (∑ j : Fin k, (C (x j) * X ^ (j:ℕ)).coeff i) = _
  by_cases hi : i < k
  · rw [dite_eq_left hi, sum_eq_single (⟨i,hi⟩ : Fin k)]
    · simp
    · intro j _ hn
      have hne : (j:ℕ) ≠ i := fun he => hn (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro j _
    have hne : (j:ℕ) ≠ i := by omega
    simp [Ne.symm hne]

lemma shpoly_inj (k : ℕ) : Function.Injective (poly (K := K) k) := by
  intro a b he
  funext i
  have := congrArg (fun p : K[X] => p.coeff i) he
  simpa [shpoly_coeff] using this

lemma shpoly_small (k : ℕ) (x : Vec K k) : poly k x = 0 ∨ (poly k x).natDegree < k := by
  by_cases h : poly k x = 0
  · exact Or.inl h
  right
  by_contra! hn
  have hne := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree, shpoly_coeff, dite_eq_right (not_lt.mpr hn)] at hne
  exact hne rfl

lemma shdegree {f : K[X]} (hf : f ≠ 0) (hd : derivative f = 0) : 3 ∣ f.natDegree := by
  by_cases h : f.natDegree = 0
  · rw [h]
    exact dvd_zero _
  have hc := coeff_derivative f (f.natDegree - 1)
  rw [hd, coeff_zero, ← Nat.cast_one (R := K), ← Nat.cast_add, Nat.sub_add_cancel (by omega), coeff_natDegree] at hc
  exact (CharP.cast_eq_zero_iff K 3 _).mp
    ((mul_eq_zero_iff_left (leadingCoeff_ne_zero.mpr hf)).mp hc.symm)

noncomputable def shproj (r d : ℕ) (p : Vec K r) : Vec K ((r+2)/3) :=
  fun i => (poly r p).coeff (3 * (i : ℕ) + (3 - d % 3) % 3)

lemma shbound (r : ℕ) (h : K[X]) (hh : h ≠ 0) (T : Finset (Vec K r))
    (ht : ∀ p ∈ T, ∀ q ∈ T, derivative ((poly r p - poly r q) * h) = 0) :
    T.card ≤ (Fintype.card K) ^ ((r+2)/3) := by
  have hi : Set.InjOn (shproj (K := K) r h.natDegree) T := by
    intro p hp q hq he
    apply shpoly_inj (K := K) r
    by_contra hn
    let f := poly r p - poly r q
    have hf : f ≠ 0 := sub_ne_zero.mpr hn
    have hc : f.coeff f.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    have hlt : f.natDegree < r := by
      by_contra! hge
      apply hc
      simp [f, shpoly_coeff, not_lt.mpr hge]
    have hd := shdegree (mul_ne_zero hf hh) (ht p hp q hq)
    rw [natDegree_mul hf hh] at hd
    let i : Fin ((r+2)/3) := ⟨f.natDegree / 3, by omega⟩
    have hi : 3 * (i : ℕ) + (3 - h.natDegree % 3) % 3 = f.natDegree := by
      dsimp [i]
      omega
    have heq := congrFun he i
    unfold shproj at heq
    rw [hi] at heq
    exact hc ((coeff_sub _ _ _).trans (sub_eq_zero.mpr heq))
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (by simp [Vec])

lemma shsub (r : ℕ) (h : K[X]) (p q : Vec K r) :
    shift r h p - shift r h q = derivative ((poly r p - poly r q) * h) := by
  rw [shift, shift, ← map_sub, ← sub_mul, monicPoly, monicPoly, add_sub_add_left_eq_sub]

theorem fibre (r : ℕ) (h : K[X]) (hh : h ≠ 0) (v : K[X]) (S : Finset (Vec K r)) :
    (S.filter (fun p => shift r h p = v)).card ≤ (Fintype.card K) ^ ((r+2)/3) := by
  apply shbound r h hh
  intro p hp q hq
  rw [← shsub, (mem_filter.mp hp).2, (mem_filter.mp hq).2, sub_self]

theorem shift_small (r : ℕ) (h : K[X]) (p q : Vec K r) :
    (shift r h p - shift r h q).natDegree ≤ r + h.natDegree := by
  have hs (v : Vec K r) : (poly r v).natDegree ≤ r := by
    rcases shpoly_small r v with h | h
    · rw [h, natDegree_zero]
      exact Nat.zero_le _
    exact h.le
  rw [shsub]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
    (natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_sub_le _ _).trans (max_le (hs p) (hs q))) _)))

theorem g2 : G2 (K := K) := by
  intro r h hh
  let : DecidableEq K[X] := Classical.decEq _
  let F : Vec K r → K[X] := fun p => derivative (poly r p * h)
  change (Fintype.card K) ^ (r - (r+2)/3) ≤ (univ.image F).card
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card K) ^ ((r+2)/3))
  rw [Nat.pow_sub_mul_pow _ (by omega)]
  calc
    (Fintype.card K) ^ r = (univ : Finset (Vec K r)).card := by simp [Vec]
    _ = ∑ v ∈ univ.image F, (univ.filter (fun p => F p = v)).card :=
      card_eq_sum_card_image F univ
    _ ≤ ∑ _v ∈ univ.image F, (Fintype.card K) ^ ((r+2)/3) := by
      apply sum_le_sum
      intro v _
      apply shbound r h hh
      intro p hp q hq
      rw [sub_mul, map_sub]
      exact sub_eq_zero.mpr (((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm)
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma ir_repr (d : ℕ) (p : K[X]) (hp : p.Monic) (he : p.natDegree = d) :
    p = monicPoly d (fun i => p.coeff i) := by
  have h := hp.as_sum
  rw [he, Finset.sum_range] at h
  exact h

lemma ir_deg_le (d : ℕ) (c : Vec K d) : (monicPoly d c).natDegree ≤ d := by
  unfold monicPoly poly
  refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow d).le ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le

theorem ir_lb (d : ℕ) (hd : 4 ≤ d) : (Fintype.card K : ℝ)^d ≤ 2 * (d:ℝ) * ((ir (K := K) d).card:ℝ) := by
  have h0 : d ≠ 0 := by omega
  let q := Fintype.card K
  have hq : 3 ≤ q := by
    simpa [q, ZMod.card] using Fintype.card_le_of_injective _ (ZMod.castHom_injective (n := 3) K)
  have hqd : 1 < q ^ d := Nat.one_lt_pow h0 (by omega)
  let f : K[X] := X ^ (q ^ d) - X
  let F := f.SplittingField
  let R (p : K[X]) := (p.aroots F).toFinset
  have hcast : (q : K) = 0 := by
    obtain ⟨n, _, hn⟩ := FiniteField.card K 3
    apply (CharP.cast_eq_zero_iff K 3 q).mpr
    change 3 ∣ Fintype.card K
    rw [hn]
    apply dvd_pow_self
    intro he
    have hp : Fintype.card K = 1 := by rw [hn, he, pow_zero]
    exact (Fintype.one_lt_card (α := K)).ne' hp
  have hsep : f.Separable := by
    change IsCoprime f (derivative f)
    have hder : derivative f = -1 := by
      simp [f, derivative_X_pow, hcast, h0]
    rw [hder]
    exact ⟨0, -1, by ring⟩
  have hF : (R f).card = q ^ d := by
    unfold R aroots
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      ← (SplittingField.splits f).natDegree_eq_card_roots, natDegree_map]
    exact natDegree_X_pow_sub_X hqd
  let B (i : ℕ) := R (X^(q^i) - X)
  let D (c : Vec K d) := R (monicPoly d c)
  have hr (p : K[X]) : (R p).card ≤ p.natDegree :=
    (p.aroots F).toFinset_card_le.trans ((card_roots' _).trans natDegree_map_le)
  have cover : R f ⊆ (range d).biUnion B ∪ (ir (K := K) d).biUnion D := by
    intro x hxf
    let p := minpoly K x
    have hx := IsIntegral.of_finite K x
    have hi : Irreducible p := minpoly.irreducible hx
    have hdvd : p ∣ f := minpoly.dvd_iff.mpr (mem_aroots.mp (Multiset.mem_toFinset.mp hxf)).2
    have hpd : p.natDegree ∣ d := by
      apply hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
      rw [Nat.card_eq_fintype_card]
      exact hdvd
    have hl := Nat.le_of_dvd (by omega : 0 < d) hpd
    rcases hl.eq_or_lt with he | hl
    · let c : Vec K d := fun i => p.coeff i
      have hc : p = monicPoly d c := ir_repr d p (minpoly.monic hx) he
      apply mem_union_right
      refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc ▸ hi⟩, ?_⟩
      unfold D R
      rw [← hc, Multiset.mem_toFinset, mem_aroots]
      exact ⟨hi.ne_zero, minpoly.aeval _ _⟩
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨p.natDegree, mem_range.mpr hl, ?_⟩
      have hm := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      rw [Nat.card_eq_fintype_card] at hm
      exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
        ⟨X_pow_sub_X_ne_zero (Nat.one_lt_pow hi.natDegree_pos.ne' (Fintype.one_lt_card (α := K))),
          minpoly.dvd_iff.mp hm⟩)
  have hb : ((range d).biUnion B).card ≤ ∑ i ∈ range d, q^i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => (hr _).trans ?_)
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X_pow, natDegree_X]
    exact max_le le_rfl (show 0 < q^i by positivity)
  have ht : ((ir (K := K) d).biUnion D).card ≤ (ir (K := K) d).card * d := by
    refine card_biUnion_le.trans ?_
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := ir (K := K) d) (f := fun c => (D c).card) (g := fun _ => d)
        fun c _ => (hr _).trans (ir_deg_le d c))
  have hcount := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hb ht))
  rw [hF] at hcount
  have hg : (∑ i ∈ range d, q^i) * 2 + 1 ≤ q^d := by
    have he := geom_sum_mul_add (q-1) d
    rw [Nat.sub_add_cancel (by omega)] at he
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : 2 ≤ q - 1)) 1).trans_eq he
  have hnat : q^d ≤ 2 * d * (ir (K := K) d).card := by
    rw [mul_assoc, mul_comm d]
    omega
  unfold q at hnat
  exact_mod_cast hnat

theorem sq_lb (d : ℕ) (hd : 4 ≤ d) : (Fintype.card K : ℝ)^d ≤ 2 * (d:ℝ) * ((sq (K := K) d).card:ℝ) := by
  have sub : ir (K := K) d ⊆ sq (K := K) d := fun _ hc =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.squarefree⟩
  exact (ir_lb (K := K) d hd).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

lemma crtMonic (d : ℕ) (c : Vec K d) : (monicPoly d c).Monic := by
  unfold monicPoly
  rcases shpoly_small d c with h | h
  · rw [h, add_zero]
    exact monic_X_pow _
  apply Monic.add_of_left (monic_X_pow d)
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)

lemma crtDeg (d : ℕ) (c : Vec K d) : (monicPoly d c).natDegree = d := by
  unfold monicPoly
  rcases shpoly_small d c with h | h
  · simp [h]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]

lemma crtPrime {d : ℕ} {c : Vec K d} (hc : c ∈ ir (K := K) d) : Irreducible (monicPoly d c) :=
  (mem_filter.mp hc).2

lemma crtCop {d : ℕ} {c : Vec K d} {Q : K[X]} (hc : c ∈ ir (K := K) d) (hq : Q ≠ 0)
    (hd : Q.natDegree < d) : IsCoprime (monicPoly d c) Q := by
  apply (crtPrime hc).coprime_iff_not_dvd.mpr
  intro h
  exact hd.not_ge (by simpa [crtDeg] using natDegree_le_of_dvd h hq)

noncomputable def crtN (k l : ℕ) (Q W b p q : K[X]) : ℕ :=
  (@Finset.filter (Vec K k × Vec K l) (fun x => p ∣ U k l Q W x ∧ q ∣ (U k l Q W x + b))
    (Classical.decPred _) univ).card

lemma crtNsum (k l : ℕ) (Q W b p q : K[X]) :
    (crtN k l Q W b p q : ℝ) = ∑ x : Vec K k × Vec K l,
      if p ∣ U k l Q W x ∧ q ∣ (U k l Q W x + b) then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold crtN
  congr 2
  ext
  simp

lemma crtOne (k l d : ℕ) (Q W : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) (c : Vec K d) (hc : c ∈ ir (K := K) d) :
    (crtN k l Q W 0 (monicPoly d c) 1 : ℝ) / den (K := K) k l = (Fintype.card K : ℝ) ^ (-(d : ℤ)) := by
  have h : (crtN k l Q W 0 (monicPoly d c) 1 : ℝ) =
      (Fintype.card K : ℝ) ^ ((k : ℤ) + (l : ℤ) - ((monicPoly d c * 1).natDegree : ℤ)) :=
    FqPairBox.part2 (K := K) k l Q W 0 (monicPoly d c) 1
      (crtMonic d c) monic_one (by rw [mul_one]; exact (crtPrime hc).squarefree)
      isCoprime_one_right (by rw [mul_one]; exact crtCop hc hq hd)
      (by rw [mul_one, crtDeg]; exact hk)
  rw [h, mul_one, crtDeg, den, sub_eq_add_neg, ← Nat.cast_add, zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0),
    zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]

lemma crtCt (d : ℕ) (v : K[X]) :
    ct d v = ∑ c ∈ ir (K := K) d, if monicPoly d c ∣ v then (1:ℝ) else 0 := by
  rw [sum_boole, ir, filter_filter]
  unfold ct
  congr 2
  ext
  simp

lemma first (k l d : ℕ) (Q W : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) :
    (∑ x : Vec K k × Vec K l, ct d (U k l Q W x)) / den (K := K) k l = wt (K := K) d := by
  simp only [crtCt]
  rw [sum_comm, sum_div, wt, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  simpa only [crtNsum, one_dvd, and_true] using crtOne k l d Q W hq hd hk c hc


noncomputable def crtV (k l : ℕ) (Q W b : K[X]) {d e : ℕ} (a : Vec K d × Vec K e) : ℝ :=
  (crtN k l Q W b (monicPoly d a.1) (monicPoly e a.2) : ℝ) / den (K := K) k l

def crtGood (Q : K[X]) {d e : ℕ} (a : Vec K d × Vec K e) : Prop :=
  let p := monicPoly d a.1
  let q := monicPoly e a.2
  Squarefree (p * q) ∧ IsCoprime p q ∧ IsCoprime (p * q) Q

lemma crtExpand (k l d e : ℕ) (Q W b : K[X]) :
    (∑ x : Vec K k × Vec K l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den (K := K) k l =
    ∑ a ∈ ir (K := K) d ×ˢ ir (K := K) e, crtV k l Q W b a := by
  unfold crtV
  rw [← sum_div]
  simp only [crtNsum]
  rw [sum_comm (s := ir (K := K) d ×ˢ ir (K := K) e)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [crtCt, crtCt, sum_product, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : monicPoly d c ∣ U k l Q W x <;> simp [h]

lemma crtGoodOfNe (d e : ℕ) (Q : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree < d) (he : Q.natDegree < e)
    (c : Vec K d) (t : Vec K e) (hc : c ∈ ir (K := K) d) (ht : t ∈ ir (K := K) e)
    (hne : monicPoly d c ≠ monicPoly e t) : crtGood Q (c,t) := by
  have hp := crtPrime hc
  have hr := crtPrime ht
  have hcop : IsCoprime (monicPoly d c) (monicPoly e t) := by
    refine hp.coprime_iff_not_dvd.mpr fun h => hne ?_
    have hh := hp.associated_of_dvd hr h
    exact (crtMonic d c).normalize_eq_self.symm.trans
      ((normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hh)).trans
        (crtMonic e t).normalize_eq_self)
  exact ⟨squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hp.squarefree, hr.squarefree⟩,
    hcop, (crtCop hc hq hd).mul_left (crtCop ht hq he)⟩

lemma crtEqPair (k l d : ℕ) (Q W b : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) (hb : b.natDegree < d) (c : Vec K d) (hc : c ∈ ir (K := K) d) :
    (crtN k l Q W b (monicPoly d c) (monicPoly d c) : ℝ) / den (K := K) k l =
    if b = 0 then (Fintype.card K : ℝ) ^ (-(d:ℤ)) else 0 := by
  by_cases h : b = 0
  · subst b
    simpa only [ite_true, crtNsum, add_zero, one_dvd, and_true, and_self] using
      crtOne k l d Q W hq hd hk c hc
  rw [ite_eq_right h, crtNsum, sum_eq_zero, zero_div]
  intro x _
  refine ite_eq_right fun hpair => ?_
  exact ((crtPrime hc).coprime_iff_not_dvd.mp (crtCop hc h hb))
    ((dvd_add_right hpair.1).mp hpair.2)

noncomputable def crtDiag (b : K[X]) {d e : ℕ} (a : Vec K d × Vec K e) : ℝ :=
  if b = 0 ∧ monicPoly d a.1 = monicPoly e a.2 then (Fintype.card K : ℝ) ^ (-(d : ℤ)) else 0

lemma crtSumDiag (d e : ℕ) (b : K[X]) :
    (∑ a ∈ ir (K := K) d ×ˢ ir (K := K) e, crtDiag b a) = if b = 0 ∧ d = e then wt (K := K) d else 0 := by
  by_cases h : b = 0 ∧ d = e
  · rw [ite_eq_left h]
    obtain ⟨rfl,rfl⟩ := h
    have hi : Function.Injective (monicPoly (K := K) d) :=
      fun _ _ h => shpoly_inj (K := K) d (add_left_cancel h)
    rw [sum_product, wt, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun c hc => ?_
    simp only [crtDiag, true_and, hi.eq_iff, sum_ite_eq, ite_eq_left hc]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro a _
  refine ite_eq_right fun hh => h ⟨hh.1, ?_⟩
  exact (crtDeg d a.1).symm.trans ((congrArg natDegree hh.2).trans (crtDeg e a.2))

lemma crtSumMain (d e : ℕ) :
    (∑ _a ∈ ir (K := K) d ×ˢ ir (K := K) e, (Fintype.card K : ℝ) ^ (-((d + e : ℕ) : ℤ))) = wt (K := K) d * wt (K := K) e := by
  rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, Nat.cast_add, neg_add,
    zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0), wt, wt]
  ring

lemma crtPoint (k l d e : ℕ) (Q W b : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (he : Q.natDegree < e) (hk : 2 * d + 2 < 3 * min k l) (hb : b.natDegree < d)
    (a : Vec K d × Vec K e) (ha : a ∈ ir (K := K) d ×ˢ ir (K := K) e) :
    crtV k l Q W b a ≤ (Fintype.card K : ℝ)^(-((d+e:ℕ):ℤ)) +
      (if crtGood Q a then |crtV k l Q W b a - (Fintype.card K : ℝ)^(-((d+e:ℕ):ℤ))| else 0) + crtDiag b a := by
  obtain ⟨c,t⟩ := a
  obtain ⟨hc,ht⟩ := mem_product.mp ha
  by_cases hn : monicPoly d c = monicPoly e t
  · have h : crtV k l Q W b (c,t) = crtDiag b (c,t) := by
      simp only [crtV, crtDiag, ← hn, and_true, crtEqPair k l d Q W b hq hd hk hb c hc]
    refine h.le.trans (le_add_of_nonneg_left (add_nonneg (by positivity) ?_))
    split <;> positivity
  rw [ite_eq_left (crtGoodOfNe d e Q hq hd he c t hc ht hn)]
  refine (sub_le_iff_le_add'.mp (le_abs_self _)).trans (le_add_of_nonneg_right ?_)
  unfold crtDiag
  split <;> positivity

lemma second (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k l d e : ℕ) (Q W b : K[X]),
    Q ≠ 0 → Q.natDegree < d → Q.natDegree < e → 2 * d + 2 < 3 * min k l → b.natDegree < d →
    (∑ x : Vec K k × Vec K l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den (K := K) k l ≤
    wt (K := K) d * wt (K := K) e + L * (Fintype.card K : ℝ)^(((-((d+e):ℤ) + ((d+e-k:ℕ):ℤ) + ((d+e-l:ℕ):ℤ)):ℝ) + ε * ((d+e:ℕ):ℝ))
      + (if b = 0 ∧ d = e then wt (K := K) d else 0) := by
  obtain ⟨L, hL, hcrt⟩ := FqPairBox.part3 (K := K) ε he
  refine ⟨L, hL, ?_⟩
  intro k l d e Q W b hq hd ht hk hb
  rw [crtExpand]
  refine (sum_le_sum (crtPoint k l d e Q W b hq hd ht hk hb)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, crtSumDiag, crtSumMain, ← sum_filter]
  refine add_le_add_left ?_ _
  refine add_le_add_right ?_ _
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.filter (crtGood Q))
    (filter_subset_filter _ (subset_univ _)) (fun _ _ _ => abs_nonneg _)).trans ?_
  exact hcrt k l d e Q W b

def expo (ε : ℝ) (k l d e : ℕ) : ℝ :=
  (((-((d+e):ℤ) + ((d+e-k:ℕ):ℤ) + ((d+e-l:ℕ):ℤ)):ℝ) + ε * ((d+e:ℕ):ℝ))

set_option maxHeartbeats 1600000 in
lemma band_params (D n N r k l gap q h : ℕ)
    (hD : 100 ≤ D) (hn : 100 * D * (gap+10) ≤ n)
    (hr : r = n / (100*D) ∨ r = n / (100*D) + 1)
    (hN : N = n + r - 1)
    (hs : 2 * (n+r) / 3 ≤ k+l+gap)
    (ht : k ≤ l + gap) (hu : l ≤ k + gap)
    (hqdeg : 10^48 * q ≤ 2*n) (hhdeg : 100*h ≤ 8*n) :
    4 ≤ r ∧ r ≤ n ∧
    (band D n N).card ≤ 2*n ∧
    (∃ d ∈ band D n N, 4 ≤ d ∧ d ≤ n) ∧
    (∀ d ∈ band D n N, q < d ∧ r + h < d ∧ 2*d + 2 < 3 * min k l) ∧
    ∀ d ∈ band D n N, ∀ e ∈ band D n N,
      expo (1 / (4*(D:ℝ))) k l d e ≤ -(1/(D:ℝ))*(n:ℝ) := by
  have hd : 0 < 100*D := by omega
  have hx : gap+10 ≤ n/(100*D) := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  have hy := Nat.div_mul_le_self n (100*D)
  have hz : n/(100*D)*100 ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega : 100 ≤ 100*D)) hy
  have hr4 : 4 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have mn : 100 ≤ n := by omega
  have ha : (1 / (D:ℝ))*n ≤ (n:ℝ)/100 := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hD)
  have hb : (2:ℝ)*((gap:ℝ)+10) ≤ (1 / (D:ℝ))*n := by
    have hh : D*(2*(gap+10)) ≤ n := by
      rw [← mul_assoc, mul_comm D]
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 2*D ≤ 100*D)) hn
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hh
  have hy' : (100:ℝ) ≤ n := by exact_mod_cast mn
  let t := (1/3 - 1/(D:ℝ))*(n:ℝ)
  have htp : 0 ≤ t := by unfold t; linarith
  have htl := Nat.floor_le htp
  have htg := Nat.lt_floor_add_one t
  have ht4 : 4 ≤ ⌊t⌋₊ := Nat.le_floor (by unfold t; push_cast; linarith)
  have htn : ⌊t⌋₊ ≤ n := by
    have hle : t ≤ n := by unfold t; linarith [(show (0 : ℝ) ≤ gap by positivity),
      (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]
    exact_mod_cast htl.trans hle
  have hmem : ⌊t⌋₊ ∈ band D n N := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,htl⟩
    unfold t at htg
    linarith [(show (0 : ℝ) ≤ gap by positivity),
      (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]
  have hc : (band D n N).card ≤ 2*n := by
    apply le_trans (card_filter_le _ _)
    rw [card_range]
    omega
  have hdb (d : ℕ) (hh : d ∈ band D n N) : 3*n ≤ 10*d ∧
      3*d + 3*(gap+10) ≤ n ∧ (d:ℝ) ≤ t := by
    have hL := (mem_filter.mp hh).2.1
    have hU := (mem_filter.mp hh).2.2
    refine ⟨?_,?_,hU⟩
    · have : 3*(n:ℝ) ≤ 10*d := by linarith
      exact_mod_cast this
    · have : 3*(d:ℝ)+3*((gap:ℝ)+10) ≤ n := by linarith [show (0:ℝ) ≤ gap by positivity,show (0:ℝ) ≤ q by positivity, show (0:ℝ) ≤ h by positivity]
      exact_mod_cast this
  refine ⟨hr4,hrn,hc,⟨_,hmem,ht4,htn⟩,?_,?_⟩
  · intro d hh
    obtain ⟨hl,hi,_⟩ := hdb d hh
    exact ⟨by omega,by omega, by omega⟩
  intro d hd' e he
  obtain ⟨hld,hud,hdt⟩ := hdb d hd'
  obtain ⟨hle,hue,het⟩ := hdb e he
  have hke : d+e-k = d+e-min k (d+e) := by omega
  have hleq : d+e-l = d+e-min l (d+e) := by omega
  have hkl : min k (d+e) ≤ d+e := min_le_right _ _
  have hll : min l (d+e) ≤ d+e := min_le_right _ _
  have hkll : 2*(n:ℝ) ≤ 3*((min k (d+e):ℝ)+(min l (d+e):ℝ)+(gap:ℝ))+2 := by
    exact_mod_cast (show 2*n ≤ 3*(min k (d+e)+min l (d+e)+gap)+2 by omega)
  have hd0 : (0:ℝ) < D := by positivity
  have heq : 1/(4*(D:ℝ)) = (1 / (D:ℝ))/4 := by ring
  have hsum : (d:ℝ)+e ≤ n := by exact_mod_cast (show d+e ≤ n by omega)
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (D:ℝ) by positivity)
  unfold expo
  rw [heq, hke, hleq]
  push_cast [hkl,hll]
  unfold t at hdt het
  linarith [(show (0 : ℝ) ≤ gap by positivity),
    (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]


open Filter

private theorem decay_field {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (B : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * (n:ℝ)^k * (Fintype.card K : ℝ)^(-a * (n:ℝ)) ≤ ε := by
  have ht : (Fintype.card K : ℝ)^(-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (qone (K := K)) (neg_neg_of_pos ha)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) ht).const_mul B
  rw [mul_zero] at h
  simpa only [← mul_assoc, Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (Fintype.card K : ℝ))]
    using h.eventually_le_const hε

theorem absorb (D : ℕ) (hD : 0 < D) (L : ℝ) (hL : 0 < L) :
    let c := 1 / (1000 * (D:ℝ));
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (16 * (n:ℝ)^4 * L * (Fintype.card K : ℝ)^(-(1/(D:ℝ)) * (n:ℝ)) ≤ 1/100000) ∧
      (∀ r : ℕ, n / (100 * D) ≤ r → r ≤ n →
        128 * (n:ℝ)^2 * (Fintype.card K : ℝ)^((r+2)/3:ℕ) ≤ (Fintype.card K : ℝ)^r * (Fintype.card K : ℝ)^(-c * (n:ℝ))) := by
  let c := 1 / (1000 * (D:ℝ))
  have hc : 0 < c := by unfold c; positivity
  apply eventually_atTop.mp
  have h₁ := decay_field (K := K) (by positivity : 0 < 1/(D:ℝ))
    (by positivity : 0 < 1/100000/L) 16 4
  have h₂ := decay_field (K := K) hc (by norm_num : (0:ℝ) < 1) 128 2
  filter_upwards [h₁, h₂, eventually_ge_atTop (2000 * D)] with n hl hq hn
  constructor
  · rw [mul_right_comm _ L]
    exact (le_div_iff₀ hL).mp hl
  intro r hr _
  rw [neg_mul, Real.rpow_neg (by positivity : (0:ℝ) ≤ (Fintype.card K : ℝ)), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at hq
  have hgap : c * n + (↑((r+2)/3:ℕ) : ℝ) ≤ (r:ℝ) + -c * n := by
    have hr' : (n:ℝ) < (r+1:ℝ) * (100 * D) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 100 * D)).mp
        (Nat.lt_succ_of_le hr)
    have hn' : 2000 * (D:ℝ) ≤ n := by exact_mod_cast hn
    have hd : (D:ℝ) * (3 * (↑((r+2)/3:ℕ) : ℝ)) ≤ (D:ℝ) * (r+2) := by
      exact_mod_cast Nat.mul_le_mul_left D (Nat.mul_div_le (r+2) 3)
    unfold c
    field_simp
    linarith only [hn', hr', hd]
  apply (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (Fintype.card K : ℝ)^((r+2)/3:ℕ))).trans
  rw [← Real.rpow_natCast _ r, ← Real.rpow_natCast _ ((r+2)/3:ℕ),
    ← Real.rpow_add (by positivity : (0:ℝ) < (Fintype.card K : ℝ)), ← Real.rpow_add (by positivity : (0:ℝ) < (Fintype.card K : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le (qone (K := K)).le hgap

set_option maxHeartbeats 800000 in
theorem variance {ι κ β : Type} [Fintype ι] (f : ι → ℝ) (g : κ → ι → ℝ)
    (tag : κ → β) (S : Finset κ) (a b D : ℝ) (hD : D = (Fintype.card ι : ℝ))
    (hpos : 0 < D) (hb : 0 ≤ b) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (ha : (∑ x, f x) / D = a) (ha0 : 7 / 10000 ≤ a)
    (hbad : ∀ u ∈ S, (∑ x, f x * g u x) / D < 3 / 4 * a)
    (hmean : ∀ u ∈ S, (∑ x, g u x) / D = 1)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, (∑ x, g u x * g v x) / D ≤
      1 + 1 / 100000 + (if tag u = tag v then b else 0))
    (B : ℕ) (hB : ∀ u ∈ S, (S.filter (fun v => tag u = tag v)).card ≤ B) :
    (S.card : ℝ) * a ≤ 32 * b * (B : ℝ) := by
  have hap : 0 < a := by linarith only [ha0]
  have hs : (∑ x, f x) = a * D := (div_eq_iff hpos.ne').mp ha
  let F (x : ι) := ∑ u ∈ S, (1 - g u x)
  have hlow : (S.card : ℝ) * (a * D / 4) ≤ ∑ x, f x * F x := by
    simp only [F, mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
    linarith only [(div_lt_iff₀ hpos).mp (hbad u hu)]
  have hcov (u : κ) (hu : u ∈ S) (v : κ) (hv : v ∈ S) :
      ∑ x, (1 - g u x) * (1 - g v x) ≤
        (1 / 100000 + (if tag u = tag v then b else 0)) * D := by
    have he (x : ι) : (1 - g u x) * (1 - g v x) = g u x * g v x - g u x - g v x + 1 := by
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← hD, (div_eq_iff hpos.ne').mp (hmean u hu), (div_eq_iff hpos.ne').mp (hmean v hv)]
    linarith only [(div_le_iff₀ hpos).mp (hpair u hu v hv)]
  have hupper : (∑ x, F x ^ 2) ≤
      (S.card : ℝ) * (((S.card : ℝ) * (1 / 100000) + (B : ℝ) * b) * D) := by
    simp only [F, pow_two, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    rw [sum_comm]
    refine (sum_le_sum (hcov u hu)).trans ?_
    rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB u hu)) hb) _) hpos.le
  have hf2 : (∑ x, f x ^ 2) = a * D := by
    rw [← hs]
    refine sum_congr rfl fun x _ => ?_
    rcases hf x with h | h <;> simp only [h] <;> norm_num
  have hcs := sum_mul_sq_le_sq_mul_sq univ f F
  rw [hf2] at hcs
  by_cases hz : S.card = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    positivity
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hbound : (S.card : ℝ) * a / 16 ≤ (S.card : ℝ) * (1 / 100000) + (B : ℝ) * b := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hN hap) (sq_pos_of_pos hpos))
    calc
      _ = ((S.card : ℝ) * (a * D / 4)) ^ 2 := by ring
      _ ≤ (∑ x, f x * F x) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hN (div_pos (mul_pos hap hpos) (by norm_num))).le hlow _
      _ ≤ a * D * ∑ x, F x ^ 2 := hcs
      _ ≤ _ := (mul_le_mul_of_nonneg_left hupper (mul_pos hap hpos).le).trans_eq (by ring)
  linarith only [hbound, mul_le_mul_of_nonneg_left ha0 hN.le]

lemma mass_lb (n : ℕ) (J : Finset ℕ)
    (hw : ∃ d ∈ J, 4 ≤ d ∧ d ≤ n) : 1 ≤ 2*(n:ℝ)*mass (K := K) J := by
  obtain ⟨d,hd,h4,hdn⟩ := hw
  have pos (i : ℕ) : 0 ≤ wt (K := K) i := by unfold wt; positivity
  have hm : wt (K := K) d ≤ mass (K := K) J := single_le_sum (fun i _ => pos i) hd
  calc
    (1:ℝ) ≤ 2*d*wt (K := K) d := by
      unfold wt
      rw [zpow_neg, zpow_natCast, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact ir_lb (K := K) d h4
    _ ≤ 2*n*mass (K := K) J := mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hdn) (by norm_num))
        hm (pos _) (by positivity)

lemma row_first {ι : Type} [Fintype ι] (V : ι → K[X]) (J : Finset ℕ) (D : ℝ)
    (hm : 0 < mass (K := K) J) (hf : ∀ d ∈ J, (∑ x, ct d (V x)) / D = wt (K := K) d) :
    (∑ x, row J (V x)) / D = 1 := by
  unfold row
  rw [← mul_sum,sum_comm,mul_div_assoc, Finset.sum_div]
  rw [sum_congr rfl hf]
  exact one_div_mul_cancel hm.ne'

lemma row_second {ι : Type} [Fintype ι] (V W : ι → K[X]) (J : Finset ℕ)
    (D E : ℝ) (b : Prop) (hm : 0 < mass (K := K) J)
    (hsize : (J.card:ℝ)^2 * E ≤ (mass (K := K) J)^2 / 100000)
    (hf : ∀ d ∈ J, ∀ e ∈ J,
     (∑ x, ct d (V x) * ct e (W x)) / D ≤ wt (K := K) d * wt (K := K) e + E + (if b ∧ d=e then wt (K := K) d else 0)) :
    (∑ x, row J (V x) * row J (W x)) / D ≤
      1 + 1 / 100000 + (if b then 1 / mass (K := K) J else 0) := by
  let T (d e : ℕ) := (∑ x, ct d (V x) * ct e (W x)) / D
  have hmul (x : ι) : row J (V x) * row J (W x) =
      (∑ d ∈ J, ∑ e ∈ J, ct d (V x) * ct e (W x)) / (mass (K := K) J)^2 := by
    unfold row
    rw [← sum_mul_sum]
    ring
  have heq : (∑ x, row J (V x) * row J (W x)) / D =
      (∑ d ∈ J, ∑ e ∈ J, T d e) / (mass (K := K) J)^2 := by
    simp_rw [hmul]
    rw [← sum_div,div_right_comm,sum_comm]
    simp only [T,Finset.sum_div]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  rw [heq,div_le_iff₀ (by positivity)]
  have he : ∑ d ∈ J, ∑ e ∈ J, (if b ∧ d=e then wt (K := K) d else 0) =
      if b then mass (K := K) J else 0 := by
    by_cases hb : b
    · rw [ite_eq_left hb]
      unfold mass
      apply sum_congr rfl
      intro d hd
      simp [hb,hd]
    · simp [hb]
  have ht : (∑ d ∈ J, ∑ e ∈ J, T d e) ≤
      ∑ d ∈ J, ∑ e ∈ J, (wt (K := K) d * wt (K := K) e + E + (if b ∧ d=e then wt (K := K) d else 0)) :=
    sum_le_sum fun d hd => sum_le_sum fun e he => hf d hd e he
  apply ht.trans
  simp only [sum_add_distrib,he,← sum_mul_sum,sum_const,nsmul_eq_mul]
  change mass (K := K) J * mass (K := K) J + ↑J.card * (↑J.card * E) + _ ≤ _
  by_cases hb : b
  · rw [ite_eq_left hb,ite_eq_left hb]
    have hi : 1 / mass (K := K) J * (mass (K := K) J)^2 = mass (K := K) J := by field_simp
    linarith
  · rw [ite_eq_right hb,ite_eq_right hb]
    linarith

lemma small_total (n : ℕ) (J : Finset ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hJ : J.card ≤ 2*n) (hm : 1 ≤ 2*(n:ℝ)*mass (K := K) J)
    (he : 16*(n:ℝ)^4*E ≤ 1/100000) :
    (J.card:ℝ)^2 * E ≤ (mass (K := K) J)^2 / 100000 := by
  have hn : 0 < (n:ℝ) := by
    by_contra! hz
    have : (n:ℝ) = 0 := le_antisymm hz (by positivity)
    simp [this] at hm
    linarith
  have hl : (J.card:ℝ) ≤ 2*n := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ (show 0 < (2*(n:ℝ))^2 by positivity)
  calc
    _ ≤ (2*(n:ℝ))^2*((2*n)^2*E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hl 2) hE) (by positivity)
    _ = 16*(n:ℝ)^4*E := by ring
    _ ≤ 1/100000 := he
    _ ≤ _ := by nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 2*(n:ℝ)*mass (K := K) J) |>.mpr hm]

lemma Uplus (k l : ℕ) (Q W a : K[X]) (x : Vec K k × Vec K l) :
    U k l Q W x + a = U k l Q (W+a) x := add_right_comm _ _ _

lemma Udiff (k l : ℕ) (Q W a b : K[X]) (x : Vec K k × Vec K l) :
    U k l Q W x + b = U k l Q (W+a) x + (b-a) := by
  unfold U
  abel

lemma row_mean (k l : ℕ) (Q W a : K[X]) (J : Finset ℕ) (hq : Q ≠ 0)
    (hh : ∀ d ∈ J, Q.natDegree < d ∧ 2*d+2 < 3*min k l)
    (hm : 0 < mass (K := K) J) :
    (∑ x, row J (U k l Q W x + a)) / den (K := K) k l = 1 := by
  apply row_first _ _ _ hm
  intro d hd
  simp_rw [Uplus]
  exact first k l d Q (W+a) hq (hh d hd).1 (hh d hd).2

def Off (ε L : ℝ) : Prop :=
    ∀ (k l d e : ℕ) (Q W b : K[X]),
    Q ≠ 0 → Q.natDegree < d → Q.natDegree < e → 2 * d + 2 < 3 * min k l → b.natDegree < d →
    (∑ x : Vec K k × Vec K l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den (K := K) k l ≤
    wt (K := K) d * wt (K := K) e + L * (Fintype.card K : ℝ)^(expo ε k l d e) + (if b = 0 ∧ d = e then wt (K := K) d else 0)

lemma lift_error (T w L u v z : ℝ) (p q : Prop) [Decidable p] [Decidable q]
    (he : p ↔ q) (hT : T ≤ w + L * (Fintype.card K : ℝ)^u + (if p then z else 0))
    (hL : 0 < L) (huv : u ≤ v) : T ≤ w + L * (Fintype.card K : ℝ)^v + (if q then z else 0) := by
  have hz : (if p then z else (0:ℝ)) = (if q then z else 0) := by
    by_cases h : p
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]
  rw [hz] at hT
  exact hT.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((qone (K := K)).le) huv) hL.le)
    _) _)

set_option maxHeartbeats 500000 in
lemma row_pair (k l : ℕ) (Q W a b : K[X]) (J : Finset ℕ) (hq : Q ≠ 0)
    (L ε E : ℝ) (hL : 0 < L) (hoff : Off (K := K) ε L)
    (hh : ∀ d ∈ J, Q.natDegree < d ∧ (b-a).natDegree < d ∧ 2*d+2 < 3*min k l)
    (hm : 0 < mass (K := K) J) (hsize : (J.card:ℝ)^2*(L*(Fintype.card K : ℝ)^E) ≤ (mass (K := K) J)^2/100000)
    (hex : ∀ d ∈ J, ∀ e ∈ J, expo ε k l d e ≤ E) :
    (∑ x, row J (U k l Q W x + a) * row J (U k l Q W x + b)) / den (K := K) k l ≤
      1 + 1/100000 + (@ite ℝ (a=b) (Classical.propDecidable _) (1 / mass (K := K) J) 0) := by
  refine row_second (fun x => U k l Q W x + a) (fun x => U k l Q W x + b)
    J (den (K := K) k l) _ (a=b) hm hsize ?_
  intro d hd e he
  have ht := hoff k l d e Q (W+a) (b-a) hq (hh d hd).1 (hh e he).1
    (hh d hd).2.2 (hh d hd).2.1
  have hi : (b-a = 0) ↔ a=b := sub_eq_zero.trans eq_comm
  have ht' : (∑ x, ct d (U k l Q W x + a) * ct e (U k l Q W x + b)) / den (K := K) k l =
      (∑ x, ct d (U k l Q (W+a) x) * ct e (U k l Q (W+a) x + (b-a))) / den (K := K) k l := by
    apply congrArg (· / den (K := K) k l)
    refine sum_congr rfl (fun x _ => congrArg₂ (· * ·)
      (congrArg (ct d) (Uplus k l Q W a x)) (congrArg (ct e) (Udiff k l Q W a b x)))
  refine le_of_eq_of_le ht' ?_
  refine @lift_error K _ _ _ _ _ (wt (K := K) d * wt (K := K) e) L (expo ε k l d e) E (wt (K := K) d) (b-a = 0 ∧ d=e) (a=b ∧ d=e) inferInstance
    (@instDecidableAnd (a=b) (d=e) (Classical.propDecidable _) inferInstance)
    (and_congr_left' hi) ht hL (hex d hd e he)

lemma row_finish (n r : ℕ) (S : Finset (Vec K r)) (J : Finset ℕ) (a c : ℝ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (ha : 7/10000 ≤ a) (hm : 1 ≤ 2*(n:ℝ)*mass (K := K) J)
    (hs : (S.card:ℝ)*a ≤ 32*(1/mass (K := K) J)*(((Fintype.card K) ^ ((r+2)/3):ℕ):ℝ))
    (he : 128*(n:ℝ)^2 * (Fintype.card K : ℝ)^((r+2)/3:ℕ) ≤ (Fintype.card K : ℝ)^r * (Fintype.card K : ℝ)^(-c * (n:ℝ))) :
    (S.card:ℝ) / ((sq (K := K) r).card:ℝ) ≤ 1 * (Fintype.card K : ℝ)^(-c*(n:ℝ)) / a := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm' : 0 < mass (K := K) J := pos_of_mul_pos_right (by linarith only [hm] : 0 < 2*(n:ℝ)*mass (K := K) J)
    (by positivity)
  have hs' := sq_lb (K := K) r hr
  have hg : (0:ℝ) < (sq (K := K) r).card := pos_of_mul_pos_right ((by positivity : 0 < (Fintype.card K : ℝ)^r).trans_le hs') (by positivity)
  have ha' : 0 < a := by linarith
  have hq : 1/mass (K := K) J ≤ 2*n := (div_le_iff₀ hm').mpr hm
  have hu : (Fintype.card K : ℝ)^r ≤ (2*n)*((sq (K := K) r).card:ℝ) := hs'.trans (by gcongr)
  push_cast at hs
  rw [one_mul,div_le_div_iff₀ hg ha']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n:ℝ))
  calc
    _ ≤ 2*(n:ℝ) * (32*(2*n)*(Fintype.card K : ℝ)^((r+2)/3:ℕ)) := by
      apply mul_le_mul_of_nonneg_left (hs.trans _) (by positivity)
      gcongr
    _ = 128*(n:ℝ)^2 * (Fintype.card K : ℝ)^((r+2)/3:ℕ) := by ring
    _ ≤ _ := he
    _ ≤ 2*(n:ℝ)*((sq (K := K) r).card:ℝ) * (Fintype.card K : ℝ)^(-c*(n:ℝ)) := by gcongr
    _ = _ := by ring

lemma evaluate (k l r : ℕ) (h Q W : K[X]) (J : Finset ℕ) (f : Vec K k × Vec K l → ℝ) (a : ℝ)
    (S : Finset (Vec K r)) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (ha : (∑ x, f x)/den (K := K) k l=a) (ha0 : 7/10000 ≤ a)
    (hbad : ∀ u ∈ S, (∑ x, f x * row J (U k l Q W x + shift r h u))/den (K := K) k l < 3/4*a)
    (hq : Q ≠ 0) (hh : h ≠ 0)
    (hB : ∀ d ∈ J, Q.natDegree < d ∧ r+h.natDegree < d ∧ 2*d+2 < 3*min k l)
    (ε L E : ℝ) (hl : 0 < L) (hoff : Off (K := K) ε L)
    (hex : ∀ d ∈ J, ∀ e ∈ J, expo ε k l d e ≤ E)
    (hsize : (J.card:ℝ)^2*(L*(Fintype.card K : ℝ)^E) ≤ (mass (K := K) J)^2/100000) (hm : 0 < mass (K := K) J) :
    (S.card:ℝ)*a ≤ 32*(1/mass (K := K) J)*(((Fintype.card K) ^ ((r+2)/3):ℕ):ℝ) := by
  let g := fun u x => row J (U k l Q W x + shift r h u)
  have hden : den (K := K) k l = (Fintype.card (Vec K k × Vec K l):ℝ) := by
    simp [den,Vec,pow_add]
  refine variance f g (shift r h) S a (1/mass (K := K) J) (den (K := K) k l) hden (by unfold den;positivity)
    (by positivity) hf ha ha0 hbad ?_ ?_ ((Fintype.card K)^((r+2)/3)) ?_
  · intro u _
    exact row_mean k l Q W (shift r h u) J hq (fun d hd => ⟨(hB d hd).1,(hB d hd).2.2⟩) hm
  · intro u _ v _
    exact row_pair k l Q W (shift r h u) (shift r h v) J hq L ε E hl hoff
      (fun d hd => ⟨(hB d hd).1, (shift_small r h v u).trans_lt ((hB d hd).2.1), (hB d hd).2.2⟩)
      hm hsize hex
  · intro u _
    refine le_trans (Finset.card_le_card ?_) (fibre r h hh (shift r h u) S)
    intro v hv
    simp only [mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.symm⟩


end FqPairing

open FqPairing

set_option maxHeartbeats 3000000 in
theorem Conjectures.TwinPrimes.FqChar3ConicSubgroupParsevalPairing : ((
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype H] (F₀ F₁ : G → ℝ),
    (∀ u : G, F₀ u = 0 ∨ F₀ u = 1) →
    let α : ℝ := (∑ u : G, F₀ u) / (Fintype.card G : ℝ);
    let Z : H → ℝ := fun w => (∑ u : G, F₀ u * F₁ (u + (w : G))) / (Fintype.card G : ℝ);
    let meanZ : ℝ := (∑ w : H, Z w) / (Fintype.card H : ℝ);
    let F₁hat0 : G → ℝ := fun c => (∑ y : H, F₁ (c + (y : G))) / (Fintype.card H : ℝ);
    ((meanZ - α) ^ 2 ≤ α * ((∑ c : G, (F₁hat0 c - 1) ^ 2) / (Fintype.card G : ℝ))) ∧
    (∀ (M : ℝ), 0 ≤ M →
      (∀ γ : H → ℂ, γ 0 = 1 → (∀ x y : H, γ (x + y) = γ x * γ y) → (∀ x : H, ‖γ x‖ = 1) →
        (∃ x : H, γ x ≠ 1) →
        ((∑ c : G, ‖((Fintype.card H : ℂ)⁻¹ * ∑ y : H, (F₁ (c + (y : G)) : ℂ) * star (γ y))‖ ^ 2) /
          (Fintype.card G : ℝ)) ≤ M) →
      ((∑ w : H, (Z w - meanZ) ^ 2) / (Fintype.card H : ℝ)) ≤ α * M)) ∧
  (∃ (c₂ : ℝ), 0 < c₂ ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
    let q : ℕ := Fintype.card K;
    let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
      fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
    let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
      fun k c => Polynomial.X ^ k + poly k c;
    let QstarOf : ℕ → Polynomial K := fun C =>
      (Finset.range (C + 1)).lcm (fun d =>
        (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
    (∀ (L_r : ℕ) (h : Polynomial K), h ≠ 0 →
      q ^ (L_r - (L_r + 2) / 3) ≤
        (@Finset.image (Fin L_r → K) (Polynomial K) (Classical.decEq _)
          (fun p => Polynomial.derivative (poly L_r p * h)) Finset.univ).card) ∧
    (∃ (A₂ : ℝ), 0 < A₂ ∧ ∀ (K_gap : ℕ), ∃ (n₀ : ℕ),
      ∀ (C n r : ℕ), 1 ≤ C → n₀ ≤ n →
        (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
        ∀ (k₁ k₂ : ℕ) (S U₀ h : Polynomial K),
          let N : ℕ := n + r - 1;
          S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
          h ≠ 0 → 100 * h.natDegree ≤ 8 * n →
          (2 * (n + r)) / 3 ≤ k₁ + k₂ + K_gap →
          k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
          let delta : ℝ := (1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ);
          let p₁ : ℝ :=
            ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                (((@Finset.filter (Fin d → K)
                  (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                  (q : ℝ) ^ (-(d : ℤ)))
              else 0;
          let f₁ : Polynomial K → ℝ := fun V =>
            (1 / p₁) * ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                ((@Finset.filter (Fin d → K)
                  (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                  (Classical.decPred _) Finset.univ).card : ℝ)
              else 0;
          ∀ (f₀ : Polynomial K → ℝ),
            (∀ X : Fin k₁ → K, ∀ Y : Fin k₂ → K,
              let U := U₀ + S ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
              f₀ U = 0 ∨ f₀ U = 1) →
            let α : ℝ :=
              (∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
                f₀ (U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3))) /
                ((q : ℝ) ^ (k₁ + k₂));
            (7 / 10000 : ℝ) ≤ α →
            let Omega : Finset (Fin r → K) :=
              @Finset.filter (Fin r → K) (fun c => Squarefree (monicPoly r c))
                (Classical.decPred _) Finset.univ;
            (((@Finset.filter (Fin r → K)
                (fun πc =>
                  let bπ : Polynomial K := Polynomial.derivative (monicPoly r πc * h);
                  let Zπ : ℝ :=
                    (∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
                      let U := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
                      f₀ U * f₁ (U + bπ)) / ((q : ℝ) ^ (k₁ + k₂));
                  Zπ < (3 / 4 : ℝ) * α)
                (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ))
              ≤ A₂ * (q : ℝ) ^ (-c₂ * (n : ℝ))))
)) := by
  refine ⟨g1, 1 / (1000 * (((10^40 : ℕ) : ℝ))), by positivity, ?_⟩
  intro K _ _ _ _ q _poly _monic _star
  refine ⟨g2 (K := K), 10000, by norm_num, ?_⟩
  intro gap
  let D : ℕ := 10^40
  have hd : 100 ≤ D := by unfold D; norm_num
  have hdp : (0:ℝ)<D := by exact_mod_cast (by omega : 0 < D)
  let c : ℝ := 1 / (1000 * (D:ℝ))
  let ε := 1 / (4*(D:ℝ))
  obtain ⟨L,hL,hOff⟩ := second (K := K) ε (by unfold ε; positivity)
  obtain ⟨n₀,habs⟩ := absorb (K := K) D (by omega) L hL
  refine ⟨max n₀ (100*D*(gap+10)),?_⟩
  intro C n r _ hn hr _ k l Q W h N hmQ _ hQdeg hh hhdeg hs ht hu delta p1 f1 f0 hf a ha Omega
  have heq : 10^42=100*D := by unfold D; norm_num
  rw [heq] at hr
  obtain ⟨hr4,hrn,hcard,hmem,hB,hx⟩ :=
    band_params D n N r k l gap Q.natDegree h.natDegree hd
      (le_of_max_le_right hn) hr rfl hs ht hu hQdeg hhdeg
  let J := band D n N
  have hm : 1 ≤ 2*(n:ℝ)*mass (K := K) J := mass_lb (K := K) n J hmem
  have hp : 0 < mass (K := K) J := pos_of_mul_pos_right
    (by linarith only [hm] : 0 < 2*(n:ℝ)*mass (K := K) J) (by positivity)
  obtain ⟨he,hend⟩ := habs n (le_of_max_le_left hn)
  let E : ℝ := -(1/(D:ℝ))*(n:ℝ)
  have hsize := small_total (K := K) n J (L*(Fintype.card K : ℝ)^E) (by positivity) hcard hm
    (by rw [← mul_assoc]; exact he)
  have hmp : p1 = mass (K := K) J := by
    unfold mass J band
    rw [Finset.sum_filter]
    rfl
  have hrow (v : Polynomial K) : f1 v = row J v := by
    unfold f1
    rw [hmp]
    unfold row J band
    rw [Finset.sum_filter]
    rfl
  let f := fun x : Vec K k × Vec K l => f0 (U k l Q W x)
  let S := @Finset.filter (Vec K r)
    (fun u => (∑ x, f x * f1 (U k l Q W x + shift r h u)) / den (K := K) k l < 3/4*a)
    (Classical.decPred _) Omega
  have hb : ∀ u ∈ S, (∑ x, f x * row J (U k l Q W x + shift r h u))/den (K := K) k l < 3/4*a := by
    intro u hu'
    simp only [S, Finset.mem_filter] at hu'
    simp_rw [← hrow]
    exact hu'.2
  have hx' := evaluate k l r h Q W J f a S (fun x => hf x.1 x.2)
    rfl ha hb hmQ.ne_zero hh hB ε L E hL hOff hx hsize hp
  refine (row_finish n r S J a c hr4 hrn ha hm hx' (hend r (by omega) hrn)).trans ?_
  have ha' : 0 < a := by linarith only [ha]
  change 1 * (Fintype.card K : ℝ)^(-c*(n:ℝ)) / a ≤ 10000 * (Fintype.card K : ℝ)^(-c*(n:ℝ))
  rw [div_le_iff₀ ha', mul_right_comm (10000 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
