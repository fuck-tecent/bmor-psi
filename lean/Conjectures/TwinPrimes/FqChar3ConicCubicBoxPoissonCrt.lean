import Mathlib

-- Adapted from Conjectures.TwinPrimes.F3ConicCubicBoxPoissonCrt by seraphinaxaihi (e60940b16).

open scoped BigOperators Classical

namespace FqChar3BoxAux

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

end FqChar3BoxAux

theorem Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt : ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let eChar : Polynomial K → Polynomial K → ℂ := fun R f =>
    if R.natDegree = 0 then 1
    else Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((( (@Algebra.trace (ZMod 3) K _ _ (ZMod.algebra K 3)) ((f % R).coeff (R.natDegree - 1)) ).val : ℕ) : ℂ) / 3);
  let countN : ℕ → ℕ → Polynomial K → Polynomial K → Polynomial K →
      Polynomial K → Polynomial K → ℕ :=
    fun k₁ k₂ S U₀ b₀ M₀ M₁ =>
      (@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
        (fun xy =>
          let U : Polynomial K :=
            U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
          M₀ ∣ U ∧ M₁ ∣ (U + b₀))
        (Classical.decPred _) Finset.univ).card;
  (∀ (k₁ k₂ : ℕ) (S U₀ b₀ M₀ M₁ : Polynomial K),
    M₀.Monic → M₁.Monic → Squarefree (M₀ * M₁) → IsCoprime M₀ M₁ →
    IsCoprime (M₀ * M₁) S →
    let R : Polynomial K := M₀ * M₁;
    let d : ℕ := R.natDegree;
    ∃ (γ c : Polynomial K),
      R ∣ (γ ^ 3 - Polynomial.X) ∧
      (Polynomial.X ∣ R → Polynomial.X ∣ γ) ∧
      M₀ ∣ (U₀ + S ^ 3 * c ^ 3) ∧
      M₁ ∣ (U₀ + b₀ + S ^ 3 * c ^ 3) ∧
      (∀ (X : Fin k₁ → K) (Y : Fin k₂ → K),
        let U : Polynomial K :=
          U₀ + S ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
        (M₀ ∣ U ∧ M₁ ∣ (U + b₀)) ↔ R ∣ (poly k₁ X - γ * poly k₂ Y - c)) ∧
      ((countN k₁ k₂ S U₀ b₀ M₀ M₁ : ℂ) =
        (q : ℂ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - (d : ℤ)) *
          ∑ u ∈ @Finset.filter (Fin (d - k₁) → K)
            (fun u =>
              let v : Polynomial K := (γ * poly (d - k₁) u) % R;
              v = 0 ∨ v.natDegree < d - k₂)
            (Classical.decPred _) Finset.univ,
            eChar R (-(poly (d - k₁) u * c)))) ∧
  (∀ (k₁ k₂ : ℕ) (S U₀ b₀ M₀ M₁ : Polynomial K),
    M₀.Monic → M₁.Monic → Squarefree (M₀ * M₁) → IsCoprime M₀ M₁ →
    IsCoprime (M₀ * M₁) S →
    2 * (M₀ * M₁).natDegree + 2 < 3 * min k₁ k₂ →
    (countN k₁ k₂ S U₀ b₀ M₀ M₁ : ℝ) =
      (q : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - ((M₀ * M₁).natDegree : ℤ))) ∧
  (∀ (ε : ℝ), 0 < ε → ∃ (Cε : ℝ), 0 < Cε ∧
    ∀ (k₁ k₂ d₀ d₁ : ℕ) (S U₀ b₀ : Polynomial K),
      let d : ℕ := d₀ + d₁;
      (∑ p ∈ @Finset.filter ((Fin d₀ → K) × (Fin d₁ → K))
          (fun p =>
            let M₀ : Polynomial K := monicPoly d₀ p.1;
            let M₁ : Polynomial K := monicPoly d₁ p.2;
            Squarefree (M₀ * M₁) ∧ IsCoprime M₀ M₁ ∧ IsCoprime (M₀ * M₁) S)
          (Classical.decPred _) Finset.univ,
        |((countN k₁ k₂ S U₀ b₀ (monicPoly d₀ p.1) (monicPoly d₁ p.2) : ℝ) /
            (q : ℝ) ^ (k₁ + k₂)) - (q : ℝ) ^ (-(d : ℤ))|)
      ≤ Cε * (q : ℝ) ^ (((-(d : ℤ) + ((d - k₁ : ℕ) : ℤ) + ((d - k₂ : ℕ) : ℤ)) : ℝ) + ε * (d : ℝ)))
)) := by
  intro K _ _ _ _
  exact ⟨FqChar3BoxAux.part1 (K := K), FqChar3BoxAux.part2 (K := K),
    FqChar3BoxAux.part3 (K := K)⟩
