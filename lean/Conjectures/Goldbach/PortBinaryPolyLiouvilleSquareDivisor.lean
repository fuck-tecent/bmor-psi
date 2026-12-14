import Mathlib

open Polynomial Finset

namespace Char2Chowla.Part5


noncomputable abbrev muZMod2 : (ZMod 2)[X] → ℤ :=
  @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _



theorem mu_eq_pow_factors (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = (-1) ^ (UniqueFactorizationMonoid.factors F).card := by
  unfold muZMod2
  exact hF.moebius_eq



theorem mu_of_not_squarefree (F : (ZMod 2)[X]) (hF : ¬ Squarefree F) :
    muZMod2 F = 0 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_of_not_squarefree hF



theorem mu_irreducible (F : (ZMod 2)[X]) (hF : Irreducible F) :
    muZMod2 F = -1 := by
  unfold muZMod2
  exact hF.moebius_eq



theorem mu_mul_coprime (F G : (ZMod 2)[X]) (h : IsRelPrime F G) :
    muZMod2 (F * G) = muZMod2 F * muZMod2 G := by
  unfold muZMod2
  exact h.moebius_mul



theorem mu_one : muZMod2 1 = 1 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_one




noncomputable instance instFintypeDegreeLT (n : ℕ) :
    Fintype (Polynomial.degreeLT (ZMod 2) n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm



noncomputable abbrev monicEquiv (n : ℕ) :
    {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} ≃ Polynomial.degreeLT (ZMod 2) n :=
  @Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n

noncomputable instance instFintypeMonicDeg (n : ℕ) :
    Fintype {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} :=
  Fintype.ofEquiv (Polynomial.degreeLT (ZMod 2) n) (monicEquiv n).symm



theorem card_monic_deg_zmod2 (n : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = 2 ^ n := by
  rw [Fintype.card_congr (monicEquiv n),
      Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]



theorem card_even_split_box (m : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = m} *
    Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ (2 * m) := by
  have hdeg : Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ m := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) m).toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [card_monic_deg_zmod2, hdeg, ← pow_add, two_mul]






noncomputable def split0 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))



noncomputable def split1 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))



theorem zmod2_sq : ∀ c : ZMod 2, c ^ 2 = c := by decide



theorem expand_two_injective : Function.Injective (Polynomial.expand (ZMod 2) 2) :=
  Polynomial.expand_injective (by decide)



private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : ((2 : ℕ) : (ZMod 2)[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h



private lemma char2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  calc
    (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]



private lemma sq_eq_expand_two (g : (ZMod 2)[X]) :
    g ^ 2 = Polynomial.expand (ZMod 2) 2 g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq_poly, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.expand_monomial]
    have hm : (monomial n a : (ZMod 2)[X]) ^ 2 = monomial (2 * n) (a ^ 2) := by
      have h1 : (monomial n a : (ZMod 2)[X]) = C a * X ^ n := (C_mul_X_pow_eq_monomial).symm
      have h2 : (monomial (2 * n) (a ^ 2) : (ZMod 2)[X]) = C (a ^ 2) * X ^ (2 * n) :=
        (C_mul_X_pow_eq_monomial).symm
      rw [h1, h2, mul_pow, ← C_pow, ← pow_mul, mul_comm n 2]
    rw [hm, zmod2_sq, mul_comm]



private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  let φ : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := fun p q => by simp }
  exact map_sum φ f s



private lemma coeff_split0 (F : (ZMod 2)[X]) (j : ℕ) :
    (split0 F).coeff j = F.coeff (2 * j) := by
  unfold split0
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]



private lemma coeff_split1 (F : (ZMod 2)[X]) (j : ℕ) :
    (split1 F).coeff j = F.coeff (2 * j + 1) := by
  unfold split1
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]



theorem frobenius_split_exists (F : (ZMod 2)[X]) :
    F = (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 := by
  ext n
  rw [coeff_add, sq_eq_expand_two (split0 F), sq_eq_expand_two (split1 F)]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hn : j + j = 2 * j := by ring
    rw [hn, coeff_expand_mul' (by decide : 0 < 2), coeff_split0]
    cases j with
    | zero => simp
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, coeff_expand (by decide : 0 < 2)]
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd, add_zero]
  · rw [coeff_expand (by decide : 0 < 2)]
    have hodd : ¬ (2 ∣ 2 * j + 1) := by rintro ⟨t, ht⟩; omega
    rw [ite_eq_right hodd, zero_add, coeff_X_mul, coeff_expand_mul' (by decide : 0 < 2),
      coeff_split1]



private lemma zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]



private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [zmod2_add_self y]
    _ = (x + y) + y := by rw [add_assoc]
    _ = 0 + y := by rw [h]
    _ = y := zero_add y



private lemma poly_eq_of_add_eq_zero {p q : (ZMod 2)[X]} (h : p + q = 0) : p = q := by
  ext n
  have hn : p.coeff n + q.coeff n = 0 := by
    have := congrArg (fun t : (ZMod 2)[X] => t.coeff n) h
    simpa [coeff_add] using this
  exact zmod2_eq_of_add_eq_zero hn



theorem frobenius_split_unique {F A B A' B' : (ZMod 2)[X]}
    (h : A ^ 2 + Polynomial.X * B ^ 2 = A' ^ 2 + Polynomial.X * B' ^ 2) :
    A = A' ∧ B = B' := by
  have hz : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  have hsum : (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) = 0 := by
    calc
      (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2)
          = (A ^ 2 + X * B ^ 2) + (A' ^ 2 + X * B' ^ 2) := by ring
      _ = (A' ^ 2 + X * B' ^ 2) + (A' ^ 2 + X * B' ^ 2) := by rw [h]
      _ = 2 * (A' ^ 2 + X * B' ^ 2) := by ring
      _ = 0 := by rw [hz, zero_mul]
  have hsq : (A + A') ^ 2 = X * (B + B') ^ 2 := by
    rw [char2_add_sq_poly, char2_add_sq_poly]
    calc
      A ^ 2 + A' ^ 2
          = (A ^ 2 + A' ^ 2) + 2 * (X * (B ^ 2 + B' ^ 2)) := by rw [hz, zero_mul, add_zero]
      _ = (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) + X * (B ^ 2 + B' ^ 2) := by ring
      _ = 0 + X * (B ^ 2 + B' ^ 2) := by rw [hsum, zero_add]
      _ = X * (B ^ 2 + B' ^ 2) := zero_add _
  have hA : A + A' = 0 := by
    ext j
    have hkey : ((A + A') ^ 2).coeff (2 * j) = (X * (B + B') ^ 2).coeff (2 * j) := by
      rw [hsq]
    rw [sq_eq_expand_two, coeff_expand_mul' (by decide : 0 < 2)] at hkey
    rw [coeff_zero]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero] at hkey
      exact hkey
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, sq_eq_expand_two, coeff_expand (by decide : 0 < 2)] at hkey
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd] at hkey
      exact hkey
  have hB : B + B' = 0 := by
    have h0 : (A + A') ^ 2 = 0 := by rw [hA, zero_pow (by decide)]
    have hX0 : X * (B + B') ^ 2 = 0 := by rw [← hsq, h0]
    have hsq0 : (B + B') ^ 2 = 0 := by
      ext n
      rw [coeff_zero]
      have hn := congrArg (fun t : (ZMod 2)[X] => t.coeff (n + 1)) hX0
      rw [coeff_zero, coeff_X_mul] at hn
      exact hn
    have hexp : Polynomial.expand (ZMod 2) 2 (B + B') = Polynomial.expand (ZMod 2) 2 0 := by
      rw [map_zero, ← sq_eq_expand_two, hsq0]
    exact expand_two_injective hexp
  exact ⟨poly_eq_of_add_eq_zero hA, poly_eq_of_add_eq_zero hB⟩



theorem frobenius_split_exists_unique (F : (ZMod 2)[X]) :
    ∃! p : (ZMod 2)[X] × (ZMod 2)[X], F = (p.1) ^ 2 + Polynomial.X * (p.2) ^ 2 := by
  refine ⟨(split0 F, split1 F), frobenius_split_exists F, ?_⟩
  rintro ⟨A, B⟩ hAB
  have hAB' : (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 = A ^ 2 + Polynomial.X * B ^ 2 :=
    (frobenius_split_exists F).symm.trans hAB
  have huniq := frobenius_split_unique (F := F) hAB'
  exact Prod.ext huniq.1.symm huniq.2.symm

end Char2Chowla.Part5

namespace Char2Chowla.Part4
theorem char2_frobenius_split_squarefree_iff_isCoprime {K : Type*} [Field K] [CharP K 2]
    [PerfectField K] (F₀ F₁ : K[X]) :
    Squarefree (F₀ ^ 2 + X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ := by
  have h2 : (2 : K[X]) = 0 := by
    have : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, CharP.cast_eq_zero K 2, map_zero]
    simpa using this
  have hderiv_sq : ∀ p : K[X], (p ^ 2).derivative = 0 := fun p => by
    rw [sq, derivative_mul, mul_comm p.derivative p, ← two_mul, h2, zero_mul]
  have hF_deriv : (F₀ ^ 2 + X * F₁ ^ 2).derivative = F₁ ^ 2 := by
    rw [derivative_add, hderiv_sq, zero_add, derivative_mul, derivative_X, one_mul,
      hderiv_sq, mul_zero, add_zero]
  rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable, hF_deriv]
  constructor
  · intro hcop
    have h1 : IsCoprime (F₀ ^ 2) (F₁ ^ 2) := by
      rcases hcop with ⟨a, b, hab⟩
      refine ⟨a, a * X + b, ?_⟩
      calc a * F₀ ^ 2 + (a * X + b) * F₁ ^ 2 = a * (F₀ ^ 2 + X * F₁ ^ 2) + b * F₁ ^ 2 := by ring
        _ = 1 := hab
    exact (IsCoprime.pow_iff (m := 2) (n := 2) (by decide) (by decide)).mp h1
  · intro hcop
    have h1 : IsCoprime (F₀ ^ 2) (F₁ ^ 2) :=
      (IsCoprime.pow_iff (m := 2) (n := 2) (by decide) (by decide)).mpr hcop
    rcases h1 with ⟨a, b, hab⟩
    refine ⟨a, b - a * X, ?_⟩
    calc a * (F₀ ^ 2 + X * F₁ ^ 2) + (b - a * X) * F₁ ^ 2 = a * F₀ ^ 2 + b * F₁ ^ 2 := by ring
      _ = 1 := hab

end Char2Chowla.Part4







namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5



private theorem scalar_eq_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

theorem monic_of_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) : F.Monic :=
  scalar_eq_one F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)

private theorem unit_eq_one {F : (ZMod 2)[X]} (hF : IsUnit F) : F = 1 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hF
  simp [scalar_eq_one c hc.ne_zero]



noncomputable def lambdaZMod2 (F : (ZMod 2)[X]) : ℤ :=
  if F = 0 then 0 else (-1) ^ (UniqueFactorizationMonoid.factors F).card

@[simp] theorem lambda_zero : lambdaZMod2 0 = 0 := by simp [lambdaZMod2]

theorem lambda_mul (F G : (ZMod 2)[X]) : lambdaZMod2 (F * G) = lambdaZMod2 F * lambdaZMod2 G := by
  by_cases hF : F = 0
  · simp [hF]
  by_cases hG : G = 0
  · simp [hG]
  have h := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hF hG)
  simp only [lambdaZMod2, mul_ne_zero hF hG, hF, hG, ite_false]
  rw [h, Multiset.card_add, pow_add]

theorem abs_lambda_of_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) : |lambdaZMod2 F| = 1 := by
  simp [lambdaZMod2, hF, abs_pow]

theorem abs_lambda_le_one (F : (ZMod 2)[X]) : |lambdaZMod2 F| ≤ 1 := by
  by_cases hF : F = 0
  · simp [hF]
  · rw [abs_lambda_of_ne_zero hF]

theorem lambda_mul_sq {D : (ZMod 2)[X]} (hD : D ≠ 0) (F : (ZMod 2)[X]) :
    lambdaZMod2 (D ^ 2 * F) = lambdaZMod2 F := by
  rw [lambda_mul, pow_two D, lambda_mul, ← pow_two (lambdaZMod2 D),
    ← sq_abs (lambdaZMod2 D), abs_lambda_of_ne_zero hD]
  simp

theorem lambda_eq_mu_of_squarefree {F : (ZMod 2)[X]} (hF : Squarefree F) :
    lambdaZMod2 F = muZMod2 F := by
  rw [lambdaZMod2, ite_eq_right hF.ne_zero, Char2Chowla.Part5.mu_eq_pow_factors _ hF]



noncomputable def frobeniusSquareRoot (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  EuclideanDomain.gcd (split0 F) (split1 F)

theorem frobeniusSquareRoot_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    frobeniusSquareRoot F ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h
  exact hF (by simpa [h0, h1] using Char2Chowla.Part5.frobenius_split_exists F)

theorem square_dvd_iff_dvd_frobeniusSquareRoot (D F : (ZMod 2)[X]) :
    D ^ 2 ∣ F ↔ D ∣ frobeniusSquareRoot F := by
  constructor
  · rintro ⟨Q, hQ⟩
    have h : (split0 F) ^ 2 + X * (split1 F) ^ 2 =
        (D * split0 Q) ^ 2 + X * (D * split1 Q) ^ 2 := by
      calc
        _ = F := (Char2Chowla.Part5.frobenius_split_exists F).symm
        _ = D ^ 2 * Q := hQ
        _ = D ^ 2 * ((split0 Q) ^ 2 + X * (split1 Q) ^ 2) :=
          congrArg (D ^ 2 * ·) (Char2Chowla.Part5.frobenius_split_exists Q)
        _ = _ := by ring
    obtain ⟨ha, hb⟩ := Char2Chowla.Part5.frobenius_split_unique (F := F) h
    exact EuclideanDomain.dvd_gcd ⟨_, ha⟩ ⟨_, hb⟩
  · intro h
    obtain ⟨a, ha⟩ := h.trans (EuclideanDomain.gcd_dvd_left (split0 F) (split1 F))
    obtain ⟨b, hb⟩ := h.trans (EuclideanDomain.gcd_dvd_right (split0 F) (split1 F))
    refine ⟨a ^ 2 + X * b ^ 2, ?_⟩
    calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem exists_frobenius_square_part {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    ∃ a b : (ZMod 2)[X], split0 F = frobeniusSquareRoot F * a ∧
      split1 F = frobeniusSquareRoot F * b ∧ IsCoprime a b ∧
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := by
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left (split0 F) (split1 F)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (split0 F) (split1 F)
  change split0 F = frobeniusSquareRoot F * a at ha
  change split1 F = frobeniusSquareRoot F * b at hb
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · let u := EuclideanDomain.gcdA (split0 F) (split1 F)
    let v := EuclideanDomain.gcdB (split0 F) (split1 F)
    refine ⟨u, v, mul_left_cancel₀ (frobeniusSquareRoot_ne_zero hF) ?_⟩
    calc
      frobeniusSquareRoot F * (u * a + v * b) = split0 F * u + split1 F * v := by
        rw [ha, hb]
        ring
      _ = frobeniusSquareRoot F := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
      _ = frobeniusSquareRoot F * 1 := (mul_one _).symm
  · calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem squarefree_frobenius_quotient {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    Squarefree (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot]
  exact (Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab

theorem lambda_eq_mu_frobenius_quotient {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    lambdaZMod2 F = muZMod2 (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot, ← lambda_eq_mu_of_squarefree
    ((Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab)]
  conv_lhs => rw [hf]
  exact lambda_mul_sq (frobeniusSquareRoot_ne_zero hF) _



noncomputable def squareDivisorRoots (F : (ZMod 2)[X]) : Finset (ZMod 2)[X] := by
  classical
  exact ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1))).image
    Subtype.val).filter (fun D => D.Monic ∧ D ^ 2 ∣ F)

theorem mem_squareDivisorRoots {F D : (ZMod 2)[X]} (hF : F ≠ 0) :
    D ∈ squareDivisorRoots F ↔ D.Monic ∧ D ^ 2 ∣ F := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hdeg := natDegree_le_of_dvd h.2 hF
  rw [natDegree_pow] at hdeg
  have hD : D ∈ Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h.1.ne_zero]
    exact_mod_cast (show D.natDegree < F.natDegree / 2 + 1 by omega)
  exact Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩

theorem squarefree_square_divisor_quotient_eq {F D : (ZMod 2)[X]} (hF : F ≠ 0)
    (hD : D.Monic) (hdiv : D ^ 2 ∣ F) (hs : Squarefree (F /ₘ D ^ 2)) :
    D = frobeniusSquareRoot F := by
  obtain ⟨K, hK⟩ := (square_dvd_iff_dvd_frobeniusSquareRoot D F).mp hdiv
  obtain ⟨a, b, _, _, _, heq⟩ := exists_frobenius_square_part hF
  have hmul : F = D ^ 2 * (K ^ 2 * (a ^ 2 + X * b ^ 2)) := by
    calc
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := heq
      _ = _ := by rw [hK]; ring
  have hquot : F /ₘ D ^ 2 = K ^ 2 * (a ^ 2 + X * b ^ 2) := by
    rw [hmul, mul_divByMonic_cancel_left _ (hD.pow 2)]
  have hunit : IsUnit K := hs K ⟨_, by rw [hquot, pow_two]⟩
  have h1 : K = 1 := unit_eq_one hunit
  simp [hK, h1]



theorem lambda_eq_sum_mu_squareDivisors {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    lambdaZMod2 F = ∑ D ∈ squareDivisorRoots F, muZMod2 (F /ₘ D ^ 2) := by
  classical
  have hDmem := (mem_squareDivisorRoots hF).mpr
    ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
      (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hDmem]
  · exact lambda_eq_mu_frobenius_quotient hF
  · intro D hmem hne
    obtain ⟨hDm, hdiv⟩ := (mem_squareDivisorRoots hF).mp hmem
    exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
      hne (squarefree_square_divisor_quotient_eq hF hDm hdiv hs))



theorem sum_mu_squareDivisors_cutoff {F : (ZMod 2)[X]} (hF : F ≠ 0) (R : ℕ) :
    (∑ D ∈ (squareDivisorRoots F).filter (fun D => D.natDegree ≤ R),
      muZMod2 (F /ₘ D ^ 2)) =
      if (frobeniusSquareRoot F).natDegree ≤ R then lambdaZMod2 F else 0 := by
  classical
  by_cases hR : (frobeniusSquareRoot F).natDegree ≤ R
  · rw [ite_eq_left hR]
    have hmem := (mem_squareDivisorRoots hF).mpr
      ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
        (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_filter.mpr ⟨hmem, hR⟩)]
    · exact (lambda_eq_mu_frobenius_quotient hF).symm
    · intro D hD hne
      obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
      exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
        hne (squarefree_square_divisor_quotient_eq hF hm hd hs))
  · rw [ite_eq_right hR]
    refine Finset.sum_eq_zero fun D hD => Char2Chowla.Part5.mu_of_not_squarefree _ ?_
    intro hs
    obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
    have heq := squarefree_square_divisor_quotient_eq hF hm hd hs
    exact hR (heq ▸ (Finset.mem_filter.mp hD).2)


end Char2Chowla.Part26

open Polynomial Finset

theorem Conjectures.Goldbach.PortBinaryPolyLiouvilleSquareDivisor : (by
  classical
  exact
    ∀ (f : Polynomial (ZMod 2)), f.Monic → ∀ N : ℕ, f.natDegree / 2 ≤ N →
      letI : Fintype (Polynomial.degreeLT (ZMod 2) (N + 1)) :=
        Fintype.ofEquiv (Fin (N + 1) → ZMod 2)
          (Polynomial.degreeLTEquiv (ZMod 2) (N + 1)).toEquiv.symm
      let monicDegLE := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N + 1))).image
          Subtype.val).filter Polynomial.Monic
      (if f = 0 then (0 : ℤ) else (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) =
        ∑ D ∈ monicDegLE, if D ^ 2 ∣ f then
          UniqueFactorizationMonoid.moebius (Polynomial.divByMonic f (D ^ 2)) else 0) := by
  classical
  intro f hf N hN
  dsimp only
  have hF : f ≠ 0 := hf.ne_zero
  have memM : ∀ {D : (ZMod 2)[X]},
      D ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N + 1))).image
        Subtype.val).filter Polynomial.Monic ↔ D.Monic ∧ D.natDegree ≤ N := by
    intro D
    constructor
    · intro h
      obtain ⟨himg, hmon⟩ := Finset.mem_filter.mp h
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨hmon, ?_⟩
      have hP := P.2
      rw [Polynomial.mem_degreeLT] at hP
      by_cases h0 : (↑P : (ZMod 2)[X]) = 0
      · rw [h0, natDegree_zero]; omega
      · have hlt : (↑P : (ZMod 2)[X]).natDegree < N + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
        omega
    · rintro ⟨hmon, hdeg⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨D, ?_⟩, Finset.mem_univ _, rfl⟩, hmon⟩
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.natDegree_lt_iff_degree_lt hmon.ne_zero).mp (by omega)
  have hset : ((Char2Chowla.Part26.squareDivisorRoots f).filter (fun D => D.natDegree ≤ N))
      = (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N + 1))).image
          Subtype.val).filter Polynomial.Monic).filter (fun D => D ^ 2 ∣ f) := by
    ext D
    rw [Finset.mem_filter, Finset.mem_filter,
      Char2Chowla.Part26.mem_squareDivisorRoots hF, memM]
    tauto
  have hfrob : (Char2Chowla.Part26.frobeniusSquareRoot f).natDegree ≤ N := by
    have hdvd : (Char2Chowla.Part26.frobeniusSquareRoot f) ^ 2 ∣ f :=
      (Char2Chowla.Part26.square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl
    have hle := natDegree_le_of_dvd hdvd hF
    rw [natDegree_pow] at hle
    omega
  have hcut := Char2Chowla.Part26.sum_mu_squareDivisors_cutoff hF N
  rw [if_pos hfrob] at hcut
  have hlam : Char2Chowla.Part26.lambdaZMod2 f =
      (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card := by
    simp only [Char2Chowla.Part26.lambdaZMod2, hF, if_false,
      UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]
  rw [if_neg hF, ← hlam, ← hcut, hset, Finset.sum_filter]
