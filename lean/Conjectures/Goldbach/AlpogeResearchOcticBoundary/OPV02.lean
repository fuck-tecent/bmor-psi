import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV01

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.MvPolynomialAeval -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module
namespace ackBoundThin

theorem sumLeOne_16 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.sum‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Multiset.mem_cons_self _ _)
    · exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem mvPolynomialCompAevalApplyEq {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] [CommRing S] [Algebra (PadicAlgCl p) S]
    (f : R →ₐ[PadicAlgCl p] S) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) :
    (mvPolynomialAeval_64 Φ x y).map (f : R →+* S) = mvPolynomialAeval_64 Φ (f x) (f y) := by
  have h := MvPolynomial.comp_aeval_apply (f := ![C x, C y, X]) (Polynomial.mapAlgHom f) Φ
  simp only [mvPolynomialAeval_64, Polynomial.map_sub, Polynomial.map_X]
  congr 1
  rw [← Polynomial.coe_mapAlgHom, h]
  refine congrArg (fun g => MvPolynomial.aeval g Φ) ?_
  funext i
  fin_cases i <;> simp

theorem mulLtOne_4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1Impl : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1Impl : d ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1) : a * b * c * d < 1 := by
  have hab : a * b ≤ 1 := by nlinarith
  have habc : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha hb]
  rcases h with h | h | h | h
  · calc a * b * c * d ≤ a * 1 * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * b * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * 1 * c * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * d := by gcongr
      _ < 1 := by simpa using h

theorem mulLtOne_23 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (ha1Impl : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1Impl : d ≤ 1) (he1 : e ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1 ∨ e < 1) : a * b * c * d * e < 1 := by
  rcases h with h | h | h | h | h
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inl h))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inl h)))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inr (Or.inl h))))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inr (Or.inr h))))
  · have h4 : a * b * c * d ≤ 1 := by nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc]
    calc a * b * c * d * e ≤ 1 * e := by gcongr
      _ < 1 := by simpa using h

theorem mvPolynomialEqPow_11 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p)
    (m : Fin 3 →₀ ℕ) (c : PadicAlgCl p) :
    MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] (MvPolynomial.monomial m c) =
      C (c * x ^ m 0 * y ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [C_mul, C_pow, mul_assoc]

theorem mvPolynomialStrictBound_2 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y t : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ht : ‖t‖ < 1) :
    ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).eval t‖ < 1 ∧
      ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).derivative.eval t‖ < 1 := by
  have hΦ := Φ.support_sum_monomial_coeff
  rw [← hΦ, map_sum]
  simp only [mvPolynomialEqPow_11, eval_finsetSum, derivative_sum, derivative_C_mul_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx.le
  have hynImpl : ∀ n : ℕ, ‖y ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy.le
  have subIff_4 : ∀ n : ℕ, ‖t ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
  have hxs : ∀ n : ℕ, n ≠ 0 → ‖x ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn
  have hysImpl : ∀ n : ℕ, n ≠ 0 → ‖y ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hn
  have htsImpl : ∀ n : ℕ, n ≠ 0 → ‖t ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hn
  have hN : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ ≤ 1 := fun n =>
    IsUltrametricDist.norm_natCast_le_one _ n
  have hm0 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 0 → m = 0 := fun m a b c => by
    ext i; fin_cases i <;> simp [a, b, c]
  have hm1 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 1 → m = Finsupp.single 2 1 :=
    fun m a b c => by ext i; fin_cases i <;> simp [a, b, c]
  constructor
  · refine sumLtOne_12 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul]
    refine mulLtOne_4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (hint m) (hxn _) (hynImpl _) (subIff_4 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases b0Impl : m 1 = 0
      · by_cases c0 : m 2 = 0
        · left; rw [hm0 m a0 b0Impl c0]; exact h0
        · exact Or.inr (Or.inr (Or.inr (htsImpl _ c0)))
      · exact Or.inr (Or.inr (Or.inl (hysImpl _ b0Impl)))
    · exact Or.inr (Or.inl (hxs _ a0))
  · refine sumLtOne_12 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    refine mulLtOne_23 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hint m) (hxn _) (hynImpl _) (hN _) (subIff_4 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases b0Impl : m 1 = 0
      · by_cases c0 : m 2 = 0
        · right; right; right; left; simp [c0]
        · by_cases c1 : m 2 = 1
          · left; rw [hm1 m a0 b0Impl c1]; exact h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (htsImpl _ (by omega)))))
      · exact Or.inr (Or.inr (Or.inl (hysImpl _ b0Impl)))
    · exact Or.inr (Or.inl (hxs _ a0))

theorem evalEqDerivative_11 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (mvPolynomialAeval_64 Φ x y).eval t = 0 ∧
      (mvPolynomialAeval_64 Φ x y).derivative.eval t ≠ 0 := by
  set Ψ := MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ with hΨ
  have hg : mvPolynomialAeval_64 Φ x y = X - Ψ := rfl
  have hderImpl : ∀ t : PadicAlgCl p, ‖t‖ < 1 → (mvPolynomialAeval_64 Φ x y).derivative.eval t ≠ 0 := by
    intro t ht h
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one, sub_eq_zero] at h
    have := (mvPolynomialStrictBound_2 hint h0 h1 hx hy ht).2
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  suffices ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (mvPolynomialAeval_64 Φ x y).eval t = 0 from
    let ⟨t, ht, h⟩ := this; ⟨t, ht, h, hderImpl t ht⟩
  have hz := mvPolynomialStrictBound_2 hint h0 h1 hx hy (t := 0) (by simp)
  by_cases hg0 : (mvPolynomialAeval_64 Φ x y).eval 0 = 0
  · exact ⟨0, by simp, hg0⟩
  by_contra hno
  push Not at hno
  have hs := (IsAlgClosed.splits (mvPolynomialAeval_64 Φ x y)).eval_derivative_eq_eval_mul_sum hg0
  have hsum : ‖((mvPolynomialAeval_64 Φ x y).roots.map fun r => 1 / (0 - r)).sum‖ ≤ 1 := by
    refine sumLeOne_16 _ fun w hw => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    have hr1 : 1 ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      exact hno r hlt (Polynomial.mem_roots'.mp hr).2
    rw [norm_div, norm_one, zero_sub, norm_neg]
    exact div_le_one_of_le₀ hr1 (norm_nonneg _)
  have hvalImpl : ‖(mvPolynomialAeval_64 Φ x y).eval 0‖ < 1 := by
    rw [hg, eval_sub, eval_X, zero_sub, norm_neg]; exact hz.1
  have hd : ‖(mvPolynomialAeval_64 Φ x y).derivative.eval 0‖ < 1 := by
    rw [hs, norm_mul]
    calc _ ≤ ‖(mvPolynomialAeval_64 Φ x y).eval 0‖ * 1 := by gcongr
      _ < 1 := by simpa using hvalImpl
  have h1Impl : (1 : PadicAlgCl p) = (mvPolynomialAeval_64 Φ x y).derivative.eval 0 +
      Ψ.derivative.eval 0 := by
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one]; ring
  have := IsUltrametricDist.norm_add_le_max ((mvPolynomialAeval_64 Φ x y).derivative.eval 0)
    (Ψ.derivative.eval 0)
  rw [← h1Impl, norm_one] at this
  exact absurd this (not_le.mpr (max_lt hd hz.2))



def powerSeries_44 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K) :
    ℕ → PowerSeries K
  | 0 => 0
  | n + 1 => powerSeries_44 G x e n - e * G.eval (x + powerSeries_44 G x e n)

theorem powerSeriesDvdEval {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e y : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (hy : PowerSeries.X ∣ y) (n : ℕ)
    (hq : PowerSeries.X ^ (n + 1) ∣ G.eval (x + y)) :
    PowerSeries.X ^ (n + 2) ∣ G.eval (x + (y - e * G.eval (x + y))) := by
  obtain ⟨k, hk⟩ := binomExpansion G (x + y) (-(e * G.eval (x + y)))
  have h1 : x + (y - e * G.eval (x + y)) = x + y + -(e * G.eval (x + y)) := by ring
  rw [h1, hk]
  have h2 : G.eval (x + y) + G.derivative.eval (x + y) * -(e * G.eval (x + y)) +
      k * (-(e * G.eval (x + y))) ^ 2 =
      e * (G.eval (x + y) * (G.derivative.eval x - G.derivative.eval (x + y))) +
      k * (-(e * G.eval (x + y))) ^ 2 := by
    linear_combination (-(G.eval (x + y))) * he
  rw [h2]
  have hd : PowerSeries.X ∣ G.derivative.eval x - G.derivative.eval (x + y) := by
    refine dvd_trans ?_ (sub_dvd_eval_sub x (x + y) G.derivative)
    have : x - (x + y) = -y := by ring
    rw [this]
    exact (dvd_neg).mpr hy
  refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
  · rw [pow_succ]
    exact mul_dvd_mul hq hd
  · have h3 : PowerSeries.X ^ (n + 1) ∣ -(e * G.eval (x + y)) :=
      (dvd_neg).mpr (dvd_mul_of_dvd_right hq _)
    have h4 := pow_dvd_pow_of_dvd h3 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by omega)) h4

theorem powerSeriesDivisibility_2 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x) (n : ℕ) :
    PowerSeries.X ∣ powerSeries_44 G x e n ∧
      PowerSeries.X ^ (n + 1) ∣ G.eval (x + powerSeries_44 G x e n) := by
  induction n with
  | zero => simpa [powerSeries_44] using h0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [powerSeries_44]
      refine dvd_sub ih.1 (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) ih.2) _)
    · simp only [powerSeries_44]
      exact powerSeriesDvdEval G x e _ he ih.1 n ih.2

theorem powerSeriesDivisibility_3 {K : Type} [Field K] (G : (PowerSeries K)[X])
    (x e : PowerSeries K) (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x)
    (i j : ℕ) (hij : i ≤ j) :
    PowerSeries.X ^ (i + 1) ∣ powerSeries_44 G x e j - powerSeries_44 G x e i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 : powerSeries_44 G x e (j + 1) - powerSeries_44 G x e i =
        -(e * G.eval (x + powerSeries_44 G x e j)) +
        (powerSeries_44 G x e j - powerSeries_44 G x e i) := by
      simp only [powerSeries_44]; ring
    rw [h1]
    refine dvd_add ((dvd_neg).mpr (dvd_mul_of_dvd_right ?_ _)) ih
    exact dvd_trans (pow_dvd_pow _ (by omega)) (powerSeriesDivisibility_2 G x e he h0 j).2

theorem valueEqZero_1210 {K : Type} [Field K] (φ : PowerSeries K)
    (h : ∀ n, PowerSeries.X ^ n ∣ φ) : φ = 0 := by
  ext m
  have := PowerSeries.X_pow_dvd_iff.mp (h (m + 1)) m (by omega)
  simpa using this

theorem powerSeriesEqEval_3 {K : Type} [Field K] {G : (PowerSeries K)[X]} {t : K}
    (h0 : (G.map PowerSeries.constantCoeff).eval t = 0)
    (h1 : (G.map PowerSeries.constantCoeff).derivative.eval t ≠ 0) :
    ∃ s : PowerSeries K, PowerSeries.constantCoeff s = t ∧ G.eval s = 0 := by
  have logHeightLeFinrank : ∀ (H : (PowerSeries K)[X]) (y : PowerSeries K),
      PowerSeries.constantCoeff (H.eval y) = (H.map PowerSeries.constantCoeff).eval
        (PowerSeries.constantCoeff y) := by
    intro H y
    rw [eval_map, eval₂_at_apply]
  set x : PowerSeries K := PowerSeries.C t with hx
  have hxc : PowerSeries.constantCoeff x = t := by simp [hx]
  set d := G.derivative.eval x with hd
  have hdc : PowerSeries.constantCoeff d ≠ 0 := by
    rw [hd, logHeightLeFinrank, hxc, ← derivative_map]
    exact h1
  have he : d⁻¹ * G.derivative.eval x = 1 := PowerSeries.inv_mul_cancel d hdc
  have hG0Impl : PowerSeries.X ∣ G.eval x := by
    rw [PowerSeries.X_dvd_iff, logHeightLeFinrank, hxc]
    exact h0
  set Y := powerSeries_44 G x d⁻¹ with hY
  let s' : PowerSeries K := PowerSeries.mk fun m => PowerSeries.coeff m (Y (m + 1))
  have hs' : ∀ n, PowerSeries.X ^ n ∣ s' - Y n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hc := powerSeriesDivisibility_3 G x d⁻¹ he hG0Impl (m + 1) n (by omega)
    rw [PowerSeries.X_pow_dvd_iff] at hc
    have := hc m (by omega)
    simp only [map_sub, s', PowerSeries.coeff_mk] at this ⊢
    rw [← hY] at this
    linear_combination -this
  have hFinitePlaceIdentity_2 : PowerSeries.constantCoeff s' = 0 := by
    have h := (powerSeriesDivisibility_2 G x d⁻¹ he hG0Impl 1).1
    rw [PowerSeries.X_dvd_iff] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h
  refine ⟨x + s', by rw [map_add, hxc, hFinitePlaceIdentity_2, add_zero], ?_⟩
  apply valueEqZero_1210
  intro n
  have h2 : G.eval (x + s') = (G.eval (x + s') - G.eval (x + Y n)) + G.eval (x + Y n) := by ring
  rw [h2]
  refine dvd_add (dvd_trans ?_ (sub_dvd_eval_sub _ _ G)) ?_
  · have : x + s' - (x + Y n) = s' - Y n := by ring
    rw [this]
    exact hs' n
  · exact dvd_trans (pow_dvd_pow _ (by omega)) (powerSeriesDivisibility_2 G x d⁻¹ he hG0Impl n).2


theorem mvPolynomialIdentity_647 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y w : R) :
    (MvPolynomial.aeval ![C x, C y, X] Φ).eval w = MvPolynomial.aeval ![x, y, w] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C k => simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp

theorem existsPadicAlgCl_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {L : Type} [Field L] [Algebra (PadicAlgCl p) L] {x s : L}
    (hx : Transcendental (PadicAlgCl p) x)
    (hNeInProof : mvPolynomialAeval_64 Φ x (algebraMap (PadicAlgCl p) L c / x) ≠ 0)
    (hs : (mvPolynomialAeval_64 Φ x (algebraMap (PadicAlgCl p) L c / x)).eval s = 0) :
    ∃ σ : F →ₐ[PadicAlgCl p] L, σ z = x ∧ σ η = s := by
  let E := (PadicAlgCl p)⟮z⟯
  let ψ : E →ₐ[PadicAlgCl p] L := (((PadicAlgCl p)⟮x⟯.val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom).comp
    (RatFunc.algEquivOfTranscendental z hE.free).symm.toAlgHom)
  let hEMembership_4 : E := AdjoinSimple.gen _ z
  have hψ : ψ hEMembership_4 = x := by
    show ((RatFunc.algEquivOfTranscendental x hx)
      ((RatFunc.algEquivOfTranscendental z hE.free).symm (AdjoinSimple.gen _ z)) : L) = x
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  let submoduleZMod : E[X] := mvPolynomialAeval_64 Φ hEMembership_4 (algebraMap _ E c / hEMembership_4)
  have hF : submoduleZMod.map (algebraMap E F) = mvPolynomialAeval_64 Φ z (algebraMap _ F c / z) := by
    have h := mvPolynomialCompAevalApplyEq E.val Φ hEMembership_4 (algebraMap _ E c / hEMembership_4)
    refine h.trans ?_
    simp [hEMembership_4, map_div₀]
  have hL : submoduleZMod.map (ψ : E →+* L) = mvPolynomialAeval_64 Φ x (algebraMap _ L c / x) := by
    rw [mvPolynomialCompAevalApplyEq]
    simp [map_div₀, hψ]
  have hAevalEqScaleRootsAevalEqZero : submoduleZMod ≠ 0 := by
    intro h; apply hNeInProof; rw [← hL, h, Polynomial.map_zero]
  have oneLeExpExp : aeval η submoduleZMod = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hF, mvPolynomialAeval_64, eval_sub, eval_X,
      mvPolynomialIdentity_647, ← hE.root, sub_self]
  have hint : IsIntegral E η := (isAlgebraic_iff_isIntegral).mp ⟨submoduleZMod, hAevalEqScaleRootsAevalEqZero, oneLeExpExp⟩
  have htop : E⟮η⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := PadicAlgCl p),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact hE.gen
  have hdegImpl : (minpoly E η).natDegree = submoduleZMod.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', ← hE.least,
      ← Polynomial.natDegree_map (f := algebraMap E F) (p := submoduleZMod), hF]
    rfl
  obtain ⟨q, hq⟩ := minpoly.dvd E η oneLeExpExp
  have hm0 : minpoly E η ≠ 0 := minpoly.ne_zero hint
  have hq0Impl : q ≠ 0 := by rintro rfl; exact hAevalEqScaleRootsAevalEqZero (by rw [hq, mul_zero])
  have hNatDegreeStrictBound : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hm0 hq0Impl] at this
    omega
  let _ : Algebra E L := ψ.toRingHom.toAlgebra
  have hmem : s ∈ (minpoly E η).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨hm0, ?_⟩
    have h1 := hs
    rw [← hL, hq, Polynomial.eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C] at h1
    have hk : (ψ : E →+* L) (q.coeff 0) ≠ 0 := by
      rw [octic_map_nonzero]
      intro h0; apply hq0Impl
      rw [Polynomial.eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp h1).resolve_right hk
  let σ' : E⟮η⟯ →ₐ[E] L := (algHomAdjoinIntegralEquiv E hint).symm ⟨s, hmem⟩
  let intermediateFieldEquivOfEq : F →ₐ[E] L := σ'.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom)
  have matrixZMod_47 : ∀ g : E, intermediateFieldEquivOfEq (algebraMap E F g) = ψ g := fun g => intermediateFieldEquivOfEq.commutes g
  refine ⟨{ intermediateFieldEquivOfEq.toRingHom with commutes' := fun k => ?_ }, ?_, ?_⟩
  · change intermediateFieldEquivOfEq (algebraMap _ F k) = _
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) E F, matrixZMod_47]
    exact ψ.commutes k
  · change intermediateFieldEquivOfEq z = x
    rw [← hψ, ← matrixZMod_47]
    rfl
  · change intermediateFieldEquivOfEq η = s
    have : ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
        (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom) η =
      AdjoinSimple.gen E η := rfl
    simp only [intermediateFieldEquivOfEq, AlgHom.comp_apply] at this ⊢
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen E hint ⟨s, hmem⟩



def multiplicativeInProof_10 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem multiplicativeIdentity_10 (n : Multiplicative ℤ) :
    multiplicativeInProof_10 n = Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n)) := rfl

theorem strictMonoMultiplicative : StrictMono multiplicativeInProof_10 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) <
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

def withZeroMultiplicative_4 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' multiplicativeInProof_10

theorem monotoneInProof_58 : Monotone withZeroMultiplicative_4 :=
  WithZero.map'_mono strictMonoMultiplicative.monotone

theorem strictMonoInProof_7 : StrictMono withZeroMultiplicative_4 :=
  WithZero.map'_strictMono strictMonoMultiplicative

theorem valueEqZero_1074 (x : WithZero (Multiplicative ℤ)) : logLeNatAbs (withZeroMultiplicative_4 x) = 0 := by
  induction x using WithZero.expRecOn with
  | zero => simp [logLeNatAbs]
  | exp n =>
    simp [logLeNatAbs, withZeroMultiplicative_4, WithZero.exp, multiplicativeIdentity_10]

theorem primrecSuccIdentity_130 (n : ℤ) : primrecSucc (withZeroMultiplicative_4 (WithZero.exp n)) = -n := by
  simp [primrecSucc, withZeroMultiplicative_4, WithZero.exp, multiplicativeIdentity_10]

theorem existsValuation_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (σ : F →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p))
    (hz : σ z = algebraMap _ _ a +
      ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)))
    (s : PowerSeries (PadicAlgCl p)) (hs : PowerSeries.constantCoeff s = t)
    (hη : σ η = (s : LaurentSeries (PadicAlgCl p))) :
    ∃ u : Valuation F Γ, PlacePadicAlgClCondition z η a u := by
  let v : Valuation (LaurentSeries (PadicAlgCl p)) (WithZero (Multiplicative ℤ)) := Valued.v
  let u : Valuation F Γ := (v.map ⟨withZeroMultiplicative_4, monotoneInProof_58⟩).comap (σ : F →+* _)
  have hu : ∀ g, u g = withZeroMultiplicative_4 (v (σ g)) := fun g => rfl
  have hconst : ∀ c : PadicAlgCl p,
      algebraMap (PadicAlgCl p) (LaurentSeries (PadicAlgCl p)) c =
        ((PowerSeries.C c : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) := by
    intro c
    rfl
  have hle1 : ∀ f : PowerSeries (PadicAlgCl p), v (f : LaurentSeries (PadicAlgCl p)) ≤ 1 := by
    intro f
    have := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero (PadicAlgCl p) (d := 0) f).mpr
      (fun n hn => absurd hn (Nat.not_lt_zero n))
    simpa using this
  refine ⟨u, ⟨⟨fun g => ?_, fun c => ?_⟩, ?_, t, ht, ?_⟩⟩
  · rw [hu]; exact valueEqZero_1074 _
  · rw [hu, AlgHom.commutes]
    by_cases hc : c = 0
    · subst hc; simp [primrecSucc]
    · have h1 : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) = 1 := by
        have ha := hle1 (PowerSeries.C c)
        have hb := hle1 (PowerSeries.C c⁻¹)
        rw [← hconst] at ha hb
        have hm : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) *
            v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        exact le_antisymm ha (by
          by_contra hlt'
          have hlt := not_le.mp hlt'
          have := mul_lt_one_of_lt_of_le hlt hb
          rw [hm] at this
          exact lt_irrefl _ this)
      rw [h1, ← WithZero.exp_zero, primrecSuccIdentity_130]
      simp
  · rw [hu, map_sub, hz, AlgHom.commutes, add_sub_cancel_left]
    have : v ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) =
        WithZero.exp (-1) := by
      simpa using LaurentSeries.valuation_X_pow (PadicAlgCl p) 1
    rw [this, primrecSuccIdentity_130]
    simp
  · rw [hu, map_sub, hη, AlgHom.commutes, hconst, ← map_sub]
    have hvImpl : v (((s - PowerSeries.C t : PowerSeries (PadicAlgCl p)) :
        LaurentSeries (PadicAlgCl p))) ≤ WithZero.exp (-(1 : ℕ) : ℤ) := by
      rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      obtain rfl : n = 0 := by omega
      simp [hs]
    calc withZeroMultiplicative_4 (v _) ≤ withZeroMultiplicative_4 (WithZero.exp (-(1 : ℕ) : ℤ)) :=
          monotoneInProof_58 hvImpl
      _ < withZeroMultiplicative_4 1 := strictMonoInProof_7 (by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
      _ = 1 := map_one _


theorem transcendentalPadicAlgCl_2 {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) :
    Transcendental (PadicAlgCl p)
      (((PowerSeries.C a + PowerSeries.X : PowerSeries (PadicAlgCl p))) :
        LaurentSeries (PadicAlgCl p)) := by
  rw [transcendental_iff_injective]
  let φ : (PadicAlgCl p)[X] →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    ({ HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl } :
      PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p)).comp
      (Polynomial.coeToPowerSeries.algHom (PadicAlgCl p))
  have key : ∀ P : (PadicAlgCl p)[X], aeval (((PowerSeries.C a + PowerSeries.X :
      PowerSeries (PadicAlgCl p))) : LaurentSeries (PadicAlgCl p)) P = φ (P.comp (X + C a)) := by
    intro P
    rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [φ, add_comm]
  intro P Q h
  rw [key, key] at h
  have h2 : P.comp (X + C a) = Q.comp (X + C a) :=
    Polynomial.coe_injective (PadicAlgCl p) (HahnSeries.ofPowerSeries_injective h)
  have h3 := congrArg (fun R : (PadicAlgCl p)[X] => R.comp (X - C a)) h2
  simpa [Polynomial.comp_assoc] using h3

theorem existsValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) : ∃ u : Valuation F Γ, PlacePadicAlgClCondition z η a u := by
  obtain ⟨ha1Impl, hca⟩ := ha
  have hy : ‖c / a‖ < 1 := by
    rcases hca with rfl | hlt
    · simp
    · have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) hlt
      rw [norm_div, div_lt_one ha0]
      exact hlt
  obtain ⟨t, ht, hgt, hdt⟩ := evalEqDerivative_11 hE.int hE.zero hE.one ha1Impl hy
  let A : PowerSeries (PadicAlgCl p) := PowerSeries.C a + PowerSeries.X
  let B : PowerSeries (PadicAlgCl p) := PowerSeries.C c * A⁻¹
  let G := mvPolynomialAeval_64 Φ A B
  have hA0Impl : PowerSeries.constantCoeff A = a := by simp [A]
  let κ : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] PadicAlgCl p :=
    { PowerSeries.constantCoeff with commutes' := fun k => by simp }
  have hG : G.map PowerSeries.constantCoeff = mvPolynomialAeval_64 Φ a (c / a) := by
    refine (mvPolynomialCompAevalApplyEq κ Φ A B).trans ?_
    congr 1
    change PowerSeries.constantCoeff (PowerSeries.C c * A⁻¹) = c / a
    rw [map_mul, PowerSeries.constantCoeff_inv, hA0Impl, PowerSeries.constantCoeff_C, div_eq_mul_inv]
  obtain ⟨s, hs0, hsG⟩ := powerSeriesEqEval_3 (G := G) (t := t) (by rw [hG]; exact hgt)
    (by rw [hG]; exact hdt)
  let ι' : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    { HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl }
  have hAlgebraMapIdentity_8 : ι' B = algebraMap _ _ c / ι' A := by
    rcases hca with rfl | hlt
    · simp [B]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg c))
      have hIntegrableGtMul_2 : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0Impl]; exact ha0)
      have hIsLocalizationIdentity : ι' A ≠ 0 := by
        intro h0
        have h1 := congrArg ι' hIntegrableGtMul_2
        rw [map_mul, h0, zero_mul, map_one] at h1
        exact zero_ne_one h1
      rw [eq_div_iff hIsLocalizationIdentity, show B = PowerSeries.C c * A⁻¹ from rfl, map_mul, mul_assoc, ← map_mul,
        mul_comm A⁻¹, hIntegrableGtMul_2, map_one, mul_one]
      rfl
  have logMax_19 : G.map (ι' : PowerSeries (PadicAlgCl p) →+* _) =
      mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A) := by
    rw [mvPolynomialCompAevalApplyEq, hAlgebraMapIdentity_8]
  have hsL : (mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A)).eval (ι' s) = 0 := by
    rw [← logMax_19, Polynomial.eval_map]
    change Polynomial.eval₂ (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p))
      ((ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) s) G = 0
    rw [Polynomial.eval₂_at_apply, hsG, map_zero]
  have hNeInProof : mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A) ≠ 0 := by
    rw [← logMax_19]
    intro h0
    apply hdt
    have hinj : Function.Injective
        (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) :=
      HahnSeries.ofPowerSeries_injective
    have hG0Impl : G = 0 := Polynomial.map_injective _ hinj (by rw [h0, Polynomial.map_zero])
    rw [← hG, hG0Impl]
    simp
  obtain ⟨σ, hAlgebraMapIdentity_11, hMulIdentity_22⟩ := existsPadicAlgCl_2 hE (transcendentalPadicAlgCl_2 a) hNeInProof hsL
  refine existsValuation_3 ht σ ?_ s hs0 hMulIdentity_22
  rw [hAlgebraMapIdentity_11]
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C a + PowerSeries.X) = _
  rw [map_add]
  rfl

theorem oneIdentity_216 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, dite_eq_right h0, WithZero.unzero_coe] at hl ho
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  have : Multiplicative.toAdd g = toLex (0, 0) := by
    rw [← toLex_ofLex (Multiplicative.toAdd g)]; congr 1; ext <;> simp [hl, h2]
  have : g = 1 := by
    rw [← ofAdd_toAdd g, this]; rfl
  rw [this]; rfl

theorem multiplicativeIdentity_26 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, dite_eq_right h0, WithZero.unzero_coe] at hl ⊢
  congr 1
  rw [← ofAdd_toAdd g]
  congr 1
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  simp [← hl]

theorem multiplicativeIff_7 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem multiplicativeIdentity_37 (a : ℤ) (N : ℕ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ^ N =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), N * a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction N with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, ← WithZero.coe_mul, ← ofAdd_add]
    congr 2
    push_cast
    rw [add_mul, one_mul, ← toLex_add, Prod.mk_add_mk, add_zero]

theorem oneStrictBound_117 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 1) : γ < 1 := by
  have h0 : γ ≠ 0 := by rintro rfl; simp [primrecSucc] at ho
  rw [multiplicativeIdentity_26 h0 hl, ho]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, multiplicativeIff_7]
  norm_num

theorem powStrictBound_89 {γ δ : Γ} (hγ : logLeNatAbs γ = 0) (hδ : logLeNatAbs δ = 0) (hValueNonneg : δ ≠ 0) (h1 : γ < 1) :
    ∃ N : ℕ, γ ^ N < δ := by
  by_cases hValueNonneg_24 : γ = 0
  · exact ⟨1, by rw [hValueNonneg_24, pow_one]; exact zero_lt_iff.mpr hValueNonneg⟩
  rw [multiplicativeIdentity_26 hValueNonneg_24 hγ] at h1 ⊢
  rw [multiplicativeIdentity_26 hValueNonneg hδ]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, multiplicativeIff_7] at h1
  refine ⟨(primrecSucc δ).natAbs + 1, ?_⟩
  rw [multiplicativeIdentity_37, multiplicativeIff_7]
  push_cast
  have hk : 1 ≤ primrecSucc γ := by omega
  have h3 := abs_nonneg (primrecSucc δ)
  have h4 := le_abs_self (primrecSucc δ)
  nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (sub_nonneg.mpr hk)]

theorem mvPolynomialBound_45 {σ R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : σ → L) (hX : ∀ i, v (X i) ≤ 1)
    (hY : ∀ i, v (Y i) ≤ 1) (ε : Γ₀) (h : ∀ i, v (X i - Y i) ≤ ε) (P : MvPolynomial σ R) :
    v (MvPolynomial.aeval X P) ≤ 1 ∧ v (MvPolynomial.aeval Y P) ≤ 1 ∧
      v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C s => simp only [MvPolynomial.aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 (hX i)
    · simpa using mul_le_mul' hP.2.1 (hY i)
    · have e : MvPolynomial.aeval X P * X i - MvPolynomial.aeval Y P * Y i =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) * X i +
            MvPolynomial.aeval Y P * (X i - Y i) := by ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' hP.2.2 (hX i)
      · simpa using mul_le_mul' hP.2.1 (h i)

theorem aevalBound_14 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : R[X]) : v (aeval x P) ≤ 1 ∧ v (aeval y P) ≤ 1 ∧ v (aeval x P - aeval y P) ≤ v (x - y) := by
  induction P using Polynomial.induction_on with
  | C s => simp only [aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | monomial n s hP =>
    have e : ∀ u : L, aeval u (C s * X ^ (n + 1)) = aeval u (C s * X ^ n) * u := by
      intro u; simp [pow_succ, mul_assoc]
    rw [e x, e y]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 hx
    · simpa using mul_le_mul' hP.2.1 hy
    · have e2 : aeval x (C s * X ^ n) * x - aeval y (C s * X ^ n) * y =
          (aeval x (C s * X ^ n) - aeval y (C s * X ^ n)) * x +
            aeval y (C s * X ^ n) * (x - y) := by
        ring
      rw [e2]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' hP.2.2 hx).trans (by rw [mul_one])
      · exact (mul_le_mul' hP.2.1 le_rfl).trans (by rw [one_mul])

theorem mvPolynomialEqAlgebraMap_40 {σ R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (Z : σ → R)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => algebraMap R L (Z i)) P =
      algebraMap R L (MvPolynomial.eval Z P) := by
  have := MvPolynomial.aeval_algebraMap_apply L Z P
  simpa [Function.comp_def, MvPolynomial.coe_aeval_eq_eval] using this

theorem mvPolynomialLeMul_5 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : Fin 3 → L) (Z : Fin 3 → R)
    (hX : ∀ i, v (X i) ≤ 1) (hY : ∀ i, v (Y i) ≤ 1) (hXY : ∀ i, i ≠ 2 → X i = Y i) (ε : Γ₀)
    (hXZ : ∀ i, v (X i - algebraMap R L (Z i)) ≤ ε) (algebraMapInProof_154 : ∀ i, v (Y i - algebraMap R L (Z i)) ≤ ε)
    (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
      (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) ≤
      v (X 2 - Y 2) * ε := by
  have hZImpl : ∀ i, v (algebraMap R L (Z i)) ≤ 1 := fun i => hR _
  induction P using MvPolynomial.induction_on with
  | C s => simp
  | add P Q hP hQ =>
    have e : MvPolynomial.aeval X (P + Q) - MvPolynomial.aeval Y (P + Q) -
        (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P + Q))) =
        (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) +
        (MvPolynomial.aeval X Q - MvPolynomial.aeval Y Q -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 Q))) := by
      simp only [map_add]; ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j hP =>
    have hPY := (mvPolynomialBound_45 v hR Y (fun i => algebraMap R L (Z i)) hY hZImpl ε algebraMapInProof_154 P).2.2
    rw [mvPolynomialEqAlgebraMap_40] at hPY
    have hp' := hR (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))
    rcases eq_or_ne j 2 with rfl | hj
    · have e : MvPolynomial.aeval X (P * MvPolynomial.X 2) -
          MvPolynomial.aeval Y (P * MvPolynomial.X 2) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X 2 +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X 2 - algebraMap R L (Z 2)) +
          (X 2 - Y 2) * (MvPolynomial.aeval Y P - algebraMap R L (MvPolynomial.eval Z P)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_one]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_) <;>
        simp only [map_mul]
      · exact (mul_le_mul' hP (hX 2)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ 2)).trans (by rw [mul_one])
      · exact mul_le_mul' le_rfl hPY
    · have hEvalAddMonoidHomIdentity := hXY j hj
      have e : MvPolynomial.aeval X (P * MvPolynomial.X j) -
          MvPolynomial.aeval Y (P * MvPolynomial.X j) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X j))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X j +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X j - algebraMap R L (Z j)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, smul_eq_mul,
          map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, mul_zero, zero_add]
        rw [← hEvalAddMonoidHomIdentity]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> simp only [map_mul]
      · exact (mul_le_mul' hP (hX j)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ j)).trans (by rw [mul_one])

theorem mvPolynomialBound_51 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X : Fin 3 → L) (ε : Γ₀) (hε : ε ≤ 1)
    (hX : ∀ i, v (X i) ≤ ε) (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) -
      algebraMap R L (P.coeff (Finsupp.single 2 1))) ≤ ε := by
  have hX1 : ∀ i, v (X i) ≤ 1 := fun i => (hX i).trans hε
  induction P using MvPolynomial.induction_on with
  | C s =>
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j _ =>
    have hd := (mvPolynomialBound_45 v hR X X hX1 hX1 1 (fun _ => by simp) (MvPolynomial.pderiv 2 P)).1
    rw [MvPolynomial.coeff_mul_X']
    rcases eq_or_ne j 2 with rfl | hj
    · have h0 := (mvPolynomialBound_45 v hR X 0 hX1 (fun _ => by simp) ε
        (fun i => by simpa using hX i) P).2.2
      rw [MvPolynomial.aeval_zero] at h0
      have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2)) -
          algebraMap R L (if (2 : Fin 3) ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single 2 1) else 0) =
          (MvPolynomial.aeval X P - algebraMap R L (MvPolynomial.constantCoeff P)) +
            X 2 * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.constantCoeff_eq]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le h0 ?_)
      rw [map_mul]
      exact (mul_le_mul' (hX 2) hd).trans (by rw [mul_one])
    · have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X j)) -
          algebraMap R L (if j ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single j 1) else 0) =
            X j * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by


        simp [Derivation.leibniz, MvPolynomial.pderiv_X, hj]
      rw [e, map_mul]
      exact (mul_le_mul' (hX j) hd).trans (by rw [mul_one])

theorem subLeAlgebraMap {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (Φ : MvPolynomial (Fin 3) K) (z w η : F) (a b t : K) (hz : v z ≤ 1) (hw : v w ≤ 1)
    (hwb : v (w - algebraMap K F b) ≤ v (z - algebraMap K F a))
    (hε : v (z - algebraMap K F a) < 1)
    (hη : η = MvPolynomial.aeval ![z, w, η] Φ) (ht : t = MvPolynomial.eval ![a, b, t] Φ)
    (hd : 1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) ≠ 0)
    (algebraMapInProof_172 : v (η - algebraMap K F t) < 1) (x : ℕ → F) (hx0 : x 0 = algebraMap K F t)
    (hxs : ∀ k, x (k + 1) = x k - (x k - MvPolynomial.aeval ![z, w, x k] Φ) /
      algebraMap K F (1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) :
    ∀ N : ℕ, v (η - x N) ≤ v (z - algebraMap K F a) ^ (N + 1) := by
  obtain ⟨ε, univErase_21⟩ : ∃ ε, ε = v (z - algebraMap K F a) := ⟨_, rfl⟩
  rw [← univErase_21] at hwb hε ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) := ⟨_, rfl⟩
  rw [← hq] at hd hxs
  have hD : v (algebraMap K F (1 - q)) = 1 := hK1 _ hd
  have hD0 : algebraMap K F (1 - q) ≠ 0 := by
    intro h; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hD' : algebraMap K F (1 - q) = 1 - algebraMap K F q := by rw [map_sub, map_one]
  have hAckMembershipIdentity : v η ≤ 1 := by
    have : η = (η - algebraMap K F t) + algebraMap K F t := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le algebraMapInProof_172.le (hK t))
  have hAlgebraMapNeMapNeZero_3 := congrArg (algebraMap K F) ht
  have step1Impl : v (η - algebraMap K F t) ≤ ε := by
    obtain ⟨e, he⟩ : ∃ e, e = v (η - algebraMap K F t) := ⟨_, rfl⟩
    rw [← he] at algebraMapInProof_172 ⊢
    have hSubMemPow : max ε e < 1 := max_lt hε algebraMapInProof_172
    have h3 := mvPolynomialLeMul_5 v hK ![z, w, η] ![z, w, algebraMap K F t] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, hAckMembershipIdentity])
      (by intro i; fin_cases i <;> simp [hz, hw, hK])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) (max ε e)
      (by intro i; fin_cases i <;> simp [← univErase_21, ← he, hwb.trans (le_max_left _ _)])
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb.trans (le_max_left _ _)]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
      (η - algebraMap K F t) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤
        v (η - algebraMap K F t) * max ε e at h3
    rw [← hq, ← he] at h3
    have hl := (mvPolynomialBound_45 v hK ![z, w, algebraMap K F t]
      (fun i => algebraMap K F (![a, b, t] i))
      (by intro i; fin_cases i <;> simp [hz, hw, hK]) (fun i => hK _) ε
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb]) Φ).2.2
    rw [mvPolynomialEqAlgebraMap_40] at hl
    have key : (η - algebraMap K F t) * algebraMap K F (1 - q) =
        (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          (η - algebraMap K F t) * algebraMap K F q) +
        (MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          algebraMap K F (MvPolynomial.eval ![a, b, t] Φ)) := by
      rw [hD']; linear_combination hη - hAlgebraMapNeMapNeZero_3
    have hb : e ≤ max (e * max ε e) ε := by
      have := congrArg v key
      rw [map_mul, hD, mul_one] at this
      rw [← he] at this
      exact this.le.trans ((v.map_add _ _).trans (max_le_max h3 hl))
    by_contra hNeInProof
    push Not at hNeInProof
    have hpos : 0 < e := lt_of_le_of_lt zero_le hNeInProof
    rcases le_max_iff.mp hb with h | h
    · exact absurd h (not_le.mpr (mul_lt_of_lt_one_right hpos hSubMemPow))
    · exact absurd h (not_le.mpr hNeInProof)
  intro N
  induction N with
  | zero => rw [hx0, zero_add, pow_one]; exact step1Impl
  | succ k ih =>
    have hPowEqPowLeOfLeOne : ε ^ (k + 1) ≤ ε := pow_le_of_le_one zero_le hε.le (Nat.succ_ne_zero k)
    have hxk : v (x k - algebraMap K F t) ≤ ε := by
      have : x k - algebraMap K F t = -(η - x k) + (η - algebraMap K F t) := by ring
      rw [this]
      exact (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact ih.trans hPowEqPowLeOfLeOne) step1Impl)
    have hByIdentity_531 : v (x k) ≤ 1 := by
      have : x k = (x k - algebraMap K F t) + algebraMap K F t := by ring
      rw [this]; exact (v.map_add _ _).trans (max_le (hxk.trans hε.le) (hK t))
    have h3 := mvPolynomialLeMul_5 v hK ![z, w, η] ![z, w, x k] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, hAckMembershipIdentity])
      (by intro i; fin_cases i <;> simp [hz, hw, hByIdentity_531])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) ε
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb, step1Impl])
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb, hxk]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
      (η - x k) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤ v (η - x k) * ε at h3
    rw [← hq] at h3
    have e1 : (x k - MvPolynomial.aeval ![z, w, x k] Φ) / algebraMap K F (1 - q) *
        algebraMap K F (1 - q) = x k - MvPolynomial.aeval ![z, w, x k] Φ := div_mul_cancel₀ _ hD0
    have key : (η - x (k + 1)) * algebraMap K F (1 - q) =
        MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
          (η - x k) * algebraMap K F q := by
      rw [hxs k]
      linear_combination e1 + (η - x k) * hD' + hη
    have := congrArg v key
    rw [map_mul, hD, mul_one] at this
    rw [this, pow_succ]
    exact h3.trans (mul_le_mul' ih le_rfl)

theorem normedFieldEqNorm_2 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) :
    ((NormedField.valuation x : NNReal) : ℝ) = ‖x‖ := by
  rw [NormedField.valuation_apply, coe_nnNorm]

theorem existsMvPolynomialNormedField {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) :
    ∃ Ψ : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      MvPolynomial.map (algebraMap _ (PadicAlgCl p)) Ψ = Φ := by
  have : Φ ∈ Set.range (MvPolynomial.map (algebraMap
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro s hs
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hs
    refine ⟨⟨Φ.coeff m, ?_⟩, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, normedFieldEqNorm_2, NNReal.coe_one]
    exact hint m
  exact this

theorem mvPolynomialLtOne_10 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    ‖MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  have valuationLtOne_10 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one]; exact hx
  obtain ⟨Ψ, rfl⟩ := existsMvPolynomialNormedField Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  set ε := max (NormedField.valuation a) (max (NormedField.valuation b) (NormedField.valuation t))
  have hε : ε < 1 := max_lt (valuationLtOne_10 a ha) (max_lt (valuationLtOne_10 b hb) (valuationLtOne_10 t ht))
  have h := mvPolynomialBound_51 NormedField.valuation hR ![a, b, t] ε hε.le
    (by intro i; fin_cases i <;> simp [ε]) Ψ
  rw [MvPolynomial.coeff_map] at honeImpl
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have hc := valuationLtOne_10 _ honeImpl
  have : NormedField.valuation (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ)) < 1 := by
    have e : MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) =
        (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) -
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1))) +
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h.trans_lt hε) hc)
  rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one] at this
  exact this

theorem tIdentity_43 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t t' : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1)
    (h : t = MvPolynomial.eval ![a, b, t] Φ) (h' : t' = MvPolynomial.eval ![a, b, t'] Φ) :
    t = t' := by
  have valuationLtOne_10 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one]; exact hx
  have hq := valuationLtOne_10 _ (mvPolynomialLtOne_10 Φ hint honeImpl ha hb ht')
  obtain ⟨Ψ, rfl⟩ := existsMvPolynomialNormedField Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  have mem : ∀ x : PadicAlgCl p, ‖x‖ < 1 →
      x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := fun x hx =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (valuationLtOne_10 x hx).le
  have ev : ∀ (X : Fin 3 → PadicAlgCl p)
      (P : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring),
      MvPolynomial.eval X (MvPolynomial.map
      (algebraMap (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p)) P) =
      MvPolynomial.aeval X P := fun X P => by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [ev] at h h'
  rw [MvPolynomial.pderiv_map, ev] at hq
  let Z : Fin 3 → (NormedField.valuation (K := PadicAlgCl p)).valuationSubring :=
    ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩, ⟨t', mem t' ht'⟩]
  have hZImpl : (fun i => algebraMap _ (PadicAlgCl p) (Z i)) = ![a, b, t'] := by
    funext i; fin_cases i <;> rfl
  have hAlgebraicIndependentGt : ∀ i, algebraMap _ (PadicAlgCl p) (Z i) = ![a, b, t'] i := fun i => congrFun hZImpl i
  have hX : ∀ i, NormedField.valuation (![a, b, t] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuationLtOne_10 _ (by assumption)).le
  have hY : ∀ i, NormedField.valuation (![a, b, t'] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuationLtOne_10 _ (by assumption)).le
  have h3 := mvPolynomialLeMul_5 NormedField.valuation hR ![a, b, t] ![a, b, t'] Z hX hY
    (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi)
    (NormedField.valuation (t - t'))
    (by intro i; rw [hAlgebraicIndependentGt]; fin_cases i <;> simp)
    (by intro i; rw [hAlgebraicIndependentGt]; fin_cases i <;> simp) Ψ
  rw [← mvPolynomialEqAlgebraMap_40, hZImpl] at h3
  change NormedField.valuation (MvPolynomial.aeval ![a, b, t] Ψ - MvPolynomial.aeval ![a, b, t'] Ψ -
    (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) ≤
    NormedField.valuation (t - t') * NormedField.valuation (t - t') at h3
  rw [← h, ← h'] at h3
  have e : t - t' - (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ) =
      (t - t') * (1 - MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) := by ring
  rw [e, map_mul, Valuation.map_one_sub_of_lt _ hq, mul_one] at h3
  by_contra hNeInProof
  have hpos : 0 < NormedField.valuation (t - t') :=
    (Valuation.pos_iff _).mpr (sub_ne_zero.mpr hNeInProof)
  have hlt : NormedField.valuation (t - t') < 1 := by
    have : t - t' = t + (-t') := sub_eq_add_neg t t'
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (valuationLtOne_10 t ht) (by rw [Valuation.map_neg]; exact valuationLtOne_10 t' ht'))
  exact absurd h3 (not_le.mpr (mul_lt_of_lt_one_right hpos hlt))

theorem aevalEqAlgebraMap_54 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (z : F) (a : K) (hε : v (z - algebraMap K F a) < 1) (P : K[X]) (hP : P ≠ 0) :
    v (aeval z P) = v (z - algebraMap K F a) ^ P.rootMultiplicity a := by
  obtain ⟨Q, hQ, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hQa : Q.eval a ≠ 0 := fun h => hdvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap K F a) + algebraMap K F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  have hl := (aevalBound_14 v hK z (algebraMap K F a) hz (hK a) Q).2.2
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hl
  have comapAlgebraMap_11 : v (aeval z Q) = 1 := by
    rw [← hK1 _ hQa]
    exact v.map_eq_of_sub_lt (hl.trans_lt (hε.trans_le (hK1 _ hQa).ge))
  conv_lhs => rw [hQ]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, comapAlgebraMap_11, mul_one]

theorem iffIntermediateFieldMemAdjoinSimple_2 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → u (algebraMap K F s) = 1)
    (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (algebraMapInProof_176 : ∀ s : K, s ≠ 0 → u' (algebraMap K F s) = 1)
    (z : F) (a : K) (hπ : z - algebraMap K F a ≠ 0) (hε : u (z - algebraMap K F a) < 1)
    (hε' : u' (z - algebraMap K F a) < 1) (B : F) (hB : B ∈ K⟮z⟯) : u B ≤ 1 ↔ u' B ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K B).mp hB
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  have key : ∀ w : Valuation F Γ₀, (∀ s : K, w (algebraMap K F s) ≤ 1) →
      (∀ s : K, s ≠ 0 → w (algebraMap K F s) = 1) → w (z - algebraMap K F a) < 1 →
      (w (aeval z P / aeval z Q) ≤ 1 ↔ Q.rootMultiplicity a ≤ P.rootMultiplicity a) := by
    intro w h1 h2 h3
    have h0 : 0 < w (z - algebraMap K F a) := (Valuation.pos_iff w).mpr hπ
    rw [map_div₀, aevalEqAlgebraMap_54 w h1 h2 z a h3 P hP, aevalEqAlgebraMap_54 w h1 h2 z a h3 Q hQ,
      div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 h3]
  rw [key u hK hK1 hε, key u' hK' algebraMapInProof_176 hε']

theorem mvPolynomialMemS_4 {K F : Type*} [Field K] [Field F] [Algebra K F] (S : IntermediateField K F)
    (X : Fin 3 → F) (hX : ∀ i, X i ∈ S) (P : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem s
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hP (hX i)

theorem powBoundInProof_1111 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (z η : F) (ε ε' : Γ₀) (hε : ε ≤ 1) (hε' : ε' ≤ 1) (hz : u z ≤ 1) (hz' : u' z ≤ 1)
    (hη : u η ≤ 1) (existsCongr : u' η ≤ 1)
    (hx : ∀ N : ℕ, ∃ y ∈ K⟮z⟯, u (η - y) ≤ ε ^ N ∧ u' (η - y) ≤ ε' ^ N)
    (A : F) (hA : A ∈ Algebra.adjoin K {z, η}) :
    u A ≤ 1 ∧ u' A ≤ 1 ∧ ∀ N : ℕ, ∃ B ∈ K⟮z⟯, u (A - B) ≤ ε ^ N ∧ u' (A - B) ≤ ε' ^ N := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx0 =>
    rcases Set.mem_insert_iff.mp hx0 with rfl | hx0
    · exact ⟨hz, hz', fun N => ⟨x, IntermediateField.mem_adjoin_simple_self K x, by simp, by simp⟩⟩
    · rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact ⟨hη, existsCongr, hx⟩
  | algebraMap s =>
    exact ⟨hK s, hK' s, fun N => ⟨_, IntermediateField.algebraMap_mem _ s, by simp, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨(u.map_add _ _).trans (max_le hx.1 hy.1), (u'.map_add _ _).trans (max_le hx.2.1 hy.2.1),
      fun N => ?_⟩
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    refine ⟨B + C, add_mem hB hC, ?_, ?_⟩ <;> rw [add_sub_add_comm]
    · exact (u.map_add _ _).trans (max_le h1 h3)
    · exact (u'.map_add _ _).trans (max_le h2 h4)
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_, fun N => ?_⟩
    · rw [map_mul]; exact (mul_le_mul' hx.1 hy.1).trans (by rw [mul_one])
    · rw [map_mul]; exact (mul_le_mul' hx.2.1 hy.2.1).trans (by rw [mul_one])
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    have e : x * y - B * C = (x - B) * y + B * (y - C) := by ring
    have hB1 : u B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u.map_sub _ _).trans (max_le hx.1 (h1.trans (pow_le_one₀ zero_le hε)))
    have hB1' : u' B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u'.map_sub _ _).trans (max_le hx.2.1 (h2.trans (pow_le_one₀ zero_le hε')))
    refine ⟨B * C, mul_mem hB hC, ?_, ?_⟩ <;> rw [e]
    · refine (u.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h1 hy.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1 h3).trans (by rw [one_mul])
    · refine (u'.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h2 hy.2.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1' h4).trans (by rw [one_mul])

theorem algebraMapEqOne_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hvImpl : PlaceImpl (PadicAlgCl p) v) :
    (∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1) ∧
      ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := by
  have h1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := fun s hs =>
    oneIdentity_216 ((Valuation.ne_zero_iff v).mpr ((octic_map_nonzero _).mpr hs)) (hvImpl.1 _)
      (hvImpl.2 s)
  refine ⟨fun s => ?_, h1⟩
  by_cases hs : s = 0
  · simp [hs]
  · exact (h1 s hs).le

theorem algebraMapBound_46 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c a : PadicAlgCl p} (ha : subalgebraInProof c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) :
    v z ≤ 1 ∧ v (algebraMap _ F c / z) ≤ 1 ∧
      v (algebraMap _ F c / z - algebraMap _ F (c / a)) ≤ v (z - algebraMap _ F a) := by
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap _ F a) + algebraMap _ F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  by_cases hc : c = 0
  · simp [hc, hz]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
  have ha1Impl := hK1 a ha0
  have hz1Impl : v z = 1 := by
    have : z = algebraMap _ F a + (z - algebraMap _ F a) := by ring
    rw [this, v.map_add_eq_of_lt_left (by rw [ha1Impl]; exact hε), ha1Impl]
  have hz0Impl : z ≠ 0 := by intro h; rw [h, map_zero] at hz1Impl; exact zero_ne_one hz1Impl
  have hAlgebraMapNeRoot : algebraMap (PadicAlgCl p) F a ≠ 0 := (octic_map_nonzero _).mpr ha0
  refine ⟨hz, by rw [map_div₀, hK1 c hc, hz1Impl, div_one], ?_⟩
  have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * (-(z - algebraMap _ F a)) / (z * algebraMap _ F a) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, map_mul, map_mul, Valuation.map_neg, hK1 c hc, hz1Impl, ha1Impl]
  simp

theorem mvPolynomialIdentity_335 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) {s : PadicAlgCl p} (hs : v (η - algebraMap _ F s) < 1) :
    v η ≤ 1 ∧ s = MvPolynomial.eval ![a, c / a, s] Φ := by
  obtain ⟨hz, hw, hwb⟩ := algebraMapBound_46 ha hK hK1 hε
  have hη : v η ≤ 1 := by
    have : η = (η - algebraMap _ F s) + algebraMap _ F s := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hs.le (hK s))
  refine ⟨hη, ?_⟩
  have hm : max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)) < 1 := max_lt hε hs
  have hl := (mvPolynomialBound_45 v hK ![z, algebraMap _ F c / z, η]
    (fun i => algebraMap _ F (![a, c / a, s] i))
    (by intro i; fin_cases i; exacts [hz, hw, hη]) (fun i => hK _)
    (max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)))
    (by
      intro i; fin_cases i
      exacts [le_max_left _ _, hwb.trans (le_max_left _ _), le_max_right _ _])
    Φ).2.2
  rw [mvPolynomialEqAlgebraMap_40, ← hE.root] at hl
  by_contra hNeInProof
  have h1 := hK1 _ (sub_ne_zero.mpr hNeInProof)
  have e : algebraMap (PadicAlgCl p) F (s - MvPolynomial.eval ![a, c / a, s] Φ) =
      -(η - algebraMap _ F s) + (η - algebraMap _ F (MvPolynomial.eval ![a, c / a, s] Φ)) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact le_max_right _ _) hl)
  rw [h1] at this
  exact absurd (this.trans_lt hm) (lt_irrefl 1)

theorem iffMapEqOfSubLtMapSubSwap {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {A Q B C : F} (hQ : Q ≠ 0) (h1 : v (A - B) < v Q) (h2 : v (Q - C) < v Q) :
    v (A / Q) ≤ 1 ↔ v (B / C) ≤ 1 := by
  have hC : v C = v Q := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact h2)
  have hpos : 0 < v Q := (Valuation.pos_iff v).mpr hQ
  rw [map_div₀, map_div₀, div_le_one₀ hpos, hC, div_le_one₀ hpos]
  constructor
  · intro h
    have : B = A - (A - B) := by ring
    rw [this]; exact (v.map_sub _ _).trans (max_le h h1.le)
  · intro h
    have : A = B + (A - B) := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le h h1.le)

theorem iffHKHu {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) {u u' : Valuation F Γ}
    (hu : PlaceImpl (PadicAlgCl p) u) (h1 : u (z - algebraMap _ F a) < 1) {t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (h2 : u (η - algebraMap _ F t) < 1) (hu' : PlacePadicAlgClCondition z η a u') : ∀ g, u g ≤ 1 ↔ u' g ≤ 1 := by
  obtain ⟨hK, hK1⟩ := algebraMapEqOne_14 hu
  obtain ⟨hK', algebraMapInProof_176⟩ := algebraMapEqOne_14 hu'.1
  have hε' : u' (z - algebraMap _ F a) < 1 := oneStrictBound_117 (hu'.1.1 _) hu'.2.1
  obtain ⟨t', hHu_11, hHu_12⟩ := hu'.2.2
  have hπ : z - algebraMap _ F a ≠ 0 := by
    intro h
    exact hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  obtain ⟨hz, hw, hwb⟩ := algebraMapBound_46 ha hK hK1 h1
  obtain ⟨hz', hw', hAevalIdentity_87⟩ := algebraMapBound_46 ha hK' algebraMapInProof_176 hε'
  obtain ⟨hη, rtImpl⟩ := mvPolynomialIdentity_335 hE ha hK hK1 h1 h2
  obtain ⟨existsCongr, valuePosCastPosEq⟩ := mvPolynomialIdentity_335 hE ha hK' algebraMapInProof_176 hε' hHu_12
  have hb : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have hpos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hpos]; exact h
  have httImpl : t = t' := tIdentity_43 Φ hE.int hE.one ha.1 hb ht hHu_11 rtImpl valuePosCastPosEq
  subst httImpl
  have hd : 1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    have := mvPolynomialLtOne_10 Φ hE.int hE.one ha.1 hb ht
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl 1 this
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → F, x 0 = algebraMap _ F t ∧ ∀ k, x (k + 1) =
      x k - (x k - MvPolynomial.aeval ![z, algebraMap _ F c / z, x k] Φ) /
        algebraMap _ F (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ)) :=
    ⟨fun n => Nat.rec (algebraMap _ F t) (fun _ y => y - (y - MvPolynomial.aeval
      ![z, algebraMap _ F c / z, y] Φ) / algebraMap _ F
        (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ))) n, rfl, fun _ => rfl⟩
  have hN := subLeAlgebraMap u hK hK1 Φ z _ η a (c / a) t hz hw hwb h1 hE.root rtImpl hd h2 x hx0 hxs
  have hN' := subLeAlgebraMap u' hK' algebraMapInProof_176 Φ z _ η a (c / a) t hz' hw' hAevalIdentity_87 hε' hE.root rtImpl hd
    hHu_12 x hx0 hxs
  have hxm : ∀ k, x k ∈ (PadicAlgCl p)⟮z⟯ := by
    intro k
    induction k with
    | zero => rw [hx0]; exact IntermediateField.algebraMap_mem _ t
    | succ k ih =>
      rw [hxs k]
      refine sub_mem ih (div_mem (sub_mem ih (mvPolynomialMemS_4 _ _ ?_ Φ))
        (IntermediateField.algebraMap_mem _ _))
      intro i
      fin_cases i
      · exact IntermediateField.mem_adjoin_simple_self _ z
      · exact div_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self _ z)
      · exact ih
  have hx : ∀ N : ℕ, ∃ y ∈ (PadicAlgCl p)⟮z⟯, u (η - y) ≤ u (z - algebraMap _ F a) ^ N ∧
      u' (η - y) ≤ u' (z - algebraMap _ F a) ^ N := by
    intro N
    refine ⟨x N, hxm N, (hN N).trans ?_, (hN' N).trans ?_⟩
    · rw [pow_succ]; exact (mul_le_mul' le_rfl h1.le).trans (by rw [mul_one])
    · rw [pow_succ]; exact (mul_le_mul' le_rfl hε'.le).trans (by rw [mul_one])
  intro g
  have hg : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨A, hA, Q, hQ, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  by_cases hAevalGtElim : Q = 0
  · simp [hAevalGtElim]
  have hPowBoundIdentity_20 := powBoundInProof_1111 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη existsCongr hx A hA
  have hPowBoundIdentity_25 := powBoundInProof_1111 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη existsCongr hx Q hQ
  obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_89 (hu.1 _) (hu.1 Q) ((Valuation.ne_zero_iff u).mpr hAevalGtElim) h1
  obtain ⟨N2, hN2⟩ :=
    powStrictBound_89 (hu'.1.1 _) (hu'.1.1 Q) ((Valuation.ne_zero_iff u').mpr hAevalGtElim) hε'
  have hM1 : u (z - algebraMap _ F a) ^ (submoduleMatrix + N2) < u Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le h1.le (Nat.le_add_right _ _)) hN1
  have hM2 : u' (z - algebraMap _ F a) ^ (submoduleMatrix + N2) < u' Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hε'.le (Nat.le_add_left _ _)) hN2
  obtain ⟨fMemTop, hBA, a1, a2⟩ := hPowBoundIdentity_20.2.2 (submoduleMatrix + N2)
  obtain ⟨basisDim, hIsCoprimeEqOfMulLeftRight, q1Impl, q2Impl⟩ := hPowBoundIdentity_25.2.2 (submoduleMatrix + N2)
  rw [iffMapEqOfSubLtMapSubSwap u hAevalGtElim (a1.trans_lt hM1) (q1Impl.trans_lt hM1),
    iffMapEqOfSubLtMapSubSwap u' hAevalGtElim (a2.trans_lt hM2) (q2Impl.trans_lt hM2)]
  exact iffIntermediateFieldMemAdjoinSimple_2 u u' hK hK1 hK' algebraMapInProof_176 z a hπ h1 hε' _ (div_mem hBA hIsCoprimeEqOfMulLeftRight)

theorem multiplicativeIdentity_40 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem primrecSuccEqZero_134 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem oneIdentity_387 (γ : Γ) (h : γ ≠ 0) (h1 : logLeNatAbs γ = 0) (h2 : primrecSucc γ = 0) : γ = 1 := by
  rw [multiplicativeIdentity_40 γ h, h1, h2]
  rfl

theorem oneStrictBound_84 (γ : Γ) (h1 : logLeNatAbs γ = 0) (h2 : 0 < primrecSucc γ) : γ < 1 := by
  have h : γ ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at h2
  rw [multiplicativeIdentity_40 γ h, h1, ← WithZero.coe_one, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), -primrecSucc γ) < toLex ((0 : ℝ), (0 : ℤ))
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by omega⟩)

theorem mulLtOne_5 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem mulLtOne_25 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem algebraMapEqOne_27 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    {t : PadicAlgCl p} (ht : t ≠ 0) : u (algebraMap _ F t) = 1 :=
  oneIdentity_387 _ ((Valuation.ne_zero_iff u).2 ((octic_map_nonzero _).2 ht)) (hu.1 _) (hu.2 t)

theorem algebraMapLeOne_43 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (algebraMapEqOne_27 hu ht).le

theorem oneBound_299 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (h : u (x - algebraMap _ F x0) < 1) : u x ≤ 1 := by
  have := Valuation.map_add u (x - algebraMap _ F x0) (algebraMap _ F x0)
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le (algebraMapLeOne_43 hu x0))

theorem algebraMapLtOne_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x y : F}
    {x0 y0Impl : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1)
    (hy : u (y - algebraMap _ F y0Impl) < 1) : u (x * y - algebraMap _ F (x0 * y0Impl)) < 1 := by
  have e : x * y - algebraMap _ F (x0 * y0Impl) =
      x * (y - algebraMap _ F y0Impl) + (x - algebraMap _ F x0) * algebraMap _ F y0Impl := by
    rw [map_mul]
    ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact mulLtOne_5 (oneBound_299 hu hx) hy
  · rw [map_mul]
    exact mulLtOne_25 hx (algebraMapLeOne_43 hu y0Impl)

theorem algebraMapLtOne_54 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1) (n : ℕ) :
    u (x ^ n - algebraMap _ F (x0 ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact algebraMapLtOne_15 hu ih hx

theorem sumLtOne_18 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem oneBound_486 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η a u) : ∀ x ∈ Algebra.adjoin (PadicAlgCl p) {z, η}, u x ≤ 1 := by
  have hz : u z ≤ 1 := oneBound_299 hu.1 (oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num))
  obtain ⟨t, -, ht⟩ := hu.2.2
  have hη : u η ≤ 1 := oneBound_299 hu.1 ht
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hz
    · exact hη
  | algebraMap r => exact algebraMapLeOne_43 hu.1 r
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem oneBound_341 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η a u) (q : (PadicAlgCl p)[X]) (hq : q.eval a ≠ 0) (h : F)
    (hh : u (aeval z q * h) ≤ 1) : u h ≤ 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  have h1 : aeval z q - algebraMap _ F (q.eval a) = (z - algebraMap _ F a) * aeval z s := by
    have := congrArg (aeval z) hs
    simpa [map_sub, map_mul] using this
  have hLogLeR_2 : z ∈ Algebra.adjoin (PadicAlgCl p) {z, η} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : u (aeval z s) ≤ 1 := by
    refine oneBound_486 hu _ ?_
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  have h3 : u (aeval z q) = 1 := by
    have h4 : u (aeval z q - algebraMap _ F (q.eval a)) < u (algebraMap _ F (q.eval a)) := by
      rw [h1, algebraMapEqOne_27 hu.1 hq, map_mul]
      exact mulLtOne_25
        (oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)) h2
    rw [Valuation.map_eq_of_sub_lt _ h4, algebraMapEqOne_27 hu.1 hq]
  rwa [map_mul, h3, one_mul] at hh

theorem qNeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hint : IsIntegral (PadicAlgCl p)⟮z⟯ η)
    (hgen : (PadicAlgCl p)⟮z, η⟯ = ⊤) (h : F) : ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧
      aeval z q * h ∈ Algebra.adjoin (PadicAlgCl p) {z, η} := by
  let R := Algebra.adjoin (PadicAlgCl p) {z, η}
  have hSpanIdentity_5 : η ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have fMembership : ∀ q : (PadicAlgCl p)[X], aeval z q ∈ R := fun q =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  let S : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { carrier := {h | ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧ aeval z q * h ∈ R}
      mul_mem' := by
        rintro x y ⟨q1Impl, h1, hx⟩ ⟨q2Impl, h2, hy⟩
        refine ⟨q1Impl * q2Impl, mul_ne_zero h1 h2, ?_⟩
        rw [map_mul]
        convert R.mul_mem hx hy using 1
        ring, add_mem' := by
        rintro x y ⟨q1Impl, h1, hx⟩ ⟨q2Impl, h2, hy⟩
        refine ⟨q1Impl * q2Impl, mul_ne_zero h1 h2, ?_⟩
        have := R.add_mem (R.mul_mem (fMembership q2Impl) hx) (R.mul_mem (fMembership q1Impl) hy)
        rw [map_mul]
        convert this using 1
        ring
      algebraMap_mem' := by
        intro r
        obtain ⟨P, Q, hr⟩ := (mem_adjoin_simple_iff (PadicAlgCl p) (r : F)).1 r.2
        by_cases hQ : aeval z Q = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have : algebraMap (PadicAlgCl p)⟮z⟯ F r = 0 := by
            rw [IntermediateField.algebraMap_apply, hr, hQ, div_zero]
          rw [this, mul_zero]
          exact R.zero_mem
        · refine ⟨Q, fun h0 => hQ (by rw [h0, map_zero]), ?_⟩
          rw [IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hQ]
          exact fMembership P }
  have hS : Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨1, one_ne_zero, by simpa using hSpanIdentity_5⟩)
  have htop : (PadicAlgCl p)⟮z⟯⟮η⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := PadicAlgCl p), adjoin_simple_adjoin_simple, hgen]
  have hmem : h ∈ (PadicAlgCl p)⟮z⟯⟮η⟯ := by
    rw [htop]
    trivial
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hmem
  exact hS hmem

theorem mvPolynomialEqSupport_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 = 1 - ∑ d ∈ Φ.support,
      if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [coeff_sub, coeff_X_one, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.algebraMap_apply]
  rw [← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp only [mul_assoc]

theorem isIntegralPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p}
    {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η a u) (ha : a ≠ 0) (ha1Impl : ‖a‖ < 1)
    (hc : ‖c‖ < ‖a‖) : IsIntegral (PadicAlgCl p)⟮z⟯ η := by
  have hza : u (z - algebraMap _ F a) < 1 :=
    oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have hz1Impl : u z = 1 := by
    have h4 : u (z - algebraMap _ F a) < u (algebraMap _ F a) := by
      rwa [algebraMapEqOne_27 hu.1 ha]
    rw [Valuation.map_eq_of_sub_lt _ h4, algebraMapEqOne_27 hu.1 ha]
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    simp at hz1Impl
  have ha0 : algebraMap _ F a ≠ 0 := (octic_map_nonzero _).2 ha
  have hw : u (algebraMap _ F c / z - algebraMap _ F (c / a)) < 1 := by
    have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
        algebraMap _ F c * (algebraMap _ F a - z) * (z * algebraMap _ F a)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_mul, hz1Impl, algebraMapEqOne_27 hu.1 ha, one_mul,
      inv_one, mul_one, Valuation.map_sub_swap]
    exact mulLtOne_5 (algebraMapLeOne_43 hu.1 c) hza
  have hca : ‖c / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    exact hc
  set e : PadicAlgCl p := ∑ d ∈ Φ.support,
    if 1 = d 2 then Φ.coeff d * a ^ d 0 * (c / a) ^ d 1 else 0 with he
  have hnorm : ‖e‖ < 1 := by
    refine sumLtOne_18 _ _ fun d _ => ?_
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
        · have hd : d = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, ← h2]
          rw [h0, h1, pow_zero, pow_zero, mul_one, mul_one, hd]
          exact hE.one
        · rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have h5 := hE.int d
          have h6Impl : ‖a‖ ^ d 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha1Impl.le
          have h7 : ‖c / a‖ ^ d 1 < 1 := pow_lt_one₀ (norm_nonneg _) hca (by omega)
          calc _ ≤ 1 * 1 * ‖c / a‖ ^ d 1 := by gcongr
            _ < 1 := by simpa using h7
      · rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h5 := hE.int d
        have h6Impl : ‖a‖ ^ d 0 < 1 := pow_lt_one₀ (norm_nonneg _) ha1Impl (by omega)
        have h7 : ‖c / a‖ ^ d 1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hca.le
        calc _ ≤ 1 * ‖a‖ ^ d 0 * 1 := by gcongr
          _ < 1 := by simpa using h6Impl
    · simp
  have aevalInProof_80 : u ((∑ d ∈ Φ.support, if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 *
      (algebraMap _ F c / z) ^ d 1 else 0) - algebraMap _ F e) < 1 := by
    rw [he, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt u one_ne_zero fun d _ => ?_
    split_ifs
    · refine algebraMapLtOne_15 hu.1 (algebraMapLtOne_15 hu.1 ?_ (algebraMapLtOne_54 hu.1 hza _))
        (algebraMapLtOne_54 hu.1 hw _)
      simp
    · simp
  have hNeInProof : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [mvPolynomialEqSupport_19, sub_ne_zero]
    intro h1
    rw [← h1] at aevalInProof_80
    have h2 : (1 : PadicAlgCl p) - e ≠ 0 := by
      intro h3
      rw [sub_eq_zero] at h3
      rw [← h3, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have h3 := algebraMapEqOne_27 hu.1 h2
    rw [map_sub, map_one] at h3
    rw [h3] at aevalInProof_80
    exact lt_irrefl _ aevalInProof_80
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hE.least]
    exact Nat.lt_of_lt_of_le one_pos (le_natDegree_of_ne_zero hNeInProof)
  have := Module.finite_of_finrank_pos hpos
  exact IsIntegral.of_finite _ _

theorem subalgebraDistinct_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F) (hg : g ≠ 0) :
    {a | subalgebraInProof c a ∧ primrecSucc (u a g) ≠ 0}.Finite := by
  obtain ⟨a0, ha0⟩ := existsFlatVleft hE.thin
  have hc : ‖c‖ < ‖a0‖ := by simpa using ha0.2.2.2
  have hIn : subalgebraInProof c a0 := ⟨ha0.2.2.1, Or.inr hc⟩
  have hint := isIntegralPadicAlgCl hE (hu a0 hIn) ha0.2.1 ha0.2.2.1 hc
  obtain ⟨q1Impl, hq1Impl, h1⟩ := qNeAeval_2 hint hE.gen g
  obtain ⟨q2Impl, hq2Impl, h2⟩ := qNeAeval_2 hint hE.gen g⁻¹
  refine ((Polynomial.finite_setOfPred_isRoot hq1Impl).union
    (Polynomial.finite_setOfPred_isRoot hq2Impl)).subset ?_
  rintro a ⟨ha, hNeInProof⟩
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hmem
  apply hNeInProof
  have hg1 := oneBound_341 (hu a ha) q1Impl hmem.1 g (oneBound_486 (hu a ha) _ h1)
  have hg2 := oneBound_341 (hu a ha) q2Impl hmem.2 g⁻¹ (oneBound_486 (hu a ha) _ h2)
  have h3 : u a g = 1 := by
    refine le_antisymm hg1 ?_
    by_contra h4
    rw [not_le] at h4
    have h5 := mulLtOne_25 h4 hg2
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h5
    exact lt_irrefl _ h5
  rw [h3]
  exact primrecSuccEqZero_134

theorem iffWithZeroNeZeroIffExists {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) : γ < 1 ↔ logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [ho, neg_eq_zero] at subgroupZMod_3
  rw [hl, WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp [subgroupZMod_3]

theorem oneIdentity_341 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (subgroupZMod_3 : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho, neg_eq_zero] at subgroupZMod_3
  have : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    exact Prod.ext (by simpa using hlg) (by simpa using subgroupZMod_3)
  rw [← WithZero.coe_one]
  congr 1

theorem oneStrictBound_94 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (subgroupZMod_3 : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho] at subgroupZMod_3
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨by simpa using hlg, by simp; omega⟩

theorem primrecSuccEqZero_10 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp [primrecSucc]
  rfl

namespace normLtAlgebraMap_3

def PadicAlgClMaxCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ) (r1 r2 : ℝ)
    (x : F) : Prop :=
  ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ L : (PadicAlgCl p)[X], ∃ m : ℕ, (r1 = 0 → m = 0) ∧
    ∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F ε)

theorem mvPolynomialIdentity_575 {K : Type} [Field K] (q : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) : ∃ A : Fin 3 → MvPolynomial (Fin 3) K,
      P - MvPolynomial.C (MvPolynomial.eval q P) =
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * A i ∧
      MvPolynomial.eval q (A 2) = MvPolynomial.eval q (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA, hA2⟩ := hP
    obtain ⟨B, hB, hB2⟩ := hQ
    refine ⟨A + B, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      linear_combination hA + hB
    · simp [hA2, hB2]
  | mul_X P n hP =>
    obtain ⟨A, hA, hA2⟩ := hP
    refine ⟨fun i => A i * MvPolynomial.X n +
      if i = n then MvPolynomial.C (MvPolynomial.eval q P) else 0, ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hA ⊢
      fin_cases n <;> simp <;> linear_combination (MvPolynomial.X _) * hA
    · fin_cases n <;> simp [hA2, MvPolynomial.pderiv_X] <;> ring

theorem mvPolynomialLeOne_25 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (logHeightLeFinrank : ∀ i, u (ev i) ≤ 1)
    (P : MvPolynomial (Fin 3) K) : u (MvPolynomial.aeval ev P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hK a
  | add P Q hP hQ =>
    rw [map_add]
    exact u.map_add_le hP hQ
  | mul_X P n hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul]
    exact mul_le_one' hP (logHeightLeFinrank n)

theorem mvPolynomialLtOne_2 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (logHeightLeFinrank : ∀ i, u (ev i) ≤ 1)
    (pt : Fin 3 → K) (hptImpl : ∀ i, u (ev i - algebraMap K F (pt i)) < 1)
    (P : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1 := by
  obtain ⟨A, hA, -⟩ := mvPolynomialIdentity_575 pt P
  have h := congrArg (MvPolynomial.aeval ev) hA
  simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  rw [h, Fin.sum_univ_three]
  have hi : ∀ i, u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i)) < 1 := by
    intro i
    calc u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i))
        = u (ev i - algebraMap K F (pt i)) * u (MvPolynomial.aeval ev (A i)) := map_mul _ _ _
      _ ≤ u (ev i - algebraMap K F (pt i)) :=
          mul_le_of_le_one_right' (mvPolynomialLeOne_25 u hK ev logHeightLeFinrank (A i))
      _ < 1 := hptImpl i
  exact u.map_add_lt (u.map_add_lt (hi 0) (hi 1)) (hi 2)

theorem algebraMapEqOne_42 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {k : K} (hk : k ≠ 0) : u (algebraMap K F k) = 1 :=
  oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((octic_map_nonzero _).mpr hk)) (hu.1 _) (hu.2 k)

theorem primrecSuccNonneg_18 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (h1 : γ ≤ 1) :
    0 ≤ primrecSucc γ := by
  by_contra hneg
  have hNeInProof : γ ≠ 1 := by
    rintro rfl
    rw [primrecSuccEqZero_10] at hneg
    exact hneg le_rfl
  have hlt : γ < 1 := lt_of_le_of_ne h1 hNeInProof
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho] at hneg
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at hlt
  rcases hlt with h | ⟨_, h⟩
  · simp [hlg] at h
  · simp at h
    omega

theorem primrecSuccIdentity_160 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hw : ∀ w : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (w : Γ) = -(ofLex (Multiplicative.toAdd w)).2 := by
    intro w
    simp [primrecSucc]
  rw [← WithZero.coe_mul, hw, hw, hw, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem mvPolynomialEqOne_23 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (valuationAlgebraMap_5 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (S : MvPolynomial (Fin 3) K) (hS : MvPolynomial.eval pt S ≠ 0) :
    u (MvPolynomial.aeval ev S) = 1 := by
  have h1 := algebraMapEqOne_42 (F := F) hu hS
  rw [← h1]
  apply u.map_eq_of_sub_lt
  rw [h1]
  exact valuationAlgebraMap_5 S

theorem mvPolynomialDistinct_21 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (h0 : primrecSucc (u (ev 0 - algebraMap K F (pt 0))) = 1)
    (hle : ∀ P : MvPolynomial (Fin 3) K, u (MvPolynomial.aeval ev P) ≤ 1)
    (valuationAlgebraMap_5 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (submonoidInProof : MvPolynomial (Fin 3) K)
    (h1 : ev 1 - algebraMap K F (pt 1) =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev submonoidInProof)
    (B G2 : MvPolynomial (Fin 3) K) (hB : MvPolynomial.eval pt B ≠ 0)
    (h2 : (ev 2 - algebraMap K F (pt 2)) * MvPolynomial.aeval ev B =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev G2) :
    ∀ N : ℕ, ∀ A : MvPolynomial (Fin 3) K, MvPolynomial.aeval ev A ≠ 0 →
      primrecSucc (u (MvPolynomial.aeval ev A)) = N → ∃ k : ℕ, ∃ P S : MvPolynomial (Fin 3) K,
        MvPolynomial.eval pt P ≠ 0 ∧ MvPolynomial.eval pt S ≠ 0 ∧
        MvPolynomial.aeval ev A * MvPolynomial.aeval ev S =
          (ev 0 - algebraMap K F (pt 0)) ^ k * MvPolynomial.aeval ev P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hA hN
  by_cases hA0Impl : MvPolynomial.eval pt A = 0
  · obtain ⟨D, hD, -⟩ := mvPolynomialIdentity_575 pt A
    rw [hA0Impl, map_zero, sub_zero] at hD
    have hDe := congrArg (MvPolynomial.aeval ev) hD
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Fin.sum_univ_three] at hDe
    have hCe : MvPolynomial.aeval ev A * MvPolynomial.aeval ev B =
        (ev 0 - algebraMap K F (pt 0)) *
          MvPolynomial.aeval ev ((D 0 + submonoidInProof * D 1) * B + G2 * D 2) := by
      simp only [map_add, map_mul]
      rw [hDe, h1]
      linear_combination (MvPolynomial.aeval ev (D 2)) * h2
    have he0 : ev 0 - algebraMap K F (pt 0) ≠ 0 := by
      intro h
      rw [h, map_zero] at h0
      simp [primrecSucc] at h0
    have hBuImpl := mvPolynomialEqOne_23 hu ev pt valuationAlgebraMap_5 B hB
    have hBDistinct : MvPolynomial.aeval ev B ≠ 0 := by
      intro h
      rw [h, map_zero] at hBuImpl
      exact zero_ne_one hBuImpl
    have hCne : MvPolynomial.aeval ev ((D 0 + submonoidInProof * D 1) * B + G2 * D 2) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hCe
      exact mul_ne_zero hA hBDistinct hCe
    have subgroupZMod_3 := congrArg (fun y => primrecSucc (u y)) hCe
    simp only [map_mul] at subgroupZMod_3
    rw [primrecSuccIdentity_160 ((u.ne_zero_iff).mpr hA) ((u.ne_zero_iff).mpr hBDistinct),
      primrecSuccIdentity_160 ((u.ne_zero_iff).mpr he0) ((u.ne_zero_iff).mpr hCne), hBuImpl,
      primrecSuccEqZero_10, h0, hN] at subgroupZMod_3
    have hNeZeroIffIdentity := primrecSuccNonneg_18 ((u.ne_zero_iff).mpr hCne) (hu.1 _) (hle _)
    obtain ⟨k, P, S, hP, hS, hk⟩ := ih (N - 1) (by omega) _ hCne (by omega)
    refine ⟨k + 1, P, S * B, hP, by simp [hS, hB], ?_⟩
    rw [map_mul]
    linear_combination (MvPolynomial.aeval ev S) * hCe + (ev 0 - algebraMap K F (pt 0)) * hk
  · exact ⟨0, A, 1, hA0Impl, by simp, by simp⟩

theorem mvPolynomialLtOne_17 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  obtain ⟨r, hr0, hr1, hPadicAlgCl_29, hrq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ r ∧ ∀ i, ‖q i‖ ≤ r := by
    refine ⟨max ‖Φ.coeff (Finsupp.single 2 1)‖ (max ‖q 0‖ (max ‖q 1‖ ‖q 2‖)),
      by positivity, by simp [honeImpl, hq], le_max_left _ _, ?_⟩
    intro i
    fin_cases i <;> simp
  refine lt_of_le_of_lt ?_ hr1
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun d _ => ?_
  rw [MvPolynomial.coeff_pderiv, norm_mul, norm_mul, norm_prod]
  have hc : ‖Φ.coeff (d + Finsupp.single 2 1)‖ ≤ 1 := hint _
  have hn : ‖((d 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (d 2 + 1)
    push_cast at this
    exact this
  have hpr : ∀ i, ‖q i ^ d i‖ ≤ 1 := fun i => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq i).le
  by_cases hd : d = 0
  · subst hd
    simpa using hPadicAlgCl_29
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    have hpi : ‖q i ^ d i‖ ≤ r := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hq i).le hi).trans (hrq i)
    have hprodImpl : ∏ j, ‖q j ^ d j‖ ≤ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_mul hpi (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hpr j)
        (Finset.prod_nonneg fun j _ => norm_nonneg _) hr0).trans_eq (mul_one r)
    calc _ ≤ 1 * 1 * r := by gcongr
      _ = r := by ring

theorem mvPolynomialDistinct_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {b t : PadicAlgCl p} (hb : subalgebraInProof c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (x : F) (hx : x ≠ 0) :
    ∃ n : ℤ, ∃ P S : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.eval ![b, c / b, t] P ≠ 0 ∧ MvPolynomial.eval ![b, c / b, t] S ≠ 0 ∧
      x = (z - algebraMap _ F b) ^ n * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S := by
  obtain ⟨hPl, hPrimrecSuccIdentity_4, -⟩ := hu b hb
  have hconst : ∀ k : PadicAlgCl p, k ≠ 0 → u b (algebraMap _ F k) = 1 :=
    fun k hk => algebraMapEqOne_42 hPl hk
  have hK : ∀ k : PadicAlgCl p, u b (algebraMap _ F k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [hconst k hk]
  have hLtOfLtOfLeIdentity_27 : z - algebraMap _ F b ≠ 0 := by
    intro h
    rw [h, map_zero] at hPrimrecSuccIdentity_4
    simp [primrecSucc] at hPrimrecSuccIdentity_4
  have hzb : u b (z - algebraMap _ F b) < 1 :=
    oneStrictBound_94 ((u b).ne_zero_iff.mpr hLtOfLtOfLeIdentity_27) (hPl.1 _) (by rw [hPrimrecSuccIdentity_4]; norm_num)
  have hz : u b z ≤ 1 := by
    have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
    rw [e]
    exact (u b).map_add_le (hK b) hzb.le
  have hz0Impl : z ≠ 0 := hE.free.ne_zero
  have hcb : c = 0 ∨ b ≠ 0 := by
    rcases hb.2 with h | h
    · exact Or.inl h
    · right
      rintro rfl
      simp at h
      linarith [norm_nonneg c]
  have hcz : u b (algebraMap _ F c / z) ≤ 1 := by
    rcases hcb with hc | hb0Impl
    · simp [hc]
    · have hzu : u b z = 1 := by
        have e := (u b).map_eq_of_sub_lt (x := algebraMap _ F b) (y := z)
          (by rw [hconst b hb0Impl]; exact hzb)
        rw [e, hconst b hb0Impl]
      rw [map_div₀, hzu, div_one]
      exact hK c
  have hη : u b η ≤ 1 := by
    have e : η = algebraMap _ F t + (η - algebraMap _ F t) := by ring
    rw [e]
    exact (u b).map_add_le (hK t) hbt.le
  have hAlgebraMapIdentity_232 : algebraMap _ F c / z - algebraMap _ F (c / b) =
      (z - algebraMap _ F b) * (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) := by
    rcases hcb with hc | hb0Impl
    · simp [hc]
    · have hb' : algebraMap (PadicAlgCl p) F b ≠ 0 := (octic_map_nonzero _).mpr hb0Impl
      rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hX : u b (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) ≤ 1 := by
    rw [map_mul, Valuation.map_neg]
    exact mul_le_one' hcz (hK _)
  have logHeightLeFinrank : ∀ i, u b (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simpa using hcz
    · simpa using hη
  have hptImpl : ∀ i, u b (![z, algebraMap _ F c / z, η] i -
      algebraMap _ F (![b, c / b, t] i)) < 1 := by
    intro i
    fin_cases i
    · simpa using hzb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hAlgebraMapIdentity_232, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hX) hzb
    · simpa using hbt
  have hle := mvPolynomialLeOne_25 (u b) hK _ logHeightLeFinrank
  have valuationAlgebraMap_5 := mvPolynomialLtOne_2 (u b) hK _ logHeightLeFinrank _ hptImpl
  have hMvPolynomialIdentity_64 : MvPolynomial.eval ![b, c / b, t] Φ = t := by
    have h := valuationAlgebraMap_5 Φ
    rw [← hE.root] at h
    by_contra hNeInProof
    have hlt : u b (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) < 1 := by
      have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
          (η - algebraMap _ F t) + -(η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
        rw [map_sub]
        ring
      rw [e]
      exact (u b).map_add_lt hbt (by rw [Valuation.map_neg]; exact h)
    rw [hconst _ (sub_ne_zero.mpr hNeInProof)] at hlt
    exact lt_irrefl _ hlt
  have hNormEqBy_46 : ‖c / b‖ < 1 := by
    rcases hb.2 with h | h
    · simp [h]
    · have hNormEqLtOfLeOfLt_2 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hNormEqLtOfLeOfLt_2]
      exact h
  obtain ⟨hPadicAlgCl_27, hPadicAlgCl_45, hPadicAlgCl_30⟩ := mvPolynomialIdentity_575 ![b, c / b, t] Φ
  have hβ : ‖MvPolynomial.eval ![b, c / b, t] (hPadicAlgCl_27 2)‖ < 1 := by
    rw [hPadicAlgCl_30]
    refine mvPolynomialLtOne_17 Φ hE.int hE.one _ ?_
    intro i
    fin_cases i
    · simpa using hb.1
    · simpa using hNormEqBy_46
    · simpa using ht
  have hB1 : MvPolynomial.eval ![b, c / b, t] (1 - hPadicAlgCl_27 2) ≠ 0 := by
    intro h
    rw [map_sub, map_one, sub_eq_zero] at h
    rw [← h, norm_one] at hβ
    exact lt_irrefl _ hβ
  have h1Impl : ![z, algebraMap _ F c / z, η] 1 - algebraMap _ F (![b, c / b, t] 1) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_neg,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simpa using hAlgebraMapIdentity_232
  have hEuclideanDomainIdentity := congrArg (MvPolynomial.aeval ![z, algebraMap _ F c / z, η]) hPadicAlgCl_45
  simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    hMvPolynomialIdentity_64, Fin.sum_univ_three, ← hE.root] at hEuclideanDomainIdentity
  have h2' : (![z, algebraMap _ F c / z, η] 2 - algebraMap _ F (![b, c / b, t] 2)) *
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (1 - hPadicAlgCl_27 2) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (hPadicAlgCl_27 0 + (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) * hPadicAlgCl_27 1) := by
    rw [map_sub, map_one, map_add, map_mul _ _ (hPadicAlgCl_27 1), mul_add, ← mul_assoc, ← h1Impl]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons] at hEuclideanDomainIdentity ⊢
    linear_combination hEuclideanDomainIdentity
  have key := mvPolynomialDistinct_21 hPl ![z, algebraMap _ F c / z, η] ![b, c / b, t]
    (by simpa using hPrimrecSuccIdentity_4) hle valuationAlgebraMap_5 _ h1Impl _ _ hB1 h2'
  have hx' : x ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx'
  have hrange : Algebra.adjoin (PadicAlgCl p) {z, η} ≤
      (MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap _ F c / z, η]).range := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 0, by simp⟩
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 2, by simp⟩
  obtain ⟨A, rfl⟩ := (AlgHom.mem_range _).mp (hrange hr)
  obtain ⟨B, rfl⟩ := (AlgHom.mem_range _).mp (hrange hs)
  obtain ⟨hA0Impl, hB0⟩ := div_ne_zero_iff.mp hx
  have hnn : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 →
      primrecSucc (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q)) =
        ((primrecSucc (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q))).toNat : ℤ) :=
    fun Q hQ => (Int.toNat_of_nonneg
      (primrecSuccNonneg_18 ((u b).ne_zero_iff.mpr hQ) (hPl.1 _) (hle Q))).symm
  obtain ⟨k, colIdentityMemValuationSubring, S1, hP1, hS1, e1⟩ := key _ A hA0Impl (hnn A hA0Impl)
  obtain ⟨j, BinaryPolynomialImpl, S2Impl, hP2, hS2, e2⟩ := key _ B hB0 (hnn B hB0)
  simp only [Matrix.cons_val_zero] at e1 e2
  have hNeInProof : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.eval ![b, c / b, t] Q ≠ 0 →
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 := by
    intro Q hQ h
    have hu1 := mvPolynomialEqOne_23 hPl _ _ valuationAlgebraMap_5 Q hQ
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨(k : ℤ) - j, colIdentityMemValuationSubring * S2Impl, S1 * BinaryPolynomialImpl, by simp [hP1, hS2], by simp [hS1, hP2], ?_⟩
  have eA : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A =
      (z - algebraMap _ F b) ^ k * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] colIdentityMemValuationSubring /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S1 := by
    rw [eq_div_iff (hNeInProof S1 hS1)]
    exact e1
  have eB : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] B =
      (z - algebraMap _ F b) ^ j * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] BinaryPolynomialImpl /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S2Impl := by
    rw [eq_div_iff (hNeInProof S2Impl hS2)]
    exact e2
  have hGoodIdentity := hNeInProof BinaryPolynomialImpl hP2
  have hPadicAlgCl := hNeInProof S1 hS1
  have hPadicAlgCl_4 := hNeInProof S2Impl hS2
  rw [eA, eB, zpow_sub₀ hLtOfLtOfLeIdentity_27, zpow_natCast, zpow_natCast, map_mul, map_mul]
  field_simp

theorem withZeroNeZeroIffExistsLe_7 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (h : logLeNatAbs γ ≤ logLeNatAbs γ') : γ ≤ γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hl' : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have ho' : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [hl, hl'] at h
  rw [ho, neg_eq_zero] at subgroupZMod_3
  rw [ho', neg_eq_zero] at hPrimrecSuccEqZero_8
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem withZeroNeZeroIffExistsLt_6 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (h : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hl' : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  rw [hl, hl'] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem algebraMapBound_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ ≤ ‖a'‖) : w (algebraMap _ F a) ≤ w (algebraMap _ F a') := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ha (norm_le_zero_iff.mp h)
  apply withZeroNeZeroIffExistsLe_7
  · simpa using ha
  · simpa using ha'
  · exact subgroupZMod_3 _
  · exact subgroupZMod_3 _
  · rw [hlg, hlg]
    exact Real.log_le_log (norm_pos_iff.mpr ha) h

theorem algebraMapStrictBound_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ < ‖a'‖) : w (algebraMap _ F a) < w (algebraMap _ F a') := by
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg a))
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr ha'))
  apply withZeroNeZeroIffExistsLt_6
  · simpa using ha
  · simpa using ha'
  · exact subgroupZMod_3 _
  · exact subgroupZMod_3 _
  · rw [hlg, hlg]
    exact Real.log_lt_log (norm_pos_iff.mpr ha) h

theorem powBoundInProof_1699 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ : Γ}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : w (a - b) ≤ δ) (k : ℕ) : w (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w a ^ k * w (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' ha k) hab
        _ = δ := one_mul δ
    · rw [map_mul]
      calc w (a ^ k - b ^ k) * w b ≤ δ * 1 := mul_le_mul' ih hb
        _ = δ := mul_one δ

theorem powLeMul_44 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ μ : Γ}
    (hμ : μ ≤ 1) (ha : w a ≤ μ) (hb : w b ≤ μ) (hab : w (a - b) ≤ δ) (k : ℕ) (hk : 2 ≤ k) :
    w (a ^ k - b ^ k) ≤ μ * δ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : a ^ (j + 2) - b ^ (j + 2) = a ^ (j + 1) * (a - b) + (a ^ (j + 1) - b ^ (j + 1)) * b := by
    ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_pow]
    refine mul_le_mul' ?_ hab
    calc w a ^ (j + 1) = w a ^ j * w a := pow_succ _ _
      _ ≤ 1 * μ := mul_le_mul' (pow_le_one' (ha.trans hμ) j) ha
      _ = μ := one_mul μ
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hb (powBoundInProof_1699 w (ha.trans hμ) (hb.trans hμ) hab _)

theorem mvPolynomialEqSupport_25 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (x : Fin 3 → F) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval x P =
      ∑ m ∈ P.support, algebraMap _ F (P.coeff m) * ∏ i, x i ^ m i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem prodBound_38 {F : Type} [Field F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (m : Fin 3 →₀ ℕ) : w (∏ i, x i ^ m i - ∏ i, y i ^ m i) ≤ δ := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hA : ∀ i, w (x i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hx i) _
  have hB : ∀ i, w (y i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hy i) _
  have hD : ∀ i, w (x i ^ m i - y i ^ m i) ≤ δ := fun i =>
    powBoundInProof_1699 w (hx i) (hy i) (hxy i) _
  have e : x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 - y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2 =
      (x 0 ^ m 0 - y 0 ^ m 0) * (x 1 ^ m 1 * x 2 ^ m 2) +
        (y 0 ^ m 0 * (x 1 ^ m 1 - y 1 ^ m 1) * x 2 ^ m 2 +
          y 0 ^ m 0 * y 1 ^ m 1 * (x 2 ^ m 2 - y 2 ^ m 2)) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (x 0 ^ m 0 - y 0 ^ m 0) * (w (x 1 ^ m 1) * w (x 2 ^ m 2)) ≤ δ * (1 * 1) :=
          mul_le_mul' (hD 0) (mul_le_mul' (hA 1) (hA 2))
      _ = δ := by rw [mul_one, mul_one]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (x 1 ^ m 1 - y 1 ^ m 1) * w (x 2 ^ m 2) ≤ 1 * δ * 1 :=
          mul_le_mul' (mul_le_mul' (hB 0) (hD 1)) (hA 2)
      _ = δ := by rw [mul_one, one_mul]
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (y 1 ^ m 1) * w (x 2 ^ m 2 - y 2 ^ m 2) ≤ 1 * 1 * δ :=
          mul_le_mul' (mul_le_mul' (hB 0) (hB 1)) (hD 2)
      _ = δ := by rw [one_mul, one_mul]

theorem mvPolynomialLeMul_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ B : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, w (algebraMap _ F (P.coeff m)) ≤ B) :
    w (MvPolynomial.aeval x P - MvPolynomial.aeval y P) ≤ B * δ := by
  rw [mvPolynomialEqSupport_25, mvPolynomialEqSupport_25, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  exact mul_le_mul' (hB m) (prodBound_38 w hx hy hxy m)

theorem mNeCoeff {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ M : PadicAlgCl p, M ≠ 0 ∧ ∀ m, ‖P.coeff m‖ ≤ ‖M‖ := by
  by_cases h : P.support.Nonempty
  · obtain ⟨m0, hm0, hmax⟩ := P.support.exists_max_image (fun m => ‖P.coeff m‖) h
    refine ⟨P.coeff m0, MvPolynomial.mem_support_iff.mp hm0, fun m => ?_⟩
    by_cases hm : m ∈ P.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _
  · refine ⟨1, one_ne_zero, fun m => ?_⟩
    have hm : m ∉ P.support := fun hm => h ⟨m, hm⟩
    rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact norm_nonneg _

theorem mvPolynomialEqAlgebraMap_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (b e t : PadicAlgCl p) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] P =
      algebraMap _ F (MvPolynomial.eval ![b, e, t] P) := by
  have h : ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] =
      algebraMap (PadicAlgCl p) F ∘ ![b, e, t] := by
    funext i
    fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_algebraMap_apply]
  congr 1

theorem notLeLeTotalLe {δ μ γ : Γ} (hμ : μ < 1) (h : δ ≤ max (μ * δ) γ) : δ ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total (μ * δ) γ with hm | hm
  · rw [max_eq_right hm] at h
    exact absurd h (not_le.mpr hlt)
  · rw [max_eq_left hm] at h
    have hδ : 0 < δ := lt_of_le_of_lt zero_le hlt
    exact absurd h (not_le.mpr (mul_lt_of_lt_one_left hδ hμ))
end normLtAlgebraMap_3
end ackBoundThin
end Arithmetic.PadicValuationGraphs
end
end
