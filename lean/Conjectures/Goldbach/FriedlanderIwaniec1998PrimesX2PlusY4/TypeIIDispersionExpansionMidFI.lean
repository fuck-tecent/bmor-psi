import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionDecoupleFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-- One dyadic Jacobi slice before summing the local corrections. -/
noncomputable def jacobiSliceFI (S : Finset ℕ) (w : ℕ → ℂ) (z y : GaussianInt) : ℂ :=
  ∑ d ∈ S, if (d : ℤ) ∣ gCross z y then w d * (jacobiSym (z.re * y.re) d : ℂ) else 0

/-- The common bilinear form for a local kernel and a Jacobi kernel. -/
noncomputable def localFormFI (D₀ D₁ k m : ℕ) (F : GaussianInt → GaussianInt → ℝ)
    (G : GaussianInt → GaussianInt → ℂ) (β α : GaussianInt → ℂ) : ℂ :=
  ∑ z ∈ gBoxAll D₀ D₁, ∑ y ∈ gBoxAll D₀ D₁,
    if (m : ℤ) ∣ gCross z y then
      β z * α y * ((((validWMod2 k 3 z y).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
        (F z y : ℂ) * G z y
    else 0

private lemma odd_of_primeFactors_subset_fi {a : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hS : ∀ p ∈ S, Odd p) (hs : a.primeFactors ⊆ S) : Odd a := by
  by_contra he
  have hd : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
  have ho : Odd 2 := hS _ (hs (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩))
  exact (by decide : ¬ Odd (2 : ℕ)) ho

private lemma sqfSupportSet_empty_fi {M : ℕ} (hM : 1 ≤ M) :
    sqfSupportSet ∅ M = {1} := by
  ext n
  simp only [sqfSupportSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h, _⟩, _, hs⟩
    by_contra hn
    have hm := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn, Nat.minFac_dvd n, by omega⟩
    exact Finset.notMem_empty _ (hs hm)
  · rintro rfl
    exact ⟨⟨le_rfl, hM⟩, squarefree_one, by simp⟩

/-- The sums of absolute local costs over the actual truncated supports. -/
noncomputable def localCostFI (S : Finset ℕ) (M R : ℕ) (B : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ sqfSupportSet S M, ∑ b ∈ (fullSupportSet S R).filter (fun b => Nat.Coprime a b), B a b

theorem localFormFI_prodTrunc {D₀ D₁ k m M R : ℕ} {S : Finset ℕ}
    (hM : 1 ≤ M) (hS : ∀ p ∈ S, Odd p)
    (G : GaussianInt → GaussianInt → ℂ) (β α : GaussianInt → ℂ)
    {B : ℕ → ℕ → ℝ}
    (h : ∀ a b : ℕ, 1 ≤ a → Odd a → Squarefree a → 1 ≤ b → Odd b →
      ‖localFormFI D₀ D₁ k m (tripleLocalWeight 1 a b) G β α‖ ≤ B a b) :
    ‖localFormFI D₀ D₁ k m (prodTruncRatio S ∅ M R) G β α‖ ≤ localCostFI S M R B := by
  let A := sqfSupportSet S M
  let T := fun a => (fullSupportSet S R).filter (fun b => Nat.Coprime a b)
  have he : localFormFI D₀ D₁ k m (prodTruncRatio S ∅ M R) G β α =
      ∑ a ∈ A, ∑ b ∈ T a, localFormFI D₀ D₁ k m (tripleLocalWeight 1 a b) G β α := by
    unfold localFormFI
    simp only [prodTruncRatio, sqfSupportSet_empty_fi hM, Finset.sum_singleton, Complex.ofReal_sum]
    conv_rhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := A)]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_rhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := A)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hd : (m : ℤ) ∣ gCross z y
    · simp only [hd, ↓reduceIte, Finset.mul_sum, Finset.sum_mul, A, T]
    · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_))
  obtain ⟨ha', hsq, has⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb', hbs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hb).1
  have ha1 := (Finset.mem_Icc.mp ha').1
  have hb1 := (Finset.mem_Icc.mp hb').1
  exact h a b ha1 (odd_of_primeFactors_subset_fi ha1 hS has) hsq hb1
    (odd_of_primeFactors_subset_fi hb1 hS hbs)


noncomputable def localL2FI (D₁ : ℕ) (B : ℝ) (a b : ℕ) : ℝ :=
  ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
    ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ)) * B * (16 * (D₁ : ℝ))

noncomputable def localLinfFI (D₁ k m : ℕ) (B : ℝ) (a b : ℕ) : ℝ :=
  ((8 : ℝ) ^ a.primeFactors.card * (a : ℝ)) *
    ((54 : ℝ) ^ b.primeFactors.card * (b : ℝ) ^ 4 * (b.divisors.card : ℝ)) *
    (m : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B * Real.sqrt (16 * (D₁ : ℝ))

noncomputable def jacobiL2FI (D D₁ L T q : ℕ) (U : ℝ) : ℝ :=
  let F := 2 * L + 2
  Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) *
    Real.sqrt (8 * (T : ℝ) * ((2 / (q : ℝ)) * ((F : ℝ) + 12 * (D : ℝ)) ^ 2 +
      48 * (D : ℝ) * ((F : ℝ) + 12 * (D : ℝ))) +
      4 * ((F : ℝ) + (q : ℝ) ^ 6 / (4 * (F : ℝ))) * ((T : ℝ) / (D : ℝ)) * U)

noncomputable def jacobiPvFI (D D₁ L T q : ℕ) : ℝ :=
  jacobiL2FI D D₁ L T q ((q : ℝ) * (2 * (L : ℝ) + 1) +
    16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2))

noncomputable def jacobiHbFI (D D₁ L T q : ℕ) (C ε : ℝ) : ℝ :=
  jacobiL2FI D D₁ L T q ((q : ℝ) + 4 * C * (((L : ℝ) * (2 * (D : ℝ))) ^ ε) *
    (4 * (q : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ))))

noncomputable def jacobiSeamFI (D D₁ L t : ℕ) : ℝ :=
  Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) *
    Real.sqrt (((t + 1 : ℕ) : ℝ) * (((t : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) +
      (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ t : ℕ) : ℝ))))

/-- Local corrections summed across a dyadic Pólya–Vinogradov block. -/
theorem localFormFI_pv {D D₀ D₁ L T q m M R k : ℕ} {S A : Finset ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hq : 1 ≤ q) (hqD : q ≤ 2 * D)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁₂ : D₁ ≤ 2 * D₀) (hD₁L : D₁ ≤ L ^ 2)
    (hM : 1 ≤ M) (hS : ∀ p ∈ S, Odd p) (hA : A ⊆ oddSqfDyadicDiv D T)
    (w : ℕ → ℂ) (hw : ∀ d ∈ A, ‖w d‖ ≤ 1)
    (β α : GaussianInt → ℂ) (hβ : ∀ z, ‖β z‖ ≤ 1) (hα : ∀ z, ‖α z‖ ≤ 1) :
    ‖localFormFI D₀ D₁ k m (prodTruncRatio S ∅ M R) (jacobiSliceFI A w) β α‖ ≤
      localCostFI S M R (localL2FI D₁ (jacobiPvFI D D₁ L T q)) := by
  apply localFormFI_prodTrunc hM hS
  intro a b ha hoa hsq hb hob
  exact decoupled_triple_l2_bound (k := k) hD₀ hD₀₁ hm ha hoa hsq hb hob (jacobiSliceFI A w)
    (B_op := jacobiPvFI D D₁ L T q) (by unfold jacobiPvFI jacobiL2FI; dsimp only; positivity)
    (fun _ hr => bilinear_jacobi_line_pv_FI hr hD hq hqD hD₀ hD₀₁ hD₁₂ hD₁L hA w hw) β α hβ hα

/-- Local corrections summed across a dyadic quadratic large sieve block. -/
theorem localFormFI_hb {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {D D₀ D₁ L T q m M R k : ℕ} {S A : Finset ℕ},
      1 ≤ m → 1 ≤ L → 1 ≤ D → 1 ≤ q → q ≤ 2 * D →
      1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      1 ≤ M → (∀ p ∈ S, Odd p) → A ⊆ oddSqfDyadicDiv D T →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k m (prodTruncRatio S ∅ M R) (jacobiSliceFI A w) β α‖ ≤
        localCostFI S M R (localL2FI D₁ (jacobiHbFI D D₁ L T q C ε)) := by
  obtain ⟨C, hC, h⟩ := bilinear_jacobi_line_hb_FI hε
  refine ⟨C, hC, ?_⟩
  intro D D₀ D₁ L T q m M R k S A hm hL hD hq hqD hD₀ hD₀₁ hD₁₂ hD₁L hM hS hA w hw β α hβ hα
  apply localFormFI_prodTrunc hM hS
  intro a b ha hoa hsq hb hob
  exact decoupled_triple_l2_bound (k := k) hD₀ hD₀₁ hm ha hoa hsq hb hob (jacobiSliceFI A w)
    (B_op := jacobiHbFI D D₁ L T q C ε) (by unfold jacobiHbFI jacobiL2FI; dsimp only; positivity)
    (fun _ hr => h hr hL hD hq hqD hD₀ hD₀₁ hD₁₂ hD₁L hA w hw) β α hβ hα

/-- Local corrections in the range where the Jacobi modulus has size near L. -/
theorem localFormFI_seam :
    ∃ L₀ : ℕ, ∀ {D D₀ D₁ L T t m M R k : ℕ} {S A : Finset ℕ},
      1 ≤ m → L₀ ≤ L →
      (L : ℝ) ^ (99 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ T → (T : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      1 ≤ t → 2 ^ t ≤ L →
      1 ≤ M → (∀ p ∈ S, Odd p) → A ⊆ oddSqfDyadicDiv D T →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k m (prodTruncRatio S ∅ M R) (jacobiSliceFI A w) β α‖ ≤
        localCostFI S M R (localLinfFI D₁ k m (jacobiSeamFI D D₁ L t)) := by
  obtain ⟨L₀, h⟩ := bilinear_jacobi_line_seam_FI
  refine ⟨L₀, ?_⟩
  intro D D₀ D₁ L T t m M R k S A hm hL hDl hDh hT hTh hD₀ hD₀₁ hD₁₂ hD₁L ht htL hM hS hA w hw β α hβ hα
  apply localFormFI_prodTrunc hM hS
  intro a b ha hoa hsq hb hob
  refine decoupled_triple_linf_bound (k := k) (by omega : 1 ≤ D₀) hD₀₁ hm ha hoa hsq hb hob
    (jacobiSliceFI A w) (B_seam := jacobiSeamFI D D₁ L t)
    (by unfold jacobiSeamFI; positivity) ?_ β α hβ hα
  intro r hr u v H hH hv
  refine (h hr hL hDl hDh hT hTh hD₀ hD₀₁ hD₁₂ hD₁L ht htL hA w hw u v hH hv).trans ?_
  unfold jacobiSeamFI
  rw [mul_right_comm (((t + 1 : ℕ) : ℝ)) (H ^ 2), Real.sqrt_mul (by positivity), Real.sqrt_sq hH.le]
  exact le_of_eq (by ring)


/-- Polar weight normalized to have norm at most one everywhere. -/
noncomputable def polarTwistFI (D₀ D₁ : ℕ) (m : ℤ) (β : GaussianInt → ℂ)
    (z : GaussianInt) : ℂ :=
  if z ∈ gBoxAll D₀ D₁ then
    β z * ((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) * gAngCharM m z /
      (((D₀ : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)
  else 0

lemma norm_polarTwistFI_le {D₀ D₁ : ℕ} (hD₀ : 1 ≤ D₀)
    (m : ℤ) {β : GaussianInt → ℂ} (hβ : ∀ z, ‖β z‖ ≤ 1) (z : GaussianInt) :
    ‖polarTwistFI D₀ D₁ m β z‖ ≤ 1 := by
  unfold polarTwistFI
  split_ifs with hz
  · have h0 : (0 : ℝ) < (D₀ : ℝ) := by positivity
    have hz0 : (D₀ : ℝ) ≤ (z.norm : ℝ) := by
      exact_mod_cast (mem_gBoxAll_iff.mp hz).2.2.1
    have hnorm := Real.rpow_le_rpow_of_nonpos h0 hz0 (by norm_num : -(1 : ℝ) / 4 ≤ 0)
    have hz1 := h0.trans_le hz0
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    calc _ ≤ 1 * ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) * 1 :=
          mul_le_mul (mul_le_mul (hβ z) hnorm (by positivity) zero_le_one)
            (norm_gAngCharM_le_one m z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp

private lemma polarTwistFI_algebra (a b x y u v p q r s t w : ℂ) (hw : w ≠ 0) :
    a * b * p * q * (r * (s * (x * u) * (y * v)) * t) =
      r * s * w ^ 2 * ((a * x * u / w) * (b * y * v / w) * p * q * t) := by
  field_simp

set_option maxHeartbeats 500000 in
/-- Pass a uniform bound for unit weights through the angular Fejér expansion. -/
theorem localFormFI_fejer {D₀ D₁ k r K : ℕ} {δ ε : ℝ}
    (hD₀ : 1 ≤ D₀) (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε : 0 < ε) (hεδ : ε ≤ δ / 4)
    (F : GaussianInt → GaussianInt → ℝ) (G : GaussianInt → GaussianInt → ℂ)
    {B : ℝ}
    (h : ∀ u v : GaussianInt → ℂ, (∀ z, ‖u z‖ ≤ 1) → (∀ z, ‖v z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r F G u v‖ ≤ B)
    (β α : GaussianInt → ℂ) (hβ : ∀ z, ‖β z‖ ≤ 1) (hα : ∀ z, ‖α z‖ ≤ 1) :
    ‖localFormFI D₀ D₁ k r F (fun z y => (polarFejerKernel δ ε K z y : ℂ) * G z y) β α‖ ≤
      ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
        ((2 * Real.pi * ((2 * δ ^ (-(1 : ℝ) / 2)) ^ 2) *
          ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) * B) := by
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let c := fejerCoeff (polarRampProf δ ε) K
  let U : ℝ := (D₀ : ℝ) ^ (-(1 : ℝ) / 4)
  have hU : 0 < U := by unfold U; positivity
  have hUne : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have he : localFormFI D₀ D₁ k r F (fun z y => (polarFejerKernel δ ε K z y : ℂ) * G z y) β α =
      ∑ m ∈ I, ((2 * Real.pi : ℂ) * (c m * c (-m)) * (U : ℂ) ^ 2) *
        localFormFI D₀ D₁ k r F G (polarTwistFI D₀ D₁ m β) (polarTwistFI D₀ D₁ (-m) α) := by
    unfold localFormFI
    conv_rhs =>
      enter [2, m]
      rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun z hz => ?_
    conv_rhs =>
      enter [2, m]
      rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hr : (r : ℤ) ∣ gCross z y
    · have hz' : 0 < z.norm := by have := (mem_gBoxAll_iff.mp hz).2.2.1; omega
      have hy' : 0 < y.norm := by have := (mem_gBoxAll_iff.mp hy).2.2.1; omega
      simp only [hr, ↓reduceIte, polarFejerKernel_eq_sum hδ hδ16 hε hεδ K hz' hy',
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [polarTwistFI, hz, hy, ↓reduceIte, c]
      exact polarTwistFI_algebra _ _ _ _ _ _ _ _ _ _ _ _ hUne
    · simp [hr]
  rw [he]
  have hB := (norm_nonneg _).trans (h β α hβ hα)
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hU.le, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat, sq (2 * δ ^ (-(1 : ℝ) / 2))]
  apply mul_le_mul _ (h _ _ (norm_polarTwistFI_le hD₀ m hβ)
    (norm_polarTwistFI_le hD₀ (-m) hα)) (norm_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (norm_fejerCoeff_polarRampProf_le hδ hδ16 hε hεδ K m)
    (norm_fejerCoeff_polarRampProf_le hδ hδ16 hε hεδ K (-m)) (norm_nonneg _) (by positivity)


lemma cross_sq_dvd_iff_fi {n d b : ℕ} (hs : Squarefree d) (hb : b ∣ d) :
    d * b ∣ n ↔ d ∣ n ∧ b ^ 2 ∣ n := by
  obtain ⟨a, rfl⟩ := hb
  have hc : Nat.Coprime b a := Nat.coprime_of_squarefree_mul hs
  constructor
  · intro hd
    refine ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans ?_ hd⟩
    rw [sq, mul_right_comm b a]
    exact dvd_mul_right _ _
  · intro h
    rw [mul_right_comm b a, ← sq]
    exact (hc.pow_left 2).mul_dvd_of_dvd_of_dvd h.2 (dvd_trans (dvd_mul_left _ _) h.1)

private lemma clean_char_eq_fi {d : ℕ} (hd : 1 ≤ d) (ho : Odd d) (hs : Squarefree d)
    {z y : GaussianInt} (hcr : gCross z y ≠ 0) :
    (if d ∈ (qClean z y).divisors then (jacobiSym (z.re * y.re) d : ℂ) else 0) =
    (∑ U ∈ d.primeFactors.powerset, (-1 : ℂ) ^ U.card *
      (if (d : ℤ) ∣ gCross z y ∧ (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y
       then (1 : ℂ) else 0)) * (jacobiSym (z.re * y.re) d : ℂ) := by
  have hpr : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hex := prod_exact_dvd_eq_sum hpr (fun _ => 1) (gCross z y)
  simp only [pow_one, Nat.prod_primeFactors_of_squarefree hs] at hex
  have hmul : ∀ U ∈ d.primeFactors.powerset,
      (↑(d * ∏ p ∈ U, p) : ℤ) ∣ gCross z y ↔
        (d : ℤ) ∣ gCross z y ∧ (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y := by
    intro U hU
    have hb : (∏ p ∈ U, p) ∣ d := by
      conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
      exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hU)
    simp only [Int.natCast_dvd]
    exact cross_sq_dvd_iff_fi hs hb
  have hsums := Finset.sum_congr (rfl : d.primeFactors.powerset = _) (fun U hU =>
    congrArg (fun x : ℂ => (-1 : ℂ) ^ U.card * x) (if_congr (hmul U hU)
      (rfl : (1 : ℂ) = 1) (rfl : (0 : ℂ) = 0)))
  rw [← hsums, ← hex]
  by_cases hj : jacobiSym (z.re * y.re) d = 0
  · simp [hj]
  have hnd : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ z.re := by
    intro p hp hdiv
    have : NeZero d := ⟨by omega⟩
    apply hj
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    intro hcop
    have hh : p ∣ Int.gcd (z.re * y.re) (d : ℤ) := by
      rw [Int.gcd_def, Int.natAbs_natCast]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_mul_of_dvd_left hdiv _)) (Nat.dvd_of_mem_primeFactors hp)
    rw [hcop] at hh
    exact (hpr p hp).not_dvd_one hh
  have hiff : d ∈ (qClean z y).divisors ↔ ∀ p ∈ d.primeFactors,
      (p : ℤ) ∣ gCross z y ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z y := by
    rw [mem_divisors_qClean_iff hd ho hs hcr]
    exact ⟨fun h p hp => ⟨(h p hp).1, (h p hp).2.1⟩,
      fun h p hp => ⟨(h p hp).1, (h p hp).2, hnd p hp⟩⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp_all only [one_mul, zero_mul]


noncomputable def squareFiltersFI (A : Finset ℕ) (P : ℕ) : Finset (Finset ℕ) :=
  (A.biUnion fun d => d.primeFactors.powerset).filter (fun U => (∏ p ∈ U, p) ≤ P)

noncomputable def jacobiCleanSliceFI (A : Finset ℕ) (w : ℕ → ℂ) (P : ℕ)
    (z y : GaussianInt) : ℂ :=
  ∑ U ∈ squareFiltersFI A P,
    if (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y then
      (-1 : ℂ) ^ U.card * jacobiSliceFI (A.filter (fun d => U ⊆ d.primeFactors)) w z y
    else 0

/-- Remove exact valuations by Möbius inversion and restrict the extra square
moduli to the square-divisor cutoff for good pairs. -/
theorem jacobiCleanSliceFI_eq {A : Finset ℕ} {P : ℕ} {z y : GaussianInt}
    (hA : ∀ d ∈ A, 1 ≤ d ∧ Odd d ∧ Squarefree d)
    (hcr : gCross z y ≠ 0)
    (hP : ∀ b : ℕ, P < b → ¬ ((b ^ 2 : ℕ) : ℤ) ∣ gCross z y) (w : ℕ → ℂ) :
    jacobiCleanSliceFI A w P z y =
      ∑ d ∈ A.filter (fun d => d ∈ (qClean z y).divisors),
        w d * (jacobiSym (z.re * y.re) d : ℂ) := by
  let B := squareFiltersFI A P
  let f := fun (U : Finset ℕ) (d : ℕ) =>
    (-1 : ℂ) ^ U.card * (if (d : ℤ) ∣ gCross z y ∧ (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y
      then (1 : ℂ) else 0) * (w d * (jacobiSym (z.re * y.re) d : ℂ))
  have hex : jacobiCleanSliceFI A w P z y =
      ∑ U ∈ B, ∑ d ∈ A, if U ⊆ d.primeFactors then f U d else 0 := by
    unfold jacobiCleanSliceFI
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold jacobiSliceFI
    rw [Finset.sum_filter]
    by_cases hu : (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y
    · rw [ite_eq_left hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : (d : ℤ) ∣ gCross z y <;> by_cases hs : U ⊆ d.primeFactors <;>
        simp only [f, hd, hu, hs, and_true, ↓reduceIte, mul_one, mul_zero, zero_mul]
    · simp only [f, hu, and_false, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
  rw [hex, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs : B.filter (fun U => U ⊆ d.primeFactors) ⊆ d.primeFactors.powerset :=
    fun _ hU => Finset.mem_powerset.mpr (Finset.mem_filter.mp hU).2
  have he : ∑ U ∈ B, (if U ⊆ d.primeFactors then f U d else 0) =
      ∑ U ∈ d.primeFactors.powerset, f U d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_subset hs fun U hU hn => ?_
    have hgt : P < ∏ p ∈ U, p := by
      by_contra! hle
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨d, hd, hU⟩, hle⟩, Finset.mem_powerset.mp hU⟩)
    simp only [f, hP _ hgt, and_false, ↓reduceIte, mul_zero, zero_mul]
  rw [he]
  obtain ⟨hd1, ho, hsq⟩ := hA d hd
  have hc := clean_char_eq_fi hd1 ho hsq hcr
  dsimp only [f]
  rw [← Finset.sum_mul, mul_left_comm, ← hc, mul_ite, mul_zero]


/-- Explicit costs of the three estimates, split at L^(1/4) and L^(99/100). -/
noncomputable def sliceCostFI (D D₁ L T q t k r : ℕ) (S : Finset ℕ)
    (M R : ℕ) (C η : ℝ) : ℝ :=
  if (D : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) then
    localCostFI S M R (localL2FI D₁ (jacobiPvFI D D₁ L T q))
  else if (D : ℝ) < (L : ℝ) ^ (99 / 100 : ℝ) then
    localCostFI S M R (localL2FI D₁ (jacobiHbFI D D₁ L T q C η))
  else localCostFI S M R (localLinfFI D₁ k r (jacobiSeamFI D D₁ L t))

/-- A uniform bound for each truncated Jacobi slice, with the Fejér kernel and
an auxiliary divisibility condition. The cost is explicit in all truncation parameters. -/
theorem decoupled_fejer_prodTrunc_jacobi_bound {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ {D D₀ D₁ L T q t k r M R K : ℕ} {S A : Finset ℕ} {δ ε : ℝ},
      1 ≤ r → L₀ ≤ L → 1 ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ q → q ≤ 2 * D → 1 ≤ t → 2 ^ t ≤ L →
      1 ≤ T → (T : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      1 ≤ M → (∀ p ∈ S, Odd p) → A ⊆ oddSqfDyadicDiv D T →
      0 < δ → δ ≤ 1 / 16 → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiSliceFI A w z y) β α‖ ≤
      ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
        ((2 * Real.pi * ((2 * δ ^ (-(1 : ℝ) / 2)) ^ 2) *
          ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) * sliceCostFI D D₁ L T q t k r S M R C η) := by
  obtain ⟨C, hC, hb⟩ := localFormFI_hb hη
  obtain ⟨L₀, hseam⟩ := localFormFI_seam
  refine ⟨C, hC, max 1 L₀, ?_⟩
  intro D D₀ D₁ L T q t k r M R K S A δ ε hr hL hD hDh hq hqD ht htL hT hTh
    hD₀ hD₀₁ hD₁₂ hD₁L hM hS hA hδ hδ16 hε hεδ w hw β α hβ hα
  have hD₀' : 1 ≤ D₀ := by omega
  refine localFormFI_fejer hD₀' hδ hδ16 hε hεδ _ _ ?_ β α hβ hα
  intro u v hu hv
  unfold sliceCostFI
  split_ifs with hp hq'
  · exact localFormFI_pv hr hD hq hqD hD₀' hD₀₁ hD₁₂ hD₁L hM hS hA w hw u v hu hv
  · exact hb hr (le_trans (le_max_left _ _) hL) hD hq hqD hD₀' hD₀₁ hD₁₂ hD₁L
      hM hS hA w hw u v hu hv
  · exact hseam hr (le_trans (le_max_right _ _) hL) (le_of_not_gt hq') hDh hT hTh
      hD₀ hD₀₁ hD₁₂ hD₁L ht htL hM hS hA w hw u v hu hv


/-- Sum the uniform block estimates over the square filters coming from exact valuations. -/
theorem localFormFI_clean_le {D₀ D₁ k r P : ℕ} {A : Finset ℕ} {w : ℕ → ℂ}
    {F : GaussianInt → GaussianInt → ℝ} {H : GaussianInt → GaussianInt → ℂ}
    {β α : GaussianInt → ℂ} {B : ℕ → ℝ}
    (h : ∀ U ∈ squareFiltersFI A P,
      ‖localFormFI D₀ D₁ k (Nat.lcm r ((∏ p ∈ U, p) ^ 2)) F
        (fun z y => H z y * jacobiSliceFI (A.filter (fun d => U ⊆ d.primeFactors)) w z y)
        β α‖ ≤ B (Nat.lcm r ((∏ p ∈ U, p) ^ 2))) :
    ‖localFormFI D₀ D₁ k r F (fun z y => H z y * jacobiCleanSliceFI A w P z y) β α‖ ≤
      ∑ U ∈ squareFiltersFI A P, B (Nat.lcm r ((∏ p ∈ U, p) ^ 2)) := by
  let I := squareFiltersFI A P
  let b := fun U : Finset ℕ => (∏ p ∈ U, p) ^ 2
  let V := fun U : Finset ℕ => localFormFI D₀ D₁ k (Nat.lcm r (b U)) F
    (fun z y => H z y * jacobiSliceFI (A.filter (fun d => U ⊆ d.primeFactors)) w z y) β α
  have he : localFormFI D₀ D₁ k r F (fun z y => H z y * jacobiCleanSliceFI A w P z y) β α =
      ∑ U ∈ I, (-1 : ℂ) ^ U.card * V U := by
    dsimp only [V, localFormFI]
    conv_rhs =>
      enter [2, U]
      rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_rhs =>
      enter [2, U]
      rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : ∀ U : Finset ℕ, (↑(Nat.lcm r (b U)) : ℤ) ∣ gCross z y ↔
        (r : ℤ) ∣ gCross z y ∧ ((b U : ℕ) : ℤ) ∣ gCross z y := fun U => by
      rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
    by_cases hr : (r : ℤ) ∣ gCross z y
    · simp only [jacobiCleanSliceFI, hiff, hr, true_and, ↓reduceIte, Finset.mul_sum, b]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> ring
    · simp only [hiff, hr, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U hU => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h U hU

theorem squareFiltersFI_prod_bounds {A : Finset ℕ} {P : ℕ}
    {U : Finset ℕ} (hU : U ∈ squareFiltersFI A P) :
    1 ≤ (∏ p ∈ U, p) ∧ (∏ p ∈ U, p) ≤ P := by
  obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hU
  obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hs
  exact ⟨Finset.prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hd hp)).pos, hle⟩


/-- Fejér estimate for the full square-filtered character sum. -/
theorem fejer_clean_jacobi_bound_fi {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ {D D₀ D₁ L T q t k r M R K P : ℕ} {S A : Finset ℕ} {δ ε : ℝ},
      1 ≤ r → L₀ ≤ L → 1 ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ q → q ≤ 2 * D → 1 ≤ t → 2 ^ t ≤ L →
      1 ≤ T → (T : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      1 ≤ M → (∀ p ∈ S, Odd p) → A ⊆ oddSqfDyadicDiv D T →
      0 < δ → δ ≤ 1 / 16 → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α‖ ≤
      ∑ U ∈ squareFiltersFI A P, ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
        ((2 * Real.pi * ((2 * δ ^ (-(1 : ℝ) / 2)) ^ 2) *
          ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) *
            sliceCostFI D D₁ L T q t k (Nat.lcm r ((∏ p ∈ U, p) ^ 2)) S M R C η) := by
  obtain ⟨C, hC, L₀, hb⟩ := decoupled_fejer_prodTrunc_jacobi_bound hη
  refine ⟨C, hC, L₀, ?_⟩
  intro D D₀ D₁ L T q t k r M R K P S A δ ε hr hL hD hDh hq hqD ht htL hT hTh
    hD₀ hD₀₁ hD₁₂ hD₁L hM hS hA hδ hδ16 hε hεδ w hw β α hβ hα
  refine localFormFI_clean_le (B := fun m => ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
    ((2 * Real.pi * ((2 * δ ^ (-(1 : ℝ) / 2)) ^ 2) * ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) *
      sliceCostFI D D₁ L T q t k m S M R C η)) ?_
  intro U hU
  have hp := (squareFiltersFI_prod_bounds hU).1
  have hpos : 1 ≤ Nat.lcm r ((∏ p ∈ U, p) ^ 2) := Nat.lcm_pos hr (pow_pos hp _)
  exact hb hpos hL hD hDh hq hqD ht htL hT hTh hD₀ hD₀₁ hD₁₂ hD₁L
    hM hS (Finset.Subset.trans (Finset.filter_subset _ _) hA)
    hδ hδ16 hε hεδ w (fun d hd => hw d (Finset.mem_filter.mp hd).1) β α hβ hα

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
