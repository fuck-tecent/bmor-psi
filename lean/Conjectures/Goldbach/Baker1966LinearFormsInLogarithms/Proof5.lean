import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof2
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof3
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof4

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Sized.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Height Real Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

def Sized (δ : ℕ) (G : ℝ) (x : K) : Prop :=
  0 < δ ∧ (δ : ℝ) ≤ G ∧ IsIntegral ℤ ((δ : K) * x) ∧ house ((δ : K) * x) ≤ G

lemma house_neg' (x : K) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem exists_int_eq_mul {y : K} (hy : IsIntegral ℤ y) (hy0 : y ≠ 0) :
    ∃ (N : ℤ) (z : K), N ≠ 0 ∧ (N : K) = y * z ∧ IsIntegral ℤ z ∧
      house z ≤ house y ^ (finrank ℚ K - 1) ∧ |(N : ℝ)| ≤ house y ^ finrank ℚ K := by
  set Y : 𝓞 K := ⟨y, hy⟩
  have hY0 : Y ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
  set N : ℤ := Algebra.norm ℤ Y with hN
  have hN0 : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hY0
  obtain ⟨Z, hZ⟩ : Y ∣ algebraMap ℤ (𝓞 K) N := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 K) Y
    rwa [Algebra.intNorm_eq_norm] at this
  have hZK : (N : K) = y * (Z : K) := by
    have h1 := congrArg (algebraMap (𝓞 K) K) hZ
    rw [algebraMap_int_eq, eq_intCast, map_intCast, map_mul] at h1
    exact h1

  have hc : ((Algebra.norm ℚ y : ℚ) : ℝ) = (N : ℝ) := by
    rw [show Algebra.norm ℚ y = Algebra.norm ℚ (Y : K) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  have hnorm : ∀ τ : K →+* ℂ, |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := by
    intro τ
    have := norm_norm_le_norm_mul_house_pow y τ
    rwa [← Rat.norm_cast_real, Real.norm_eq_abs, hc] at this
  have hτN : ∀ τ : K →+* ℂ, |(N : ℝ)| = ‖τ y‖ * ‖τ (Z : K)‖ := by
    intro τ
    rw [← norm_mul, ← map_mul, ← hZK, map_intCast, Complex.norm_intCast]
  refine ⟨N, Z, hN0, hZK, Z.isIntegral_coe, ?_, ?_⟩
  · refine house_le_of (pow_nonneg (house_nonneg _) _) fun τ ↦ ?_
    have hτ : 0 < ‖τ y‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hy0)
    have h1 := hnorm τ
    rw [hτN τ] at h1
    exact le_of_mul_le_mul_left h1 hτ
  · obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have hD : 1 ≤ finrank ℚ K := finrank_pos
    calc |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := hnorm τ
      _ ≤ house y * house y ^ (finrank ℚ K - 1) :=
          mul_le_mul_of_nonneg_right (norm_embedding_le_house y τ) (pow_nonneg (house_nonneg _) _)
      _ = house y ^ finrank ℚ K := by rw [← pow_succ', Nat.sub_add_cancel hD]

theorem logHeight₁_le_of_isIntegral {y : K} (hy : IsIntegral ℤ y) {G : ℝ} (hG : 1 ≤ G)
    (hyG : house y ≤ G) : logHeight₁ y ≤ finrank ℚ K * log G := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, log⁺ (v y) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      have h1 : v y ≤ 1 := by
        have := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
        rwa [FinitePlace.norm_embedding_eq] at this
      rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v y)]
      exact h1
  rw [hfin, add_zero]
  have hlogG : 0 ≤ log G := log_nonneg hG
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v y)
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log G := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hv : v y ≤ G := by
          rw [← InfinitePlace.norm_embedding_eq]
          exact (norm_embedding_le_house y _).trans hyG
        rw [posLog_apply]
        refine max_le hlogG ?_
        rcases (apply_nonneg v y).eq_or_lt with h0 | h0
        · rw [← h0, log_zero]; exact hlogG
        · exact log_le_log h0 hv
    _ = finrank ℚ K * log G := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

namespace Sized

variable {δ δ₁ δ₂ c : ℕ} {G G' G₁ G₂ Gc : ℝ} {x y : K}

lemma one_le (h : Sized δ G x) : 1 ≤ G :=
  (Nat.one_le_cast.mpr h.1).trans h.2.1

lemma mono (h : Sized δ G x) (hG : G ≤ G') : Sized δ G' x :=
  ⟨h.1, h.2.1.trans hG, h.2.2.1, h.2.2.2.trans hG⟩

lemma norm_le (h : Sized δ G x) (σ : K →+* ℂ) : ‖σ x‖ ≤ G := by
  have h1 := (norm_embedding_le_house ((δ : K) * x) σ).trans h.2.2.2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr h.1)).trans h1

lemma house_le (h : Sized δ G x) : house x ≤ G :=
  house_le_of (zero_le_one.trans h.one_le) h.norm_le

theorem logHeight₁_le (h : Sized δ G x) : logHeight₁ x ≤ 2 * finrank ℚ K * log G := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have e : x = ((δ : K) * x) * (δ : K)⁻¹ := by field_simp
  have h1 := logHeight₁_le_of_isIntegral h.2.2.1 h.one_le h.2.2.2
  have h2 := logHeight₁_natCast_le (K := K) δ
  rw [totalWeight_eq_finrank] at h2
  have h3 : log δ ≤ log G := log_le_log (Nat.cast_pos.mpr h.1) h.2.1
  have h4 : (finrank ℚ K : ℝ) * log δ ≤ finrank ℚ K * log G :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  calc logHeight₁ x = logHeight₁ (((δ : K) * x) * (δ : K)⁻¹) := by rw [← e]
    _ ≤ logHeight₁ ((δ : K) * x) + logHeight₁ ((δ : K)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((δ : K) * x) + logHeight₁ (δ : K) := by rw [logHeight₁_inv]
    _ ≤ 2 * finrank ℚ K * log G := by linarith

lemma zero : Sized 1 1 (0 : K) :=
  ⟨one_pos, by simp, by simpa using isIntegral_zero, by
    have := house_intCast (K := K) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp [this]⟩

lemma intCast (z : ℤ) : Sized 1 (max 1 |(z : ℝ)|) (z : K) := by
  refine ⟨one_pos, by simp, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]; exact isIntegral_intCast z
  · rw [Nat.cast_one, one_mul, house_intCast]
    push_cast
    exact le_max_right _ _

lemma one : Sized 1 1 (1 : K) := by
  simpa using intCast (K := K) 1

lemma natCast (n : ℕ) : Sized 1 (max 1 n) (n : K) := by
  simpa using intCast (K := K) n

lemma neg (h : Sized δ G x) : Sized δ G (-x) :=
  ⟨h.1, h.2.1, by rw [mul_neg]; exact h.2.2.1.neg, by rw [mul_neg, house_neg']; exact h.2.2.2⟩

lemma den_mul (h : Sized δ G x) (hc : 0 < c) (hcG : (c : ℝ) ≤ Gc) :
    Sized (c * δ) (Gc * G) x := by
  have hGc : 1 ≤ Gc := (Nat.one_le_cast.mpr hc).trans hcG
  have e : ((c * δ : ℕ) : K) * x = (c : K) * ((δ : K) * x) := by push_cast; ring
  refine ⟨Nat.mul_pos hc h.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hcG h.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact (isIntegral_natCast c).mul h.2.2.1
  · rw [e, house_nat_mul]
    exact mul_le_mul hcG h.2.2.2 (house_nonneg _) (by linarith)

lemma add_same (h₁ : Sized δ G₁ x) (h₂ : Sized δ G₂ y) : Sized δ (G₁ + G₂) (x + y) := by
  have hG₂ := h₂.one_le
  refine ⟨h₁.1, by linarith [h₁.2.1], ?_, ?_⟩
  · rw [mul_add]; exact h₁.2.2.1.add h₂.2.2.1
  · rw [mul_add]; exact (house_add_le _ _).trans (add_le_add h₁.2.2.2 h₂.2.2.2)

lemma add (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x + y) := by
  have a := h₁.den_mul h₂.1 h₂.2.1
  have b := h₂.den_mul h₁.1 h₁.2.1
  rw [mul_comm δ₂ δ₁, mul_comm G₂ G₁] at a
  refine (a.add_same b).mono (le_of_eq ?_)
  ring

lemma sub (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x - y) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

lemma mul (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (G₁ * G₂) (x * y) := by
  have e : ((δ₁ * δ₂ : ℕ) : K) * (x * y) = ((δ₁ : K) * x) * ((δ₂ : K) * y) := by push_cast; ring
  have hG₁ := h₁.one_le
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h₁.2.1 h₂.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact h₁.2.2.1.mul h₂.2.2.1
  · rw [e]
    exact (house_mul_le _ _).trans
      (mul_le_mul h₁.2.2.2 h₂.2.2.2 (house_nonneg _) (by linarith))

lemma intCast_mul (h : Sized δ G x) (z : ℤ) : Sized δ (max 1 |(z : ℝ)| * G) ((z : K) * x) := by
  simpa only [one_mul] using (intCast (K := K) z).mul h

theorem inv (h : Sized δ G x) (hx : x ≠ 0) : ∃ δ' : ℕ, Sized δ' (G ^ finrank ℚ K) x⁻¹ := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hy0 : (δ : K) * x ≠ 0 := mul_ne_zero hδ hx
  have hG := h.one_le
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  obtain ⟨N, z, hN0, hNz, hz, hzh, hNh⟩ := exists_int_eq_mul h.2.2.1 hy0
  have hhy := h.2.2.2

  have key : (N : K) * x⁻¹ = (δ : K) * z := by
    rw [hNz]; field_simp
  have hGD : G ^ (finrank ℚ K - 1) * G = G ^ finrank ℚ K := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have hzG : house z ≤ G ^ (finrank ℚ K - 1) :=
    hzh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  have hδz : house ((δ : K) * z) ≤ G ^ finrank ℚ K := by
    rw [house_nat_mul, ← hGD, mul_comm]
    exact mul_le_mul hzG h.2.1 (Nat.cast_nonneg _) (by positivity)
  refine ⟨N.natAbs, Int.natAbs_pos.mpr hN0, ?_, ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    exact hNh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact (isIntegral_natCast δ).mul hz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key]
      exact ((isIntegral_natCast δ).mul hz).neg
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact hδz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key, house_neg']
      exact hδz

end Sized

theorem exists_sized (x : K) : ∃ (δ : ℕ) (G : ℝ), Sized δ G x := by
  have halg : IsAlgebraic ℤ x := IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ x)
  obtain ⟨m, s, hm, hs⟩ := halg.exists_nsmul_eq (𝓞 K)
  have hmx : (m : K) * x = (s : K) := by rw [← nsmul_eq_mul]; exact hs
  refine ⟨m, max m (house ((m : K) * x)), Nat.pos_of_ne_zero hm, le_max_left _ _, ?_,
    le_max_right _ _⟩
  rw [hmx]; exact s.isIntegral_coe

theorem exists_sized_finset {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ (δ : ℕ) (G : ℝ), 0 < δ ∧ (δ : ℝ) ≤ G ∧ ∀ i ∈ s, Sized δ G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, G, hδ, hδG, hs⟩ := ih
    obtain ⟨δa, Ga, hfa⟩ := exists_sized (f a)
    refine ⟨δa * δ, Ga * G, Nat.mul_pos hfa.1 hδ, ?_, fun i hi ↦ ?_⟩
    · push_cast
      exact mul_le_mul hfa.2.1 hδG (Nat.cast_nonneg _) (zero_le_one.trans hfa.one_le)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · have := hfa.den_mul hδ hδG
        rwa [mul_comm δ δa, mul_comm G Ga] at this
      · exact (hs i hi).den_mul hfa.1 hfa.2.1

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/MainStep.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset Height NumberField

namespace Matveev.Baker

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in

theorem main_step {N : ℕ} (σ : K →+* ℂ) {α : Fin N → K} {αn : K} {ℓ : Fin N → ℂ} {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (α r)) (hℓn : Complex.exp ℓn = σ αn)
    (hℓ0 : ∀ r, ℓ r ≠ 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ L₀ : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin N → K),
      Sized δ B β₀ → (∀ r, Sized δ B (β r)) →
      ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ B ^ (-C₁) →
      ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L₀) ∧
        |bn| ≤ L₀ ∧ ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  classical
  set D := Module.finrank ℚ K with hD

  set E : ℝ := 1 + ∑ r, ‖ℓ r‖ with hE
  set Bℓ : ℝ := ‖ℓn‖ + 1 + ∑ r, ‖ℓ r‖ with hBℓ
  set Bd : ℝ := ∑ r, |log ‖ℓ r‖| with hBd
  set Hα : ℝ := logHeight₁ αn + ∑ r, logHeight₁ (α r) with hHα
  set g : ℝ := 2 * D + 1 with hg
  have hsum0 : 0 ≤ ∑ r, ‖ℓ r‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE1 : 1 ≤ E := le_add_of_nonneg_right hsum0
  have hℓE : ∀ r, ‖ℓ r‖ ≤ E := fun r ↦ by
    have := single_le_sum (f := fun r ↦ ‖ℓ r‖) (fun _ _ ↦ norm_nonneg _) (mem_univ r)
    linarith only [this, hE]
  have hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ := fun r ↦ by
    linarith only [hℓE r, norm_nonneg ℓn, hE, hBℓ]
  have hℓnB : ‖ℓn‖ ≤ Bℓ := by linarith only [hBℓ, hsum0]
  have hBd0 : 0 ≤ Bd := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd := fun r ↦
    single_le_sum (f := fun r ↦ |log ‖ℓ r‖|) (fun _ _ ↦ abs_nonneg _) (mem_univ r)
  have hg1 : 1 ≤ g := by rw [hg]; have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith only [this]

  obtain ⟨δa, Ga, hδa, hδGa, hsz⟩ :=
    exists_sized_finset Finset.univ (Fin.cons αn α : Fin (N + 1) → K)
  have sα : ∀ r, Sized δa Ga (α r) := fun r ↦ by
    have := hsz r.succ (mem_univ _); rwa [Fin.cons_succ] at this
  have sαn : Sized δa Ga αn := by
    have := hsz 0 (mem_univ _); rwa [Fin.cons_zero] at this
  have hGa : 1 ≤ Ga := sαn.one_le
  set CK := siegelConst K with hCK
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa

  set m := 4 * D + 5 with hm
  set M := mexp N m with hM
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_a (M * (2 * N + 3) + 2)
    (2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα)) (2 * (7 + (N + 1) * Bℓ))
    (C9 N D M g cP Ga)
  set Jmax := a * (m - 1) with hJ
  set L := 2 ^ (a * (M - 2 * m)) with hL
  set Yc := (L + 1) ^ (N + 1) * (L + 2) with hYc
  obtain ⟨ha, hm2, hJ1, hJle, HN1, hYcb, HN9, hsmall⟩ := params_ok (N := N) (D := D) (a := a)
    (m := m) (Jmax := Jmax) (Yc := Yc) (CK := CK) (Ga := Ga) (g := g) (Bℓ := Bℓ) (Bd := Bd)
    (Hα := Hα) hGa (by linarith only [hg1]) hcP rfl rfl rfl ha1 ha2 ha3 ha4

  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = 2 ^ (a * Jmax) * 2 ^ (a * M) * Cδ6 N m a CK Ga g Bℓ :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x =
      Z9 N ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) (a * M : ℕ) (L : ℕ) Yc
          (2 ^ (a * M) : ℕ) g cP Ga +
        CE9 N (L : ℕ) (2 ^ (a * M - Jmax) : ℕ) ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * M) : ℕ)
          g cP Bℓ +
        CF9 N (L : ℕ) Yc (2 ^ (a * M) : ℕ) g cP Bℓ + 4 := ⟨_, rfl⟩
  set Kst : ℝ := |X1| + |X2| with hKst
  have hK0 : 0 ≤ Kst := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hX1K : X1 ≤ Kst := by linarith only [le_abs_self X1, abs_nonneg X2, hKst]
  have hX2K : X2 ≤ Kst := by linarith only [le_abs_self X2, abs_nonneg X1, hKst]
  set c0 : ℝ := ((a * M : ℕ) : ℝ) * log 2 + log E with hc0
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith only [this]
  have hlogE : 0 ≤ log E := log_nonneg hE1
  have haM : (0 : ℝ) ≤ ((a * M : ℕ) : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl2])
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith only [haM, hlogE]
  refine ⟨Kst * (2 * (c0 + 1) + 1), mul_nonneg hK0 (by linarith only [hc00]), L, ?_⟩
  intro B hB δ β₀ β sβ₀ sβ hΛ
  have hB1 : 1 ≤ B := by linarith only [hB]
  have hB0 : 0 < B := by linarith only [hB]
  have hlogB : 1 / 2 ≤ log B := hl2.trans (log_le_log (by norm_num) hB)
  have hΛ1 : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ 1 :=
    hΛ.trans (Real.rpow_le_one_of_one_le_of_nonpos hB1
      (neg_nonpos.mpr (mul_nonneg hK0 (by linarith only [hc00]))))

  set h : ℕ := ⌈c0 + log B⌉₊ with hhdef
  have hh_ge : c0 + log B ≤ h := Nat.le_ceil _
  have hh_lt : (h : ℝ) < c0 + log B + 1 := Nat.ceil_lt_add_one (by linarith only [hc00, hlogB])
  have hh1 : 1 ≤ h := Nat.ceil_pos.mpr (by linarith only [hc00, hlogB])
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _

  set δ' : ℝ := exp (-((h : ℝ) * Kst)) with hδ'
  have hδ0 : 0 < δ' := exp_pos _
  have hΛδ : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ δ' := by
    refine hΛ.trans ?_
    rw [Real.rpow_def_of_pos hB0, hδ']
    refine exp_le_exp.mpr ?_
    have h1 : (h : ℝ) * Kst ≤ (c0 + log B + 1) * Kst :=
      mul_le_mul_of_nonneg_right hh_lt.le hK0
    have h2 : Kst * ((c0 + 1) * 1) ≤ Kst * ((c0 + 1) * (2 * log B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hlogB]) (by linarith only [hc00])) hK0
    have h3 : (c0 + log B + 1) * Kst ≤ Kst * (2 * (c0 + 1) + 1) * log B := by
      linear_combination h2
    linarith only [h1, h3]
  have hlogδ : log δ' = -((h : ℝ) * Kst) := by rw [hδ', log_exp]

  have hBc : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le hB1 hE1
  have hβc : ∀ r, ‖σ (β r)‖ ≤ B * E := fun r ↦
    ((sβ r).norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hβ₀c : ‖σ β₀‖ ≤ B * E := (sβ₀.norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hℓc : ∀ r, ‖ℓ r‖ ≤ B * E := fun r ↦
    (hℓE r).trans (le_mul_of_one_le_left (by linarith only [hE1]) hB1)
  have hlt : ‖σ β₀ + ∑ r, σ (β r) * ℓ r‖ ≤ Bℓ := by
    have := norm_sub_norm_le (σ β₀ + ∑ r, σ (β r) * ℓ r) ℓn
    linarith only [this, hΛ1, hBℓ, hsum0]
  have hkh : ((a * M : ℕ) : ℝ) * log 2 ≤ h := by
    linarith only [hh_ge, hc0, hlogE, hlogB]
  have hBcg : log (B * E) ≤ g * h := by
    rw [log_mul hB0.ne' (ne_of_gt (by linarith only [hE1]))]
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc0, haM]
  have hGbg : log B ≤ g * h := by
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc00]
  have hHβg : 2 * (D : ℝ) * log B ≤ g * h := by
    have e : g * h = 2 * (D : ℝ) * h + h := by rw [hg]; ring
    have : 2 * (D : ℝ) * log B ≤ 2 * (D : ℝ) * h :=
      mul_le_mul_of_nonneg_left (by linarith only [hh_ge, hc00]) (by positivity)
    linarith only [e, this, hh0]
  have Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
    have e : (h : ℝ) * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ
        = h * X1 := by rw [hX1]; ring
    rw [e, hlogδ]
    have := mul_le_mul_of_nonneg_left hX1K hh0
    linarith only [this]
  have Hδ9 : log δ' + h * X2 ≤ 0 := by
    rw [hlogδ]
    have := mul_le_mul_of_nonneg_left hX2K hh0
    linarith only [this]
  rw [hX2] at Hδ9

  let A : AlgData K N := ⟨α, αn, β, β₀⟩
  obtain ⟨p, P, hp0, -, -, -, -, hvan⟩ := AlgData.lemma7 (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn)
    (Bc := B * E) (Bℓ := Bℓ) (Bd := Bd) (Hα := Hα) (Hβ := 2 * D * log B) (g := g) (δ' := δ')
    (δa := δa) (δb := δ) (Ga := Ga) (Gb := B) (a := a) (m := m) (h := h) (Jmax := Jmax)
    (Yc := Yc) hℓ hℓn hBc hβc hβ₀c hℓc hℓB hℓnB hlt hBd0 hℓ0 hlog le_rfl
    sβ₀.logHeight₁_le (fun r ↦ (sβ r).logHeight₁_le) hΛδ hδ0 hδa sβ₀.1 hGa hδGa hB1 sβ₀.2.1
    (fun r ↦ (sα r).2.2.1) sαn.2.2.1 (fun r ↦ (sβ r).2.2.1) sβ₀.2.2.1
    (fun r ↦ (sα r).2.2.2) sαn.2.2.2 (fun r ↦ (sβ r).2.2.2) sβ₀.2.2.2
    ha hm2 hh1 hJ1 hJle hkh hg1 hBcg hGbg hHβg HN1 Hδ hYcb HN9 Hδ9

  have hr := lrange_ok (N := N) (L := L) hh1
  exact exists_int_relation (La := h - 1) (by omega) (Nat.two_pow_pos _) p hp0 hℓB hℓnB hsmall
    fun l hl ↦ hvan l (Nat.lt_of_lt_of_le hl hr).le

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Elimination.lean
   Grouped dependencies and retained only relevant source text.
-/

open Finset Module NumberField

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

namespace Sized

theorem one_le_norm_mul_pow {δ : ℕ} {G : ℝ} {x : K} (h : Sized δ G x) (hx : x ≠ 0)
    (σ : K →+* ℂ) : 1 ≤ ‖σ x‖ * G ^ finrank ℚ K := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  have h1 := one_le_norm_mul_house_pow σ h.2.2.1 (mul_ne_zero hδ hx)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  have hG := h.one_le
  have h2 : house ((δ : K) * x) ^ (finrank ℚ K - 1) ≤ G ^ (finrank ℚ K - 1) :=
    pow_le_pow_left₀ (house_nonneg _) h.2.2.2 _
  calc (1 : ℝ) ≤ δ * ‖σ x‖ * house ((δ : K) * x) ^ (finrank ℚ K - 1) := h1
    _ ≤ G * ‖σ x‖ * G ^ (finrank ℚ K - 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)) h2
          (pow_nonneg (house_nonneg _) _) (by positivity)
    _ = ‖σ x‖ * G ^ finrank ℚ K := by
        rw [show finrank ℚ K = finrank ℚ K - 1 + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring

end Sized

namespace Baker

theorem normalize {n : ℕ} (σ : K →+* ℂ) (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {δ : ℕ} {B : ℝ}
    {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀) (sβ : ∀ i, Sized δ B (β i))
    (hj : β j ≠ 0) :
    ∃ (δ' : ℕ) (β₀' : K) (β' : Fin n → K), Sized δ' (B ^ (finrank ℚ K + 1)) β₀' ∧
      (∀ k, Sized δ' (B ^ (finrank ℚ K + 1)) (β' k)) ∧
      σ β₀ + ∑ i, σ (β i) * ℓ i =
        σ (-β j) * ((σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j) := by
  have hnj : -β j ≠ 0 := neg_ne_zero.mpr hj
  obtain ⟨δi, hinv⟩ := (sβ j).neg.inv hnj
  have hpow : B ^ (finrank ℚ K + 1) = B * B ^ finrank ℚ K := pow_succ' _ _
  refine ⟨δ * δi, β₀ * (-β j)⁻¹, fun k ↦ β (j.succAbove k) * (-β j)⁻¹, ?_, fun k ↦ ?_, ?_⟩
  · rw [hpow]; exact sβ₀.mul hinv
  · rw [hpow]; exact (sβ _).mul hinv
  · have hu : σ (-β j) ≠ 0 := (map_ne_zero σ).mpr hnj
    have e : ∀ x : K, σ (-β j) * σ (x * (-β j)⁻¹) = σ x := fun x ↦ by
      rw [map_mul, map_inv₀]; field_simp
    rw [Fin.sum_univ_succAbove _ j, mul_sub, mul_add, e, mul_sum]
    have e2 : ∑ k, σ (-β j) * (σ (β (j.succAbove k) * (-β j)⁻¹) * ℓ (j.succAbove k)) =
        ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) :=
      sum_congr rfl fun k _ ↦ by rw [← mul_assoc, e]
    rw [e2, map_neg]
    ring

lemma relation_insertNth {n : ℕ} (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {L₀ : ℕ}
    (b : Fin n → ℤ) (bn : ℤ) (hne : (∃ r, b r ≠ 0) ∨ bn ≠ 0) (hb : ∀ r, |b r| ≤ L₀)
    (hbn : |bn| ≤ L₀) (hrel : ∑ r, (b r : ℂ) * ℓ (j.succAbove r) + (bn : ℂ) * ℓ j = 0) :
    ∃ c : Fin (n + 1) → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ L₀) ∧ ∑ i, (c i : ℂ) * ℓ i = 0 := by
  refine ⟨Fin.insertNth j bn b, ?_, fun i ↦ ?_, ?_⟩
  · rcases hne with ⟨r, hr⟩ | h
    · exact ⟨j.succAbove r, by rwa [Fin.insertNth_apply_succAbove]⟩
    · exact ⟨j, by rwa [Fin.insertNth_apply_same]⟩
  · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rwa [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]; exact hb k
  · rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    rw [← hrel]; ring

theorem eliminate {n : ℕ} (σ : K →+* ℂ) {ℓ : Fin (n + 1) → ℂ} {c : Fin (n + 1) → ℤ}
    {L₀ : ℕ} (hc : ∀ i, |c i| ≤ L₀) (hrel : ∑ i, (c i : ℂ) * ℓ i = 0) (j : Fin (n + 1))
    {δ : ℕ} {B : ℝ} {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀)
    (sβ : ∀ i, Sized δ B (β i)) :
    ∃ (β₀' : K) (β' : Fin n → K), Sized δ (2 * max 1 (L₀ : ℝ) * B) β₀' ∧
      (∀ k, Sized δ (2 * max 1 (L₀ : ℝ) * B) (β' k)) ∧
      σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k) = (c j : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := by
  have hB := sβ₀.one_le
  have hcm : ∀ i, max 1 |((c i : ℤ) : ℝ)| ≤ max 1 (L₀ : ℝ) := fun i ↦
    max_le_max le_rfl (by exact_mod_cast hc i)
  have hm1 : (1 : ℝ) ≤ max 1 (L₀ : ℝ) := le_max_left _ _

  have sm : ∀ (i : Fin (n + 1)) {x : K}, Sized δ B x →
      Sized δ (max 1 (L₀ : ℝ) * B) ((c i : K) * x) := fun i x hx ↦
    (hx.intCast_mul (c i)).mono (mul_le_mul_of_nonneg_right (hcm i) (by linarith))
  have hle : max 1 (L₀ : ℝ) * B ≤ 2 * max 1 (L₀ : ℝ) * B := by nlinarith
  refine ⟨(c j : K) * β₀,
    fun k ↦ (c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j,
    (sm j sβ₀).mono hle, fun k ↦ ?_, ?_⟩
  · have := (sm j (sβ (j.succAbove k))).add_same (sm (j.succAbove k) (sβ j)).neg
    rw [← sub_eq_add_neg] at this
    exact this.mono (le_of_eq (by ring))
  · have e : ∑ k, σ ((c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j) *
          ℓ (j.succAbove k) =
        (c j : ℂ) * ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) -
          σ (β j) * ∑ k, (c (j.succAbove k) : ℂ) * ℓ (j.succAbove k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [map_sub, map_mul, map_intCast]
      ring
    rw [e, Fin.sum_univ_succAbove _ j]
    rw [Fin.sum_univ_succAbove _ j] at hrel
    simp only [map_mul, map_intCast]
    linear_combination (-(σ (β j))) * hrel

end Baker

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Theorem31.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset Module NumberField

namespace Matveev.Baker

variable {K : Type*} [Field K] [NumberField K]

lemma one_le_mul_pow_of_rpow_lt {X B c : ℝ} (hB : 1 ≤ B) (h : B ^ (-c) < X) :
    1 ≤ X * B ^ ⌈c⌉₊ := by
  have hpos : 0 < B ^ ⌈c⌉₊ := pow_pos (by linarith) _
  have h1 : B ^ (-(⌈c⌉₊ : ℝ)) ≤ B ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (Nat.le_ceil c))
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at h1
  have := mul_lt_mul_of_pos_right (h1.trans_lt h) hpos
  rw [inv_mul_cancel₀ hpos.ne'] at this
  exact this.le

lemma const_case (σ : K →+* ℂ) {δ : ℕ} {B : ℝ} {β₀ : K} (s : Sized δ B β₀) :
    σ β₀ = 0 ∨ 1 ≤ ‖σ β₀‖ * B ^ finrank ℚ K := by
  by_cases h : β₀ = 0
  · left; simp [h]
  · right; exact s.one_le_norm_mul_pow h σ

set_option maxHeartbeats 1000000 in

theorem baker_core (σ : K →+* ℂ) : ∀ (n : ℕ) (α : Fin n → K) (ℓ : Fin n → ℂ),
    (∀ i, Complex.exp (ℓ i) = σ (α i)) →
    ∃ C : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
      Sized δ B β₀ → (∀ i, Sized δ B (β i)) →
      σ β₀ + ∑ i, σ (β i) * ℓ i = 0 ∨ 1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ C := by
  classical
  intro n
  induction n with
  | zero =>
    intro α ℓ hℓ
    refine ⟨finrank ℚ K, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    simp only [Fin.sum_univ_zero, add_zero]
    exact const_case σ sβ₀
  | succ n ih =>
    intro α ℓ hℓ
    by_cases hz : ∃ i₀, ℓ i₀ = 0
    ·
      obtain ⟨i₀, hi₀⟩ := hz
      obtain ⟨C, hC⟩ := ih (α ∘ i₀.succAbove) (ℓ ∘ i₀.succAbove) (fun k ↦ hℓ _)
      refine ⟨C, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i =
          σ β₀ + ∑ k, σ ((β ∘ i₀.succAbove) k) * (ℓ ∘ i₀.succAbove) k := by
        rw [Fin.sum_univ_succAbove _ i₀, hi₀, mul_zero, zero_add]; rfl
      rw [e]
      exact hC B hB δ β₀ _ sβ₀ fun k ↦ sβ _
    push Not at hz

    choose C' hC' using fun j : Fin (n + 1) ↦
      ih (α ∘ j.succAbove) (ℓ ∘ j.succAbove) (fun k ↦ hℓ _)
    choose C₁ hC₁0 L₀ hms using fun j : Fin (n + 1) ↦
      main_step (N := n) σ (α := α ∘ j.succAbove) (αn := α j) (ℓ := ℓ ∘ j.succAbove)
        (ℓn := ℓ j) (fun r ↦ hℓ _) (hℓ j) (fun r ↦ hz _)
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = univ.sup L₀ := ⟨_, rfl⟩
    obtain ⟨Cm, hCm⟩ : ∃ Cm : ℕ, Cm = univ.sup fun j ↦ ⌈C₁ j⌉₊ := ⟨_, rfl⟩
    obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ, Cs = univ.sup C' := ⟨_, rfl⟩
    have hL1 : (1 : ℝ) ≤ max 1 (L : ℝ) := le_max_left _ _
    have h2L1 : (1 : ℝ) ≤ 2 * max 1 (L : ℝ) := by linarith
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs), fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hB0 : (0 : ℝ) ≤ B := by linarith

    have key : ∀ e : ℕ, e ≤ finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs) →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ e →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ (finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs)) :=
      fun e he h ↦ h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 he) (norm_nonneg _))
    by_cases hβ : ∀ i, β i = 0
    ·
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i = σ β₀ := by simp [hβ]
      rcases const_case σ sβ₀ with h | h
      · left; rw [e]; exact h
      · right; rw [← e] at h; exact key _ (by omega) h
    push Not at hβ
    obtain ⟨j, hj⟩ := hβ
    obtain ⟨δ', β₀', β', s₀, s', hnorm⟩ := normalize σ ℓ j sβ₀ sβ hj
    have hB' : 2 ≤ B ^ (finrank ℚ K + 1) := hB.trans (le_self_pow₀ hB1 (by omega))
    by_cases hsmall : ‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ ≤
        (B ^ (finrank ℚ K + 1)) ^ (-C₁ j)
    ·
      obtain ⟨b, bn, hne, hb, hbn, hrel⟩ :=
        hms j (B ^ (finrank ℚ K + 1)) hB' δ' β₀' β' s₀ s' hsmall
      obtain ⟨c, ⟨i₁, hi₁⟩, hcL, hcrel⟩ := relation_insertNth ℓ j b bn hne hb hbn hrel
      have hLj : L₀ j ≤ L := hL ▸ Finset.le_sup (f := L₀) (mem_univ j)
      have hcL' : ∀ i, |c i| ≤ (L : ℤ) := fun i ↦ (hcL i).trans (by exact_mod_cast hLj)
      obtain ⟨β₀'', β'', s₀'', s'', hE⟩ := eliminate σ hcL' hcrel i₁ sβ₀ sβ
      have hB'' : 2 ≤ 2 * max 1 (L : ℝ) * B := by nlinarith
      have hE' : σ β₀'' + ∑ k, σ (β'' k) * (ℓ ∘ i₁.succAbove) k =
          (c i₁ : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := hE
      rcases hC' i₁ (2 * max 1 (L : ℝ) * B) hB'' δ β₀'' β'' s₀'' s'' with h0 | h1
      · left
        rw [hE'] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hi₁)
      · right
        rw [hE', norm_mul] at h1
        set X := ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have hcn : ‖(c i₁ : ℂ)‖ ≤ max 1 (L : ℝ) := by
          rw [Complex.norm_intCast]
          exact (by exact_mod_cast hcL' i₁ : |((c i₁ : ℤ) : ℝ)| ≤ L).trans (le_max_right _ _)
        have hCi : C' i₁ ≤ Cs := hCs ▸ Finset.le_sup (f := C') (mem_univ i₁)
        have hP0 : (0 : ℝ) ≤ (2 * max 1 (L : ℝ)) ^ Cs := pow_nonneg (by linarith) _
        have hBC0 : (0 : ℝ) ≤ B ^ Cs := pow_nonneg hB0 _
        have h2m : (2 : ℝ) ^ m ≤ B ^ m := pow_le_pow_left₀ (by norm_num) hB m
        refine key (m + Cs) (by omega) ?_
        calc (1 : ℝ) ≤ ‖(c i₁ : ℂ)‖ * X * (2 * max 1 (L : ℝ) * B) ^ C' i₁ := h1
          _ ≤ max 1 (L : ℝ) * X * ((2 * max 1 (L : ℝ)) ^ Cs * B ^ Cs) := by
              rw [mul_pow]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hcn hX0)
                (mul_le_mul (pow_le_pow_right₀ h2L1 hCi) (pow_le_pow_right₀ hB1 hCi)
                  (pow_nonneg hB0 _) hP0)
                (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hB0 _))
                (mul_nonneg (by linarith) hX0)
          _ = X * (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs) * B ^ Cs := by ring
          _ ≤ X * 2 ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le hX0) hBC0
          _ ≤ X * B ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m hX0) hBC0
          _ = X * B ^ (m + Cs) := by rw [pow_add]; ring
    ·
      right
      push Not at hsmall
      have h2 := one_le_mul_pow_of_rpow_lt (by linarith) hsmall
      have h1 := (sβ j).one_le_norm_mul_pow hj σ
      have hCj : ⌈C₁ j⌉₊ ≤ Cm := hCm ▸ Finset.le_sup (f := fun j ↦ ⌈C₁ j⌉₊) (mem_univ j)
      refine key (finrank ℚ K + (finrank ℚ K + 1) * ⌈C₁ j⌉₊) (by nlinarith) ?_
      calc (1 : ℝ) ≤ (‖σ (β j)‖ * B ^ finrank ℚ K) *
            (‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ *
              (B ^ (finrank ℚ K + 1)) ^ ⌈C₁ j⌉₊) := one_le_mul_of_one_le_of_one_le h1 h2
        _ = _ := by
            rw [hnorm, norm_mul, map_neg, norm_neg, ← pow_mul, pow_add]
            ring

theorem baker_effective (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
      0 < δ → (δ : ℝ) ≤ B → IsIntegral ℤ ((δ : K) * β₀) → house ((δ : K) * β₀) ≤ B →
      (∀ i, IsIntegral ℤ ((δ : K) * β i) ∧ house ((δ : K) * β i) ≤ B) →
      σ β₀ + ∑ i, σ (β i) * ℓ i = 0 ∨ B ^ (-C) < ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ := by
  obtain ⟨C, hC⟩ := baker_core σ n α ℓ hℓ
  refine ⟨C + 1, by positivity, fun B hB δ β₀ β h0 h1 h2 h3 h4 ↦ ?_⟩
  rcases hC B hB δ β₀ β ⟨h0, h1, h2, h3⟩ (fun i ↦ ⟨h0, h1, (h4 i).1, (h4 i).2⟩) with h | h
  · exact Or.inl h
  · right
    set X := ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖
    have hpos : (0 : ℝ) < B ^ (C + 1) := pow_pos (by linarith) _
    rw [show -((C : ℝ) + 1) = -((C + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hlt : 1 < X * B ^ (C + 1) := by
      rw [pow_succ, ← mul_assoc]
      nlinarith
    calc (B ^ (C + 1))⁻¹ = (B ^ (C + 1))⁻¹ * 1 := (mul_one _).symm
      _ < (B ^ (C + 1))⁻¹ * (X * B ^ (C + 1)) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
      _ = X := by rw [mul_comm X, inv_mul_cancel_left₀ hpos.ne']

end Matveev.Baker

end
