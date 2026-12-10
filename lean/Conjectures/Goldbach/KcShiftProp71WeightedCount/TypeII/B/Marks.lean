import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Side
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Inputs
import Conjectures.Goldbach.KcShiftLem43FewLargeFrequencies
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Struct

/-! Block H-B, the set `A` at a scale `Y` (Section 4): its elements are products of one mark
from each interval, so that `Σ_{b ∈ A ∩ [Y, 4Y]} 1/b ≤ V`, their prime factors exceed
`exp λ₁`; and the bridge to KcShiftLem43 (Lemma 4.3), whose mark sets are cut at
`exp(2 L^θ₂)` instead of `5x + |N|`: for large `x` both give the same set `A`, once the
exponent `θ₂` of KcShiftLem43 is enlarged to `(θ₂ + 1/2)/2`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## The objects of KcShiftLem43 -/

def P43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ =>
    Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

def inA43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P43 k θ₂ x lam N i)).card = 1)

def V43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ P43 k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ)

def Aset43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : Finset ℕ :=
  @Finset.filter ℕ (inA43 k θ₂ x lam N) (Classical.decPred (inA43 k θ₂ x lam N))
    (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))))

def Bg43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  (1 / (V43 k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset43 k θ₂ x lam N,
    g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)

def fam43 (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) : Prop :=
  B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧
    Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧
    (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0)

def meas43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) : ℝ :=
  MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg43 k θ₂ x lam N g q χ τ‖})

theorem lem43_meas (θ₂ B : ℝ) (h1 : 0 < θ₂) (h2 : θ₂ < 1 / 2) (h3 : 2 ≤ B) (k : ℕ)
    (hk : 1 ≤ k) (A₂ : ℝ) (hA₂ : 0 < A₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ,
      fam43 k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ,
          (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas43 k θ₂ x lam 1 g q χ ((Real.log x) ^ (-A₂)) T₀ T ≤
              x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
  obtain ⟨_, _, _, h⟩ := Conjectures.Goldbach.KcShiftLem43FewLargeFrequencies θ₂ B h1 h2 h3
  exact (h k hk).2 A₂ hA₂

/-! ## The marks -/

section Marks

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}

lemma markSet_prime (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma markSet_gt (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) :
    Real.exp (lam ((i : ℕ) + 1)) < p :=
  (mem_filter.mp hp).2.2.1

lemma markSet_le (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) :
    (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
  (mem_filter.mp hp).2.2.2

lemma lam_le_top (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (i : Fin k) : lam ((i : ℕ) + 1) ≤ lam k := by
  have h := KcMaj.lam_mono hpos hsep (k - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega)
    (by have := i.isLt; omega)
  rwa [show (i : ℕ) + 1 + (k - ((i : ℕ) + 1)) = k by have := i.isLt; omega] at h

lemma lam_ge_one (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (i : Fin k) : lam 1 ≤ lam ((i : ℕ) + 1) :=
  KcMaj.lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)

lemma markSet_disj (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ i j : Fin k, i ≠ j → ∀ p ∈ markSet x N k lam i, p ∉ markSet x N k lam j := by
  have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p ∈ markSet x N k lam i,
      p ∈ markSet x N k lam j → False := by
    intro i j hij p hi hj
    have hi' := markSet_le i p hi
    have hj' := markSet_gt j p hj
    have hj0 : (j : ℕ) < k := j.isLt
    have h1 := KcMaj.lam_mono hpos hsep ((j : ℕ) - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega)
      (by omega)
    rw [show (i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)) = j by omega] at h1
    have h2 := hsep j (by omega) hj0
    have h3 := KcMaj.lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by omega)
    have h4 : 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1) := by linarith
    have h5 := Real.exp_le_exp.mpr h4
    linarith
  intro i j hij p hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h p hi hj
  · exact key j i h p hj hi

lemma inA_exists (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {a : ℕ} (ha : InA x N k lam a) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet x N k lam i) ∧ a = ∏ i, f i :=
  KcMaj.exists_of_inP (markSet x N k lam) (markSet_disj hpos hsep) ha

lemma AY_mem (Y b : ℕ) : b ∈ AY x N k lam Y ↔ (Y ≤ b ∧ b ≤ 4 * Y) ∧ InA x N k lam b := by
  simp only [AY, Finset.mem_filter, Finset.mem_Icc]

/-- The prime factors of the elements of `A` exceed `exp λ₁`. -/
lemma AY_prime_gt (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) :
    Real.exp (lam 1) < p := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd hpb
  have hfi := markSet_prime i (f i) (hf i)
  have hpe : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi).mp hi
  rw [hpe]
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (lam_ge_one hpos hsep i)) (markSet_gt i _ (hf i))

lemma AY_coprime (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) (Q : ℕ) (hQ0 : 0 < Q) (hQ : (Q : ℝ) < Real.exp (lam 1)) :
    Nat.Coprime b Q := by
  apply Nat.coprime_of_dvd
  intro p hp hpb hpQ
  have h1 := AY_prime_gt hpos hsep hb p hp hpb
  have h3 : p ≤ Q := Nat.le_of_dvd hQ0 hpQ
  have h4 : (p : ℝ) ≤ Q := by exact_mod_cast h3
  linarith

lemma AY_lower (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (hk : 1 ≤ k) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) : Real.exp (lam 1) < b := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  have hle : f ⟨0, hk⟩ ≤ ∏ i, f i := by
    refine Finset.single_le_prod' (fun i _ => ?_) (mem_univ _)
    exact (markSet_prime i _ (hf i)).one_lt.le
  have h1 := markSet_gt ⟨0, hk⟩ _ (hf ⟨0, hk⟩)
  have h2 : (f ⟨0, hk⟩ : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hle
  simp only [Fin.val_mk, zero_add] at h1
  linarith

lemma AY_upper (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) : (b : ℝ) ≤ Real.exp (2 * lam k) ^ k := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  push_cast
  calc ∏ i, (f i : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * lam k) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
        exact le_trans (markSet_le i _ (hf i))
          (Real.exp_le_exp.mpr (by linarith [lam_le_top hpos hsep i]))
    _ = Real.exp (2 * lam k) ^ k := by simp

/-- `Σ_{b ∈ A ∩ [Y, 4Y]} 1/b ≤ V`. -/
lemma sum_recip_AY_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) :
    ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ) ≤ Vmass x N k lam := by
  classical
  set S := Fintype.piFinset (markSet x N k lam) with hS
  have hsub : AY x N k lam Y ⊆ S.image (fun f : Fin k → ℕ => (∏ i, f i : ℕ)) := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
    exact mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
  calc ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ)
      ≤ ∑ b ∈ S.image (fun f : Fin k → ℕ => (∏ i, f i : ℕ)), (1 : ℝ) / (b : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun (b : ℕ) _ _ => by positivity)
    _ ≤ ∑ f ∈ S, (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun (b : ℕ) _ => by positivity)
    _ = ∑ f ∈ S, ∏ i, (1 : ℝ) / (f i : ℝ) := by
        refine sum_congr rfl fun f _ => ?_
        push_cast
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
    _ = Vmass x N k lam := by
        unfold Vmass
        rw [Finset.prod_univ_sum]

lemma card_AY_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) :
    ((AY x N k lam Y).card : ℝ) ≤ 4 * Y * Vmass x N k lam := by
  have h1 := sum_recip_AY_le (x := x) (N := N) hpos hsep Y
  have h2 : ((AY x N k lam Y).card : ℝ) ≤ ∑ b ∈ AY x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun b hb => ?_
    have hbY := ((AY_mem Y b).mp hb).1
    have hb0 : 0 < b := Nat.pos_of_ne_zero ((AY_mem Y b).mp hb).2.1.ne_zero
    rw [le_div_iff₀ (by exact_mod_cast hb0), one_mul]
    exact_mod_cast hbY.2
  calc ((AY x N k lam Y).card : ℝ) ≤ ∑ b ∈ AY x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := h2
    _ = 4 * Y * ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ ≤ 4 * Y * Vmass x N k lam := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma Vmass_pos (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y : ℕ}
    (hne : (AY x N k lam Y).Nonempty) : 0 < Vmass x N k lam := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨f, hf, -⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  unfold Vmass
  refine Finset.prod_pos fun i _ => ?_
  refine Finset.sum_pos (fun ℓ hℓ => ?_) ⟨f i, hf i⟩
  have := (markSet_prime i ℓ hℓ).pos
  positivity

lemma norm_Bs_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) (wB : ℕ → ℂ)
    (hw : ∀ b, ‖wB b‖ ≤ 1) (τ : ℝ) :
    ‖∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * Y * Vmass x N k lam := by
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (card_AY_le hpos hsep Y))
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_le_sum fun b hb => ?_
  have hb0 : 0 < b := Nat.pos_of_ne_zero ((AY_mem Y b).mp hb).2.1.ne_zero
  rw [norm_mul, norm_natCpowI hb0, mul_one]
  exact hw b

end Marks

/-! ## The bridge to KcShiftLem43 -/

lemma rpow_gap' {a b K L : ℝ} (hab : a < b) (hK : 0 < K) (hL1 : 1 ≤ L)
    (hL : K ^ (1 / (b - a)) ≤ L) : K * L ^ a ≤ L ^ b := by
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : K ≤ L ^ (b - a) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hL hba.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hba.ne', Real.rpow_one] at this
  calc K * L ^ a ≤ L ^ (b - a) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- Lemma 4.3 for the set `A` of the Defs: the frequencies in a window of length `2x²` where
the sum over the multipliers exceeds `V Y L^(-A₂)` have measure at most `x^((4A₂+2k+3)/B)`. -/
theorem exc_bound (θ₂ B A₂ : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ)
    (hk : 1 ≤ k) (hA₂ : 0 < A₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (N : ℤ) (lam : ℕ → ℝ) (Y : ℕ),
      Family x k lam B θ₂ → (AY x N k lam Y).Nonempty →
      ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB b = 0) →
      ∀ s : ℝ, volume.real (excSet x s (Vmass x N k lam * Y * Real.log x ^ (-A₂))
          (fun τ => ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
        x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
  set θ' := (θ₂ + 1 / 2) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 1 / 2 := by rw [hθ']; linarith
  have hθθ' : θ₂ < θ' := by rw [hθ']; linarith
  obtain ⟨x₁, hx₁, hmeas⟩ := lem43_meas θ' B hθ'0 hθ'1 hB k hk A₂ hA₂
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L₀ : ℝ := max (max ((k : ℝ) ^ (1 / (θ' - θ₂))) ((2 : ℝ) ^ (1 / (1 - θ₂)))) 3 with hL₀
  refine ⟨max x₁ (Real.exp L₀), le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx N lam Y hF hne wB hw hw0 s
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁ hx1
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  -- size conditions
  have hc2 : (k : ℝ) * L ^ θ₂ ≤ L ^ θ' :=
    rpow_gap' hθθ' hk0 hL1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
  have hc3 : 2 * L ^ θ₂ ≤ L := by
    have := rpow_gap' (a := θ₂) (b := 1) (K := 2) (by linarith) (by norm_num) hL1
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀)
    rwa [Real.rpow_one] at this
  have hθle : L ^ θ₂ ≤ L ^ θ' := Real.rpow_le_rpow_of_exponent_le hL1 hθθ'.le
  -- the family
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hF.1
  have hsep := hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  -- marks are equal
  have hP : ∀ i : Fin k, P43 k θ' x lam 1 i = markSet x N k lam i := by
    intro i
    ext ℓ
    simp only [P43, markSet, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, hp, h1, h2, _⟩
      refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2⟩
      have h3 : (ℓ : ℝ) ≤ 5 * x := by
        refine le_trans h2 ?_
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 5 * x)]
        refine Real.exp_le_exp.mpr ?_
        have := lam_le_top hpos hsep i
        have h5 : Real.log x ≤ Real.log (5 * x) :=
          Real.log_le_log hxpos (by linarith)
        linarith
      have : ℓ ≤ Nat.floor (5 * x) := Nat.le_floor h3
      omega
    · rintro ⟨_, hp, h1, h2⟩
      refine ⟨⟨hp.one_lt.le, Nat.le_floor ?_⟩, hp, h1, h2, ?_⟩
      · refine le_trans h2 (Real.exp_le_exp.mpr ?_)
        have := lam_le_top hpos hsep i
        linarith
      · simp only [Int.natAbs_one, Nat.dvd_one]
        exact hp.one_lt.ne'
  have hInA : ∀ a, inA43 k θ' x lam 1 a ↔ InA x N k lam a := by
    intro a
    simp only [inA43, InA, hP]
  have hV : V43 k θ' x lam 1 = Vmass x N k lam := by
    simp only [V43, Vmass, hP]
  -- elements of A are small
  have hbig : ∀ b ∈ AY x N k lam Y, (b : ℝ) ≤ Real.exp (2 * L ^ θ') := by
    intro b hb
    refine le_trans (AY_upper hpos hsep hb) ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hsub : AY x N k lam Y ⊆ Aset43 k θ' x lam 1 := by
    intro b hb
    have hb' := (AY_mem Y b).mp hb
    simp only [Aset43, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero hb'.2.1.ne_zero, Nat.le_floor (hbig b hb)⟩, (hInA b).mpr hb'.2⟩
  -- the weight of KcShiftLem43
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀' := (AY_mem Y b₀).mp hb₀
  have hY0 : 0 < Y := by
    have h1 := AY_lower hpos hsep hk hb₀
    have h2 : (1 : ℝ) < b₀ := lt_of_le_of_lt (Real.one_le_exp hpos.le) h1
    have : 1 < b₀ := by exact_mod_cast h2
    omega
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hVpos := Vmass_pos hpos hsep ⟨b₀, hb₀⟩
  set g : ℕ → ℂ := fun b => ((b : ℂ) / (Y : ℂ)) * wB b with hg
  have hfam : fam43 k B θ' x lam (Y : ℝ) g := by
    refine ⟨hF.1, le_trans hlamk hθle, hsep, ?_, ?_, ?_, ?_⟩
    · have h1 := AY_lower hpos hsep hk hb₀
      have h2 : L ^ B = Real.exp (B * Real.log L) := by
        rw [Real.rpow_def_of_pos hLpos]; ring_nf
      have h3 : L ^ B ≤ Real.exp (lam 1) := by
        rw [h2]; exact Real.exp_le_exp.mpr (by rw [hLdef]; linarith [hF.1])
      have h4 : (b₀ : ℝ) ≤ 4 * Y := by exact_mod_cast hb₀'.1.2
      linarith
    · have h1 : (Y : ℝ) ≤ b₀ := by exact_mod_cast hb₀'.1.1
      refine le_trans h1 (le_trans (hbig b₀ hb₀) (Real.exp_le_exp.mpr ?_))
      have : 0 ≤ L ^ θ' := by positivity
      linarith
    · intro b
      simp only [hg]
      by_cases hb : Y ≤ b ∧ b ≤ 4 * Y
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : (b : ℝ) / Y ≤ 4 := by
          rw [div_le_iff₀ hYR]; exact_mod_cast hb.2
        have h2 := hw b
        have h3 : 0 ≤ (b : ℝ) / Y := by positivity
        nlinarith [norm_nonneg (wB b)]
      · rw [hw0 b hb, mul_zero, norm_zero]; norm_num
    · intro b hb
      simp only [hg]
      rw [hw0 b (fun h => hb ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩), mul_zero]
  -- n₀
  have h4Y : (1 : ℝ) < 4 * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    linarith
  obtain ⟨n₀, hn₁, hn₂⟩ := exists_nat_pow_near (by nlinarith : (1 : ℝ) ≤ x ^ 2) h4Y
  have hm := hmeas x hx1 lam (Y : ℝ) g hfam 1 1 n₀ hn₁ hn₂ (s / 2 - x ^ 2) (2 * x ^ 2)
    (by positivity) (by nlinarith)
  refine le_trans (le_of_eq ?_) hm
  -- the two sets agree
  unfold meas43 excSet
  congr 1
  have hIcc : s / 2 - x ^ 2 + 2 * x ^ 2 = s / 2 + x ^ 2 := by ring
  rw [hIcc]
  congr 1
  ext τ
  simp only [Set.mem_setOf_eq]
  have hBg : Bg43 k θ' x lam 1 g 1 1 τ =
      (1 / ((Vmass x N k lam * Y : ℝ) : ℂ)) *
        ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    unfold Bg43
    rw [hV]
    have hsum : ∑ b ∈ Aset43 k θ' x lam 1,
        g b * (1 : DirichletCharacter ℂ 1) (b : ZMod 1) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) =
        (1 / (Y : ℂ)) * ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset hsub ?_ |>.trans (sum_congr rfl fun b hb => ?_)
      · intro b hb hbn
        have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA43 k θ' x lam 1 b := by simpa only [Aset43, Finset.mem_filter] using hb
        have hbA : InA x N k lam b := (hInA b).mp hb'.2
        have : ¬ (Y ≤ b ∧ b ≤ 4 * Y) := fun h => hbn ((AY_mem Y b).mpr ⟨h, hbA⟩)
        rw [hw0 b this]; simp
      · have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA43 k θ' x lam 1 b := by simpa only [Aset43, Finset.mem_filter] using hb
        have hb1 : 1 ≤ b := (mem_Icc.mp hb'.1).1
        have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
        rw [dirichlet_one_apply]
        simp only [hg]
        field_simp
    rw [hsum]
    push_cast
    field_simp
  rw [hBg, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end KcShiftTII.HB
