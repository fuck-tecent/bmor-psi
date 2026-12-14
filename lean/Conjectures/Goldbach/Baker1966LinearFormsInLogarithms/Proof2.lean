import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Order.Filter.AtTopBot.Finset
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof1

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Extrapolation.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric

namespace Matveev.Baker.Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

def Vanishes (R T : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T → D.f S p m₀ m r = 0

variable {D S p}

theorem Vanishes.mono {R T R' T' : ℕ} (h : D.Vanishes S p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    D.Vanishes S p R' T' :=
  fun r h1 h2 m₀ m hm ↦ h r h1 (h2.trans hR) m₀ m (hm.trans hT)

theorem norm_f_le_of_vanishes {R₀ T s : ℕ} (hvan : D.Vanishes S p R₀ T) {m₀ : ℕ}
    {m : Fin N → ℕ} (hm : s + (m₀ + ∑ i, m i) ≤ T) {ρ R M : ℝ} (hρ0 : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖D.f S p m₀ m w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (R₀ * s) := by
  classical
  let Z : Finset ℂ := (Finset.Icc 1 R₀).image (fun r : ℕ ↦ (r : ℂ))
  have hsum : ∑ _z ∈ Z, s = R₀ * s := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  rw [← hsum]
  have hdiff := D.differentiable_f S p m₀ m
  refine norm_le_of_zeros' hρ0 hρR hM (fun z _ ↦ hdiff.analyticAt z) hbound
    (by simpa using hw) Z ?_ (fun _ ↦ s) ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    refine natCast_le_analyticOrderAt_of_iteratedDeriv' hdiff fun k hk ↦ ?_
    exact D.iteratedDeriv_f_eq_zero S p (hvan r hr.1 hr.2) k m₀ m (by omega)

theorem vanishes_step {R₀ R₁ T T' s : ℕ} (hvan : D.Vanishes S p R₀ T) (hs : s + T' ≤ T)
    {ρ R M : ℝ} (hρ0 : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      D.f S p m₀ m l ≠ 0 → M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < ‖D.f S p m₀ m l‖) :
    D.Vanishes S p R₁ T' := by
  intro l hl1 hlR₁ m₀ m hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l hl1 hlR₀ m₀ m (by omega)
  by_contra hne
  have hup := norm_f_le_of_vanishes hvan (s := s) (by omega) hρ0 hR₀ρ hρR hM
    (hbound m₀ m hm) (w := l)
    (by rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ)
  exact absurd (hlower l hlR₀ hlR₁ m₀ m hm hne) (not_lt.mpr hup)

theorem vanishes_of_steps (R T : ℕ → ℕ) {J₀ : ℕ} (h0 : D.Vanishes S p (R 0) (T 0))
    (hstep : ∀ K < J₀, D.Vanishes S p (R K) (T K) → D.Vanishes S p (R (K + 1)) (T (K + 1))) :
    ∀ J ≤ J₀, D.Vanishes S p (R J) (T J) := by
  intro J
  induction J with
  | zero => exact fun _ ↦ h0
  | succ K ih => exact fun hK ↦ hstep K (by omega) (ih (by omega))

end Matveev.Baker.Data

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/HeightArith.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * log n := by
  rw [Height.logHeight₁_eq]
  have hnonarch : ∑ᶠ v : nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (v.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one (by simp) v.val.map_one
        (isNonarchimedean _ v.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun v ↦ log⁺ (v (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun v _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [v.nonneg (n : K)]) (v.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl

theorem logHeight₁_intCast_le (z : ℤ) :
    logHeight₁ (z : K) ≤ totalWeight K * log z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using logHeight₁_natCast_le (K := K) n
  · simpa using logHeight₁_natCast_le (K := K) n

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesHeight.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real Polynomial NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} (A : AlgData K N)

theorem logHeight₁_γ_le (j : Idx N) (r : Fin N) :
    logHeight₁ (A.γ j r) ≤ totalWeight K * log 2 + totalWeight K * log (j.2.1 r) +
      (totalWeight K * log j.2.2 + logHeight₁ (A.β r)) := by
  unfold γ
  refine (logHeight₁_add_le _ _).trans ?_
  gcongr
  · exact logHeight₁_natCast_le _
  · exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_natCast_le _) _)

theorem logHeight₁_τ_le (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.τ j m₀ m l) ≤ logHeight₁ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) +
      ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) +
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) +
      ((l * j.2.2 : ℕ) : ℝ) * logHeight₁ A.αn := by
  unfold τ
  have h1 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * ∏ r, A.γ j r ^ m r)
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
  have h2 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) (∏ r, A.γ j r ^ m r)
  have h3 := logHeight₁_mul_le (∏ r, A.α r ^ (l * j.2.1 r)) (A.αn ^ (l * j.2.2))
  have h4 : logHeight₁ (∏ r, A.γ j r ^ m r) ≤ ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h5 : logHeight₁ (∏ r, A.α r ^ (l * j.2.1 r)) ≤
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h6 := logHeight₁_pow A.αn (l * j.2.2)
  linarith

omit A in

theorem logHeight₁_Qsum_le (c x : K) (k m : ℕ) :
    logHeight₁ (∑ μ ∈ Finset.range (m + 1),
        ((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ)) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  gcongr with μ hμ
  calc logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ))
      ≤ logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := logHeight₁_mul_le _ _
    _ ≤ logHeight₁ ((m.choose μ * k.descFactorial μ : ℕ) : K) + logHeight₁ (c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := by gcongr; exact logHeight₁_mul_le _ _
    _ ≤ _ := by
        rw [logHeight₁_pow, logHeight₁_pow]
        gcongr
        exact logHeight₁_natCast_le _

omit A in

theorem logHeight₁_eval_Q_le (c x : K) (k m : ℕ) :
    logHeight₁ ((Q c k m).eval x) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  rw [eval_Q]
  exact logHeight₁_Qsum_le c x k m

theorem logHeight₁_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.ξ S p m₀ m l) ≤ totalWeight K * log S.card +
      ∑ j ∈ S, (totalWeight K * log (p j).natAbs + logHeight₁ (A.τ j m₀ m l)) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  gcongr with j hj
  exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_intCast_le _) _)

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem log_norm_f_natCast_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hf : (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    ∑ r, (m r : ℝ) * log ‖ℓ r‖ - logHeight₁ (A.ξ S p m₀ m l) ≤
      log ‖(A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  rw [f_natCast hℓ hℓn hrel] at hf ⊢
  have hP : ∏ r, ℓ r ^ m r ≠ 0 := left_ne_zero_of_mul hf
  have hξ : σ (A.ξ S p m₀ m l) ≠ 0 := right_ne_zero_of_mul hf
  have hfac : ∀ r, ℓ r ^ m r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp hP r (Finset.mem_univ r)
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hξ), norm_prod,
    log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hfac r))]
  simp only [norm_pow, log_pow]
  linarith [neg_logHeight₁_le_log_norm σ (A.ξ S p m₀ m l)]

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/LiouvilleBox.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem log_norm_f_box_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {L T l : ℕ} {B X : ℝ} (hB : 1 ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    (P : ℕ) (hP : 1 ≤ P) (p : Idx N → ℤ) (hp : ∀ j ∈ box N L, (p j).natAbs ≤ P)
    (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hlX : (l : ℝ) + 1 ≤ X)
    {m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hf : (A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    -(2 * T * B + Module.finrank ℚ K * ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P) +
        l * L * (N + 1) * B) ≤
      log ‖(A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE1 : 1 ≤ E := by nlinarith
  have hXE : X ≤ E := by nlinarith
  have hm₀T : (m₀ : ℝ) ≤ T := by exact_mod_cast (by omega : m₀ ≤ T)
  have h1 := log_norm_f_natCast_ge hℓ hℓn hrel (box N L) p m₀ m l hf
  have h2 := A.logHeight₁_ξ_le_places (box N L) p (l := l) (m₀ := m₀) m
    (fun j hj ↦ mem_box.mp hj) hp
  have hmT : ((m₀ : ℕ) : ℝ) + ∑ r, (m r : ℝ) ≤ T := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _

  have h3 : -(T * B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ := by
    have : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlogℓ r]) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    nlinarith

  have h4 : ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) ≤
      l * L * (N + 1) * B := by
    have hs : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    push_cast
    have : (0 : ℝ) ≤ l * L := by positivity
    nlinarith

  have h5 : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * B := by
    have hs : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ (∑ r, (m r : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hβ r) (Nat.cast_nonneg _)
    nlinarith

  have h6 : log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
      (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1) ≤ ((N : ℝ) + 3 + 2 * T + L) * log E + log P := by
    have hPE : (1 : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
      (one_le_pow₀ hE1)
    have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
    have h2LE : 2 * (L : ℝ) ≤ E := by nlinarith
    have h2LE' : 2 * (L : ℝ) ≤ E := h2LE
    have hx : ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) := by
      simp only [card_box, qBound]
      push_cast
      have e1 : ((L : ℝ) + 1) ^ (N + 2) ≤ E ^ (N + 2) := pow_le_pow_left₀ (by positivity) hLE _
      have e2 : (m₀ : ℝ) + 1 ≤ E := by linarith
      have e3 : (2 : ℝ) ^ m₀ * (L : ℝ) ^ m₀ ≤ E ^ T := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      have e4 : ((l : ℝ) + 1) ^ L ≤ E ^ L := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have e5 : (2 * (L : ℝ)) ^ (∑ r, m r) ≤ E ^ T :=
        (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      calc ((L : ℝ) + 1) ^ (N + 2) * P * (m₀ + 1) * (2 ^ m₀ * L ^ m₀ * (l + 1) ^ L) *
            (2 * L) ^ (∑ r, m r)
          ≤ E ^ (N + 2) * P * E * (E ^ T * E ^ L) * E ^ T := by gcongr
        _ = P * E ^ (N + 3 + 2 * T + L) := by ring
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    calc log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
          (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1)
        ≤ log (P * E ^ (N + 3 + 2 * T + L)) :=
          log_le_log (lt_max_of_lt_right one_pos) (max_le hx hPE)
      _ = _ := by
          rw [log_mul hP0 (pow_pos (by linarith) _).ne', log_pow]
          push_cast
          ring
  have hD : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hD
  linarith

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma4.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Filter Height Metric

namespace Matveev.Baker

lemma lemma4_numerics {N k J : ℕ} (hk : 1 ≤ k) {x B Dd L T l P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hD : 0 ≤ Dd) (hL : L = x ^ (2 * k - 2)) (hT0 : 0 ≤ T) (hT : T ≤ x ^ (2 * k))
    (hl : l ≤ x ^ (k + J + 1)) (hP : log P ≤ x ^ (3 * k)) :
    ((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) + log P +
        2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
      (2 * T * B + Dd * (((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) +
        log P) + l * L * ((N : ℝ) + 1) * B) ≤
      ((1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
        4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B) * x ^ (3 * k + J) := by
  set e := 3 * k + J with he
  set Λ := log (4 * B ^ 2 * (2 * x ^ e)) with hΛ_def
  set A := (N : ℝ) + 3 + 2 * T + L with hA_def
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N

  have hΛ0 : 0 ≤ Λ := log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)])
  have hΛ : Λ ≤ (8 * B ^ 2 + e) * x := by
    rw [hΛ_def, show 4 * B ^ 2 * (2 * x ^ e) = (8 * B ^ 2) * x ^ e by ring,
      log_mul (by positivity) (by have := hpow1 e; positivity), log_pow]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : (e : ℝ) * log x ≤ e * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg _)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith

  have hA : A ≤ ((N : ℝ) + 6) * x ^ (2 * k) := by
    have h1 := hpow1 (2 * k)
    have h2 : L ≤ x ^ (2 * k) := hL ▸ hmono _ _ (by omega)
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have p1 : A * Λ ≤ ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e := by
    calc A * Λ ≤ (((N : ℝ) + 6) * x ^ (2 * k)) * ((8 * B ^ 2 + e) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p3 : (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    calc (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ (2 * k - 2) * x ^ (k + J + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * x ^ e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p4 : T ≤ x ^ e := hT.trans (hmono _ _ (by omega))
  have p5 : l * L ≤ x ^ e := by
    calc l * L ≤ x ^ (k + J + 1) * x ^ (2 * k - 2) := by
          rw [hL]; exact mul_le_mul_of_nonneg_right hl (pow_nonneg hx0 _)
      _ = x ^ (3 * k + J - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ e := hmono _ _ (by omega)
  have h1D : 0 ≤ 1 + Dd := by linarith
  calc A * Λ + log P + 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
        (2 * T * B + Dd * (A * Λ + log P) + l * L * ((N : ℝ) + 1) * B)
      = (1 + Dd) * (A * Λ) + (1 + Dd) * log P +
          2 * ((N : ℝ) + 1) * B ^ 2 * ((L + 1) * x ^ (k + J + 2)) + 2 * B * T +
          ((N : ℝ) + 1) * B * (l * L) := by ring
    _ ≤ (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e) + (1 + Dd) * x ^ e +
          2 * ((N : ℝ) + 1) * B ^ 2 * (2 * x ^ e) + 2 * B * x ^ e +
          ((N : ℝ) + 1) * B * x ^ e := by
        exact add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 h1D) (mul_le_mul_of_nonneg_left p2 h1D))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
          (mul_le_mul_of_nonneg_left p4 (by positivity)))
          (mul_le_mul_of_nonneg_left p5 (by positivity))
    _ = _ := by ring

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem lemma4_step (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) (J : ℕ) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J))
        (t ^ (2 * k) / 2 ^ J) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J + 1))
        (t ^ (2 * k) / 2 ^ (J + 1)) := by
  set Dd : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hDd
  set C : ℝ := (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
    4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B with hC
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (J + 2) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 4 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 * exp (2 ^ (J + 2) * C) + 1 < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
  intro p hp hvan
  have hD : 0 ≤ Dd := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx4 : 4 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1

  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by
    simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), (p j).natAbs ≤ Pn :=
    fun j hj ↦ Nat.le_floor (hp j hj)

  set e := 3 * k + J with he
  set X : ℝ := 2 * x ^ e with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hscast_le : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ x ^ (2 * k) := by
    have : t ^ (2 * k) / 2 ^ (J + 1) ≤ t ^ (2 * k) := Nat.div_le_self _ _
    have h' : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ ((t ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hx_def]; simpa using h'
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) e (by omega), hpow1 e]
  have hTX : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; linarith [hmono (2 * k) e (by omega), hpow1 e]
  have hRX : x ^ (k + J + 2) ≤ X := by
    rw [hX]; linarith [hmono (k + J + 2) e (by omega), hpow1 e]

  have hs_lower : x ^ (2 * k) / 2 ^ (J + 2) ≤ ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (J + 1)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (J + 1) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (J + 1) * (((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (J + 1) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
    rw [this]
    nlinarith

  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg : 2 ^ (J + 2) * C < Lg := by
    rw [hLg_def, ← log_exp (2 ^ (J + 2) * C)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hC0 : 0 ≤ C := by positivity
  have hLg0 : 0 ≤ Lg := (by positivity : (0 : ℝ) ≤ 2 ^ (J + 2) * C).trans hLg.le
  refine Data.vanishes_step hvan (s := t ^ (2 * k) / 2 ^ (J + 1)) ?_ (ρ := x ^ (k + J + 1))
    (R := x ^ (k + J + 2))
    (M := exp ((N + 3 + 2 * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) +
      ((t ^ (2 * k - 2) : ℕ) : ℝ)) * log (4 * B ^ 2 * X) + log Pn +
        2 * (N + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + J + 2)))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  · push_cast; exact hmono _ _ (by omega)
  · push_cast; exact le_rfl
  · have h := pow_pos hx0 (k + J + 1)
    rw [show x ^ (k + J + 2) = x ^ (k + J + 1) * x from pow_succ _ _]
    nlinarith
  · refine one_le_exp (add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)]))) (log_nonneg (by
        exact_mod_cast hPn1))) (by positivity))
  · intro m₀ m hm z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (A.toData σ ℓ).norm_f_box_le_exp hB hβc hβ₀c hℓc _ hPn0
      (fun j hj ↦ by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hpP j hj) hm (hpow1 _) hLX hTX hRX hz
  · intro l hl0 hl1 m₀ m hm hf
    have hlX : (l : ℝ) + 1 ≤ X := by
      have : (l : ℝ) ≤ x ^ (k + J + 1) := by rw [hx_def]; exact_mod_cast hl1
      rw [hX]; linarith [hmono (k + J + 1) e (by omega), hpow1 e]
    have hV := log_norm_f_box_ge hℓ hℓn hrel hB hlogℓ hα hαn hβ hβ₀ Pn hPn1 p hpP hLX hTX hlX
      hm hf
    have hnum := lemma4_numerics (N := N) (J := J) hk hx1 hB hD hLcast
      (Nat.cast_nonneg _) hscast_le (l := (l : ℝ)) (by rw [hx_def]; exact_mod_cast hl1) hlogP

    have hgain : C * x ^ e < ((t ^ (k + J) * (t ^ (2 * k) / 2 ^ (J + 1)) : ℕ) : ℝ) * Lg := by
      have hxe : x ^ (k + J) * x ^ (2 * k) = x ^ e := by rw [← pow_add]; congr 1; omega
      calc C * x ^ e < x ^ e * Lg / 2 ^ (J + 2) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_left hLg (pow_pos hx0 e)
            calc C * x ^ e * 2 ^ (J + 2) = x ^ e * (2 ^ (J + 2) * C) := by ring
              _ < x ^ e * Lg := this
        _ = x ^ (k + J) * (x ^ (2 * k) / 2 ^ (J + 2)) * Lg := by rw [← hxe]; ring
        _ ≤ x ^ (k + J) * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) * Lg := by gcongr
        _ = _ := by rw [hx_def]; push_cast; ring
    have hq : 2 * x ^ (k + J + 1) / (x ^ (k + J + 2) - x ^ (k + J + 1)) = exp (-Lg) := by
      rw [exp_neg, hLg_def, exp_log (by linarith)]
      have : x ^ (k + J + 2) - x ^ (k + J + 1) = x ^ (k + J + 1) * (x - 1) := by ring
      rw [this]
      field_simp
    rw [hq, ← exp_nat_mul, ← exp_add]
    refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log (norm_pos_iff.mpr hf))
    simp only [hX, he, hDd] at hV hnum hgain ⊢
    linarith

theorem lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) →
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  have h := (eventually_all_finset (Finset.range (k ^ 2))).mpr fun J _ ↦
    lemma4_step hℓ hℓn hrel hk J hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀
  filter_upwards [h] with t ht p hp h0
  exact Data.vanishes_of_steps (fun J ↦ t ^ (k + J)) (fun J ↦ t ^ (2 * k) / 2 ^ J)
    (by simpa using h0) (fun K hK ↦ ht K (Finset.mem_range.mpr hK) p hp)

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Siegel.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Module Matrix Finset

namespace Matveev

variable (K : Type*) [Field K] [NumberField K]

local instance {m n : Type*} [Fintype m] [Fintype n] :
    SeminormedAddCommGroup (Matrix m n ℤ) := Matrix.seminormedAddCommGroup

theorem exists_abs_basis_repr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)),
      |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ C * house (x : K) := by
  classical
  have remark := NumberField.house.basis_repr_norm_le_const_mul_house K
  simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at remark
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (x : 𝓞 K) i,
      |((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℝ)| ≤
        C * house (algebraMap (𝓞 K) K x) := ⟨_, remark⟩
  refine ⟨max C 1, by positivity, fun x k => ?_⟩
  have := hC x ((NumberField.equivReindex K).symm k)
  simp only [Equiv.apply_symm_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))

noncomputable def siegelConst : ℝ := Classical.choose (exists_abs_basis_repr_le K)

theorem siegelConst_pos : 0 < siegelConst K :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).1

theorem abs_basis_repr_le (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ siegelConst K * house (x : K) :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).2 x k

theorem exists_ne_zero_int_vec_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → 𝓞 K) {A : ℝ} (hA : ∀ i j, house (a i j : K) ≤ A)
    (hMN : Fintype.card α * finrank ℚ K < Fintype.card β) :
    ∃ x : β → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, (a i j : K) * x j = 0) ∧
      ∀ j, (|x j| : ℝ) ≤ ((Fintype.card β : ℝ) * max 1 (siegelConst K * A)) ^
        (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
  classical
  let b := RingOfIntegers.basis K
  have hN : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hMN
  have hcard : Fintype.card (α × Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card α * finrank ℚ K := by
    rw [Fintype.card_prod, ← finrank_eq_card_basis b, RingOfIntegers.rank]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hM | hM
  ·
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hM
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
    refine ⟨Pi.single j₀ 1, ?_, fun i => isEmptyElim i, fun j => ?_⟩
    · intro h
      have := congrFun h j₀
      simp at this
    · simp only [hM, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
  · let B : Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ := fun p j => b.repr (a p.1 j) p.2
    obtain ⟨t, ht0, htB, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B
      (by rw [hcard]; exact hMN) (by rw [hcard]; exact Nat.mul_pos hM finrank_pos)
    rw [hcard] at htn
    refine ⟨t, ht0, fun i => ?_, fun j => ?_⟩
    · have h1 : ∑ j, t j • a i j = 0 := by
        apply b.repr.injective
        ext k
        have := congrFun htB (i, k)
        simp only [mulVec, dotProduct, Pi.zero_apply, B] at this
        rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
          ← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, map_zsmul, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_comm]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hM
      obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
      have hA0 : 0 ≤ A := (house_nonneg _).trans (hA i₀ j₀)
      have hCA : 0 ≤ siegelConst K * A := mul_nonneg (siegelConst_pos K).le hA0
      have hB : ‖B‖ ≤ siegelConst K * A := by
        rw [Matrix.norm_le_iff hCA]
        intro p j
        rw [Int.norm_eq_abs]
        change |((b.repr (a p.1 j) p.2 : ℤ) : ℝ)| ≤ _
        exact (abs_basis_repr_le K (a p.1 j) p.2).trans
          (mul_le_mul_of_nonneg_left (hA p.1 j) (siegelConst_pos K).le)
      have he : 0 ≤ (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
        apply div_nonneg (Nat.cast_nonneg _)
        rw [sub_nonneg]
        exact_mod_cast hMN.le
      calc (|t j| : ℝ) = ‖t j‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖t‖ := norm_le_pi_norm t j
        _ ≤ _ := htn
        _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) _ he
          gcongr

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma2.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Real Filter

namespace Matveev.Baker

def orders (N T : ℕ) : Finset (ℕ × (Fin N → ℕ)) :=
  (Finset.range (T + 1) ×ˢ Fintype.piFinset fun _ : Fin N ↦ Finset.range (T + 1)).filter
    fun mm ↦ mm.1 + ∑ r, mm.2 r ≤ T

lemma mem_orders {N T : ℕ} {mm : ℕ × (Fin N → ℕ)} :
    mm ∈ orders N T ↔ mm.1 + ∑ r, mm.2 r ≤ T := by
  simp only [orders, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, fun r ↦ ?_⟩, h⟩⟩
  have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (mm.2 i)) (Finset.mem_univ r)
  omega

lemma card_orders_le (N T : ℕ) : (orders N T).card ≤ (T + 1) ^ (N + 1) := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]

def rows (N R T : ℕ) : Finset (ℕ × ℕ × (Fin N → ℕ)) := Finset.Icc 1 R ×ˢ orders N T

lemma card_rows_le (N R T : ℕ) : (rows N R T).card ≤ R * (T + 1) ^ (N + 1) := by
  rw [rows, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (card_orders_le N T)

noncomputable def houseBound (N : ℕ) (G : ℝ) (L R T : ℕ) : ℝ :=
  (T + 1) * ((2 * (L + 1) * G) ^ T * (R + 1) ^ L) * (2 * (L + 1) * G) ^ T *
    G ^ ((N + 1) * (R * L))

lemma one_le_houseBound {N : ℕ} {G : ℝ} (hG : 1 ≤ G) (L R T : ℕ) : 1 ≤ houseBound N G L R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hR : (1 : ℝ) ≤ R + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  unfold houseBound
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2)
      (one_le_pow₀ hR))) (one_le_pow₀ h2)) (one_le_pow₀ hG)

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem exists_p_vanishes (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    (L R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (L + 1) ^ (N + 2)) :
    ∃ p : Idx N → ℤ, (∃ j ∈ box N L, p j ≠ 0) ∧
      (∀ j, (|p j| : ℝ) ≤ ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound N G L R T)) ∧
      (A.toData σ ℓ).Vanishes (box N L) (fun j ↦ (p j : ℂ)) R T := by
  classical

  let a : rows N R T → box N L → 𝓞 K := fun i j ↦
    ⟨(scale δ L i.1.1 i.1.2.1 i.1.2.2 : K) * A.τ j.1 i.1.2.1 i.1.2.2 i.1.1,
      A.isIntegral_scale_mul_τ iα iαn iβ iβ₀ i.1.1 i.1.2.1 i.1.2.2 j.2⟩
  have hA : ∀ i j, house (a i j : K) ≤ houseBound N G L R T := by
    rintro ⟨⟨l, m₀, m⟩, hi⟩ ⟨j, hj⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hi
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hG0 : 0 ≤ G := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
    refine (A.house_scale_mul_τ_le hG hδG gα gαn gβ gβ₀ hj l m₀ m).trans ?_
    unfold houseBound
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (2 * ((L : ℝ) + 1) * G) ^ m₀ ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e3 : ((l : ℝ) + 1) ^ L ≤ ((R : ℝ) + 1) ^ L := by
      gcongr; exact_mod_cast hl.2
    have e4 : (2 * ((L : ℝ) + 1) * G) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : G ^ ((N + 1) * (l * L)) ≤ G ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr

  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box N L) = (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box N L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box N L) := by rw [hcardβ]; exact Nat.one_le_pow _ _ (by omega)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box N L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx N → ℤ := fun j ↦ if h : j ∈ box N L then x ⟨j, h⟩ else 0
  have hpx : ∀ j : box N L, p j = x j := fun j ↦ by simp [p, j.2]
  refine ⟨p, ?_, ?_, ?_⟩
  ·
    by_contra h
    push Not at h
    exact hx0 (funext fun j ↦ by rw [← hpx j]; exact h j j.2)
  ·
    intro j
    have hbase : 1 ≤ (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤ Fintype.card (box N L) := by
        exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box N L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hj : j ∈ box N L
    · rw [hpx ⟨j, hj⟩]
      exact (hxbd ⟨j, hj⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hj, dite_false, Int.cast_zero, abs_zero]
      exact (by positivity : (0 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])) (le_max_left _ _))
  ·
    intro l hl1 hlR m₀ m hm
    have hi : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hrow := hxsol ⟨(l, m₀, m), hi⟩
    have hscale : (scale δ L l m₀ m : K) ≠ 0 := by
      rw [scale, Nat.cast_pow]; exact pow_ne_zero _ (by exact_mod_cast hδ.ne')
    have hξ : A.ξ (box N L) p m₀ m l = 0 := by
      have : (scale δ L l m₀ m : K) * A.ξ (box N L) p m₀ m l = 0 := by
        rw [← hrow, ξ, Finset.mul_sum, ← Finset.sum_coe_sort (box N L)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a, hpx j]
        change _ = ((scale δ L l m₀ m : K) * A.τ j m₀ m l) * (x j : K)
        ring
      exact (mul_eq_zero.mp this).resolve_left hscale
    rw [f_natCast hℓ hℓn hrel, hξ, map_zero, mul_zero]

end AlgData

lemma lemma2_exponent {N k : ℕ} (hk : 2 * N + 5 ≤ k) :
    k + 2 * k * (N + 1) + 1 ≤ (2 * k - 2) * (N + 2) := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith

lemma lemma2_count {N k t D : ℕ} (hk : 2 * N + 5 ≤ k) (ht : 2 ^ (N + 2) * D ≤ t) (ht1 : 1 ≤ t) :
    2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D) ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := by
  have h1 : (t ^ (2 * k) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by
    calc (t ^ (2 * k) + 1) ^ (N + 1) ≤ (2 * t ^ (2 * k)) ^ (N + 1) :=
          Nat.pow_le_pow_left (by have := Nat.one_le_pow (2 * k) t ht1; omega) _
      _ = 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by rw [mul_pow, ← pow_mul]
  set E := k + 2 * k * (N + 1)
  calc 2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D)
      ≤ 2 * (t ^ k * (2 ^ (N + 1) * t ^ (2 * k * (N + 1))) * D) := by gcongr
    _ = (2 ^ (N + 2) * D) * t ^ E := by rw [pow_add t k]; ring
    _ ≤ t * t ^ E := Nat.mul_le_mul_right _ ht
    _ = t ^ (E + 1) := by ring
    _ ≤ t ^ ((2 * k - 2) * (N + 2)) := Nat.pow_le_pow_right ht1 (lemma2_exponent hk)
    _ = (t ^ (2 * k - 2)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := Nat.pow_le_pow_left (Nat.le_succ _) _

noncomputable def lemma2Const (N k : ℕ) (G : ℝ) : ℝ :=
  ((N : ℝ) + 3) * (2 + 2 * k) + 2 * (4 * G + 2 * k) + (2 + k) + (N + 1) * G

lemma lemma2_numerics {N k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) {G : ℝ} (hG : 1 ≤ G) :
    ((N : ℝ) + 2) * log (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) +
        log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) ≤
      lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) := by
  unfold lemma2Const
  set x : ℝ := (t : ℝ) with hx_def
  have hx : 1 ≤ x := by rw [hx_def]; exact_mod_cast ht
  have hx0 : 0 ≤ x := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : ∀ (c : ℝ) (a : ℕ), 1 ≤ c → log (c * x ^ a) ≤ c + a * x := fun c a hc ↦ by
    rw [log_mul (by positivity) (by have := hpow1 a; positivity), log_pow]
    have := mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    linarith [log_le_self (by linarith : (0 : ℝ) ≤ c)]
  have hcx : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d * x ≤ (c + d) * x := fun c d hc hd ↦ by nlinarith
  have hL : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hR : ((t ^ k : ℕ) : ℝ) = x ^ k := by push_cast; rfl
  have hT : ((t ^ (2 * k) : ℕ) : ℝ) = x ^ (2 * k) := by push_cast; rfl
  have hLT : x ^ (2 * k - 2) ≤ x ^ (2 * k) := hmono _ _ (by omega)
  have hx3 : x ≤ x ^ (3 * k - 1) := by simpa using hmono 1 (3 * k - 1) (by omega)

  have a1 : log (x ^ (2 * k - 2) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k - 2) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a2 : log (x ^ (2 * k) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a3 : log (2 * (x ^ (2 * k - 2) + 1) * G) ≤ (4 * G + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : 2 * (x ^ (2 * k - 2) + 1) * G ≤
      (4 * G) * x ^ (2 * k))).trans ((hlog (4 * G) (2 * k) (by linarith)).trans ?_)
    · nlinarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by positivity) (by positivity)
  have a4 : log (x ^ k + 1) ≤ (2 + k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ k + 1 ≤ 2 * x ^ k)).trans
      ((hlog 2 k (by norm_num)).trans (hcx _ _ (by norm_num) hk0))
    linarith [hpow1 k]
  have a5 : log G ≤ G := log_le_self hG0

  have b1 : x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) ≤
      (4 * G + 2 * k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G)
        ≤ x ^ (2 * k) * ((4 * G + 2 * k) * x) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = (4 * G + 2 * k) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b2 : x ^ (2 * k - 2) * log (x ^ k + 1) ≤ (2 + k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k - 2) * log (x ^ k + 1) ≤ x ^ (2 * k - 2) * ((2 + k) * x) :=
          mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = (2 + k) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b3 : ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G ≤
      (N + 1) * G * x ^ (3 * k - 1) := by
    have : x ^ k * x ^ (2 * k - 2) ≤ x ^ (3 * k - 1) := by
      rw [← pow_add]; exact hmono _ _ (by omega)
    calc ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G
        ≤ ((N : ℝ) + 1) * x ^ (3 * k - 1) * G := by
          have := log_nonneg hG
          gcongr
      _ = _ := by ring
  have b4 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) + log (x ^ (2 * k) + 1) ≤
      ((N : ℝ) + 3) * (2 + 2 * k) * x ^ (3 * k - 1) := by
    have h1 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) ≤ ((N : ℝ) + 2) * ((2 + 2 * k) * x) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have h2 : (2 + 2 * (k : ℝ)) * x ≤ (2 + 2 * k) * x ^ (3 * k - 1) :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    nlinarith

  have hH : log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) =
      log (x ^ (2 * k) + 1) + (x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        x ^ (2 * k - 2) * log (x ^ k + 1)) + x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G := by
    have hb : 0 < 2 * (x ^ (2 * k - 2) + 1) * G := by positivity
    unfold houseBound
    rw [hL, hR, hT, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow]
    push_cast
    ring
  rw [hH, hL]
  nlinarith

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem lemma2 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) := by
  set D := Module.finrank ℚ K
  set c₀ := log (max 1 (siegelConst K)) with hc₀
  filter_upwards [eventually_ge_atTop (2 ^ (N + 2) * D), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (lemma2Const N k G + c₀)] with t h1 h2 h3
  obtain ⟨p, hp0, hpb, hpv⟩ := exists_p_vanishes hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ
    gβ₀ (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) (lemma2_count hk h1 h2)
  have hnum := lemma2_numerics (N := N) (by omega : 2 ≤ k) h2 hG
  refine ⟨p, hp0, fun j _ ↦ ?_, hpv⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (hpb j).trans ?_
  have hH1 := one_le_houseBound (N := N) hG (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))
  generalize houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) = H at hH1 hnum ⊢
  have hc₀0 : 0 ≤ c₀ := log_nonneg (le_max_left _ _)
  have hx : (1 : ℝ) ≤ t := by exact_mod_cast h2
  have hL1 : (1 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ))]
  have hmax : max 1 (siegelConst K * H) ≤ max 1 (siegelConst K) * H :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hH1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hC₂0 : 0 ≤ lemma2Const N k G := by unfold lemma2Const; positivity
  have hpow : (1 : ℝ) ≤ (t : ℝ) ^ (3 * k - 1) := one_le_pow₀ hx
  have hfinal : lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) + c₀ ≤ (t : ℝ) ^ (3 * k) := by
    have : (t : ℝ) ^ (3 * k) = (t : ℝ) * (t : ℝ) ^ (3 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    nlinarith
  push_cast at hL1 ⊢
  rw [← exp_log (by positivity : (0 : ℝ) < ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 2) *
    max 1 (siegelConst K * H))]
  refine exp_le_exp.mpr ?_
  rw [log_mul (by positivity) (by positivity), log_pow]
  have hlogmax : log (max 1 (siegelConst K * H)) ≤ c₀ + log H := by
    rw [hc₀, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) hmax
  push_cast at hnum ⊢
  linarith

theorem lemma2_lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  filter_upwards [lemma2 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hk,
    lemma4 hℓ hℓn hrel (by omega : 1 ≤ k) hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀] with t h2 h4
  obtain ⟨p, hp0, hpb, hpv⟩ := h2
  exact ⟨p, hp0, hpb, h4 p hpb hpv⟩

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/SiegelCh3.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Real Polynomial Finset

namespace Matveev.Baker

def V3 (l La h : ℕ) : ℕ := binomCommonMultiple l (La + h)

lemma dvd_V3 {l La h a j : ℕ} (ha : a ≤ La) (hj : j < h) : l + a + j + 1 ∣ V3 l La h := by
  have := add_dvd_binomCommonMultiple l (La + h) (a + j + 1) (by omega) (by omega)
  simpa [V3, add_assoc] using this

lemma V3_pos (l La h : ℕ) : 0 < V3 l La h := binomCommonMultiple_pos _ _

lemma V3_mono {l l' La h : ℕ} (hl : l ≤ l') : V3 l La h ≤ V3 l' La h :=
  Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))

lemma bakerCoeff_mul_le_bakerQB {N La L h l m₀ V μ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hμ : μ ≤ m₀) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤ bakerQB La L h l m₀ V := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
      m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
    exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ hV
  have h2 : 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) ≤ 2 ^ ((l + La + h + 1) * (L + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : (lam3 i).2 ^ (m₀ - μ) ≤ (L + 1) ^ m₀ :=
    (Nat.pow_le_pow_left (by simp only [lam3]; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  unfold bakerQB
  calc bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ)
      ≤ m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) * (L + 1) ^ m₀ :=
        Nat.mul_le_mul h1 h3
    _ ≤ _ := by gcongr

lemma bakerQB_le_bakerQB {La L h l m₀ R T : ℕ} (hl : l ≤ R) (hm₀ : m₀ ≤ T) :
    bakerQB La L h l m₀ (V3 l La h) ≤ bakerQB La L h R T (V3 R La h) := by
  have hV := V3_mono (La := La) (h := h) hl
  have hV1 := V3_pos R La h
  unfold bakerQB
  gcongr

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

noncomputable def Qd3 (δ V h l m₀ : ℕ) (i : Idx3 N) : K :=
  ∑ μ ∈ range (m₀ + 1),
    ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

section CharZero

variable [CharZero K]

lemma pow_mul_QP3 (δ V h l m₀ : ℕ) (i : Idx3 N) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    (δ : K) ^ m₀ * ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) =
      A.Qd3 δ V h l m₀ i := by
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV, mul_sum, Qd3]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

theorem scale3_mul_τG (δa δb V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    ((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l =
      A.Qd3 δb V h l m₀ i * A.Γd δb m (0, lam3 i) * A.Ad δa L l (0, lam3 i) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  rw [← A.pow_mul_QP3 δb V h l m₀ i hV, ← A.pow_mul_prod_γ δb m (0, lam3 i),
    ← A.pow_mul_prod_α (δ := δa) l hj, τG]
  push_cast
  rw [pow_add]
  ring

section Integral

variable {δa δb : ℕ} (hα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r))
  (hαn : IsIntegral ℤ ((δa : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
include hα hαn hβ hβ₀

theorem isIntegral_scale3_mul_τG (V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    IsIntegral ℤ (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
      A.τG (F3 K h) lam3 i m₀ m l) := by
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

end CharZero

section House

variable [NumberField K] {δa δb : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga)
  (hα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (hαn : house ((δa : K) * A.αn) ≤ Ga)
  (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
  (hβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (hβ₀ : house ((δb : K) * A.β₀) ≤ Gb)

include hGb hδGb hβ₀ in
lemma house_Qd3_le {La L V h l m₀ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (A.Qd3 δb V h l m₀ i) ≤ (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) := by
  have hGb0 : 0 ≤ Gb := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ range (m₀ + 1),
      house (((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δb ^ μ : ℕ) : K) *
        ((δb : K) * A.β₀) ^ (m₀ - μ)) ≤ bakerQB La L h l m₀ V * Gb ^ m₀ := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hN := bakerCoeff_mul_le_bakerQB hi hμ' hV
    have hN' : ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : ℝ) ≤
        bakerQB La L h l m₀ V := by exact_mod_cast hN
    have hh := house_nonneg ((δb : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    rw [house_natCast_mul, house_pow]
    push_cast at hN' ⊢
    have e : Gb ^ μ * Gb ^ (m₀ - μ) = Gb ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : ℝ) * ((lam3 i).2 : ℝ) ^ (m₀ - μ) *
          (δb : ℝ) ^ μ * house ((δb : K) * A.β₀) ^ (m₀ - μ)
        ≤ (bakerQB La L h l m₀ V : ℝ) * Gb ^ μ * Gb ^ (m₀ - μ) := by gcongr
      _ = bakerQB La L h l m₀ V * Gb ^ m₀ := by rw [mul_assoc, e]
  calc ∑ μ ∈ range (m₀ + 1), _ ≤ ∑ _μ ∈ range (m₀ + 1), bakerQB La L h l m₀ V * Gb ^ m₀ :=
        sum_le_sum hterm
    _ = _ := by simp

include hGa hδGa hα hαn hGb hδGb hβ hβ₀ in

theorem house_scale3_mul_τG_le {La L V h l m₀ : ℕ} (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) ≤
      (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) * (2 * (L + 1) * Gb) ^ (∑ r, m r) *
        Ga ^ ((N + 1) * (l * L)) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hGa0 : 0 ≤ Ga := by linarith
  have hGb0 : 0 ≤ Gb := by linarith
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hGa hδGa hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd3_le hGb hδGb hβ₀ hi hV) (A.house_Γd_le hGb hδGb hβ hj m)
    (house_nonneg _) (by positivity)

end House

end AlgData

noncomputable def houseBound3 (N : ℕ) (Ga Gb : ℝ) (La L h R T : ℕ) : ℝ :=
  (T + 1) * (bakerQB La L h R T (V3 R La h) * Gb ^ T) * (2 * (L + 1) * Gb) ^ T *
    Ga ^ ((N + 1) * (R * L))

lemma one_le_houseBound3 {N : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb) (La L h R T : ℕ) :
    1 ≤ houseBound3 N Ga Gb La L h R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hQB : (1 : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  unfold houseBound3
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le hQB (one_le_pow₀ hGb)))
      (one_le_pow₀ h2)) (one_le_pow₀ hGa)

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N}

theorem exists_p_proxies_vanish {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    (La L h R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (La + 1) * (L + 1) ^ (N + 2)) :
    ∃ p : Idx3 N → ℤ, (∃ i ∈ box3 N La L, p i ≠ 0) ∧
      (∀ i, (|p i| : ℝ) ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ∧
      ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
  classical
  have hVi : ∀ (l : ℕ) (i : Idx3 N), i ∈ box3 N La L → ∀ j < h, l + i.1 + j + 1 ∣ V3 l La h :=
    fun l i hi j hj ↦ dvd_V3 (mem_box3.mp hi).1 hj

  let a : rows N R T → box3 N La L → 𝓞 K := fun row i ↦
    ⟨((δb ^ (row.1.2.1 + ∑ r, row.1.2.2 r) * δa ^ ((N + 1) * (row.1.1 * L)) *
        V3 row.1.1 La h ^ row.1.2.1 : ℕ) : K) * A.τG (F3 K h) lam3 i.1 row.1.2.1 row.1.2.2 row.1.1,
      A.isIntegral_scale3_mul_τG iα iαn iβ iβ₀ _ h _ _ _ i.2 (hVi _ _ i.2)⟩
  have hA : ∀ row i, house (a row i : K) ≤ houseBound3 N Ga Gb La L h R T := by
    rintro ⟨⟨l, m₀, m⟩, hrow⟩ ⟨i, hi⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hrow
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hGb0 : 0 ≤ Gb := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
    refine (A.house_scale3_mul_τG_le hGa hδGa gα gαn hGb hδGb gβ gβ₀ m hi (hVi l i hi)).trans ?_
    unfold houseBound3
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (bakerQB La L h l m₀ (V3 l La h) : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
      exact_mod_cast bakerQB_le_bakerQB hl.2 (by omega)
    have e3 : Gb ^ m₀ ≤ Gb ^ T := pow_le_pow_right₀ hGb (by omega)
    have e4 : (2 * ((L : ℝ) + 1) * Gb) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * Gb) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : Ga ^ ((N + 1) * (l * L)) ≤ Ga ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hGa (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr

  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box3 N La L) = (La + 1) * (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box3]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box3 N La L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx3 N → ℤ := fun i ↦ if hi : i ∈ box3 N La L then x ⟨i, hi⟩ else 0
  have hpx : ∀ i : box3 N La L, p i = x i := fun i ↦ by simp [p, i.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hx0 (funext fun i ↦ by rw [← hpx i]; exact hcon i i.2)
  · intro i
    have hbase : 1 ≤ (Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤
          Fintype.card (box3 N La L) := by exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box3 N La L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box3 N La L) : ℝ) *
          max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hi : i ∈ box3 N La L
    · rw [hpx ⟨i, hi⟩]
      exact (hxbd ⟨i, hi⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hi, dite_false, Int.cast_zero, abs_zero]
      exact zero_le_one.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg La : (0 : ℝ) ≤ La)])
          (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))) (le_max_left _ _))
  · intro l m₀ m hl1 hlR hm
    have hrow : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hsol := hxsol ⟨(l, m₀, m), hrow⟩
    have hscale :
        (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) ≠ 0 := by
      have : δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hδb.ne') (pow_ne_zero _ hδa.ne'))
          (pow_ne_zero _ (V3_pos l La h).ne')
      exact_mod_cast this
    have : (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) *
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
      rw [← hsol, ξG, mul_sum, ← sum_coe_sort (box3 N La L)]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [a, hpx i]
      change _ = (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) * (x i : K)
      ring
    exact (mul_eq_zero.mp this).resolve_left hscale

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/SizeBox3.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Polynomial Finset

namespace Matveev.Baker

lemma map_bakerF {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (σ : K →+* L)
    (h a l : ℕ) : (bakerF h a l : Polynomial K).map σ = bakerF h a l := by
  rw [bakerF, bakerF, taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_pow,
    binomPoly, binomPoly, Polynomial.map_mul, Polynomial.map_prod]
  simp [map_natCast, map_inv₀]

lemma norm_eval_QP_bakerF_le (c z : ℂ) (h a l m : ℕ) {C R : ℝ} (hc : ‖c‖ ≤ C) (hC : 1 ≤ C)
    (hz : ‖z‖ ≤ R) :
    ‖(QP c (bakerF h a l) m).eval z‖ ≤
      (m + 1) * m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
  rw [eval_QP_bakerF]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ ∈ range (m + 1), ‖(m.choose μ : ℂ) * c ^ (m - μ) *
      (μ.factorial * binomDelta ℂ h l μ (z + a))‖ ≤
      m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
    intro μ hμ
    have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hΔ := norm_binomDelta_le h l μ (z + a)
    have hceil : ⌈‖z + a‖⌉₊ ≤ ⌈R⌉₊ + a := by
      have : ‖z + (a : ℂ)‖ ≤ R + a := (norm_add_le _ _).trans (by
        rw [Complex.norm_natCast]; linarith)
      have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
      calc ⌈‖z + a‖⌉₊ ≤ ⌈R + (a : ℝ)⌉₊ := Nat.ceil_mono this
        _ = ⌈R⌉₊ + a := Nat.ceil_add_natCast hR0 a
    have hΔ' : ‖binomDelta ℂ h l μ (z + a)‖ ≤ 2 ^ ((⌈R⌉₊ + a + h + 1) * l) :=
      hΔ.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    have hch : ((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ) ≤ m.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hμ'
      have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
        calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = m.factorial := h1
      exact_mod_cast h2
    have hcpow : ‖c‖ ^ (m - μ) ≤ C ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_pow_right₀ hC (Nat.sub_le _ _))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc ((m.choose μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * ((μ.factorial : ℕ) * ‖binomDelta ℂ h l μ (z + a)‖)
        = (((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ)) * ‖c‖ ^ (m - μ) *
            ‖binomDelta ℂ h l μ (z + a)‖ := by ring
      _ ≤ m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by gcongr
  calc ∑ μ ∈ range (m + 1), _ ≤ ∑ _μ ∈ range (m + 1),
        m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := sum_le_sum hterm
    _ = _ := by simp; ring

namespace Data

variable {N : ℕ} (D : Data N)

theorem norm_fG_box3_le {La L h : ℕ} {B P R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤ (box3 N La L).card *
      (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
  have hB0 : 0 ≤ B := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
      obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
      exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
    have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
      obtain ⟨-, -, h2⟩ := mem_box.mp hi2
      rw [c, norm_mul, Complex.norm_natCast]
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
    have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
      (le_max_right _ _) hz
    have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
        (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
      refine hQ.trans ?_
      gcongr
      · norm_num
      · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
        omega
    have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
    have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
    have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
      (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
        rw [norm_mul]
        calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
              mul_le_mul hz hW (norm_nonneg _) hR
          _ = _ := by ring))
    rw [termG, norm_mul, norm_mul, norm_mul]
    have hQnn : (0 : ℝ) ≤ (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by positivity
    have hPnn : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
    calc ‖p i‖ * (‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ * ‖D.P (0, lam3 i) m‖ *
          ‖Complex.exp (z * D.W (0, lam3 i))‖)
        ≤ P * (((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
            2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
            exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
          gcongr
          exact hp i hi
      _ = _ := by ring
  calc ∑ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖
      ≤ ∑ _i ∈ box3 N La L, P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
          exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem norm_termG_box3_le {La L h : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]
      calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
            mul_le_mul hz hW (norm_nonneg _) hR
        _ = _ := by ring))
  rw [termG, norm_mul, norm_mul]
  gcongr

theorem norm_termG_box3_le_of {La L h : ℕ} {B R Wb : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hW : ‖D.W (0, lam3 i)‖ ≤ Wb) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T * exp (R * Wb) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (R * Wb) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]; exact mul_le_mul hz hW (norm_nonneg _) hR))
  rw [termG, norm_mul, norm_mul]
  gcongr

end Data

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/ApproxSchwarz.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric Polynomial Finset

namespace Matveev

lemma polyCD (p : Polynomial ℂ) {n : WithTop ℕ∞} : ContDiff ℂ n (fun z ↦ p.eval z) :=
  Differentiable.contDiff p.differentiable

lemma iteratedDeriv_eval_sub (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative^[m] p).eval (z - a) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative p).eval (z - a) := by
      funext z
      have h := (p.hasDerivAt (z - a)).comp z ((hasDerivAt_id z).sub_const a)
      exact h.deriv.trans (by simp)
    rw [hd, ih, Function.iterate_succ_apply]

lemma iteratedDeriv_eval_sub_self (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) a = m.factorial * p.coeff m := by
  rw [iteratedDeriv_eval_sub]
  simp only [sub_self]
  rw [ ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

lemma contDiff_eval_sub (p : Polynomial ℂ) (a : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun z ↦ p.eval (z - a)) :=
  Differentiable.contDiff (p.differentiable.comp (differentiable_id.sub_const a))

noncomputable def taylorPoly (h : ℂ → ℂ) (a : ℂ) (s : ℕ) : Polynomial ℂ :=
  ∑ n ∈ range s, C (iteratedDeriv n h a / n.factorial) * X ^ n

lemma coeff_taylorPoly (h : ℂ → ℂ) (a : ℂ) {s m : ℕ} (hm : m < s) :
    (taylorPoly h a s).coeff m = iteratedDeriv m h a / m.factorial := by
  rw [taylorPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [hm]

lemma iteratedDeriv_sub_taylorPoly_eq_zero {h : ℂ → ℂ} {a : ℂ} (hh : AnalyticAt ℂ h a)
    {s m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ h z - (taylorPoly h a s).eval (z - a)) a = 0 := by
  have h1 := iteratedDeriv_eval_sub_self (taylorPoly h a s) a m
  rw [coeff_taylorPoly h a hm] at h1
  have hm0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  change iteratedDeriv m (h - fun z ↦ (taylorPoly h a s).eval (z - a)) a = 0
  rw [iteratedDeriv_sub hh.contDiffAt (contDiff_eval_sub _ a).contDiffAt, h1, mul_div_assoc',
    mul_div_cancel_left₀ _ hm0, sub_self]

lemma iteratedDeriv_mul_eq_zero {P R : ℂ → ℂ} {a : ℂ} {m : ℕ} (hP : ContDiffAt ℂ m P a)
    (hR : ContDiffAt ℂ m R a) (hz : ∀ i ≤ m, iteratedDeriv i R a = 0) :
    iteratedDeriv m (fun z ↦ P z * R z) a = 0 := by
  rw [iteratedDeriv_fun_mul hP hR]
  exact sum_eq_zero fun i _ ↦ by rw [hz (m - i) (Nat.sub_le m i), mul_zero]

lemma iteratedDeriv_sub_pow_mul_eq_zero {Q : ℂ → ℂ} {a : ℂ} {s m : ℕ} (hQ : ContDiffAt ℂ m Q a)
    (hm : m < s) : iteratedDeriv m (fun z ↦ Q z * (z - a) ^ s) a = 0 := by
  have e : (fun z : ℂ ↦ (z - a) ^ s) = fun z ↦ (X ^ s : Polynomial ℂ).eval (z - a) := by
    funext z; simp
  refine iteratedDeriv_mul_eq_zero hQ ?_ fun i hi ↦ ?_
  · rw [e]; exact (contDiff_eval_sub _ a).contDiffAt
  · simp [e, iteratedDeriv_eval_sub_self, coeff_X_pow, show i ≠ s by omega]

section Hermite

variable (f : ℂ → ℂ) (Z : Finset ℂ) (s : ℕ)

noncomputable def hermitePi (a : ℂ) : Polynomial ℂ := ∏ b ∈ Z.erase a, (X - C b) ^ s

noncomputable def hermiteG (a : ℂ) (z : ℂ) : ℂ := ((hermitePi Z s a).eval z)⁻¹

noncomputable def hermiteT (a : ℂ) : Polynomial ℂ := taylorPoly (fun z ↦ f z * hermiteG Z s a z) a s

noncomputable def hermite : Polynomial ℂ :=
  ∑ a ∈ Z, hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)

variable {Z}

def Separated (Z : Finset ℂ) : Prop := ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ ‖a - b‖

lemma eval_hermitePi_ne_zero (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : (hermitePi Z s a).eval z ≠ 0 := by
  rw [hermitePi, eval_prod, prod_ne_zero_iff]
  intro b hb
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
  rw [eval_pow, eval_sub, eval_X, eval_C]
  refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
  rw [h] at hz
  have := hsep b hbZ a ha hba
  linarith

lemma analyticAt_hermiteG (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : AnalyticAt ℂ (hermiteG Z s a) z :=
  ((hermitePi Z s a).differentiable.analyticAt z).inv (eval_hermitePi_ne_zero s hsep ha hz)

variable {f}

theorem iteratedDeriv_sub_hermite_eq_zero (hf : Differentiable ℂ f) (hsep : Separated Z)
    {a : ℂ} (ha : a ∈ Z) {m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ f z - (hermite f Z s).eval z) a = 0 := by
  classical
  set Pa := hermitePi Z s a
  set h : ℂ → ℂ := fun z ↦ f z * hermiteG Z s a z
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  have hh : AnalyticAt ℂ h a := (hf.analyticAt a).mul hG

  have hgerm : (fun z ↦ f z - (hermite f Z s).eval z) =ᶠ[nhds a]
      fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a)) -
        ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b) := by
    have hball : ball a 1 ∈ nhds a := ball_mem_nhds a one_pos
    filter_upwards [hball] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hne := eval_hermitePi_ne_zero s hsep ha hz
    rw [hermite, eval_finsetSum, ← add_sum_erase Z _ ha]
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_C, h, hermiteG]
    rw [mul_sub, ← mul_assoc, mul_comm (Pa.eval z) (f z), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ring
  rw [hgerm.iteratedDeriv_eq]
  have hc1 : ContDiffAt ℂ m (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a :=
    ((polyCD Pa).contDiffAt).mul (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
  have hc2 : ∀ b ∈ Z.erase a, ContDiffAt ℂ m
      (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a := fun b _ ↦
    ((polyCD (hermitePi Z s b)).mul (contDiff_eval_sub _ b)).contDiffAt
  change iteratedDeriv m ((fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) -
    fun z ↦ ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a = 0
  rw [iteratedDeriv_sub hc1 (ContDiffAt.sum hc2), iteratedDeriv_fun_sum hc2]
  have hfirst : iteratedDeriv m
      (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a = 0 :=
    iteratedDeriv_mul_eq_zero (polyCD Pa).contDiffAt
      (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
      fun i hi ↦ iteratedDeriv_sub_taylorPoly_eq_zero hh (by omega)
  rw [hfirst, zero_sub, neg_eq_zero]
  refine sum_eq_zero fun b hb ↦ ?_
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb

  have hfac : (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) =
      fun z ↦ ((∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s).eval z *
        (hermiteT f Z s b).eval (z - b)) * (z - a) ^ s := by
    funext z
    have ha' : a ∈ Z.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
    rw [hermitePi, ← mul_prod_erase _ _ ha', eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  rw [hfac]
  exact iteratedDeriv_sub_pow_mul_eq_zero
    (((polyCD (∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s)).mul
      (contDiff_eval_sub _ b)).contDiffAt) hm

end Hermite

section Bounds

variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}

lemma norm_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ 2 ^ (s * (Z.card - 1)) := by
  have hb : ∀ b ∈ Z.erase a, (1 / 2 : ℝ) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have h1 := hsep a ha b hbZ (Ne.symm hba)
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hprod : ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) hb
  have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card := by positivity
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = 2 ^ (s * (Z.card - 1)) := by
        rw [card_erase_of_mem ha, ← pow_mul, one_div, inv_pow, inv_inv]

lemma norm_iteratedDeriv_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * 2 ^ (s * (Z.card - 1)) * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ norm_hermiteG_le hsep ha (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]

lemma norm_coeff_hermiteT_le (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤
      ε * 2 ^ (s * (Z.card - 1)) * 4 ^ n := by
  set Gm : ℝ := 2 ^ (s * (Z.card - 1))
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := norm_iteratedDeriv_hermiteG_le (s := s) hsep ha (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

theorem norm_hermite_le (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ} (hε : 0 ≤ ε)
    (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤ ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ (s * Z.card) := by
    intro a ha
    set Gm : ℝ := 2 ^ (s * (Z.card - 1)) with hGm
    have hcard : 1 ≤ Z.card := card_pos.mpr ⟨a, ha⟩

    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]

    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * Gm * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * Gm * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le hf hsep ha hε (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            calc _ ≤ ε * Gm * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * Gm * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * Gm * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le)
                    (mul_nonneg hε (by positivity))
        _ = s * (ε * Gm * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * Gm * (8 * R) ^ s)) := by gcongr
      _ = ε * s * ((2 * (2 * R)) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          rw [hGm, mul_pow (2 : ℝ) (2 * R)]; ring
      _ ≤ ε * s * ((8 * R) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          have h8 : 2 * (2 * R) ≤ 8 * R := by linarith
          have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (2 * R)) h8 (s * (Z.card - 1))
          have hs0 : 0 ≤ ε * s := mul_nonneg hε (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) _)) hs0
      _ = ε * s * (8 * R) ^ (s * Z.card) := by
          rw [← pow_add]; congr 2
          rw [← Nat.mul_succ]; congr 1; omega
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ _a ∈ Z, ε * s * (8 * R) ^ (s * Z.card) := sum_le_sum fun a ha ↦ by
        simpa [eval_mul, eval_comp] using hterm a ha
    _ = ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by simp; ring

end Bounds

theorem norm_le_of_approx_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * (s * Z.card) * (8 * R) ^ (s * Z.card)) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) + ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  set E := ε * (s * Z.card) * (8 * R) ^ (s * Z.card) with hE
  have hE0 : 0 ≤ E := by positivity
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le hf hsep hε hR hZR hsmall hz
  set g : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg : Differentiable ℂ g := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g) (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g w + (hermite f Z s).eval w := by simp [g]
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/ApproxSchwarzSharp.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric Polynomial Finset

namespace Matveev

variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}

noncomputable def hermiteGBound (Z : Finset ℂ) (s : ℕ) (a : ℂ) : ℝ :=
  ∏ b ∈ Z.erase a, (2 / ‖a - b‖) ^ s

lemma hermiteGBound_nonneg (Z : Finset ℂ) (s : ℕ) (a : ℂ) : 0 ≤ hermiteGBound Z s a :=
  prod_nonneg fun _ _ ↦ by positivity

lemma norm_hermiteG_le_sharp (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ hermiteGBound Z s a := by
  have hab : ∀ b ∈ Z.erase a, 1 ≤ ‖a - b‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    exact hsep a ha b hbZ (Ne.symm hba)
  have hb : ∀ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb' ↦ by
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by have := hab b hb'; positivity) ?_ _
    have h1 := hab b hb'
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hpos : 0 < ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s :=
    prod_pos fun b hb' ↦ by have := hab b hb'; positivity
  have hprod : ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod]
    exact prod_le_prod₀ (fun b hb' ↦ by have := hab b hb'; positivity) hb
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = hermiteGBound Z s a := by
        rw [hermiteGBound, ← prod_inv_distrib]
        refine prod_congr rfl fun b _ ↦ ?_
        rw [← inv_pow, inv_div]

lemma norm_iteratedDeriv_hermiteG_le_of (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {Gm : ℝ}
    (hG : ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ Gm) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ hG z (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]

lemma norm_coeff_hermiteT_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ}
    (ha : a ∈ Z) {ε Gm : ℝ} (hε : 0 ≤ ε) (hGm : 0 ≤ Gm)
    (hGd : ∀ j, ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j)
    (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤ ε * Gm * 4 ^ n := by
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := hGd (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

theorem norm_hermite_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by
    intro a ha
    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]
    have hGd := norm_iteratedDeriv_hermiteG_le_of hsep ha (hg a ha)
    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * g a * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * g a * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le_of hf hsep ha hε (hg0 a ha) hGd (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            have hεg : 0 ≤ ε * g a := mul_nonneg hε (hg0 a ha)
            calc _ ≤ ε * g a * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * g a * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * g a * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le) hεg
        _ = s * (ε * g a * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * g a * (8 * R) ^ s)) :=
          mul_le_mul hPi ht (norm_nonneg _) (by positivity)
      _ = ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by ring
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ a ∈ Z, ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a :=
        sum_le_sum fun a ha ↦ by simpa [eval_mul, eval_comp] using hterm a ha
    _ = _ := by rw [mul_sum]

theorem norm_le_of_approx_zeros_of {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) +
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  set E := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a with hE
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (sum_nonneg hg0)
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le_of hf hsep hε hR hZR g hg0 hg hsmall hz
  set g' : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg' : Differentiable ℂ g' := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g') (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg'.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg'
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g' w + (hermite f Z s).eval w := by simp [g']
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))

end Matveev

end
