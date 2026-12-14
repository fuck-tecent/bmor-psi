import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldGeom
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfile

/-! Collect the products of the two frequencies before applying the single-frequency bound. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


variable {H R s l X : ℕ} {C T Y E Λ Q : ℝ} {σ : ℤ}
    {S : Pairs} {f : ℕ × ℕ → ℕ} {B : ℕ × ℕ → ℝ → ℂ}

structure Test (E Λ : ℝ) (w : ℝ → ℂ) : Prop where
  supp : Function.support w ⊆ Set.Icc (1/2:ℝ) 3
  reg : ContDiff ℝ 4 w
  deriv : ∀ z : ℝ, ∀ i : ℕ, i ≤ 4 → ‖iteratedDeriv i w z‖ ≤ E * Λ^i

def combine (S : Pairs) (f : ℕ × ℕ → ℕ) (B : ℕ × ℕ → ℝ → ℂ) (n : ℕ) (z : ℝ) : ℂ :=
  ∑ p ∈ S with f p = n, B p z

theorem combined_test (he : 0 ≤ E) (hΛ : 1 ≤ Λ)
    (hB : ∀ p ∈ S, Test E Λ (B p)) {n : ℕ}
    (hc : ((S.filter (fun p => f p = n)).card:ℝ) ≤ Q) :
    Test (Q*E) Λ (combine S f B n) := by
  have hl : 0 < Λ := by linarith
  let P := S.filter (fun p => f p = n)
  have hw : ∀ p ∈ P, Test E Λ (B p) := fun p hp => hB p (mem_filter.mp hp).1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    by_contra ho
    exact hz (sum_eq_zero (s:=P) (f:=fun p => B p z)
      (fun p hp => by by_contra hn; exact ho ((hw p hp).supp hn)))
  · exact ContDiff.sum (fun p hp => (hw p hp).reg)
  · intro z i hi
    have hreg : ∀ p ∈ P, ContDiffAt ℝ i (B p) z := fun p hp =>
      ((hw p hp).reg.of_le (by exact_mod_cast hi)).contDiffAt
    unfold combine
    rw [iteratedDeriv_fun_sum hreg]
    calc
      _ ≤ ∑ _p ∈ P, E * Λ^i :=
        (norm_sum_le _ _).trans (sum_le_sum fun p hp => (hw p hp).deriv z i hi)
      _ = (P.card:ℝ) * E * Λ^i := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by gcongr

theorem combine_eq (A : ZMod H → Prop) :
    ∑ p ∈ S, block R s σ A C l (f p) (B p) =
    ∑ t ∈ window R s A C, ∑ n ∈ S.image f,
      Geo.K R l (σ*n) t * combine S f B n ((t:ℝ)/C) / ((t:ℝ) * Real.sqrt R : ℝ) := by
  unfold block
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f)]
  refine sum_congr rfl fun n _ => ?_
  rw [combine, mul_sum, sum_div]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

def cost (R s l H : ℕ) (T E Λ D : ℝ) : ℝ :=
  (H:ℝ)^2 * E * Λ^4 * Real.sqrt D *
    (1 + Real.sqrt (Real.sqrt T * Real.sqrt (l.gcd (R*s)) / ((R*s:ℕ):ℝ)))

theorem group_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {H R s l : ℕ} {T Y C E Λ Q : ℝ} {σ : ℤ}
      {S : Pairs} {f : ℕ × ℕ → ℕ} {B : ℕ × ℕ → ℝ → ℂ},
      2 ≤ R → 0 < s → 0 < H → 0 < l → ∀ A : ZMod H → Prop,
      0 < T → 0 < Y → 0 < C →
      Real.sqrt T * Real.sqrt Y = Real.sqrt R * C →
      Y ≤ 100 * ((R*s:ℕ):ℝ) → 0 ≤ E → 1 ≤ Λ → (l:ℝ)/T ≤ Λ →
      |σ| = 1 → (∀ p ∈ S, (f p:ℝ)/Y ≤ Λ) →
      (∀ p ∈ S, Test E Λ (B p)) → 0 ≤ Q →
      (∀ n ∈ S.image f, ((S.filter (fun p => f p = n)).card:ℝ) ≤ Q) →
      ‖∑ p ∈ S, block R s σ A C l (f p) (B p)‖ ≤
        C₀ * ((1+T)*l)^ε * cost R s l H T (Q*E) Λ (S.image f).card := by
  obtain ⟨C₀,hC₀,ht⟩ := Geo.geo_profile ε he
  refine ⟨C₀,hC₀,?_⟩
  intro H R s l T Y C E Λ Q σ S f B hR hs hH hl A hT hY hC heq hlo hE hΛ hl' hσ hn hB hQ hc
  have hw := fun n hh => combined_test hE hΛ hB (hc n hh)
  rw [combine_eq]
  refine (ht hR hs hH hl A hT hY hC heq hlo (mul_nonneg hQ hE) hΛ hl' σ hσ
    (S.image f) (combine S f B) ?_ (fun n h => (hw n h).supp) (fun n h => (hw n h).reg)
      (fun n h => (hw n h).deriv)).trans_eq ?_
  · intro n hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact hn p hp
  · simp only [cost, mul_assoc]

end TDAP.Fold
end
