import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Packing
import Conjectures.Erdos.MerelProjectorTorsion.Chart

open Finset

namespace MPTLocalPacking

set_option maxHeartbeats 1500000 in
theorem of_chart {K A G : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup G] {g : ℕ} (hg : ringKrullDim A = g)
    (mk : (A →ₐ[K] ℂ) → G) (hmk : Function.Injective mk) (p : ℕ) (hp : 2 ≤ p)
    (hfin : Finite {x : G // p • x = 0})
    (hsur : Function.Surjective (fun x : G => p • x))
    (B : ℝ → Set G) (hmono : Monotone B)
    (hcover : ∀ t : ℝ, 0 < t → ∃ F : Finset G, ∀ x : G, ∃ a ∈ F, x - a ∈ B t)
    (h₁ : ∀ a : A →ₐ[K] ℂ, ∀ (R : Finset A) (δ : ℝ), 0 < δ →
      ∃ F : Finset G, ∀ x : G, ∃ u ∈ F, x-u ∈ mk '' {b : A →ₐ[K] ℂ | ∀ z ∈ R, ‖b z-a z‖ < δ})
    (h₂ : ∃ E : Finset A, ∀ W : Set (A →ₐ[K] ℂ), (∀ z ∈ E, ∃ C : ℝ, ∀ a ∈ W, ‖a z‖ ≤ C) →
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ t : ℝ, 0 < t → t ≤ r →
      (∀ z ∈ E, ‖a z-b z‖ < t) → mk a-mk b ∈ B (C*t))
    (h₃ : ∀ W : Set (A →ₐ[K] ℂ), (∀ z : A, ∃ C : ℝ, ∀ a ∈ W, ‖a z‖ ≤ C) →
      ∀ E : Finset A, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ t : ℝ, 0 < t → t ≤ r →
      mk a-mk b ∈ B t → ∀ z ∈ E, ‖a z-b z‖ < C*t)
    (hsub : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x ∈ B t, ∀ y ∈ B t, x - y ∈ B (C*t))
    (hisol : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B r, p • x = 0 → x = 0)
    (hexp : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G,
        (x ∈ B t → p • x ∈ B (((p:ℝ)+ε)*t)) ∧
        (p • x ∈ B t → ∃ y : G, p • y = 0 ∧ x-y ∈ B (t/((p:ℝ)-ε)))) :
    Nat.card {x : G // p • x = 0} = p ^ (2*g) := by
  classical
  obtain ⟨t,ht,hb,hs⟩ := MPTLocalChart.normalization (K := K) hg
  let T (b : A →ₐ[K] ℂ) : Fin g → ℂ := fun i => b (t i)
  obtain ⟨a₀,_⟩ := ht 0
  have hN : Nonempty (A →ₐ[K] ℂ) := ⟨a₀⟩
  let φ (x : G) := T (Function.invFun mk x)
  have he (b : A →ₐ[K] ℂ) : φ (mk b) = T b :=
    congrArg T (Function.leftInverse_invFun hmk b)
  refine packing g p hp hfin hsur B hmono hcover ?_ ?_ hsub hisol hexp
  · obtain ⟨E,hE⟩ := h₂
    obtain ⟨a,R,δ,L,hδ,hL,hlip⟩ := hs E
    let R' := R ∪ E ∪ univ.image t
    let W := {b : A →ₐ[K] ℂ | ∀ z ∈ R', ‖b z - a z‖ < δ}
    have hW (b : A →ₐ[K] ℂ) (h : b ∈ W) : ∀ z ∈ R, ‖b z-a z‖ < δ :=
      fun z hz => h z (mem_union_left _ (mem_union_left _ hz))
    have hw (z : A) (hz : z ∈ R') (b : A →ₐ[K] ℂ) (h : b ∈ W) :
        ‖b z‖ ≤ δ + ‖a z‖ := by
      exact (norm_le_norm_sub_add (b z) (a z)).trans (add_le_add (h z hz).le le_rfl)
    obtain ⟨F,hF⟩ := h₁ a R' δ hδ
    obtain ⟨r,C,hr,hC,hctrl⟩ := hE W (fun z hz =>
      ⟨δ + ‖a z‖, hw z (mem_union_left _ (mem_union_right _ hz))⟩)
    let M := max (C*L) (δ + ‖T a‖)
    have hM : 0 < M := lt_of_lt_of_le (mul_pos hC hL) (le_max_left _ _)
    refine ⟨mk '' W, φ, F, r/L, M, by positivity, hM, hF, ?_, ?_⟩
    · rintro _ ⟨b,hb',rfl⟩
      rw [he]
      apply (pi_norm_le_iff_of_nonneg hM.le).mpr
      intro i
      have hi : t i ∈ R' := mem_union_right _ (mem_image_of_mem t (mem_univ i))
      exact (hw _ hi b hb').trans ((add_le_add le_rfl
        (norm_le_pi_norm (T a) i)).trans (le_max_right _ _))
    · rintro _ ⟨b,hb',rfl⟩ _ ⟨c,hc',rfl⟩ u hu hu' h
      rw [he,he] at h
      have h' : C * (L*u) ≤ M*u := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le
      apply hmono h'
      have hr' : L*u ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hL).mp hu'
      refine hctrl _ hb' _ hc' (L*u) (by positivity) hr' fun z hz => ?_
      exact (hlip b c (hW _ hb') (hW _ hc') z hz).trans_lt (mul_lt_mul_of_pos_left h hL)
  · let W := {b : A →ₐ[K] ℂ | ‖T b‖ ≤ 1}
    obtain ⟨r,C,hr,hC,hctrl⟩ := h₃ W hb (univ.image t)
    refine ⟨mk '' W, φ, r, C, hr, hC, ?_, ?_⟩
    · intro w hw
      obtain ⟨b,hb'⟩ := ht w
      change T b = w at hb'
      exact ⟨mk b, ⟨b, show ‖T b‖ ≤ 1 by rwa [hb'], rfl⟩, (he b).trans hb'⟩
    · rintro _ ⟨b,hb',rfl⟩ _ ⟨c,hc',rfl⟩ u hu hu' h
      rw [he,he]
      apply (pi_norm_le_iff_of_nonneg (mul_pos hC hu).le).mpr
      intro i
      exact (hctrl _ hb' _ hc' u hu hu' h _ (mem_image_of_mem t (mem_univ i))).le

end MPTLocalPacking
