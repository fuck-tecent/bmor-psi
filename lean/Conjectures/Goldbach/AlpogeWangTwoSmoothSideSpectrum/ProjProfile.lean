import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- ProjProfile -/
section SourceProjProfile

namespace WangSieve

open Finset

noncomputable section

def blockW (x : ℝ) : ℝ := if 1 ≤ x then x⁻¹ ^ 2 * (1-x⁻¹)^5 else 0

def blockDiff (R : ℝ) (P m : ℕ) (D : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (P/m),
    (D / ((m:ℝ)*k)^2 * blockW (D / (R*(m:ℝ)*k)) - blockW (((m:ℝ)*k)/R))

def LittleProfile (M : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ F1 F2 F3 F4 : ℝ → ℝ,
    ∀ x : ℝ, 1 ≤ x → x ≤ 16 →
      HasDerivAt F (F1 x) x ∧ HasDerivAt F1 (F2 x) x ∧
      HasDerivAt F2 (F3 x) x ∧ HasDerivAt F3 (F4 x) x ∧
      |F x| ≤ M ∧ |F1 x| ≤ M ∧ |F2 x| ≤ M ∧ |F3 x| ≤ M ∧ |F4 x| ≤ M

def SmoothBlockEstimate : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R U : ℝ) (P m : ℕ), 1 ≤ R → 0 < U → U ≤ 16*R^2 →
      R^2 ≤ P → 16*U ≤ R*P → 1 ≤ m → m ≤ P →
      LittleProfile (C*(R^2/U)) (fun x => blockDiff R P m (U*x))

end

end WangSieve

end SourceProjProfile

/- ProjVariation -/
section SourceProjVariation

namespace WangSieve

open Finset
open scoped Classical

noncomputable section

lemma interval_deriv_bound {a b M : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt F (G t) t)
    (hM : ∀ t, a ≤ t → t ≤ b → |G t| ≤ M) :
    |F b - F a| ≤ (b-a)*M := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  have hc : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G h hc (fun x hx => hd x hx.1.le hx.2.le)
  have hb := hM t ht.1.le ht.2.le
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at hb
  rwa [mul_comm] at hb

lemma variation_sum {ι : Type*} (s : Finset ι) (X : ι → ℝ) (F G : ι → ℝ → ℝ)
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hx : ∀ i ∈ s, a ≤ X i ∧ X i ≤ b)
    (hd : ∀ i ∈ s, ∀ t, a ≤ t → t ≤ b → HasDerivAt (F i) (G i t) t)
    (hG : ∀ u ⊆ s, ∀ t, a ≤ t → t ≤ b → |∑ i ∈ u, G i t| ≤ M) :
    |∑ i ∈ s, (F i (X i) - F i a)| ≤ (b-a)*M := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h] using mul_nonneg (sub_nonneg.mpr hab) hM
    obtain ⟨j,hj,hmin⟩ := exists_min_image s X h
    let c := X j
    have hac : a ≤ c := (hx j hj).1
    have hcb : c ≤ b := (hx j hj).2
    let u := s.filter (fun i => c < X i)
    have hu : u ⊆ s := filter_subset _ _
    have hlt : u ⊂ s := ⟨hu,fun hh => lt_irrefl c (mem_filter.mp (hh hj)).2⟩
    have hr := ih u hlt hcb
      (fun i hi => ⟨(mem_filter.mp hi).2.le,(hx i (hu hi)).2⟩)
      (fun i hi t ht => hd i (hu hi) t (hac.trans ht))
      (fun r hr t ht => hG r (hr.trans hu) t (hac.trans ht))
    have hleft : |(∑ i ∈ s, F i c) - ∑ i ∈ s, F i a| ≤ (c-a)*M := by
      refine interval_deriv_bound (F := fun t => ∑ i ∈ s, F i t)
        (G := fun t => ∑ i ∈ s, G i t) hac ?_ ?_
      · intro t ht hc
        exact HasDerivAt.fun_sum fun i hi => hd i hi t ht (hc.trans hcb)
      · intro t ht hc
        exact hG s (Subset.refl s) t ht (hc.trans hcb)
    have he : (∑ i ∈ s, (F i (X i)-F i a)) =
        (∑ i ∈ u, (F i (X i)-F i c)) + ((∑ i ∈ s, F i c) - ∑ i ∈ s, F i a) := by
      unfold u
      rw [sum_filter,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      split
      · ring
      · rename_i hn
        rw [le_antisymm (not_lt.mp hn) (hmin i hi),zero_add]
    rw [he]
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add hr hleft) (le_of_eq (by ring)))

lemma variation_anchor {ι : Type*} (s : Finset ι) (X : ι → ℝ) (F G : ι → ℝ → ℝ)
    {a b M B : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hx : ∀ i ∈ s, a ≤ X i ∧ X i ≤ b)
    (hd : ∀ i ∈ s, ∀ t, a ≤ t → t ≤ b → HasDerivAt (F i) (G i t) t)
    (h0 : |∑ i ∈ s, F i a| ≤ B)
    (hG : ∀ u ⊆ s, ∀ t, a ≤ t → t ≤ b → |∑ i ∈ u, G i t| ≤ M) :
    |∑ i ∈ s, F i (X i)| ≤ B+(b-a)*M := by
  have h := variation_sum s X F G hab hM hx hd hG
  rw [sum_sub_distrib] at h
  exact le_trans (le_of_eq (congrArg abs (show (∑ i ∈ s, F i (X i)) =
    (∑ i ∈ s, F i a) + ((∑ i ∈ s, F i (X i)) - ∑ i ∈ s, F i a) by ring)))
    (le_trans (abs_add_le _ _) (add_le_add h0 h))

def Profile : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, M, F => ∀ x : ℝ, 1 ≤ x → x ≤ 16 → |F x| ≤ M
  | k+1, M, F => Profile k M F ∧ ∃ G, Profile k M G ∧
      ∀ x : ℝ, 1 ≤ x → x ≤ 16 → HasDerivAt F (G x) x

lemma LittleProfile.four {F : ℝ → ℝ} {M : ℝ} (h : LittleProfile M F) :
    Profile 4 M F := by
  obtain ⟨F1,F2,F3,F4,h⟩ := h
  have h0 : Profile 0 M F := fun x h1 h2 => (h x h1 h2).2.2.2.2.1
  have h1 : Profile 0 M F1 := fun x ha hb => (h x ha hb).2.2.2.2.2.1
  have h2 : Profile 0 M F2 := fun x ha hb => (h x ha hb).2.2.2.2.2.2.1
  have h3 : Profile 0 M F3 := fun x ha hb => (h x ha hb).2.2.2.2.2.2.2.1
  have h4 : Profile 0 M F4 := fun x ha hb => (h x ha hb).2.2.2.2.2.2.2.2
  have d0 := fun x ha hb => (h x ha hb).1
  have d1 := fun x ha hb => (h x ha hb).2.1
  have d2 := fun x ha hb => (h x ha hb).2.2.1
  have d3 := fun x ha hb => (h x ha hb).2.2.2.1
  simp only [Profile] at *
  exact ⟨⟨⟨⟨h0,F1,h1,d0⟩,F1,⟨h1,F2,h2,d1⟩,d0⟩,F1,
    ⟨⟨h1,F2,h2,d1⟩,F2,⟨h2,F3,h3,d2⟩,d1⟩,d0⟩,F1,
      ⟨⟨⟨h1,F2,h2,d1⟩,F2,⟨h2,F3,h3,d2⟩,d1⟩,F2,⟨⟨h2,F3,h3,d2⟩,F3,⟨h3,F4,h4,d3⟩,d2⟩,d1⟩,d0⟩

end

end WangSieve

end SourceProjVariation
