import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PrimeTuples
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.AllLayers

namespace RadicalSieve.Mesh
open Finset Filter NumberField CMGold MaynardComparison MaynardIdealAnalytic
open scoped Classical Topology
noncomputable section
variable {m : ℕ}

variable {K : Type} [Field K] [NumberField K] {n H : ℕ} {a c : ℝ}

def limits (K : Type) [Field K] [NumberField K] (n H : ℕ) (a c : ℝ) :=
  ∀ u : ℕ, 0<u → u≤whole*stepCount →
    smallLimit K n H u ∧ largeLimit K n H u a c

theorem limits_eventually (K : Type) [Field K] [NumberField K]
    (hn : 0<n) (ha : 0<a) (hc : a<c) : ∀ᶠ H : ℕ in atTop, limits K n H a c := by
  have hh : ∀ᶠ H : ℕ in atTop, ∀ u ∈ Icc 1 (whole*stepCount),
      smallLimit K n H u ∧ largeLimit K n H u a c := by
    rw [eventually_all_finset]
    intro u hu
    have hu' : 0<u := (mem_Icc.mp hu).1
    exact (mesh_harmonic K hn hu').and (residual_prime K ha hc hn hu')
  filter_upwards [hh] with H h
  exact fun u h₁ h₂ => h u (mem_Icc.mpr ⟨h₁,h₂⟩)

def tag (n H m : ℕ) (I : Ideal (𝓞 K)) (v : ℝ) :=
  ∃ x : Fin (m+1) → ℕ, state (initial (m+1)) 1 0 x (contribution x v) ∧
    ∃ P, fitsPrime n H x I P

theorem group_bound (ha : 0<a) (hc : a<c) (hB : 0<baseline n H a c)
    (hl : limits K n H a c) (hm : m+1≤22)
    {S : Finset (Ideal (𝓞 K))} {f : Ideal (𝓞 K) → ℝ}
    (hs : S ⊆ window K n a c H) (hf : ∀ I ∈ S, 0 ≤ f I)
    (htag : ∀ I ∈ S, tag n H m I (f I)) :
    ∑ I ∈ S, f I ≤ (221/10)*baseline n H a c * ((allocation (m+1):ℝ)/unitCost) := by
  unfold tag at htag
  choose! X hx using htag
  let F := fun x => S.filter fun I => X I = x
  have hmax : ∀ x ∈ S.image X, ∃ y : ℝ,
      state (initial (m+1)) 1 0 x y ∧
        (∑ I ∈ F x, f I) ≤ 221/10 * baseline n H a c * y := by
    intro x hx'
    have ho : (F x).Nonempty := by
      obtain ⟨I,hI,h⟩ := mem_image.mp hx'
      exact ⟨I,mem_filter.mpr ⟨hI,h⟩⟩
    have hfor (I) (hi : I ∈ F x) :
        state (initial (m+1)) 1 0 x (contribution x (f I)) ∧ ∃ P, fitsPrime n H x I P := by
      obtain ⟨hI,h⟩ := mem_filter.mp hi
      rw [←h]
      exact hx I hI
    obtain ⟨J,hJ,hmx⟩ := exists_max_image (F x) f ho
    have hj := (hfor J hJ).1
    have hu (j : Fin (m+1)) := hl (x j) (hj.2.1 j)
      ((single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hj.1)
    choose! P hp using fun I hi => (hfor I hi).2
    have hcard := (prime_product_sum ((filter_subset ..).trans hs) hp ha hc hB
      (hu _).2 (fun j => (hu j.castSucc).1)).trans (pack_constant hm x hB)
    refine ⟨_,hj,?_⟩
    calc
      _ ≤ ∑ _I ∈ F x, f J := sum_le_sum hmx
      _ = ((F x).card:ℝ)*f J := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hcard (hf J (mem_filter.mp hJ).1)).trans_eq ?_
        unfold contribution
        ring
  choose! y hy using hmax
  have h₀ := all_layers (m+1) (Nat.succ_pos _) hm (S.image X) y fun x he => (hy x he).1
  have hb : ∑ x ∈ S.image X, y x ≤ (allocation (m+1):ℝ)/unitCost :=
    (le_div_iff₀ (Nat.cast_pos.mpr (show 0<unitCost by decide))).mpr (by
      rw [mul_comm];exact h₀)
  have he : ∑ x ∈ S.image X, ∑ I ∈ F x, f I = ∑ I ∈ S, f I :=
    sum_fiberwise_of_maps_to (fun I hi => mem_image_of_mem X hi) f
  rw [← he]
  refine (sum_le_sum fun x h => (hy x h).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem all_bound (ha : 0<a) (hc : a<c) (hB : 0<baseline n H a c)
    (hl : limits K n H a c) {S : Finset (Ideal (𝓞 K))} {f : Ideal (𝓞 K) → ℝ}
    (hs : S ⊆ window K n a c H) (hf : ∀ I ∈ S, 0 ≤ f I)
    (htag : ∀ I ∈ S, 0 < f I → ∃ j : Fin 22, tag n H j.val I (f I)) :
    ∑ I ∈ S, f I ≤ 94/100 * baseline n H a c := by
  let T := S.filter fun I => 0 < f I
  have he : ∑ I ∈ T, f I = ∑ I ∈ S, f I :=
    sum_subset (filter_subset ..) fun I hi h => le_antisymm
      (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hi,hh⟩)) (hf I hi)
  choose! d hd using (fun I (hi : I ∈ T) => htag I (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  rw [← he,← sum_fiberwise_of_maps_to (fun I (_ : I ∈ T) => mem_univ (d I)) f]
  have hw (j : Fin 22) : ∑ I ∈ T with d I = j, f I ≤
      221/10 * baseline n H a c * ((allocation (j.val+1):ℝ)/unitCost) := by
    refine group_bound ha hc hB hl j.isLt
      ((filter_subset ..).trans ((filter_subset ..).trans hs))
      (fun I hi => hf _ (mem_filter.mp (mem_filter.mp hi).1).1) ?_
    intro I hi
    rw [← (mem_filter.mp hi).2]
    exact hd _ (mem_filter.mp hi).1
  refine (sum_le_sum (fun j _ => hw j)).trans ?_
  rw [← mul_sum, ← sum_div,← Nat.cast_sum,← addN_spec 22 (fun k => allocation (k+1)),
    allocation_sum]
  norm_num [unitCost]
  linarith

end
end RadicalSieve.Mesh
