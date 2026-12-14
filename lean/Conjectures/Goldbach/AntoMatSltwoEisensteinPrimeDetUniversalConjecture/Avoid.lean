import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMQCharBasic

/-!
The split is possible at every finite set of places. A root of W² = W−1
in a residue field is a third element alongside 0 and 1.
-/
open NumberField CMGold
open scoped Classical
noncomputable section
namespace SLEis

private lemma third {k : Type} [Field k] (u : k) (hu : u^2 = u-1) (a b : k) :
    ∃ x : k, x ≠ a ∧ x ≠ b := by
  have h₀ : u ≠ 0 := by rintro rfl; simp at hu
  have h₁ : u ≠ 1 := by rintro rfl; simp at hu
  by_contra! h
  have hzero : (0:k) = a ∨ 0 = b := or_iff_not_imp_left.mpr (h _)
  have hone : (1:k) = a ∨ 1 = b := or_iff_not_imp_left.mpr (h _)
  have hu' : u = a ∨ u = b := or_iff_not_imp_left.mpr (h _)
  rcases hzero with ha|ha <;> rcases hone with hb|hb <;> rcases hu' with hc|hc <;>
    grind

lemma avoid_field {k : Type} [Field k] (u : k) (hu : u^2 = u-1) (z a v : k) :
    ∃ t b : k, t^2 + a*b ≠ 0 ∧ (z-t)^2 + a*(v-b) ≠ 0 := by
  by_cases ha : a = 0
  · obtain ⟨t,ht,ht'⟩ := third u hu 0 z
    exact ⟨t,0,by simp [ht],by simp [ha,sub_ne_zero.mpr ht'.symm]⟩
  obtain ⟨b,hb,hb'⟩ := third u hu 0 ((z^2 + a*v)/a)
  refine ⟨0,b,by simpa using mul_ne_zero ha hb,fun h => hb' ((eq_div_iff ha).mpr ?_)⟩
  linear_combination -h

lemma avoid_finite {S : Type} [CommRing S] [Finite S]
    (u : S) (hu : u^2 = u-1) (z a v : S) :
    ∃ t b : S, IsUnit (t^2 + a*b) ∧ IsUnit ((z-t)^2 + a*(v-b)) := by
  let ι := {I : Ideal S // I.IsMaximal}
  let I : ι → Ideal S := Subtype.val
  have : Finite (Ideal S) := Finite.of_injective (fun J : Ideal S => (J : Set S))
    SetLike.coe_injective
  have : Finite ι := inferInstanceAs (Finite {I : Ideal S // I.IsMaximal})
  let π := fun i : ι => Ideal.Quotient.mk (I i)
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    have : (I i).IsMaximal := i.property
    have : (I j).IsMaximal := j.property
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))
  have lift (t : ∀ i, S ⧸ I i) : ∃ x : S, ∀ i, π i x = t i := by
    obtain ⟨x,hx⟩ := Ideal.quotientInfToPiQuotient_surj hc t
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x,fun i => congrFun hx i⟩
  have unit (x : S) (hx : ∀ i, π i x ≠ 0) : IsUnit x := by
    by_contra h
    obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal (Ideal.span {x})
      (fun he => h (Ideal.span_singleton_eq_top.mp he))
    exact hx ⟨J,hJ⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hsub (Ideal.mem_span_singleton.mpr dvd_rfl)))
  have loc (i : ι) : ∃ t b : S ⧸ I i, t^2 + π i a*b ≠ 0 ∧
      (π i z-t)^2 + π i a*(π i v-b) ≠ 0 := by
    have : (I i).IsMaximal := i.property
    let := Ideal.Quotient.field (I i)
    exact avoid_field (π i u) (by rw [← map_pow,hu,map_sub,map_one]) _ _ _
  choose t b ht using loc
  obtain ⟨x,hx⟩ := lift t
  obtain ⟨y,hy⟩ := lift b
  refine ⟨x,y,unit _ (fun i => ?_),unit _ (fun i => ?_)⟩
  · rw [map_add,map_pow,map_mul,hx,hy]
    exact (ht i).1
  · rw [map_add,map_pow,map_sub,map_mul,map_sub,hx,hy]
    exact (ht i).2

lemma avoid (z a v : O) {m : ℕ} (hm : 0 < m) :
    ∃ t b : O, IsUnit (qModMk (m:O) (t^2+a*b)) ∧
      IsUnit (qModMk (m:O) (-((z-t)^2+a*(v-b)))) := by
  have := finite_qMod (K:=K) (by exact_mod_cast hm.ne' : (m:O) ≠ 0)
  let π := qModMk (m:O)
  obtain ⟨t,b,h₁,h₂⟩ := avoid_finite (π w) (by rw [← map_pow,w_sq,map_sub,map_one])
    (π z) (π a) (π v)
  obtain ⟨x,rfl⟩ := qModMk_surjective (m:O) t
  obtain ⟨y,rfl⟩ := qModMk_surjective (m:O) b
  exact ⟨x,y,by rw [map_add,map_pow,map_mul];exact h₁,
    by rw [map_neg,map_add,map_pow,map_sub,map_mul,map_sub];exact h₂.neg⟩

end SLEis
end
