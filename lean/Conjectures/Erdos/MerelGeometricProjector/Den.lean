import Mathlib

namespace MGPAuxMerelAffine

variable (A : Type) [CommRing A] {K : Type} [Field K] [Algebra A K]

noncomputable def den (y : K) : Ideal A :=
  (LinearMap.range (Algebra.linearMap A K)).comap (LinearMap.toSpanSingleton A K y)

lemma den_mem {y : K} {a : A} :
    a ∈ den A y ↔ ∃ b : A, algebraMap A K b = algebraMap A K a * y := by
  change (∃ b : A, algebraMap A K b = a • y) ↔ _
  rw [Algebra.smul_def]

variable [IsNoetherianRing A]

lemma pole {x : K} (hx : ¬ ∃ a : A, algebraMap A K a = x) :
    ∃ y : K, (¬ ∃ a : A, algebraMap A K a = y) ∧
      den A x ≤ den A y ∧ (den A y).IsPrime := by
  let P : Set (Ideal A) := {I | ∃ y : K, (¬ ∃ a : A, algebraMap A K a = y) ∧
    den A x ≤ den A y ∧ den A y = I}
  have hh := (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A))
    P ⟨den A x,x,hx,le_rfl,rfl⟩
  obtain ⟨I,⟨y,hy,hxy,rfl⟩,hm⟩ := hh
  refine ⟨y,hy,hxy,⟨?_,?_⟩⟩
  · intro he
    have hh : (1 : A) ∈ den A y := by rw [he]; exact Submodule.mem_top
    apply hy
    simpa only [map_one,one_mul] using (den_mem A).mp hh
  · intro a b hab
    by_cases ha : a ∈ den A y
    · exact Or.inl ha
    right
    let z := algebraMap A K a * y
    have hz : ¬ ∃ c : A, algebraMap A K c = z := fun h => ha ((den_mem A).mpr h)
    have hle : den A y ≤ den A z := by
      intro c hc
      obtain ⟨d,hd⟩ := (den_mem A).mp hc
      apply (den_mem A).mpr
      refine ⟨a*d,?_⟩
      rw [map_mul,hd]
      dsimp only [z]
      ring
    have hb : b ∈ den A z := by
      obtain ⟨c,hc⟩ := (den_mem A).mp hab
      apply (den_mem A).mpr
      refine ⟨c,?_⟩
      rw [hc,map_mul]
      dsimp only [z]
      ring
    have he := hle.eq_or_lt.resolve_right (hm (den A z) ⟨z,hz,hxy.trans hle,rfl⟩)
    exact he.symm ▸ hb

variable [IsDomain A] [IsFractionRing A K]

lemma nonstable [IsIntegrallyClosed A] {y : K}
    (hy : ¬ ∃ a : A, algebraMap A K a = y) :
    ∃ a ∈ den A y, ∃ b : A, b ∉ den A y ∧
      algebraMap A K b = algebraMap A K a * y := by
  by_contra he
  obtain ⟨b,a,ha,h⟩ := IsFractionRing.div_surjective A y
  have ha' := IsLocalization.map_units K (⟨a,ha⟩ : nonZeroDivisors A)
  have hma : a ∈ den A y :=
    (den_mem A).mpr ⟨b, ((div_eq_iff ha'.ne_zero).mp h).trans (mul_comm _ _)⟩
  apply hy
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply IsAlmostIntegral.isIntegral
  have ih (n : ℕ) : ∃ c ∈ den A y, algebraMap A K c = algebraMap A K a * y ^ n := by
    induction n with
    | zero => exact ⟨a,hma,by rw [pow_zero,mul_one]⟩
    | succ n ih =>
      obtain ⟨c,hc,h'⟩ := ih
      obtain ⟨d,hd⟩ := (den_mem A).mp hc
      refine ⟨d,?_,by rw [hd,h',pow_succ,mul_assoc]⟩
      by_contra hn
      exact he ⟨c,hc,d,hn,hd⟩
  refine ⟨a,ha,fun n => ?_⟩
  obtain ⟨c,_,hc⟩ := ih n
  exact ⟨c,by rw [Algebra.smul_def]; exact hc⟩

end MGPAuxMerelAffine
