import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllScalingRatio
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.FiberCountSixth
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.FiberCountCover
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.IncidenceCountPoly

/- UniversalDefs -/
section

namespace MixPow

/-- A uniform bound depending only on the support of the chart polynomials. -/
def UniversalProp : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Finset (Option ι →₀ ℕ)), ∃ N : ℕ,
  ∀ f : Eqns ι ℂ, (∀ j, (f j).support ⊆ U) → ∀ u : Slot → ℤ,
  ∃ S : Finset (EP (1:ℂ)), S.card ≤ N ∧
  ∀ {n : ℕ} {a b : Slot → ℕ} (h : Rep n a b) (t : ℂ) (ht : t^6=(n:ℂ)) (r : ι → ℂ),
    Regular f r (Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ))) →
    Normal (fun i => (a i:ℂ)) (fun i => (b i:ℂ)) (fun i => (u i:ℂ))
      (tangent f r (Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ)))) →
    (∑ i, u i • Ell.NP h t ht i) ∈ S

end MixPow

end

/- FiberCountOf -/
section

/-! The finite collection of elliptic sums gives a uniform bound for the
number of distinct first coordinates in the chart. -/

namespace MixPow
open Filter FiberCount

theorem fiber_count_of (hv : UniversalProp) (s : Finset Index)
    (U : Finset (Option ↥s →₀ ℕ)) :
    ∃ C : ℕ, ∀ (X : ℕ) (f : Eqns ↥s ℚ) (u : Slot → ℤ),
      (∀ j, (f j).support ⊆ U) → u ≠ 0 → ∀ T : Finset (Index → ℚ),
      Set.InjOn (fun x : Index → ℚ => x none) T →
      (∀ x ∈ T, Valid X x ∧ Regular f (proj s x) (cols x) ∧
        Normal (fun i => x (some (.inl i))) (fun i => x (some (.inr i)))
          (fun i => (u i:ℚ)) (chart s f x)) →
      T.card ≤ C * (rad X + 1) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 Ell.norm_sum_finite
  obtain ⟨K,hK⟩ := hv U
  refine ⟨N + K,?_⟩
  intro X f u hf hu T hinj hT
  obtain ⟨S,hS,hval⟩ := hK (extend f) (extend_support hf) u
  refine (count_of_values X N S T hinj ?_).trans ?_
  swap
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.mul_le_mul hS (Nat.le_succ _))
  intro x hx
  obtain ⟨⟨n,a,b,hp,hX,h,rfl⟩,hr,hn⟩ := hT x hx
  refine ⟨n,rfl,hp,hX,?_⟩
  intro hlarge
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (n:ℂ) (by decide : 0 < 6)
  obtain ⟨hr',hn'⟩ := pack_cast hr hn
  exact ⟨_,hval h t ht _ hr' hn',t,ht,Ell.root_ne_zero h ht,hN n hlarge a b h t ht u hu⟩

end MixPow

end

/- IncidenceCountOf -/
section

/-! For each normal direction, use the univariate root bound except when the
leading coefficient vanishes. The exceptional directions lie on a surface. -/

noncomputable section
namespace MixPow
open Finset MvPolynomial Incidence

theorem incidence_count_of (hv : UniversalProp) (s : Finset Index) (U : Finset (Option ↥s →₀ ℕ)) (D : ℕ) :
    ∃ C : ℕ, ∀ (X : ℕ) (f : Eqns ↥s ℚ) (P : MvPolynomial (Option Slot) ℚ)
      (u : (Index → ℚ) → Slot → ℤ) (T : Finset (Index → ℚ)),
      (∀ j,(f j).support ⊆ U) → P ≠ 0 → P.totalDegree ≤ D →
      Set.InjOn (fun x : Index → ℚ => x none) T →
      (∀ x ∈ T, Valid X x ∧ Regular f (proj s x) (cols x) ∧ u x ≠ 0 ∧
        (∀ i, |u x i| ≤ (rad X:ℤ)) ∧
        Normal (fun i=> x (some (.inl i))) (fun i=>x (some (.inr i)))
          (fun i=>(u x i:ℚ)) (chart s f x) ∧
        eval (ins (rho x) (fun i=>(u x i:ℚ))) P = 0) →
      T.card ≤ C * (rad X + 1)^3 := by
  classical
  obtain ⟨C, hC⟩ := fiber_count_of hv s U
  refine ⟨8 * D + 4 * D * C, ?_⟩
  intro X f P u T hf hp hd hinj hT
  obtain ⟨Q, hQ, hdeg, hordinary⟩ := ordinary hp hd
  let V := T.image u
  have hV : ∀ w ∈ V, ∀ i, |w i| ≤ (rad X : ℤ) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact (hT x hx).2.2.2.1
  obtain ⟨hcard, hbad⟩ := grid hV hQ
  have hmap : Set.MapsTo u T V := fun x hx => mem_image_of_mem u hx
  calc
    T.card = ∑ w ∈ V, (T.filter fun x => u x = w).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ w ∈ V, (D + if eval (rational w) Q = 0 then C * (rad X + 1) else 0) := by
      refine sum_le_sum fun w hw => ?_
      have hi := hinj.mono (show ↑(T.filter fun x => u x = w) ⊆ (↑T : Set (Index → ℚ)) from
        fun _ hx => (mem_filter.mp hx).1)
      by_cases he : eval (rational w) Q = 0
      · rw [ite_eq_left he]
        obtain ⟨x, hx, heq⟩ := mem_image.mp hw
        have hw0 : w ≠ 0 := heq ▸ (hT x hx).2.2.1
        refine le_trans (hC X f w hf hw0 _ hi ?_) (Nat.le_add_left _ _)
        intro y hy
        obtain ⟨hyT, hyw⟩ := mem_filter.mp hy
        obtain ⟨hyv, hyr, _, _, hyn, _⟩ := hT y hyT
        exact ⟨hyv, hyr, hyw ▸ hyn⟩
      · rw [ite_eq_right he, Nat.add_zero]
        refine hordinary (rational w) he X _ hi ?_
        intro y hy
        obtain ⟨hyT, hyw⟩ := mem_filter.mp hy
        obtain ⟨hyv, _, _, _, _, hyp⟩ := hT y hyT
        exact ⟨hyv, by rw [← hyw]; exact hyp⟩
    _ = V.card * D + (V.filter (fun w => eval (rational w) Q = 0)).card *
        (C * (rad X + 1)) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ (2 * (rad X + 1)) ^ 3 * D + D * (2 * (rad X + 1)) ^ 2 *
        (C * (rad X + 1)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hcard)
        (Nat.mul_le_mul_right _ (hbad.trans (Nat.mul_le_mul_right _ hdeg)))
    _ = (8 * D + 4 * D * C) * (rad X + 1) ^ 3 := by ring

end MixPow

end

end
