import Conjectures.Goldbach.Anon16Fermat7p11.Part5Wild

noncomputable section
namespace F711.Descent
open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

theorem all_parity {A V : K[X]} (ha : A.Monic) (hp : A ∣ c3 - V^2)
    (v : HeightOneSpectrum O) :
    ∃ z : L, v.valuation L (candidate A) = v.valuation L z ^ 2 := by
  by_cases h : (22:O) ∈ v.asIdeal
  · exact parity_bad (candidate_norm ha hp) v h
  · exact candidate_parity ha hp v h

theorem global_conditions (P : Jac c3) :
    D0.normSC K L (deltaC P).toMul = 1 ∧
      D0.push (D0.principal L) (deltaC P).toMul = 1 := by
  obtain ⟨A,V,ha,hc,hv,he⟩ := candidate_image P
  have hx := candidate_ne ha hc
  let x := Units.mk0 (candidate A) hx
  have h : (deltaC P).toMul = (↑x : D0.SC Lˣ) := by
    rw [he,sc,dite_eq_right hx]
    rfl
  rw [h]
  constructor
  · change (↑(Units.map (Algebra.norm K) x) : D0.SC Kˣ) = 1
    apply (D0.trivial_iff _).mpr
    obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp (candidate_norm ha hv)
    have hb0 : b ≠ 0 := by
      intro e
      exact (Algebra.norm_ne_zero_iff.mpr hx) (by rw [hb,e]; norm_num)
    exact ⟨Units.mk0 b hb0, Units.ext hb.symm⟩
  · rw [D0.push_mk,D0.trivial_iff]
    let I := FractionalIdeal.spanSingleton O⁰ (candidate A)
    have hn : I ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
    obtain ⟨J,hJ⟩ := D0.Good.ideal_square hn (fun v =>
      D0.Good.even_count v hx (all_parity ha hv v))
    have hj : J ≠ 0 := by
      intro hj
      rw [hj,zero_pow (by decide : 2 ≠ 0)] at hJ
      exact hn hJ.symm
    exact ⟨Units.mk0 J hj,Units.ext hJ⟩

abbrev imageC := Set.range deltaC

def embedGlobal (x : imageC) : D0.Global K L :=
  ⟨x.val.toMul, by obtain ⟨P,hP⟩ := x.prop; rw [← hP]; exact global_conditions P⟩

theorem embedGlobal_injective : Function.Injective embedGlobal :=
  fun _ _ h => Subtype.ext (Additive.toMul.injective (congrArg (fun a : D0.Global K L => a.val) h))

theorem finite_image : Finite imageC := by
  let := global_finite
  exact Finite.of_injective embedGlobal embedGlobal_injective

theorem image_bound : Nat.card imageC ≤ Nat.card (D0.ClTwo L) * 32768 := by
  let := global_finite
  exact (Nat.card_le_card_of_injective embedGlobal embedGlobal_injective).trans global_bound

abbrev doubles := (nsmulAddMonoidHom (α := Jac c3) 2).range

theorem ker_eq : deltaC.ker = doubles := by
  ext X
  rw [AddMonoidHom.mem_ker,deltaC_kernel]
  exact exists_congr fun _ => eq_comm

/-- The degree-33 square class is a complete invariant modulo doubles. -/
def modTwoEquiv : (Jac c3 ⧸ doubles) ≃ imageC := by
  classical
  choose r hr using (fun x : Jac c3 ⧸ doubles => QuotientAddGroup.mk_surjective x)
  refine Equiv.ofBijective (fun x => (⟨deltaC (r x),r x,rfl⟩ : imageC)) ⟨?_,?_⟩
  · intro a b h
    have he : deltaC (r a) = deltaC (r b) := congrArg (fun x : imageC => x.val) h
    have he' : -(r a) + r b ∈ doubles := by
      rw [← ker_eq, AddMonoidHom.mem_ker, map_add, map_neg, he]
      exact neg_add_cancel (deltaC (r b))
    exact (hr a).symm.trans ((QuotientAddGroup.eq.mpr he').trans (hr b))
  · rintro ⟨a,x,hx⟩
    refine ⟨QuotientAddGroup.mk x, Subtype.ext ?_⟩
    have h := ker_eq.ge (QuotientAddGroup.eq.mp (hr (QuotientAddGroup.mk x)))
    rw [AddMonoidHom.mem_ker,map_add,map_neg] at h
    exact (neg_add_eq_zero.mp h).trans hx

/-- Weak Mordell-Weil in the given affine presentation. -/
theorem finite_mod_two : doubles.FiniteIndex := by
  let := finite_image
  let : Finite (Jac c3 ⧸ doubles) := Finite.of_injective _ modTwoEquiv.injective
  exact AddSubgroup.finiteIndex_of_finite_quotient

theorem index_bound : doubles.index ≤ Nat.card (D0.ClTwo L) * 32768 := by
  rw [AddSubgroup.index_eq_card,Nat.card_congr modTwoEquiv]
  exact image_bound

end F711.Descent
end
