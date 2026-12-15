import Conjectures.Goldbach.Anon16Fermat7p11.Part9CWild
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QDescent

noncomputable section
namespace F711.D4
open Polynomial NumberField IsDedekindDomain

theorem all_parity {A V : K[X]} (ha : A.Monic) (hp : A ∣ d4 - V^2)
    (v : HeightOneSpectrum O) :
    ∃ z : L, v.valuation L (candidate A) = v.valuation L z ^ 2 := by
  by_cases h : (22:O) ∈ v.asIdeal
  · exact parity_bad (candidate_norm ha hp) v h
  · exact parity_good ha hp v h

theorem image_global (P : Jac d4) : ∃ c : D0.Global K L, c.val = (δ P).toMul := by
  obtain ⟨A,V,ha,hc,hv,he⟩ := candidate_image P
  rw [he]
  exact D0.global_of_valuation (candidate_ne ha hc) (candidate_norm ha hv) (all_parity ha hv)

abbrev doubles := (nsmulAddMonoidHom 2 : Jac d4 →+ Jac d4).range

theorem ker_eq : δ.ker = doubles := by
  ext P
  rw [AddMonoidHom.mem_ker, kernel]
  exact exists_congr fun Q => eq_comm

abbrev M := Jac d4 ⧸ doubles

def descent : M →+ Descent.SC L := QuotientAddGroup.lift (M := Descent.SC L) doubles δ ker_eq.ge

theorem descent_injective : Function.Injective descent := by
  intro x y
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective y
  intro h
  change δ P = δ Q at h
  apply QuotientAddGroup.eq.mpr
  rw [← ker_eq,AddMonoidHom.mem_ker,map_add,map_neg,h]
  exact neg_add_cancel (δ Q)

def globalMap (x : M) : D0.Global K L :=
  ⟨(descent x).toMul, by
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
    change D0.normSC K L (δ P).toMul = 1 ∧ D0.push (D0.principal L) (δ P).toMul = 1
    obtain ⟨c,hc⟩ := image_global P
    rw [← hc]
    exact c.prop⟩

theorem globalMap_injective : Function.Injective globalMap := by
  intro x y h
  exact descent_injective (Additive.toMul.injective
    (congrArg (fun c : D0.Global K L => c.val) h))

theorem weak_mordell_weil : Finite M ∧ Nat.card M ≤ Nat.card (D0.ClTwo L) * 32768 := by
  let := global_finite
  exact ⟨Finite.of_injective globalMap globalMap_injective,
    (Nat.card_le_card_of_injective globalMap globalMap_injective).trans global_bound⟩

theorem finite_of_height {h : Jac d4 → ℝ} [Northcott h] {C : ℝ}
    (hpos : ∀ x, 0 ≤ h x)
    (hb : ∀ x y, |h (x+y) + h (x-y) - 2*(h x+h y)| ≤ C) : Module.Finite ℤ (Jac d4) := by
  let : Finite M := weak_mordell_weil.1
  exact Module.Finite.iff_addGroup_fg.mpr <|
    AddCommGroup.fg_of_descent' AddSubgroup.finiteIndex_of_finite_quotient hpos hb

/-- Each distinct local obstruction contributes a disjoint translate of
the descent image inside the finite set of global square classes. -/
theorem local_bound {ι B : Type} [Finite ι] [CommGroup B]
    (reps : ι → D0.Global K L) (test : D0.SC Lˣ →* B)
    (hi : Function.Injective (fun i => test (reps i).val))
    (ht : ∀ A V : K[X], A.Monic → IsCoprime d4 A → A ∣ d4-V^2 →
      test (Descent.sc (candidate A)).toMul = 1) :
    Nat.card ι * Nat.card M ≤ Nat.card (D0.ClTwo L) * 32768 := by
  let := global_finite
  have htest (x : M) : test (globalMap x).val = 1 := by
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
    change test (δ P).toMul = 1
    obtain ⟨A,V,ha,hc,hv,he⟩ := candidate_image P
    rw [he]
    exact ht A V ha hc hv
  let join (i : ι) (x : M) : D0.Global K L :=
    ⟨(reps i).val * (globalMap x).val, by
      rw [map_mul,map_mul,(reps i).prop.1,(reps i).prop.2,(globalMap x).prop.1,
        (globalMap x).prop.2,one_mul,one_mul]
      exact ⟨rfl,rfl⟩⟩
  have hinj : Function.Injective (Function.uncurry join) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have he' : (reps i).val * (globalMap x).val = (reps j).val * (globalMap y).val :=
      congrArg Subtype.val he
    have hh := congrArg test he'
    rw [map_mul,map_mul,htest,htest,mul_one,mul_one] at hh
    obtain rfl : i = j := hi hh
    exact Prod.ext rfl (globalMap_injective (Subtype.ext (mul_left_cancel he')))
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective _ hinj).trans global_bound

end F711.D4
end
