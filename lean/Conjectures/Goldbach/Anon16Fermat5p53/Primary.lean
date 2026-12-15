import Conjectures.Goldbach.Anon16Fermat5p53.Units1
import Conjectures.Goldbach.Anon16Fermat5p53.Units2
import Conjectures.Goldbach.Anon16Fermat5p53.Units3
import Conjectures.Goldbach.Anon16Fermat5p53.Units4

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Unit count and primary criterion from Anon16Fermat5p17.BPrimary,
   with a nested product constructed by the family lemmas. -/
section
noncomputable section
namespace F553Real.Digits
open NumberField NumberField.InfinitePlace

theorem real_places : nrRealPlaces K = 26 := (IsTotallyReal.finrank K).symm.trans degree

theorem tor (x : NumberField.Units.torsion K) : x.val^53 = x.val := by
  by_cases! hc : 2 < orderOf x.val
  · rw [← orderOf_units] at hc
    have hroot := (IsPrimitiveRoot.orderOf (x.val:R)).map_of_injective
      (f:=algebraMap R K) (IsFractionRing.injective R K)
    linarith [IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc hroot,real_places]
  · interval_cases hi : orderOf x.val
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · rw [orderOf_eq_one_iff.1 hi, one_pow]
    · have he := pow_orderOf_eq_one x.val
      rw [hi] at he
      rw [show (53:ℕ)=2*26+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul]

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 53

theorem card : Fintype.card Bucket = 53^25 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,IsTotallyReal.nrComplexPlaces_eq_zero]

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^53 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨fun i => ⟨(e i % 53).toNat,by omega⟩,
    ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 53),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,represent,mul_pow,tor,mul_left_comm _ ζ.val,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val * ·)
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_add]
  congr 1
  norm_num
  omega

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 53^25)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^53 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^53 := by
  classical
  choose t v hv using fun i => decomp (f i)
  have hi : Function.Injective t := by
    intro i j he
    apply hinj i j (v i/v j)
    rw [hv i,hv j,he,div_pow]
    simp [mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,hc.trans card.symm⟩).2
  obtain ⟨c,w,hw⟩ := decomp u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,v i/w,?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end F553Real.Digits
end
end

section
noncomputable section
namespace F553Real
open Digits


theorem primary_aux {I : Type} [Fintype I] (hfam : Family 1 25 I)
    {x : R} (hx : IsUnit x) (h : ∃ n : ℤ, (53:R) ∣ x - n) : ∃ y : R, x = y^53 := by
  obtain ⟨hc,f,⟨z,hz⟩,hf,inj⟩ := hfam
  simp only [pow_one] at hf
  have hi (a b : I) (v : Rˣ) (e : f a = f b * v^53) : a=b := by
    apply inj
    exact rigid (hf a) (hf b) (by rw [e,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R))
  obtain ⟨a,v,he⟩ := cover hc f hi hx.unit
  have hval : (f a:R) = x*(v:R)^53 := by
    rw [he,Units.val_mul,Units.val_pow_eq_pow_val,hx.unit_spec]
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := rational_pow (v:R)
  have ht : lam^26 ∣ (f a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show x*(v:R)^53-(n:R)*m=(x-n)*(v:R)^53+n*((v:R)^53-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn) _) (dvd_mul_of_dvd_right hm _)
  have ha : a=z := inj _ _ (rigid (hf a) (hf z) (t:=(f a:R))
    (by rw [hz,Units.val_one,one_mul]) ⟨n*m,ht⟩)
  have hunit : hx.unit = (v⁻¹)^53 := by
    rw [ha,hz] at he
    rw [inv_pow,eq_inv_iff_mul_eq_one]
    exact he.symm
  exact ⟨↑v⁻¹,by rw [←hx.unit_spec,hunit,Units.val_pow_eq_pow_val]⟩


theorem primary {x : R} (hx : IsUnit x) (h : ∃ n : ℤ, (53:R) ∣ x - n) : ∃ y : R, x = y^53 := by
  have f26 := family_nil
  have f25 := family_step (by decide) (by decide) unit25 f26
  have f24 := family_step (by decide) (by decide) unit24 f25
  have f23 := family_step (by decide) (by decide) unit23 f24
  have f22 := family_step (by decide) (by decide) unit22 f23
  have f21 := family_step (by decide) (by decide) unit21 f22
  have f20 := family_step (by decide) (by decide) unit20 f21
  have f19 := family_step (by decide) (by decide) unit19 f20
  have f18 := family_step (by decide) (by decide) unit18 f19
  have f17 := family_step (by decide) (by decide) unit17 f18
  have f16 := family_step (by decide) (by decide) unit16 f17
  have f15 := family_step (by decide) (by decide) unit15 f16
  have f14 := family_step (by decide) (by decide) unit14 f15
  have f13 := family_step (by decide) (by decide) unit13 f14
  have f12 := family_step (by decide) (by decide) unit12 f13
  have f11 := family_step (by decide) (by decide) unit11 f12
  have f10 := family_step (by decide) (by decide) unit10 f11
  have f9 := family_step (by decide) (by decide) unit9 f10
  have f8 := family_step (by decide) (by decide) unit8 f9
  have f7 := family_step (by decide) (by decide) unit7 f8
  have f6 := family_step (by decide) (by decide) unit6 f7
  have f5 := family_step (by decide) (by decide) unit5 f6
  have f4 := family_step (by decide) (by decide) unit4 f5
  have f3 := family_step (by decide) (by decide) unit3 f4
  have f2 := family_step (by decide) (by decide) unit2 f3
  have f1 := family_step (by decide) (by decide) unit1 f2
  exact primary_aux f1 hx h

end F553Real
end
end
