import Conjectures.Goldbach.Anon16Fermat5p19.ClassTheta

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
variable {K : Type*} [Field K] [NumberField K]

abbrev IntIdeal (K : Type*) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰
abbrev RelIdeals (J : IntIdeal K) :=
  {I : IntIdeal K // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}
abbrev liftJ (J : IntIdeal K) : Frac K := FractionalIdeal.mk0 K J
abbrev Points (J : IntIdeal K) := {z : (liftJ J : Submodule (𝓞 K) K) // z ≠ 0}

def orbitGen {J : IntIdeal K} (I : RelIdeals J) : 𝓞 K :=
  (ClassGroup.mk0_eq_mk0_inv_iff.mp I.property).choose

lemma orbitGen_ne {J : IntIdeal K} (I : RelIdeals J) : orbitGen I ≠ 0 :=
  (ClassGroup.mk0_eq_mk0_inv_iff.mp I.property).choose_spec.1

lemma orbitGen_ne' {J : IntIdeal K} (I : RelIdeals J) : (orbitGen I:K) ≠ 0 := by
  intro h
  exact orbitGen_ne I (RingOfIntegers.coe_injective (h.trans (map_zero _).symm))

lemma orbitGen_eq {J : IntIdeal K} (I : RelIdeals J) :
    I.val.val * J.val = Ideal.span {orbitGen I} :=
  (ClassGroup.mk0_eq_mk0_inv_iff.mp I.property).choose_spec.2

lemma orbitGen_mem {J : IntIdeal K} (I : RelIdeals J) : orbitGen I ∈ J.val := by
  rw [←Ideal.span_singleton_le_iff_mem,←orbitGen_eq]
  exact Ideal.mul_le_right

lemma orbitGen_norm {J : IntIdeal K} (I : RelIdeals J) :
    normA (orbitGen I : K) = I.val.val.absNorm * (J.val.absNorm:ℝ) := by
  have h : FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitGen I:K) =
      (↑(I.val.val * J.val) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [orbitGen_eq,FractionalIdeal.coeIdeal_span_singleton]
  have h' := congrArg (fun A : FractionalIdeal (𝓞 K)⁰ K => FractionalIdeal.absNorm A) h
  rw [FractionalIdeal.absNorm_span_singleton,FractionalIdeal.coeIdeal_absNorm,map_mul] at h'
  rw [normA,h']
  push_cast
  rfl

lemma orbitGen_ratio {J : IntIdeal K} (I : RelIdeals J) :
    cNorm (liftJ J) / normA (orbitGen I : K) =
      Real.sqrt |(NumberField.discr K : ℝ)| / I.val.val.absNorm := by
  rw [orbitGen_norm,cNorm,liftJ,FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr
    (Ideal.absNorm_pos_of_nonZeroDivisors J).ne')

def choosePoint (J : IntIdeal K) (p : RelIdeals J × (𝓞 K)ˣ) : Points J :=
  ⟨⟨algebraMap (𝓞 K) K (orbitGen p.1 * p.2.val),
    FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.mul_mem_right _ _ (orbitGen_mem p.1))⟩,
   fun h => (mul_ne_zero (orbitGen_ne' p.1) (NumberField.Units.coe_ne_zero p.2)) <|
     (map_mul (algebraMap (𝓞 K) K) _ _).symm.trans (congrArg Subtype.val h)⟩

lemma choosePoint_inj (J : IntIdeal K) : Function.Injective (choosePoint J) := by
  rintro ⟨I,u⟩ ⟨I',u'⟩ he
  have h : orbitGen I * u.val = orbitGen I' * u'.val :=
    RingOfIntegers.coe_injective (congrArg (fun z : Points J => z.val.val) he)
  have hi : I = I' := by
    apply Subtype.ext
    apply Subtype.ext
    apply mul_right_cancel₀ (nonZeroDivisors.ne_zero J.property)
    rw [orbitGen_eq,orbitGen_eq,← Ideal.span_singleton_mul_right_unit u.isUnit,h,
      Ideal.span_singleton_mul_right_unit u'.isUnit]
  subst I'
  exact Prod.ext rfl (Units.ext (mul_left_cancel₀ (orbitGen_ne I) h))

lemma choosePoint_surj (J : IntIdeal K) : Function.Surjective (choosePoint J) := by
  intro z
  obtain ⟨x,hx,he⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (P:=K) (I:=J.val)).mp z.val.property
  have h0 : x ≠ 0 := by
    intro h
    exact z.property (Subtype.ext (he.symm.trans (by rw [h,map_zero];rfl)))
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  rw [mul_comm] at hI
  have hne : I ≠ 0 := by
    intro e
    rw [e,zero_mul] at hI
    exact h0 (Ideal.span_singleton_eq_bot.mp hI)
  let I' : RelIdeals J := ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hne⟩,
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,h0,hI.symm⟩⟩
  have hs : Ideal.span {orbitGen I'} = Ideal.span {x} := (orbitGen_eq I').symm.trans hI.symm
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hs
  refine ⟨⟨I',u⟩,Subtype.ext (Subtype.ext ?_)⟩
  exact (congrArg (algebraMap (𝓞 K) K) hu).trans he

def pointEquiv (J : IntIdeal K) : RelIdeals J × (𝓞 K)ˣ ≃ Points J :=
  Equiv.ofBijective _ ⟨choosePoint_inj J,choosePoint_surj J⟩

end
end Fermat519.Mixed
