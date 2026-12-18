import Conjectures.Erdos.P82.Part023

section SourceMartonPureMulti
section MartonFile39
open Filter Function MeasureTheory Measure ProbabilityTheory
variable {Ω Ω' Ω'' Ω''' S T : Type} {G : Type}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
  [mΩ'' : MeasurableSpace Ω''] {μ'' : Measure Ω''}
  [mΩ''' : MeasurableSpace Ω'''] {μ''' : Measure Ω'''}
  [hG : MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Countable G]
  [Countable S] [MeasurableSpace S]
  [Countable T] [MeasurableSpace T]
variable {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_of_neg_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hX : Measurable X)
    (hY : Measurable Y) [Finite G] :
    (rdist X (-Y) μ μ') ≤ 3 * (rdist X Y μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @FiniteRange.neg.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst8 := @pfr_prob0_prod.{0,0}
  have _inst9 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  obtain ⟨ν, X', Y', hν, mX', mY', h_indep', hXX', hYY'⟩ := independent_copies hX hY μ μ'
  rw [← hXX'.rdist_congr hYY', ← hXX'.rdist_congr hYY'.neg]
  obtain ⟨Ω₀, mΩ₀, XY'₁, XY'₂, Z', ν'₀, hν'₀, hXY'₁, hXY'₂, hZ', h_condIndep, h_id1sub, h_id2sub⟩
    := condIndep_copies ((Proof82Pair (X') (Y'))) (X' - Y') (mX'.prodMk mY') (by fun_prop) ν
  let X₁' := fun ω ↦ (XY'₁ ω).fst
  let Y'₁ := fun ω ↦ (XY'₁ ω).snd
  let X₂' := fun ω ↦ (XY'₂ ω).fst
  let Y'₂ := fun ω ↦ (XY'₂ ω).snd
  have mX₁' : Measurable X₁' := by fun_prop
  have mY'₁ : Measurable Y'₁ := by fun_prop
  have Z'eq1 : Z' =ᵐ[ν'₀] X₁' - Y'₁ :=
    (IdentDistrib.ae_snd h_id1sub.symm (MeasurableSet.of_discrete (s := {x | x.2 = x.1.1 - x.1.2}))
      (Eventually.of_forall fun ω ↦ rfl) :)
  obtain ⟨ν₀, XY₁XY₂Z, XY₃, hν₀, hXY₁XY₂Z, hXY₃, h_indep, h_idXY₁XY₂Z, h_idXY₃⟩ :=
    independent_copies (hXY'₁.prodMk hXY'₂ |>.prodMk hZ') (mX'.prodMk mY') ν'₀ ν
  let X₁ ω := (XY₁XY₂Z ω).fst.fst.fst
  let Y₁ ω := (XY₁XY₂Z ω).fst.fst.snd
  let X₂ ω := (XY₁XY₂Z ω).fst.snd.fst
  let Y₂ ω := (XY₁XY₂Z ω).fst.snd.snd
  let Z ω := (XY₁XY₂Z ω).snd
  let X₃ ω := (XY₃ ω).fst
  let Y₃ ω := (XY₃ ω).snd
  have mX₁ : Measurable X₁ := by fun_prop
  have mY₁ : Measurable Y₁ := by fun_prop
  have mX₂ : Measurable X₂ := by fun_prop
  have mY₂ : Measurable Y₂ := by fun_prop
  have mX₃ : Measurable X₃ := by fun_prop
  have mY₃ : Measurable Y₃ := by fun_prop
  have mZ : Measurable Z := by fun_prop
  have idXY₁Z : IdentDistrib ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) (Z))) ((Proof82Pair ((Proof82Pair (X') (Y'))) (X' - Y'))) ν₀ ν :=
    h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ (x.1.1, x.2))) |>.trans h_id1sub
  have idXY₂Z : IdentDistrib ((Proof82Pair ((Proof82Pair (X₂) (Y₂))) (Z))) ((Proof82Pair ((Proof82Pair (X') (Y'))) (X' - Y'))) ν₀ ν :=
    h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ (x.1.2, x.2))) |>.trans h_id2sub
  have idXY₁ : IdentDistrib ((Proof82Pair (X₁) (Y₁))) ((Proof82Pair (X') (Y'))) ν₀ ν := by
    convert! h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ x.1.1)) |>.trans ?_
    exact h_id1sub.comp (.of_discrete (f := fun ((x, y), _) ↦ (x, y)))
  have idXY₂ : IdentDistrib ((Proof82Pair (X₂) (Y₂))) ((Proof82Pair (X') (Y'))) ν₀ ν := by
    convert! h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ x.1.2)) |>.trans ?_
    exact h_id2sub.comp (.of_discrete (f := fun ((x, y), _) ↦ (x, y)))
  have idXY₃ : IdentDistrib ((Proof82Pair (X₃) (Y₃))) ((Proof82Pair (X') (Y'))) ν₀ ν := h_idXY₃
  have idX₁ : IdentDistrib X₁ X' ν₀ ν := idXY₁.comp (by fun_prop)
  have idY₁ : IdentDistrib Y₁ Y' ν₀ ν := idXY₁.comp (by fun_prop)
  have idX₂ : IdentDistrib X₂ X' ν₀ ν := idXY₂.comp (by fun_prop)
  have idY₂ : IdentDistrib Y₂ Y' ν₀ ν := idXY₂.comp (by fun_prop)
  have idX₃ : IdentDistrib X₃ X' ν₀ ν := idXY₃.comp (by fun_prop)
  have idY₃ : IdentDistrib Y₃ Y' ν₀ ν := idXY₃.comp (by fun_prop)
  have idXY₁₂XY'₁₂ : IdentDistrib ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) ((Proof82Pair (X₂) (Y₂))))) ((Proof82Pair ((Proof82Pair (X₁') (Y'₁))) ((Proof82Pair (X₂') (Y'₂))))) ν₀ ν'₀ :=
    h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ x.1))
  have idXY₁ZXY'₁Z' : IdentDistrib ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) (Z))) ((Proof82Pair ((Proof82Pair (X₁') (Y'₁))) (Z'))) ν₀ ν'₀ :=
    h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ (x.1.1, x.2)))
  have idXY₂ZXY'₂Z' : IdentDistrib ((Proof82Pair ((Proof82Pair (X₂) (Y₂))) (Z))) ((Proof82Pair ((Proof82Pair (X₂') (Y'₂))) (Z'))) ν₀ ν'₀ :=
    h_idXY₁XY₂Z.comp (.of_discrete (f := fun x ↦ (x.1.2, x.2)))
  have idZZ' : IdentDistrib Z Z' ν₀ ν'₀ :=
    h_idXY₁XY₂Z.comp .of_discrete
  have Zeq1 : Z =ᵐ[ν₀] X₁ - Y₁ := (IdentDistrib.ae_snd idXY₁Z.symm
      (MeasurableSet.of_discrete (s := {x | x.2 = x.1.1 - x.1.2}))
      (Eventually.of_forall fun ω ↦ rfl) :)
  have Zeq2 : Z =ᵐ[ν₀] X₂ - Y₂ :=
    (IdentDistrib.ae_snd idXY₂Z.symm (MeasurableSet.of_discrete (s := {x | x.2 = x.1.1 - x.1.2}))
      (Eventually.of_forall fun ω ↦ rfl) :)
  have iX₁Y₃ : IndepFun X₁ Y₃ ν₀ := by
    exact h_indep.comp (.of_discrete (f := fun x ↦ x.1.1.1)) (.of_discrete (f := fun x ↦ x.2))
  have iX₃Y₂ : IndepFun X₃ Y₂ ν₀ := by
    exact h_indep.symm.comp (.of_discrete (f := fun x ↦ x.1)) (.of_discrete (f := fun x ↦ x.1.2.2))
  have iX₁Y₁ : IndepFun X₁ Y₁ ν₀ := indepFun_of_identDistrib_pair h_indep' idXY₁.symm
  have iX₂Y₂ : IndepFun X₂ Y₂ ν₀ := indepFun_of_identDistrib_pair h_indep' idXY₂.symm
  have iX₃Y₃ : IndepFun X₃ Y₃ ν₀ := indepFun_of_identDistrib_pair h_indep' idXY₃.symm
  have iX₃negY₃ : IndepFun X₃ (-Y₃) ν₀ := iX₃Y₃.comp measurable_id measurable_neg
  have i112233 : IndepFun ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) ((Proof82Pair (X₂) (Y₂))))) ((Proof82Pair (X₃) (Y₃))) ν₀ :=
    h_indep.comp (.of_discrete (f := fun (xy, _) ↦ xy)) measurable_id
  have hX1 : (ProbabilityTheory.entropy X' ν) = (ProbabilityTheory.entropy X₁ ν₀) := idX₁.entropy_congr.symm
  have hX2 : (ProbabilityTheory.entropy X' ν) = (ProbabilityTheory.entropy X₂ ν₀) := idX₂.entropy_congr.symm
  have hX3 : (ProbabilityTheory.entropy X' ν) = (ProbabilityTheory.entropy X₃ ν₀) := idX₃.entropy_congr.symm
  have hY1 : (ProbabilityTheory.entropy Y' ν) = (ProbabilityTheory.entropy Y₁ ν₀) := idY₁.entropy_congr.symm
  have hY2 : (ProbabilityTheory.entropy Y' ν) = (ProbabilityTheory.entropy Y₂ ν₀) := idY₂.entropy_congr.symm
  have hY3 : (ProbabilityTheory.entropy Y' ν) = (ProbabilityTheory.entropy Y₃ ν₀) := idY₃.entropy_congr.symm
  have hnegY3 : (ProbabilityTheory.entropy Y₃ ν₀) = (ProbabilityTheory.entropy (-Y₃) ν₀) := (entropy_neg mY₃).symm
  have hX1Y1 : (ProbabilityTheory.entropy ((Proof82Pair (X₁) (Y₁))) ν₀) = (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν) :=
    hX1.symm ▸ hY1.symm ▸ (entropy_pair_eq_add mX₁ mY₁).mpr iX₁Y₁
  have hX2Y2 : (ProbabilityTheory.entropy ((Proof82Pair (X₂) (Y₂))) ν₀) = (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν) :=
    hX2.symm ▸ hY2.symm ▸ (entropy_pair_eq_add mX₂ mY₂).mpr iX₂Y₂
  have hX3Y3 : (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) = (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν) :=
    hX3.symm ▸ hY3.symm ▸ (entropy_pair_eq_add mX₃ mY₃).mpr iX₃Y₃
  have dX3negY3 : (rdist X' (-Y') ν ν) = (rdist X₃ (-Y₃) ν₀ ν₀) := (idX₃.rdist_congr idY₃.neg).symm
  have dX1Y1 : (rdist X' Y' ν ν) = (rdist X₁ Y₁ ν₀ ν₀) := (idX₁.rdist_congr idY₁).symm
  have dX1Y3 : (rdist X' Y' ν ν) = (rdist X₁ Y₃ ν₀ ν₀) := (idX₁.rdist_congr idY₃).symm
  have dX3Y2 : (rdist X' Y' ν ν) = (rdist X₃ Y₂ ν₀ ν₀) := (idX₃.rdist_congr idY₂).symm
  have meas1321 : Measurable ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))) := (mX₁.sub mY₃).prodMk <| mX₂.prodMk mY₁
  have meas321321 : Measurable ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) := (mX₃.sub mY₂).prodMk meas1321
  have meas11 : Measurable ((Proof82Pair (X₁) (Y₁))) := mX₁.prodMk mY₁
  have meas22 : Measurable ((Proof82Pair (X₂) (Y₂))) := mX₂.prodMk mY₂
  have meas1122 : Measurable ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) ((Proof82Pair (X₂) (Y₂))))) := meas11.prodMk meas22
  have meas33 : Measurable ((Proof82Pair (X₃) (Y₃))) := mX₃.prodMk mY₃
  have meas1neg1 : Measurable (X₁ - Y₁) := mX₁.sub mY₁
  have in1 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))))) ν₀) + (ProbabilityTheory.entropy (X₃ + Y₃) ν₀)
      ≤ (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) (X₃ + Y₃))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))) ν₀) :=
    entropy_triple_add_entropy_le _ (by fun_prop) meas33 (mX₃.add mY₃)
  have eq2 : (ProbabilityTheory.entropy (X₃ + Y₃) ν₀) = 1/2 * (ProbabilityTheory.entropy X' ν) + 1/2 * (ProbabilityTheory.entropy Y' ν) + (rdist X' (-Y') ν ν) := by
    rw [hX3, hY3, dX3negY3, hnegY3, iX₃negY₃.rdist_eq mX₃ mY₃.neg, sub_neg_eq_add]
    ring
  have eq3 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))) ν₀) = (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν) :=
    hX3Y3 ▸ entropy_of_comp_eq_of_comp ν₀ (meas33 |>.prodMk <| mX₃.add mY₃) meas33
      (fun ((x3, y3), _) ↦ (x3, y3)) (fun (x3, y3) ↦ ((x3, y3), x3 + y3)) rfl rfl
  have eq4' : X₁ =ᵐ[ν₀] X₂ - Y₂ + Y₁ := by
    filter_upwards [Zeq1, Zeq2] with ω hZ hZ'
    simp only [Pi.add_apply, ← hZ', hZ, Pi.sub_apply, sub_add_cancel]
  have eq4 : X₃ + Y₃ =ᵐ[ν₀] (X₃ - Y₂) - (X₁ - Y₃) + X₂ + Y₁ := by
    filter_upwards [eq4'] with ω h
    simp only [Pi.add_apply, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, Pi.neg_apply, h,
      neg_add_cancel, add_zero, neg_add_cancel_comm_assoc]
  have eq5 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) (X₃ + Y₃))) ν₀)
      = (ProbabilityTheory.entropy ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ν₀) :=
    calc
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ((X₃ - Y₂) - (X₁ - Y₃) + X₂ + Y₁))) ν₀) := by
        refine IdentDistrib.entropy_congr <|
          IdentDistrib.of_ae_eq (meas321321.prodMk <| mX₃.add mY₃).aemeasurable ?_
        filter_upwards [eq4] with ω h
        simp only [Prod.mk.injEq, h, Pi.add_apply, Pi.sub_apply, and_self]
      _ = _ := by
        refine entropy_of_comp_eq_of_comp ν₀
          (meas321321.prodMk <| (((mX₃.sub mY₂).sub (mX₁.sub mY₃)).add mX₂).add mY₁) meas321321
          (fun ((x3y2, (x1y3, (x2, y1))), _) ↦ (x3y2, (x1y3, (x2, y1))))
          (fun (x3y2, (x1y3, (x2, y1))) ↦ ((x3y2, (x1y3, (x2, y1))), x3y2 - x1y3 + x2 + y1))
          rfl rfl
  have in6 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) (X₃ + Y₃))) ν₀)
      ≤ (ProbabilityTheory.entropy (X₃ - Y₂) ν₀) + (ProbabilityTheory.entropy (X₁ - Y₃) ν₀) + (ProbabilityTheory.entropy X₂ ν₀) + (ProbabilityTheory.entropy Y₁ ν₀) := by
    rw [eq5]
    refine (entropy_pair_le_add ?_ meas1321 ν₀).trans ?_
    · exact (mX₃.sub mY₂)
    simp only [add_assoc, add_le_add_iff_left]
    refine (entropy_pair_le_add ?_ ?_ ν₀).trans ?_
    · exact (mX₁.sub mY₃)
    · exact (mX₂.prodMk mY₁)
    simp only [add_le_add_iff_left]
    exact entropy_pair_le_add mX₂ mY₁ ν₀
  have eq7 : (ProbabilityTheory.entropy (X₃ - Y₂) ν₀) = 1/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + (rdist X' Y' ν ν) := by
    rw [dX3Y2, iX₃Y₂.rdist_eq mX₃ mY₂, hX3, hY2]
    ring_nf
  have eq8 : (ProbabilityTheory.entropy (X₁ - Y₃) ν₀) = 1/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + (rdist X' Y' ν ν) := by
    rw [dX1Y3, iX₁Y₃.rdist_eq mX₁ mY₃, hX1, hY3]
    ring_nf
  have eq8' : (ProbabilityTheory.entropy (X₁ - Y₁) ν₀) = 1/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + (rdist X' Y' ν ν) := by
    rw [dX1Y1, iX₁Y₁.rdist_eq mX₁ mY₁, hX1, hY1]
    ring_nf
  have in9 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) (X₃ + Y₃))) ν₀)
      ≤ 2 * (ProbabilityTheory.entropy X' ν) + 2 * (ProbabilityTheory.entropy Y' ν) + 2 * (rdist X' Y' ν ν) := by
    rw [eq7, eq8, ← hX2, ← hY1] at in6
    ring_nf at in6 ⊢
    exact in6
  have in10 : (ProbabilityTheory.entropy ((Proof82Pair (X₁) (Proof82Pair (Y₁) ((Proof82Pair (X₂) ((Proof82Pair (Y₂) ((Proof82Pair (X₃) (Y₃)))))))))) ν₀)
      ≤ (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))))) ν₀) := by
    convert! entropy_comp_le ν₀
      (meas321321.prodMk <| meas33.prodMk <| mX₃.add mY₃)
      (fun ((x3y2, x1y3, x2, y1), (x3, y3), _) ↦ (x1y3 + y3, y1, x2, x3 - x3y2, x3, y3))
      <;> simp only [comp_apply, Pi.sub_apply, sub_add_cancel, sub_sub_cancel]
  have eq11 : (ProbabilityTheory.entropy ((Proof82Pair (X₁) (Proof82Pair (Y₁) ((Proof82Pair (X₂) ((Proof82Pair (Y₂) ((Proof82Pair (X₃) (Y₃)))))))))) ν₀)
      = (ProbabilityTheory.entropy ((Proof82Pair (X₁) ((Proof82Pair (Y₁) (X₁ - Y₁))))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₂) ((Proof82Pair (Y₂) (X₂ - Y₂))))) ν₀)
        - (ProbabilityTheory.entropy (X₁ - Y₁) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
    calc
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₁') (Y'₁))) ((Proof82Pair (X₂') (Y'₂))))) ν'₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        rw [← idXY₁₂XY'₁₂.entropy_congr, ← (entropy_pair_eq_add meas1122 meas33).mpr i112233]
        exact entropy_of_comp_eq_of_comp ν₀
          (mX₁.prodMk <| mY₁.prodMk <| mX₂.prodMk <| mY₂.prodMk <| meas33)
          (meas1122.prodMk meas33)
          (fun (x1, (y1, (x2, (y2, (x3, y3))))) ↦ (((x1, y1), (x2, y2)), (x3, y3)))
          (fun (((x1, y1), (x2, y2)), (x3, y3)) ↦ (x1, (y1, (x2, (y2, (x3, y3)))))) rfl rfl
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₁') (Y'₁))) ((Proof82Pair ((Proof82Pair (X₂') (Y'₂))) (X₁' - Y'₁))))) ν'₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        congr 1
        exact entropy_of_comp_eq_of_comp ν'₀ (hXY'₁.prodMk hXY'₂)
          (hXY'₁.prodMk <| hXY'₂.prodMk <| mX₁'.sub mY'₁)
          (fun ((x1, y1), (x2, y2)) ↦ ((x1, y1), ((x2, y2), x1 - y1)))
          (fun ((x1, y1), ((x2, y2), _)) ↦ ((x1, y1), (x2, y2))) rfl rfl
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₁') (Y'₁))) ((Proof82Pair ((Proof82Pair (X₂') (Y'₂))) (Z'))))) ν'₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        congr 1
        refine IdentDistrib.entropy_congr <| IdentDistrib.of_ae_eq
          (hXY'₁.prodMk <| hXY'₂.prodMk <| mX₁'.sub mY'₁).aemeasurable ?_
        filter_upwards [Z'eq1] with ω h
        simp only [Prod.mk.injEq, Pi.sub_apply, h, and_self]
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) (Z))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₂) (Y₂))) (Z))) ν₀) - (ProbabilityTheory.entropy Z ν₀)
          + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        rw [ent_of_cond_indep (μ := ν'₀) hXY'₁ hXY'₂ hZ' h_condIndep, idXY₁ZXY'₁Z'.entropy_congr,
          idXY₂ZXY'₂Z'.entropy_congr, idZZ'.entropy_congr]
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₁) (Y₁))) (X₁ - Y₁))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₂) (Y₂))) (X₂ - Y₂))) ν₀) - (ProbabilityTheory.entropy (X₁ - Y₁) ν₀)
          + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        rw [IdentDistrib.entropy_congr <| IdentDistrib.of_ae_eq mZ.aemeasurable Zeq1]
        congr 3
        · refine IdentDistrib.entropy_congr <| IdentDistrib.of_ae_eq
            (((mX₁.prodMk mY₁).prodMk mZ).aemeasurable) ?_
          filter_upwards [Zeq1] with ω h
          simp only [Prod.mk.injEq, h, Pi.sub_apply, and_self]
        · refine IdentDistrib.entropy_congr <| IdentDistrib.of_ae_eq
            ((mX₂.prodMk mY₂).prodMk mZ).aemeasurable ?_
          filter_upwards [Zeq2] with ω h
          simp only [Prod.mk.injEq, h, Pi.sub_apply, and_self]
      _ = (ProbabilityTheory.entropy ((Proof82Pair (X₁) ((Proof82Pair (Y₁) (X₁ - Y₁))))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₂) ((Proof82Pair (Y₂) (X₂ - Y₂))))) ν₀)
          - (ProbabilityTheory.entropy (X₁ - Y₁) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair (X₃) (Y₃))) ν₀) := by
        congr 3
        · exact entropy_of_comp_eq_of_comp ν₀ (meas11.prodMk meas1neg1)
            (mX₁.prodMk <| mY₁.prodMk <| mX₁.sub mY₁)
            (fun ((x1, y1),x1y1) ↦ (x1, (y1, x1y1))) (fun (x1, (y1, x1y1)) ↦ ((x1, y1),x1y1))
            rfl rfl
        · exact entropy_of_comp_eq_of_comp ν₀ (meas22.prodMk <| (mX₂).sub (mY₂))
            (mX₂.prodMk <| mY₂.prodMk <| mX₂.sub mY₂)
            (fun ((x1, y1),x1y1) ↦ (x1, (y1, x1y1))) (fun (x1, (y1, x1y1)) ↦ ((x1, y1),x1y1))
            rfl rfl
  have eq12_aux1 : (ProbabilityTheory.entropy ((Proof82Pair (X₁) ((Proof82Pair (Y₁) (X₁ - Y₁))))) ν₀) = (ProbabilityTheory.entropy ((Proof82Pair (X₁) (Y₁))) ν₀) :=
    entropy_of_comp_eq_of_comp ν₀
      (mX₁.prodMk <| mY₁.prodMk <| mX₁.sub mY₁) meas11
      (fun (x1, (y1, _)) ↦ (x1, y1)) (fun (x1, y1) ↦ (x1, (y1, x1 - y1))) rfl rfl
  have eq12_aux2 : (ProbabilityTheory.entropy ((Proof82Pair (X₂) ((Proof82Pair (Y₂) (X₂ - Y₂))))) ν₀) = (ProbabilityTheory.entropy ((Proof82Pair (X₂) (Y₂))) ν₀) :=
    entropy_of_comp_eq_of_comp ν₀
      (mX₂.prodMk <| mY₂.prodMk <| mX₂.sub mY₂) meas22
      (fun (x1, (y1, _)) ↦ (x1, y1)) (fun (x1, y1) ↦ (x1, (y1, x1 - y1))) rfl rfl
  have eq12 : (ProbabilityTheory.entropy ((Proof82Pair (X₁) (Proof82Pair (Y₁) ((Proof82Pair (X₂) ((Proof82Pair (Y₂) ((Proof82Pair (X₃) (Y₃)))))))))) ν₀)
      = 5/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) - (rdist X' Y' ν ν) := by
    rw [eq11, eq8', eq12_aux1, eq12_aux2, hX1Y1, hX2Y2, hX3Y3]
    ring_nf
  suffices h : 3 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) - (rdist X' Y' ν ν) + (rdist X' (-Y') ν ν)
      ≤ 3 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + 2 * (rdist X' Y' ν ν) by
    simp only [sub_eq_add_neg, add_assoc, add_le_add_iff_left, neg_add_le_iff_le_add] at h
    ring_nf at h ⊢
    exact h
  calc
    _ = 5/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) - (rdist X' Y' ν ν)
        + 1/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + (rdist X' (-Y') ν ν) := by
      ring
    _ ≤ (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))))) ν₀)
        + 1/2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + (rdist X' (-Y') ν ν) := by
      simp only [one_div, add_le_add_iff_right, eq12 ▸ in10]
    _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))))) ν₀) + (ProbabilityTheory.entropy (X₃ + Y₃) ν₀) := by
      simp only [one_div, eq2]
      ring
    _ ≤ (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃ - Y₂) ((Proof82Pair (X₁ - Y₃) ((Proof82Pair (X₂) (Y₁))))))) (X₃ + Y₃))) ν₀) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))) ν₀) := in1
    _ ≤ 2 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + 2 * (rdist X' Y' ν ν) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X₃) (Y₃))) (X₃ + Y₃))) ν₀) := by
      gcongr
      ring_nf at in9 ⊢
      simp only [in9]
    _ = 3 * ((ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)) + 2 * (rdist X' Y' ν ν) := by
      simp only [eq3]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kvm_ineq_I {I : Type} {i₀ : I} {s : Finset I} (hs : ¬ i₀ ∈ s)
    {Y : I → Ω → G} [∀ i, FiniteRange (Y i)] (hY : ∀ i, Measurable (Y i))
    (h_indep : iIndepFun Y μ) :
    (ProbabilityTheory.entropy (Y i₀ + ∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ) ≤ ∑ i ∈ s, ((ProbabilityTheory.entropy (Y i₀ + Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.finsum.{0,0,0}
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi IH =>
    simp_rw [Finset.sum_insert hi]
    have his : i₀ ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
    have hii₀ : i ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self i s)
    let J := Fin 3
    let S : J → Finset I := ![s, {i₀}, {i}]
    have h_dis : Set.univ.PairwiseDisjoint S := by
      intro j _ k _ hjk
      change Disjoint (S j) (S k)
      fin_cases j <;> fin_cases k <;> try exact (hjk rfl).elim
      all_goals
        simp_all [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.disjoint_singleton_right, S]
    let φ : (j : J) → ((_ : S j) → G) → G
      | 0 => fun Ys ↦ ∑ i : s, Ys ⟨i.1, i.2⟩
      | 1 => fun Ys ↦ Ys ⟨i₀, by simp [S]⟩
      | 2 => fun Ys ↦ Ys ⟨i, by simp [S]⟩
    have hφ : (j : J) → Measurable (φ j) := fun j ↦ .of_discrete
    have h_ind : iIndepFun ![∑ j ∈ s, Y j, Y i₀, Y i] μ := by
      convert h_indep.finsets_comp S h_dis hY φ hφ with j x
      fin_cases j <;> simp [φ, (s.sum_attach _).symm]
    have measSum : Measurable (∑ j ∈ s, Y j) := by
      convert Finset.measurable_sum s (fun j _ ↦ hY j)
      simp
    have hkv := kaimanovich_vershik h_ind measSum (hY i₀) (hY i)
    convert! add_le_add (IH his) hkv using 1
    · nth_rw 2 [add_comm (Y i₀)]
      norm_num
      congr 1
      rw [add_comm _ (Y i₀), add_comm (Y i), add_assoc]
    · ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kvm_ineq_II {I : Type} {i₀ : I} {s : Finset I} (hs : ¬ i₀ ∈ s)
    (hs' : Finset.Nonempty s) {Y : I → Ω → G} [∀ i, FiniteRange (Y i)]
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y μ) :
    (rdist (Y i₀) (∑ i ∈ s, Y i) μ μ) ≤ 2 * ∑ i ∈ s, (rdist (Y i₀) (Y i) μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @FiniteRange.neg.{0,0}
  have _inst6 := @FiniteRange.finsum.{0,0,0}
  have _inst7 := @FiniteRange.ofConst.{0,0}
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let φ i : G → G := if i = i₀ then id else - id
  have hφ i : Measurable (φ i) := .of_discrete
  let Y' i : Ω → G := φ i ∘ Y i
  have mnY : ∀ i, Measurable (Y' i) := fun i ↦ (hφ i).comp (hY i)
  have h_indep2 : IndepFun (Y i₀) (∑ i ∈ s, Y i) μ :=
    h_indep.indepFun_finsetSum_of_notMem (fun i ↦ hY i) hs |>.symm
  have ineq4 : (rdist (Y i₀) (∑ i ∈ s, Y i) μ μ) + 1/2 * ((ProbabilityTheory.entropy (∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))
      ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + 1/2 * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) := by
    calc
      _ = (ProbabilityTheory.entropy (Y i₀ - ∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ) := by
        rw [h_indep2.rdist_eq (hY i₀) (by fun_prop)]
        ring
      _ = (ProbabilityTheory.entropy (Y' i₀ + ∑ x ∈ s, Y' x) μ) - (ProbabilityTheory.entropy (Y' i₀) μ) := by
        have hsum : (∑ x ∈ s, Y' x) = -(∑ x ∈ s, Y x) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          simp [Y', φ, ne_of_mem_of_not_mem hi hs, Pi.neg_comp]
        have hzero : Y' i₀ = Y i₀ := by simp [Y', φ]
        rw [hzero, hsum]
        simp only [sub_eq_add_neg]
      _ ≤ ∑ x ∈ s, ((ProbabilityTheory.entropy (Y' i₀ + Y' x) μ) - (ProbabilityTheory.entropy (Y' i₀) μ)) := kvm_ineq_I hs mnY (h_indep.comp φ hφ)
      _ = ∑ i ∈ s, ((ProbabilityTheory.entropy (Y i₀ - Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)) := by
        congr! 1 with i hi; simp [Y', φ, ne_of_mem_of_not_mem hi hs, Pi.neg_comp, sub_eq_add_neg]
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(h_indep.indepFun (ne_of_mem_of_not_mem hi hs).symm).rdist_eq (hY i₀) (hY i)]
        ring
  replace ineq4 : (rdist (Y i₀) (∑ i ∈ s, Y i) μ μ) ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ)
      + 1/2 * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) - 1/2 * ((ProbabilityTheory.entropy (∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)) :=
    le_tsub_of_add_le_right ineq4
  have ineq5 (j : I) (hj : j ∈ s) : (ProbabilityTheory.entropy (Y j) μ) ≤ (ProbabilityTheory.entropy (∑ i ∈ s, Y i) μ) :=
    max_entropy_le_entropy_sum hj hY h_indep
  have ineq6 :
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)) ≤ (ProbabilityTheory.entropy (∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ) := by
    rw [inv_mul_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hs'), ← smul_eq_mul,
      Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    gcongr
    exact ineq5 i hi
  have ineq7 : (rdist (Y i₀) (∑ i ∈ s, Y i) μ μ)
    ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + (s.card - 1) / (2 * s.card) * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) := by
    calc
      _ ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + 1/2 * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)))
          - 1/2 * ((ProbabilityTheory.entropy (∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)) := ineq4
      _ ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + 1/2 * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)))
          - 1/2 * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) := by gcongr
      _ = ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + 1/2 * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))
          - 1/2 * ((s.card : ℝ)⁻¹ * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ s,
          ((rdist (Y i₀) (Y i) μ μ) + (s.card - 1) / (2 * s.card) * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_sub_assoc, ← mul_assoc, ← sub_mul]
        field_simp
  have ineq8 (i : I) : (ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ) ≤ 2 * (rdist (Y i₀) (Y i) μ μ) := by
    calc
      _ ≤ |(ProbabilityTheory.entropy (Y i₀) μ) - (ProbabilityTheory.entropy (Y i) μ)| := by
        rw [← neg_sub]
        exact neg_le_abs _
      _ ≤ 2 * (rdist (Y i₀) (Y i) μ μ) := diff_ent_le_rdist (hY i₀) (hY i)
  calc
    _ ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + (s.card - 1) / (2 * s.card) * ((ProbabilityTheory.entropy (Y i) μ) - (ProbabilityTheory.entropy (Y i₀) μ))) :=
      ineq7
    _ ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + (s.card - 1) / s.card * (rdist (Y i₀) (Y i) μ μ)) := by
      simp_rw [div_eq_mul_inv, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc]
      gcongr ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + (s.card - 1) * ((s.card : ℝ)⁻¹ * ?_))
      · simp only [sub_nonneg, Nat.one_le_cast]
        exact Nat.one_le_iff_ne_zero.mpr <| Finset.card_ne_zero.mpr hs'
      · exact (inv_mul_le_iff₀ zero_lt_two).mpr (ineq8 _)
    _ ≤ ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + (rdist (Y i₀) (Y i) μ μ)) := by
      gcongr ∑ i ∈ s, ((rdist (Y i₀) (Y i) μ μ) + ?_) with i
      refine mul_le_of_le_one_left (rdist_nonneg (hY i₀) (hY i)) ?_
      exact (div_le_one (Nat.cast_pos.mpr <| Finset.card_pos.mpr hs')).mpr (by simp)
    _ = 2 * ∑ i ∈ s, (rdist (Y i₀) (Y i) μ μ) := by
      ring_nf
      exact (Finset.sum_mul ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kvm_ineq_III_aux {X Y Z : Ω → G} [FiniteRange X] [FiniteRange Y]
    [FiniteRange Z] (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h_indep : iIndepFun ![X, Y, Z] μ) :
    (rdist X (Y + Z) μ μ) ≤ (rdist X Y μ μ) + (2 : ℝ)⁻¹ * ((ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have h_indep1 : IndepFun X (Y + Z) μ := by
    convert! h_indep.indepFun_add_right (fun i ↦ ?_) 0 1 2 (by simp) (by simp)
    fin_cases i <;> assumption
  have h_indep2 : IndepFun X Y μ := h_indep.indepFun (show 0 ≠ 1 by simp)
  rw [h_indep1.rdist_eq hX (hY.add hZ), h_indep2.rdist_eq hX hY]
  simp only [tsub_le_iff_right, ge_iff_le]
  ring_nf
  rw [sub_add_eq_add_sub, add_sub_assoc, ← tsub_le_iff_left]
  refine kaimanovich_vershik' h_indep hX hY hZ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kvm_ineq_III_aux' {X Y Z : Ω → G} [FiniteRange X] [FiniteRange Y]
    [FiniteRange Z] (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h_indep : IndepFun Y Z μ) [IsProbabilityMeasure μ] :
  (rdist X (Y + Z) μ μ) ≤ (rdist X Y μ μ) + (2 : ℝ)⁻¹ * ((ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ)) := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst1 := @FiniteRange.ofPair.{0,0,0}
    have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
    have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
    have _inst5 := @FiniteRange.sub.{0,0}
    obtain ⟨Ω', hΩ', μ', X', Y', Z', hprob, h_indep', hX', hY', hZ', hident_X, hident_Y, hident_Z,
      hfin_X, hfin_Y, hfin_Z⟩ := independent_copies3_nondep_finiteRange hX hY hZ μ μ μ
    have hident_YZ : IdentDistrib ((Proof82Pair (Y') (Z'))) ((Proof82Pair (Y) (Z))) μ' μ := {
      aemeasurable_fst := by fun_prop
      aemeasurable_snd := by fun_prop
      map_eq := by
        replace h_indep' : IndepFun Y' Z' μ' := h_indep'.indepFun (show 1 ≠ 2 by simp)
        rw [indepFun_iff_map_prod_eq_prod_map_map] at h_indep h_indep' <;> try fun_prop
        rw [h_indep, h_indep']; congr 1
        · exact hident_Y.map_eq
        exact hident_Z.map_eq
    }
    replace hident_YZ : IdentDistrib (Y' + Z') (Y + Z) μ' μ := by
      convert! hident_YZ.comp measurable_add
    rw [←IdentDistrib.rdist_congr hident_X hident_Y, ←IdentDistrib.rdist_congr hident_X hident_YZ,
        ←IdentDistrib.entropy_congr hident_Y, ←IdentDistrib.entropy_congr hident_YZ]
    apply kvm_ineq_III_aux _ _ _ h_indep' <;> fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kvm_ineq_III {I : Type} {i₀ i₁ : I} {s : Finset I}
    (hs₀ : ¬ i₀ ∈ s) (hs₁ : ¬ i₁ ∈ s) (h01 : i₀ ≠ i₁)
    (Y : I → Ω → G) [∀ i, FiniteRange (Y i)]
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y μ) :
    (rdist (Y i₀) (Y i₁ + ∑ i ∈ s, Y i) μ μ)
      ≤ (rdist (Y i₀) (Y i₁) μ μ) + (2 : ℝ)⁻¹ * ((ProbabilityTheory.entropy (Y i₁ + ∑ i ∈ s, Y i) μ) - (ProbabilityTheory.entropy (Y i₁) μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.finsum.{0,0,0}
  let J := Fin 3
  let S : J → Finset I := ![{i₀}, {i₁}, s]
  have h_dis : Set.univ.PairwiseDisjoint S := by
    intro j _ k _ hjk
    change Disjoint (S j) (S k)
    fin_cases j <;> fin_cases k <;> try exact (hjk rfl).elim
    all_goals
      simp_all [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.disjoint_singleton_right, S, h01.symm]
  let φ : (j : J) → ((_ : S j) → G) → G
    | 0 => fun Ys ↦ Ys ⟨i₀, by simp [S]⟩
    | 1 => fun Ys ↦ Ys ⟨i₁, by simp [S]⟩
    | 2 => fun Ys ↦ ∑ i : s, Ys ⟨i.1, i.2⟩
  have hφ : (j : J) → Measurable (φ j) := fun j ↦ .of_discrete
  have h_indep' : iIndepFun ![Y i₀, Y i₁, ∑ i ∈ s, Y i] μ := by
    convert iIndepFun.finsets_comp S h_dis h_indep hY φ hφ with j x
    fin_cases j <;> simp [φ, (s.sum_attach _).symm]
  exact kvm_ineq_III_aux (hY i₀) (hY i₁) (by fun_prop) h_indep'
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_kvm_step {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Countable G] {I : Type}
    {s t : Finset I} (hdisj : Disjoint s t) {X : I → Ω → G} (hX : ∀ i, Measurable (X i))
    [∀ i, FiniteRange (X i)] (hindep : iIndepFun X μ)
    (f : I → I) (hf : Finset.image f t ⊆ s) (i : I) (hi : i ∈ t) :
    (ProbabilityTheory.entropy (-∑ i ∈ s \ {f i}, X i + -X (f i) + X i) μ) - (ProbabilityTheory.entropy (-∑ i ∈ s \ {f i}, X i + -X (f i)) μ) ≤
      (ProbabilityTheory.entropy (-X (f i) + X i) μ) - (ProbabilityTheory.entropy (-X (f i)) μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @FiniteRange.finsum.{0,0,0}
  have _inst5 := @FiniteRange.ofConst.{0,0}
  apply kaimanovich_vershik
  · set S : Fin 3 → Finset I := ![s \ {f i}, {f i}, {i}] with hS
    set φ : (j : Fin 3) → (i : {k : I // k ∈ S j} → G) → G :=
      fun j => match j with
    | 0 => fun Y => - ∑ l : (S 0).attach, Y l
    | 1 => fun Y => - Y ⟨f i, Finset.mem_singleton.mpr rfl⟩
    | 2 => fun Y => Y ⟨i, Finset.mem_singleton.mpr rfl⟩
    with hφ
    have s_disj : Set.univ.PairwiseDisjoint S := by
      rw [hS, show (Set.univ : Set <| Fin 3) = insert 0 (insert 1 {2}) by
        ext x; fin_cases x <;> simp]
      apply Set.PairwiseDisjoint.insert (Set.PairwiseDisjoint.insert _ _)
      · intro j hj hj'
        have hj_mem : j ∈ ({1, 2} : Finset _) := by simp_all
        have := Finset.disjoint_right.mp hdisj hi
        fin_cases hj_mem <;> simp
        aesop
      · simp_rw [Set.pairwiseDisjoint_singleton]
      rintro j rfl hj
      have : f i ≠ i := by
        intro h
        exact Finset.disjoint_right.mp hdisj hi (h ▸ hf (Finset.mem_image_of_mem f hi))
      simp [this]
    have := iIndepFun.finsets_comp S s_disj hindep hX φ (fun j => by
      fin_cases j <;> simp only [hφ] <;> fun_prop)
    suffices (fun j a ↦ φ j fun i ↦ X (↑i) a) = ![-∑ i ∈ s \ {f i}, X i, -X (f i), X i] by
      rwa [←this]
    rw [hφ]
    ext x a : 2
    fin_cases x <;> simp only [Fin.isValue, Finset.univ_eq_attach, Fin.zero_eta,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Pi.neg_apply, Finset.sum_apply,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, neg_inj,Nat.succ_eq_add_one, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [hS]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    erw [Finset.sum_attach (s \ {f i}).attach  (X · a), Finset.sum_attach (s \ {f i}) (X · a)]
  · convert Finset.measurable_sum (s \ {f i}) (fun i _ => (hX i).neg)
    simp [Pi.neg_apply, Finset.sum_apply, Finset.sum_neg_distrib]
  · apply (hX <| f i).neg
  · apply hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_sum_le_entropy_neg_add {I : Type} {s t : Finset I} (hdisj : Disjoint s t)
  (X : I → Ω → G) (hX : ∀ i, Measurable (X i)) [∀ i, FiniteRange (X i)]
  (hindep : iIndepFun X μ)
  (W_meas : Measurable (∑ i ∈ s, X i)) (U_meas : Measurable (∑ i ∈ t, X i)) :
  (ProbabilityTheory.entropy (∑ i ∈ t, X i) μ) ≤ (ProbabilityTheory.entropy (-(∑ i ∈ s, X i) + ∑ i ∈ t, X i) μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @FiniteRange.finsum.{0,0,0}
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rw [neg_add_eq_sub]
  apply le_trans (le_max_left (ProbabilityTheory.entropy (∑ i ∈ t, X i) μ) (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ))
  apply ProbabilityTheory.max_entropy_le_entropy_sub U_meas W_meas
    <| IndepFun.finsetSum hindep hX hdisj.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kvm_decomposition_indep_helper {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Countable G]
    {I : Type} {s t : Finset I} (hdisj : Disjoint s t) (X : I → Ω → G)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (W : Ω → G) (hW : W = ∑ i ∈ s, X i) (W_meas : Measurable W)
    (Y : Option { x // x ∈ t } → Ω → G)
    (hY : Y = fun i ↦ match i with | some i => X ↑i | none => -W)
    (Y_meas : ∀ i, Measurable (Y i))
    (Y_finite : ∀ i, FiniteRange (Y i)) :
    iIndepFun Y μ := by
  classical
  set S : Option {x // x ∈ t} → Finset I := fun | some i => {i.val} | none => s with hS
  set φ : I → G → G := fun i ↦ if i ∈ t then id else - id with hφ
  set X' : I → Ω → G := fun i ↦ φ i ∘ X i with hX'
  have h_disjoint : Set.PairwiseDisjoint Set.univ S := by
    intro i _ j _ hij
    match i, j with
    | some i, some j =>
      change Disjoint ({i.val} : Finset I) {j.val}
      apply Finset.disjoint_singleton_left.mpr
      intro hval
      exact hij (congrArg some (Subtype.ext (Finset.mem_singleton.mp hval)))
    | some i, none =>
      change Disjoint ({i.val} : Finset I) s
      exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj i.property)
    | none, some j => simpa [hS, Function.onFun] using Finset.disjoint_right.mp hdisj j.property
    | none, none => exact (hij rfl).elim
  have h_sum : Y = (fun (j : Option {x // x ∈ t}) ↦ (fun a ↦ ∑ i ∈ S j, X' i a)) := by
    rw [hY, hS]
    ext j a
    match j with
    | some i => simp [Finset.sum_singleton, hX', hφ]
    | none =>
      simp only [Pi.neg_apply, Finset.sum_apply, hX', hφ, hW, ←Finset.sum_neg_distrib]
      congr! with x hx
      simp [Finset.disjoint_left.mp hdisj hx]
  rw [h_sum]
  refine iIndepFun.finsetSum _ h_disjoint ?_ (fun i ↦ by by_cases hi : i ∈ t <;> measurability)
  apply iIndepFun.comp hindep
  all_goals
    intro i
    by_cases hi : i ∈ t <;> measurability
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_kvm_decomposition {I : Type} {s t : Finset I} (hdisj : Disjoint s t)
    (X : I → Ω → G) (hX : ∀ i, Measurable (X i))
    [∀ i, FiniteRange (X i)] (hindep : iIndepFun X μ) :
    (ProbabilityTheory.entropy (-(∑ i ∈ s, X i) + ∑ i ∈ t, X i) μ) ≤ (ProbabilityTheory.entropy (-(∑ i ∈ s, X i)) μ)
      + ∑ i ∈ t, ((ProbabilityTheory.entropy (-(∑ i ∈ s, X i) + X i) μ) - (ProbabilityTheory.entropy (-(∑ i ∈ s, X i)) μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @FiniteRange.finsum.{0,0,0}
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set W := ∑ i ∈ s, X i with hW_def
  set U := ∑ i ∈ t, X i with hU_def
  set Y : Option {x // x ∈ t} → Ω → G := fun i => match i with| some i => X i | none => - W with hY
  have W_meas : Measurable W := by
    convert Finset.measurable_sum s (fun i _ => hX i)
    simp only [hW_def, Finset.sum_apply]
  have Y_meas : ∀ i, Measurable (Y i)
    | some i => by simpa only [hY] using hX i
    | none => by simpa only [hY, Pi.neg_def] using W_meas.neg
  have this (i) : FiniteRange (Y i) := by
    match i with | some i => simp only [hY]; infer_instance | none => simp only [hY]; infer_instance
  have Y_indep : iIndepFun Y μ := by
    apply kvm_decomposition_indep_helper hdisj X hX hindep W hW_def W_meas Y hY Y_meas
    exact fun i => by infer_instance
  have kvm := kvm_ineq_I (show none ∉ t.attach.image some by aesop) Y_meas Y_indep
  have lem₁ : ∑ i ∈ t.attach.image some, Y i = ∑ i ∈ t, X i := by
    rw [Finset.sum_image, Finset.sum_attach]
    intro x hx y hy hxy
    apply Option.some.inj hxy
  have lem₂ : ∑ x ∈ t.attach, ((ProbabilityTheory.entropy (Y none + Y (some x)) μ) - (ProbabilityTheory.entropy (Y none) μ))
      = ∑ i ∈ t, ((ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ)) :=
    calc
      _ = ∑ x ∈ t.attach, (fun i : I => (ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ)) x.val := by
          simp [hY]
      _ = ∑ i ∈ t, ((ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ)) := by
          rw [t.sum_attach (fun i : I => (ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ))]
  rw [lem₁, Finset.sum_image (fun x hx y hy =>  Option.some.inj), lem₂, tsub_le_iff_right,
    /- term -/ add_comm _ ((ProbabilityTheory.entropy (Y none) μ))] at kvm
  simpa [hY, ← hU_def, ← hW_def] using kvm
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_of_sum_le_ent_of_sum {I : Type} {s t : Finset I} (hdisj : Disjoint s t)
    (X : I → Ω → G) (hX : ∀ i, Measurable (X i)) [∀ i, FiniteRange (X i)]
    (hindep : iIndepFun X μ) (f : I → I) (hf : Finset.image f t ⊆ s) :
    (ProbabilityTheory.entropy (∑ i ∈ t, X i) μ) ≤ (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) + ∑ i ∈ t, ((ProbabilityTheory.entropy (X i - X (f i)) μ) - (ProbabilityTheory.entropy (X (f i)) μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @FiniteRange.finsum.{0,0,0}
  set W := ∑ i ∈ s, X i with hW
  set U := ∑ i ∈ t, X i with hU
  have : FiniteRange U := .finsum X
  have : FiniteRange W := .finsum X
  have U_meas : Measurable U := by
    convert Finset.measurable_sum t (fun i _ => hX i)
    simp only [hU, Finset.sum_apply]
  have W_meas : Measurable W := by
    convert Finset.measurable_sum s (fun i _ => hX i)
    simp only [hW, Finset.sum_apply]
  calc
    _ ≤ (ProbabilityTheory.entropy (-W + U) μ) := entropy_sum_le_entropy_neg_add hdisj X hX hindep W_meas U_meas
    _ ≤ (ProbabilityTheory.entropy (-W) μ) + ∑ i ∈ t, ((ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ)) := by
      apply entropy_kvm_decomposition hdisj
      · apply hX
      · apply hindep
    _ ≤ (ProbabilityTheory.entropy (-W) μ) + ∑ i ∈ t, ((ProbabilityTheory.entropy (X i - X (f i)) μ) - (ProbabilityTheory.entropy (X (f i)) μ)) := by
      rw [add_le_add_iff_left]
      apply Finset.sum_le_sum
      intro i hi
      calc
        (ProbabilityTheory.entropy (-W + X i) μ) - (ProbabilityTheory.entropy (-W) μ)
          = (ProbabilityTheory.entropy ((- ∑ i ∈ s \ {f i}, X i) + (- (X (f i))) + X i) μ) - (ProbabilityTheory.entropy ((- ∑ i ∈ s \ {f i}, X i) +
            (- (X (f i)))) μ):= by
          congr 3
          all_goals
            rw [hW, Finset.sum_sdiff_eq_sub, Finset.sum_singleton, neg_sub]
            · abel
            · rw [Finset.singleton_subset_iff]
              apply hf (Finset.mem_image_of_mem _ hi)
        _ ≤ (ProbabilityTheory.entropy ((- (X <| f i)) + X i) μ) - (ProbabilityTheory.entropy (- (X (f i))) μ) :=
          entropy_kvm_step hdisj hX hindep f hf i hi
        _ = (ProbabilityTheory.entropy ((- (X <| f i)) + X i) μ) - (ProbabilityTheory.entropy ((X (f i))) μ) := by
          rw [entropy_neg (hX <| f i)]
      apply le_of_eq
      congr
      abel
    _ = (ProbabilityTheory.entropy W μ) + ∑ i ∈ t, ((ProbabilityTheory.entropy (X i - X (f i)) μ) - (ProbabilityTheory.entropy (X (f i)) μ)) := by
      rw [entropy_neg]
      measurability
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_sub_zsmul_le {Y : Ω → G} {X' : Ω → G} [FiniteRange X] [FiniteRange Y] [FiniteRange X']
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X')
    (h_indep : iIndepFun ![X, Y, X'] μ) (hident : IdentDistrib X X' μ μ) {a : ℤ} :
    (ProbabilityTheory.entropy (X - (a+1) • Y) μ) ≤ (ProbabilityTheory.entropy (X - a • Y) μ) + (ProbabilityTheory.entropy (X - Y - X') μ) - (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _z := @FiniteRange.zsmul.{0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @FiniteRange.neg.{0,0}
  have _inst7 := @FiniteRange.ofConst.{0,0}
  rw [add_smul, one_smul, add_comm, sub_add_eq_sub_sub]
  have iX'Y : IndepFun X' Y μ := h_indep.indepFun (show 2 ≠ 1 by simp)
  have iXY : IndepFun X Y μ := h_indep.indepFun (show 0 ≠ 1 by simp)
  have hident' : IdentDistrib (X' - a • Y) (X - a • Y) μ μ := by
    simp_rw [sub_eq_add_neg]
    apply hident.symm.add (.refl (hY.const_smul a).neg.aemeasurable)
    · exact iX'Y.comp measurable_id (.of_discrete (f := fun y ↦ -(a • y)))
    · exact iXY.comp measurable_id (.of_discrete (f := fun y ↦ -(a • y)))
  have iXY_X' : IndepFun ((Proof82Pair (X) (Y))) X' μ :=
    h_indep.indepFun_prodMk (fun i ↦ (by fin_cases i <;> assumption)) 0 1 2
      (show 0 ≠ 2 by simp) (show 1 ≠ 2 by simp)
  calc
    _ ≤ (ProbabilityTheory.entropy (X - Y - X') μ) + (ProbabilityTheory.entropy (X' - a • Y) μ) - (ProbabilityTheory.entropy X' μ) := by
      refine ent_of_diff_le _ _ _ (hX.sub hY) (hY.const_smul a) hX' ?_
      exact iXY_X'.comp (φ := fun (x, y) ↦ (x - y, a • y)) .of_discrete measurable_id
    _ = _ := by
      rw [hident.entropy_congr, hident'.entropy_congr]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_sub_nsmul_le {Y : Ω → G} {X' : Ω → G} [FiniteRange X] [FiniteRange Y] [FiniteRange X']
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X')
    (h_indep : iIndepFun ![X, Y, X'] μ) (hident : IdentDistrib X X' μ μ) {a : ℕ} :
    (ProbabilityTheory.entropy (X - (a + 1) • Y) μ) ≤ (ProbabilityTheory.entropy (X - a • Y) μ) + (ProbabilityTheory.entropy (X - Y - X') μ) - (ProbabilityTheory.entropy X μ) :=
  mod_cast ent_sub_zsmul_le hX hY hX' h_indep hident (a := a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_of_sub_smul' {Y : Ω → G} {X' : Ω → G} [FiniteRange X] [FiniteRange Y] [FiniteRange X']
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X')
    (h_indep : iIndepFun ![X, Y, X'] μ) (hident : IdentDistrib X X' μ μ) {a : ℤ} :
    (ProbabilityTheory.entropy (X - (a-1) • Y) μ) ≤ (ProbabilityTheory.entropy (X - a • Y) μ) + (ProbabilityTheory.entropy (X - Y - X') μ) - (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _z := @FiniteRange.zsmul.{0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @FiniteRange.neg.{0,0}
  have _inst7 := @FiniteRange.ofConst.{0,0}
  rw [sub_smul, one_smul, sub_eq_add_neg, neg_sub, add_sub]
  have iX'Y : IndepFun X' Y μ := h_indep.indepFun (show 2 ≠ 1 by simp)
  have iXY : IndepFun X Y μ := h_indep.indepFun (show 0 ≠ 1 by simp)
  have hident' : IdentDistrib (X' - a • Y) (X - a • Y) μ μ := by
    simp_rw [sub_eq_add_neg]
    apply hident.symm.add (.refl (hY.const_smul a).neg.aemeasurable)
    · exact iX'Y.comp measurable_id (.of_discrete (f := fun y ↦ -(a • y)))
    · exact iXY.comp measurable_id (.of_discrete (f := fun y ↦ -(a • y)))
  have hident'' : IdentDistrib (-(X + Y - X')) (X - Y - X') μ μ := by
    simp_rw [neg_sub, ← sub_sub, sub_eq_add_neg, add_assoc]
    refine hident.symm.add ?_ ?_ ?_
    rotate_left
    · rw [← neg_add]
      apply IndepFun.comp _ measurable_id measurable_neg
      refine h_indep.indepFun_add_right (fun i ↦ (by fin_cases i <;> assumption))
        2 0 1 (by simp) (by simp)
    · rw [← neg_add]
      apply IndepFun.comp _ measurable_id measurable_neg
      refine h_indep.indepFun_add_right (fun i ↦ (by fin_cases i <;> assumption))
        0 1 2 (by simp) (by simp)
    rw [add_comm, ← neg_add, ← neg_add]
    exact (IdentDistrib.refl hY.aemeasurable).add hident iXY.symm iX'Y.symm |>.neg
  have iXY_X' : IndepFun ((Proof82Pair (X) (Y))) X' μ :=
    h_indep.indepFun_prodMk (fun i ↦ (by fin_cases i <;> assumption)) 0 1 2
      (show 0 ≠ 2 by simp) (show 1 ≠ 2 by simp)
  calc
    _ ≤ (ProbabilityTheory.entropy (X + Y - X') μ) + (ProbabilityTheory.entropy (X' - a • Y) μ) - (ProbabilityTheory.entropy X' μ) := by
      have _XY := FiniteRange.add X Y
      refine ent_of_diff_le _ _ _ (hX.add hY) (hY.const_smul a) hX' ?_
      exact iXY_X'.comp (φ := fun (x, y) ↦ (x + y, a • y)) .of_discrete measurable_id
    _ = (ProbabilityTheory.entropy (- (X + Y - X')) μ) + (ProbabilityTheory.entropy (X - a • Y) μ) - (ProbabilityTheory.entropy X μ) := by
      rw [hident.entropy_congr, hident'.entropy_congr, entropy_neg (hX.add hY |>.sub hX')]
    _ = _ := by
      rw [add_comm, hident''.entropy_congr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_sub_zsmul_sub_ent_le {Y : Ω → G} [IsProbabilityMeasure μ] [Finite G]
    (hX : Measurable X) (hY : Measurable Y) (h_indep : IndepFun X Y μ) {a : ℤ} :
    (ProbabilityTheory.entropy (X - a • Y) μ) - (ProbabilityTheory.entropy X μ) ≤ 4 * |a| * (rdist X Y μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _z := @FiniteRange.zsmul.{0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @FiniteRange.neg.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst8 := @pfr_prob0_prod.{0,0}
  have _inst9 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  obtain ⟨Ω', mΩ', μ', X₁', Y', X₂', hμ', h_indep', hX₁', hY', hX₂', idX₁, idY, idX₂⟩
    := independent_copies3_nondep hX hY hX μ μ μ
  have iX₁Y : IndepFun X₁' Y' μ' := h_indep'.indepFun (show 0 ≠ 1 by simp)
  have iYX₂ : IndepFun Y' X₂' μ' := h_indep'.indepFun (show 1 ≠ 2 by simp)
  have iX₂nY : IndepFun X₂' (-Y') μ' := iYX₂.symm.comp measurable_id measurable_neg
  have inX₁YX₂ : iIndepFun ![-X₁', Y', X₂'] μ' := by
    convert h_indep'.comp ![-id, id, id] (by fun_prop) with i
    match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have idX₁X₂' : IdentDistrib X₁' X₂' μ' μ' := idX₁.trans idX₂.symm
  have idX₁Y : IdentDistrib ((Proof82Pair (X) (Y))) ((Proof82Pair (X₁') (Y'))) μ μ' :=
    IdentDistrib.prodMkPfr idX₁.symm idY.symm h_indep iX₁Y
  have h1 : (ProbabilityTheory.entropy (Y' - X₁' + X₂') μ') - (ProbabilityTheory.entropy (Y' - X₁') μ') ≤ (ProbabilityTheory.entropy (Y' + X₂') μ') - (ProbabilityTheory.entropy Y' μ') := by
    simp_rw [sub_eq_add_neg Y', add_comm Y' (-X₁')]
    exact kaimanovich_vershik inX₁YX₂ hX₁'.neg hY' hX₂'
  have h2 :
      (ProbabilityTheory.entropy (X₁' - Y' - X₂') μ') - (ProbabilityTheory.entropy X₁' μ') ≤ (rdist X₁' Y' μ' μ') + (rdist X₁' (-Y') μ' μ') := by
    rw [idX₁X₂'.rdist_congr_left (Y := -Y') hY'.aemeasurable.neg, iX₁Y.rdist_eq hX₁' hY',
      iX₂nY.rdist_eq hX₂' hY'.neg, entropy_neg hY', idX₁X₂'.entropy_congr.symm]
    rw [show (ProbabilityTheory.entropy (X₁' - Y' - X₂') μ') = (ProbabilityTheory.entropy (-(X₁' - Y' - X₂')) μ')
      from entropy_neg (hX₁'.sub hY' |>.sub hX₂') |>.symm]
    rw [show (ProbabilityTheory.entropy (X₁' - Y') μ') = (ProbabilityTheory.entropy (-(X₁' - Y')) μ') from entropy_neg (hX₁'.sub hY') |>.symm]
    simp only [sub_sub, neg_sub, add_sub_right_comm, sub_neg_eq_add, add_comm X₂']
    linear_combination h1
  have h3 : (ProbabilityTheory.entropy (X₁' - Y' - X₂') μ') - (ProbabilityTheory.entropy X₁' μ') ≤ 4 * (rdist X₁' Y' μ' μ') :=
    calc
      _ ≤ (rdist X₁' Y' μ' μ') + (rdist X₁' (-Y') μ' μ') := h2
      _ ≤ (rdist X₁' Y' μ' μ') + 3 * (rdist X₁' Y' μ' μ') := by
        gcongr
        exact rdist_of_neg_le hX₁' hY'
      _ = _ := by ring_nf
  have h4 (a : ℤ) : (ProbabilityTheory.entropy (X - (a + 1) • Y) μ) ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + 4 * (rdist X₁' Y' μ' μ') := by
    calc
      _ = (ProbabilityTheory.entropy (X₁' - (a + 1) • Y') μ') :=
        IdentDistrib.entropy_congr <|
          idX₁Y.comp (show Measurable (fun xy ↦ (xy.1 - (a + 1) • xy.2)) by fun_prop)
      _ ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + (ProbabilityTheory.entropy (X₁' - Y' - X₂') μ') - (ProbabilityTheory.entropy X₁' μ') :=
        ent_sub_zsmul_le hX₁' hY' hX₂' h_indep' idX₁X₂'
      _ ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + 4 * (rdist X₁' Y' μ' μ') := by
        rw [add_sub_assoc]
        gcongr
  have h4' (a : ℤ) : (ProbabilityTheory.entropy (X - (a - 1) • Y) μ) ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + 4 * (rdist X₁' Y' μ' μ') := by
    calc
      _ = (ProbabilityTheory.entropy (X₁' - (a - 1) • Y') μ') :=
        IdentDistrib.entropy_congr <|
          idX₁Y.comp (show Measurable (fun xy ↦ (xy.1 - (a - 1) • xy.2)) by fun_prop)
      _ ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + (ProbabilityTheory.entropy (X₁' - Y' - X₂') μ') - (ProbabilityTheory.entropy X₁' μ') :=
        ent_of_sub_smul' hX₁' hY' hX₂' h_indep' idX₁X₂'
      _ ≤ (ProbabilityTheory.entropy (X₁' - a • Y') μ') + 4 * (rdist X₁' Y' μ' μ') := by
        rw [add_sub_assoc]
        gcongr
  have (a : ℤ) : (ProbabilityTheory.entropy (X₁' - a • Y') μ') = (ProbabilityTheory.entropy (X - a • Y) μ) :=
    idX₁Y.symm.comp (show Measurable (fun xy ↦ (xy.1 - a • xy.2)) by fun_prop) |>.entropy_congr
  simp_rw [idX₁.rdist_congr idY, this] at h4 h4'
  set n := |a| with ha
  clear_value n
  have hn : 0 ≤ n := by simp [ha]
  lift n to ℕ using hn with n
  induction n generalizing a with
  | zero => simp [abs_eq_zero.mp ha.symm]
  | succ n ih =>
  have : a ≠ 0 := by rw [ne_eq, ← abs_eq_zero, ← ha]; norm_cast
  have : n = |a - 1| ∨ n = |a + 1| := by
    rcases lt_or_gt_of_ne this with h | h
    · right
      rw [abs_of_neg h] at ha
      rw [abs_of_nonpos (by exact h), neg_add, ← ha]
      norm_num
    · left
      rw [abs_of_pos h] at ha
      rw [abs_of_nonneg ?_, ← ha]
      · norm_num
      · exact Int.sub_nonneg_of_le h
  rcases this with h | h
  · calc
      _ ≤ (ProbabilityTheory.entropy (X - (a - 1) • Y) μ) - (ProbabilityTheory.entropy X μ) + 4 * (rdist X Y μ μ) := by
        nth_rw 1 [(a.sub_add_cancel 1).symm, sub_add_eq_add_sub _ (ProbabilityTheory.entropy X μ)]
        gcongr
        exact h4 (a - 1)
      _ ≤ 4 * |a - 1| * (rdist X Y μ μ) + 4 * (rdist X Y μ μ) := by
        gcongr
        rw [← h]
        exact ih h
      _ = 4 * |a| * (rdist X Y μ μ) := by
        nth_rw 2 [← mul_one 4]
        rw [← add_mul, ← mul_add, ← ha, ← h]
        norm_num
      _ = _ := by rw [← ha]
  · calc
      _ ≤ (ProbabilityTheory.entropy (X - (a + 1) • Y) μ) - (ProbabilityTheory.entropy X μ) + 4 * (rdist X Y μ μ) := by
        nth_rw 1 [(a.add_sub_cancel 1).symm, sub_add_eq_add_sub _ (ProbabilityTheory.entropy X μ)]
        gcongr
        exact h4' (a + 1)
      _ ≤ 4 * |a + 1| * (rdist X Y μ μ) + 4 * (rdist X Y μ μ) := by
        gcongr
        rw [← h]
        exact ih h
      _ = 4 * |a| * (rdist X Y μ μ) := by
        nth_rw 2 [← mul_one 4]
        rw [← add_mul, ← mul_add, ← ha, ← h]
        norm_num
      _ = _ := by rw [← ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_sub_nsmul_sub_ent_le {Y : Ω → G} [IsProbabilityMeasure μ] [Finite G]
    (hX : Measurable X) (hY : Measurable Y) (h_indep : IndepFun X Y μ) {a : ℕ} :
    (ProbabilityTheory.entropy (X - a • Y) μ) - (ProbabilityTheory.entropy X μ) ≤ 4 * a * (rdist X Y μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simpa using ent_sub_zsmul_sub_ent_le hX hY h_indep (a := a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_add_nsmul_sub_ent_le {Y : Ω → G} [IsProbabilityMeasure μ] [Finite G]
    (hX : Measurable X) (hY : Measurable Y) (h_indep : IndepFun X Y μ) {a : ℕ} :
    (ProbabilityTheory.entropy (X + a • Y) μ) - (ProbabilityTheory.entropy X μ) ≤ 4 * a * (rdist X Y μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simpa using ent_sub_zsmul_sub_ent_le hX hY h_indep (a := -a)
end MartonFile39
end SourceMartonPureMulti
