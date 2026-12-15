import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Cone/Rear.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)

theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩

private theorem rear_ne (I : Sector) : I.rear.Nonempty :=
  Finset.insert_nonempty ..

theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩

private theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]

private theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp

private theorem neg_tail (I : Sector) (r : ℝ) :
    (tail I r).image (-·) = (I.rear.image (-·)).image (r • ·) := by
  simp only [tail, Finset.image_image, Function.comp_def, smul_neg]

theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  have e : (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
    simp only [Finset.image_image, Function.comp_def, smul_neg]
  rw [width_eq_integral_add,width_eq_integral_add,e,
    funext (top_smul hr hs),funext (top_smul hr (hs.image (-·))),
    integral_const_mul,integral_const_mul,mul_add]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr (Finset.insert_nonempty 0 I.rear)

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))

private def x (u : ℝ) := (1 + max u 0)⁻¹

private theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity

private theorem xanti : Antitone x :=
  fun _ _ h => inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))

private def high (s u : ℝ) := (s-u) * x u
private def low (s u : ℝ) := -(s+1) * x u + 1

private theorem hi_eq (s u : ℝ) :
    high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
  have he : max 0 (-u) = max u 0 - u := by rw [← max_sub_sub_right]; simp
  rw [he]
  have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
  unfold high; linear_combination -k

private theorem x_bound (u : ℝ) : x u - 1 ≤ -u * x u := by
  have k := hi_eq 0 u
  unfold high at k
  linear_combination -k + mul_nonneg (le_max_left 0 (-u)) (xpos u).le

private theorem clipped {f : ℝ → ℝ} (hf : Antitone f) {u v : ℝ} (h : u ≤ v) (c : ℝ) :
    f v * x v + c ≤ max c (f u * x u + c) := by
  rcases le_total (f v) 0 with hn|hp
  · exact le_max_of_le_left (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (xpos v).le))
  · exact le_max_of_le_right (add_le_add
      (mul_le_mul (hf h) (xanti h) (xpos v).le (hp.trans (hf h))) le_rfl)

private theorem high_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) := by
  rw [hi_eq,hi_eq]
  exact clipped (f := fun u => s+1 + max 0 (-u))
    (fun _ _ e => add_le_add le_rfl (max_le_max le_rfl (neg_le_neg e))) h _

private theorem low_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    low s v ≤ max 1 (low s u) :=
  clipped (f := fun _ => -(s+1)) (fun _ _ _ => le_rfl) h _

private theorem top_up (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp (Sector.rearSide d u) s = high (d*s) u := by
    rw [Sector.rearSide,topTemp_pair]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_right (by linarith [x_bound u])]
    unfold high; ring
  have hn (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  rw [Sector.rear,topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_up,one_mul,neg_one_mul]

private theorem top_down (I : Sector) (s : ℝ) :
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    rw [Sector.rearSide,Finset.image_insert,Finset.image_singleton,topTemp_pair,temp_neg,temp_neg]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_left (by linarith [x_bound u])]
    unfold low; ring
  have hn (d u : ℝ) : ((Sector.rearSide d u).image (-·)).Nonempty :=
    Finset.Nonempty.image (Finset.insert_nonempty ..) _
  rw [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_neg,temp_up,neg_neg,one_mul,neg_one_mul]

private theorem packed {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))

theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have v := neg_le_neg l
  have e : topTemp (tail I r ∪ tail J r) = topTemp (tail I r) := by
    funext s
    rw [top_union (tail_ne ..) (tail_ne ..)]
    apply max_eq_left
    rw [tail,tail,top_smul hr (rear_ne J),top_smul hr (rear_ne I),top_up,top_up]
    exact mul_le_mul_of_nonneg_left (packed (high_le u _) (high_le v _)) hr
  have e' : topTemp ((tail I r ∪ tail J r).image (-·)) =
      topTemp ((tail I r).image (-·)) := by
    funext s
    rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _)]
    apply max_eq_left
    rw [neg_tail,neg_tail,top_smul hr ((rear_ne J).image _),top_smul hr ((rear_ne I).image _),
      top_down,top_down]
    exact mul_le_mul_of_nonneg_left (packed (low_le u _) (low_le v _)) hr
  rw [width_eq_integral_add,width_eq_integral_add,e,e']

private theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := by simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [top_up]
  unfold high
  constructor
  · rintro ⟨hl,hu⟩
    exact max_lt (by norm_num) (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hu.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (hl.lt_of_ne l.symm))) (xpos _)))
  · intro h
    refine lt_max_of_lt_right ?_
    by_cases hl : I.lo ≤ s
    · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr (lt_of_not_ge (fun e => h ⟨hl,e⟩))) (xpos _))
    · exact lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg (lt_of_not_ge hl))) (xpos _))

private theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by
    refine .of_forall fun s => ⟨fun h => h.elim,fun _ => ?_⟩
    rw [top_down]
    exact lt_max_of_lt_left one_pos
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    neg_tail,add_sub_add_comm]
  rfl

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Slide.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {t : ℝ} {b₀ b₁ bm : Body L X}

private abbrev mix (t : ℝ) (a : Plane × Plane) := (1-t) • a.1 + t • a.2

private theorem slide_witness (hs : Slide t b₀ b₁ bm) :
    ∃ (I : Type) (_ : Finite I) (D : Layout (Plane × Plane) I)
      (u₀ u₁ um : X → I → L.K) (d₀ d₁ : I → L.K),
      b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
      bm.Gen ⟨I, D.map (mix t), um⟩ ∧
      (∀ x i, u₀ x i = um x i * d₀ i) ∧ (∀ x i, u₁ x i = um x i * d₁ i) ∧
      D.Pure d₀ ∧ D.Pure d₁ ∧ (∀ i, d₀ i ≠ 0) ∧ (∀ i, d₁ i ≠ 0) ∧
      ∀ i, (1-t) * Real.log (L.av (d₀ i)) + t * Real.log (L.av (d₁ i)) = 0 := by
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,fun _ => 1,fun _ => 1,?_,?_,?_,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · rw [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · have he : mix t ∘ diag = id := by funext a; simp [mix,diag, ← add_smul]
      rw [← Layout.map_comp, he, Layout.map_id]
      exact b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨J,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨I × J,inferInstance,D.prod D',fun x => tmul (u₀ x) (u₀' x),
      fun x => tmul (u₁ x) (u₁' x), fun x => tmul (um x) (um' x),
      _,_,?_,?_,?_,?_,?_,h₀.tmul h₀',h₁.tmul h₁',
      fun i => mul_ne_zero (n₀ _) (n₀' _),fun i => mul_ne_zero (n₁ _) (n₁' _),?_⟩
    · rw [Layout.map_prod]; exact g₀.add g₀'
    · rw [Layout.map_prod]; exact g₁.add g₁'
    · rw [Layout.map_prod]; exact gm.add gm'
    · intro x i; simp only [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    · intro x i; simp only [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    · intro i
      simp only [tmul_apply,map_mul]
      rw [Real.log_mul (L.av.ne_zero (n₀ _)) (L.av.ne_zero (n₀' _)),
          Real.log_mul (L.av.ne_zero (n₁ _)) (L.av.ne_zero (n₁' _))]
      linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,u₀ ∘ f,u₁ ∘ f,um ∘ f,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      fun x => e₀ (f x), fun x => e₁ (f x), h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,D.map f,u₀,u₁,um,d₀,d₁,?_,?_,?_,e₀,e₁,h₀.map f,h₁.map f,h⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ f = (· + a) ∘ Prod.fst from rfl, Layout.map_comp]
      exact g₀.map _
    · rw [← Layout.map_comp, show Prod.snd ∘ f = (· + p) ∘ Prod.snd from rfl, Layout.map_comp]
      exact g₁.map _
    · have he : mix t ∘ f = (· + mix t (a,p)) ∘ mix t := by
        funext x; simp only [Function.comp_apply,mix,f,smul_add]; exact add_add_add_comm ..
      rw [← Layout.map_comp,he,Layout.map_comp]
      exact gm.map _
  | @leg X I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let u (c : I → L.K) (x : X) (i : I) := c i * f i x
    have e (c : I → L.K) (x : X) (i : I) : u c x i = u cm x i * (c i / cm i) := by
      dsimp only [u]
      rw [mul_right_comm,mul_div_cancel₀ _ (nm i)]
    refine ⟨I,inferInstance,.atom (a,p) _,u c₀,u c₁,u cm,_,_,?_,?_,?_,e c₀,e c₁,
      (Layout.at_atom _ _).pure,(Layout.at_atom _ _).pure,
      fun i => div_ne_zero (n₀ _) (nm _),fun i => div_ne_zero (n₁ _) (nm _),?_⟩
    · rw [Layout.map_atom]; exact g₀.atSite a
    · rw [Layout.map_atom]; exact g₁.atSite p
    · rw [Layout.map_atom]; exact gm.atSite _
    · intro i
      simp only [map_div₀]
      rw [Real.log_div (L.av.ne_zero (n₀ i)) (L.av.ne_zero (nm i)),
          Real.log_div (L.av.ne_zero (n₁ i)) (L.av.ne_zero (nm i))]
      linear_combination -h i

theorem slide_ord [Finite X] (hs : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord := by
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := slide_witness hs
  let := Fintype.ofFinite X
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let T (u : X → I → L.K) (i : I) := ∑ᶠ x, u x i
  have et {u : X → I → L.K} {d : I → L.K}
      (e : ∀ x i, u x i = um x i * d i) : T u = T um * d := by
    funext i; simp only [T,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real _ (T um) ≤
    (1-t) * L.price.real _ (T u₀) + t * L.price.real _ (T u₁)
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Mix.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}

private abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane) :
    Body L (X × Y) :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p (fun x => x.2 - f x.1)

private theorem anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p z : Plane} (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left (b.comap Prod.fst)
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) (h.sep (sep_tap _)), ord_shift]
  intro x y he; simp [he]

private theorem two_anchors (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p : Plane} {r : ℝ} (hr : 1 < r) (hc' : Holds c (tap L (p - r • (p-a)) id)) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  let z := r • (p-a)
  have hr0 : 0 < r := one_pos.trans hr
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hr
  have hs : Slide t (mixed b c f p) (mixed b (c.shift z) f p)
      (mixed b (c.shift (p-a)) f p) := by
    have k := (Slide.refl c (t := t)).shift 0 z
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add (k.comap Prod.snd)).add (.refl _)
  have h := slide_ord hs ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f (by abel), anchor hb hc' f (sub_add_cancel p z)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination h

private theorem one_anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    (p : Plane) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep (sep_tap _)
  let q (r : ℝ) := p - r • (p-a)
  have ht : Tendsto q (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous q := by unfold q; fun_prop
    simpa [q] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have ht' := ((tendsto_const_nhds (x := a)).dist ht).mul_const (Real.log (Nat.card Y))
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  refine (add_le_add le_rfl (ord_mono kc (c.le_add d))).trans ?_
  refine (two_anchors hb (hc.right d) f hr (holds_tap.left _)).trans ?_
  have hs : (mixed b c f p).Sep := (hb.prod kc).add_right _
  have e (v : Body L Y) :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p := by
    unfold mixed
    rw [comap_add, add_right_comm (_ + _), add_assoc (b.comap Prod.fst)]
  have k := frame_tap id a (q r) Prod.snd _ hs
  rwa [e,e,hc.eq] at k

theorem mixing (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y) (p : Plane) :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun x => (x.1, f x.1 + x.2)
      invFun := fun x => (x.1, x.2 - f x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have h := one_anchor hb hc f p
  rw [← ord_equiv (mixed ..) e] at h
  simpa [mixed,e,Function.comp_def] using h

private theorem ord_tap_group {f : X → Y} {S : Finset Plane} (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (p : Plane) :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  rw [comap_taps] at k
  have hi := Finset.insert_nonempty p S
  have e : taps L S (@Prod.snd X Y) + tap L p Prod.snd =
      (taps L (insert p S) id).comap Prod.snd := by
    rw [comap_taps,Function.id_comp,taps_insert,add_comm]
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, Function.id_comp,
    k.swap (g' := Prod.snd) ?_,add_assoc,e,
    ord_prod hb (sep_taps hi),ord_taps L Y hi] at h'
  · linear_combination h'
  · intro x y he
    simp [show f x.1 = f y.1 from he]
end

variable {f : X → Y} {S : Finset Plane}

theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  let := Fintype.ofFinite Y
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T _ ih =>
    rw [taps_insert,add_comm (tap ..),← add_assoc,Finset.union_insert]
    have k := ord_tap_group (hb.add_right (taps L T f)) (hs.mono (Finset.subset_union_left
      (s₂ := T))) ((h.right _).union (holds_taps.left _)) p
    linear_combination k + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card (Set.range f)) := by
  have e (T) : taps L T f = taps L T (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Back.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type}

theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono ((le_add_of_nonneg_left c.nonneg).trans k)

theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc,
      (add_comm) (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)

theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)

theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) (S : Finset Plane) :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  exact view_mono L (fun _ _ _ k ha => h _ _ (fun i => k i ha))

abbrev coord (R : Rows X) (i : R.ι) (x : X) := R.equiv x i

variable [Finite X]

theorem back_sum (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl (fun _ _ => map_taps ..)

theorem holds_back (L : PriceModel) (R : Rows X) (r : ℝ) (i : R.ι) :
    Holds (view L (R.backs r)) (taps L (tail (R.tag i) r) (coord R i)) := by
  rw [back_sum]
  exact Holds.in_sum (v := fun i => taps L (tail (R.tag i) r) (coord R i)) (i := i)
    holds_taps (Finset.mem_univ i)

variable [Nonempty X]

theorem ord_backed_taps (L : PriceModel) (R : Rows X) (S : Finset Plane) (r : ℝ) :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  have he : (taps L S id).backed R r =
      (∑ i, (c i).comap (fun x : ∀ i, R.α i => x i)).comap R.equiv := by
    rw [backed,taps_split (coord R) (f := id) (fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff),
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← taps_union,comap_comap]
    simp only [c,comap_taps]; rfl
  rw [he,ord_equiv,ord_pi (b := c) (fun i => sep_taps (ht i))]
  exact Finset.sum_congr rfl (fun i _ => ord_taps _ _ (ht i))

theorem ord_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}

theorem free_rear {f : X → Y} (hr : 0 ≤ r) (hb : b.Sep)
    (h : Holds b ((view L (R.backs r)).comap f))
    {I : Sector} {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  refine (ord_mono (hb.add_right _) (add_le_add le_rfl
    (taps_le_sum v (fun _ _ k => hg (fun i hi => k ⟨i,hi⟩)) _))).trans ?_
  refine price_free_sum ord b (fun i c => ?_)
  have k := (h.trans ((holds_back L R r i).comap f)).right c
  rw [comap_taps] at k
  simpa [width_tail_union hr i.2,v] using
    ord_taps_image (hb.add_right c) (tail_ne ..) k (tail I r)
end

variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}

omit [Nonempty Y] in
private theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let c := (b.comap e).backed R r
  let d := (view L (R'.backs r)).comap e
  have hle : (b.backed R' r).comap e ≤ c + d := by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl
  rw [← ord_equiv (b.backed R' r) e]
  refine (ord_mono ((sep_backed ..).comap e.injective) hle).trans ?_
  simp only [d,back_sum,comap_sum,comap_taps]
  refine price_free_sum ord c (fun i s => ?_)
  have hc : c.Sep := sep_backed ..
  have h : Holds (c+s) ((view L (R.backs r)).comap id) := by
    rw [comap_id]
    exact (holds_view.left _).right s
  have hg : R.env.Typed (R'.tag i) (coord R' i ∘ e) :=
    fun _ _ k => he.local k i le_rfl
  simpa only [Function.comp_id] using free_rear hr (hc.add_right s) h hg

theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  refine le_antisymm ?_ (le_iso he b hr)
  simpa using le_iso he.symm (b.comap e) hr

def stage (b : Body L X) (R : Rows X) (r : ℝ) :=
  (b.backed R r).ord - r * R.base

theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  have ee : (tap L 0 id).comap e = tap L 0 id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => e.injective.eq_iff)
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← ee,
    ord_iso he _ hr, ord_std _ _ hr]

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Limit.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X]
variable {b c : Body L X}

private theorem stage_anti (R : Rows X) (b : Body L X) : Antitone (stage b R) := by
  have hc : ConvexOn ℝ Set.univ (stage b R) :=
    b.stage_convex_of_slide R (fun h ht _ _ _ => slide_ord h ht)
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  refine antitone_of_convex_bdd hc ⟨d, ?_⟩
  change ∀ᶠ r in atTop, stage b R r ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage, ← ord_std L R hr, sub_le_iff_le_add']
  exact hd.stage R r

theorem tendsto_cost (R : Rows X) (hb : b.Sep) :
    Tendsto (stage b R) atTop (𝓝 (b.cost R.env)) := by
  obtain ⟨d,hd⟩ := exists_frame hb (tap L 0 id)
  have ha := stage_anti R b
  have hbd : BddBelow (Set.range (stage b R)) := by
    refine ⟨-d, ?_⟩
    rintro _ ⟨r,rfl⟩
    refine le_trans ?_ (ha (le_max_left r 0))
    rw [stage, ← ord_std L R (le_max_right r 0), neg_le_sub_iff_le_add]
    exact hd.stage R _
  have h := tendsto_atTop_ciInf ha hbd
  have he : R.env.IsIso R.env.rows.env (.refl X) := by
    rw [Env.rows_env]; exact fun _ _ _ => Iff.rfl
  have k : stage b R =ᶠ[atTop] stage b R.env.rows := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso he b hr
  have eq : b.cost R.env = ⨅ r, stage b R r := (h.congr' k).limUnder_eq
  rwa [eq]

theorem cost_le_stage (R : Rows X) (hb : b.Sep) (r : ℝ) :
    b.cost R.env ≤ stage b R r :=
  le_of_tendsto (tendsto_cost R hb) ((eventually_ge_atTop r).mono (fun _ h => stage_anti R b h))

theorem cost_iso [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cost R (hb.comap e.injective))
    (tendsto_cost R' hb) ?_
  exact (eventually_ge_atTop 0).mono (fun _ => stage_iso he b)

theorem tendsto_delta (R : Rows X) (hb : b.Sep) (hc : c.Sep) :
    Tendsto (fun r => (b.backed R r).ord - (c.backed R r).ord)
      atTop (𝓝 (b.cost R.env - c.cost R.env)) := by
  simpa only [stage, sub_sub_sub_cancel_right] using (tendsto_cost R hb).sub (tendsto_cost R hc)

theorem cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' (tendsto_cost R hb) (tendsto_cost R hc) fun r =>
    sub_le_sub_right (ord_mono (sep_backed ..) (add_le_add h le_rfl)) _

theorem cost_slide {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (tendsto_cost R hm)
    (((tendsto_cost R h₀).const_mul _).add ((tendsto_cost R h₁).const_mul _)) (fun r => ?_)
  simp only [stage, backed]
  linear_combination slide_ord (h.add (.refl (view L (R.backs r)))) ht

theorem cost_taps (L : PriceModel) (R : Rows X) {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost R.env = ∑ i, (R.tag i).w S * Real.log (Nat.card (R.α i)) := by
  apply tendsto_nhds_unique (tendsto_cost R (sep_taps hs))
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (width_tail_sub (R.tag i) hs (Finset.singleton_nonempty 0)).mul_const
      (Real.log (Nat.card (R.α i))))
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L R hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X) := by
  rw [← Rows.env_atom,cost_taps L _ hs]
  simp [Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)

private theorem cost_tap (L : PriceModel) (R : Rows X) (a : Plane) :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L R (Finset.singleton_nonempty a)

theorem cost_tap_zero (L : PriceModel) (A : Env X) :
    (tap L 0 id).cost A = 0 := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

omit [Finite X] [Nonempty X] in
theorem drift_mix (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

private theorem cost_shift_le (R : Rows X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost R.env ≤ b.cost R.env + R.drift a := by
  let F (x : ℝ) := (b.shift (x • a)).cost R.env
  have hc : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht e
    have : s = 1-t := by linarith
    subst s
    simp only [smul_eq_mul,F,add_smul,mul_smul]
    exact cost_slide _ ((Slide.refl b).shift _ _) ⟨ht,by linarith⟩
      (hb.shift _) (hb.shift _) (hb.shift _)
  have hc' : ConvexOn ℝ Set.univ (fun x => F x - x * R.drift a) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy s t hs ht e
    refine (sub_le_sub_right (hc.2 hx hy hs ht e) _).trans_eq ?_
    simp only [smul_eq_mul]; ring
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  have hbound (x : ℝ) : F x - x * R.drift a ≤ d := by
    have h := frame_shift hd (x • a)
    rw [shift_tap,zero_add] at h
    have e : (tap L (x • a) id).cost R.env = x * R.drift a := by
      simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
    rw [← e]
    exact le_of_tendsto (tendsto_delta R (hb.shift _) (sep_tap _))
      (.of_forall fun r => sub_le_iff_le_add'.mpr (h.stage R r))
  have ha := antitone_of_convex_bdd hc' ⟨d,show ∀ᶠ x in atTop, F x - x * R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one
  simpa [F, sub_le_iff_le_add] using ha

theorem cost_shift (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  rw [drift L]
  refine le_antisymm (cost_shift_le R hb a) ?_
  have h := cost_shift_le R (hb.shift a) (-a)
  have hn : R.drift (-a) = -R.drift a := by simp [Rows.drift,Sector.dot_neg]
  simpa [hn, ← sub_eq_add_neg, le_sub_iff_add_le] using h

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body L Y}
    (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique (tendsto_cost _ (hb.prod hc))
    (((tendsto_cost R hb).add (tendsto_cost S hc)).congr ?_)
  intro r
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed (R.prod S) r =
      (b.backed R r).comap Prod.fst + (c.backed S r).comap Prod.snd := by
    rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm (b.comap Prod.fst),
      back_sum,back_sum,back_sum]
    simp only [comap_sum,comap_taps]
    apply congrArg
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  have hbase : (R.prod S).base = R.base + S.base := by
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  rw [stage,stage,stage,he,ord_prod (sep_backed ..) (sep_backed ..),
    hbase,mul_add,add_sub_add_comm]

theorem backed_pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (R : ∀ i, Rows (X i)) (b : ∀ i, Body L (X i)) (r : ℝ) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).backed (Rows.pi R) r =
      ∑ i, ((b i).backed (R i) r).comap (fun x => x i) := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma (α := fun i => (R i).ι) _

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = fun i => (R i).env from funext fun i => (A i).rows_env.symm, ← Rows.env_pi]
  refine tendsto_nhds_unique (tendsto_cost _ (sep_pi hb))
    ((tendsto_finsetSum Finset.univ (fun i _ => tendsto_cost (R i) (hb i))).congr ?_)
  intro r
  have hbase : (Rows.pi R).base = ∑ i, (R i).base := by
    exact Fintype.sum_sigma (α := fun i => (R i).ι) _
  simp only [stage,backed_pi,ord_pi (fun i => (b i).sep_backed (R i) r),Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Projection.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c : Body L X}

def power (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ i, b.comap (fun x => x i)

theorem power_add (b c : Body L X) (n : ℕ) :
    power (b+c) n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem batch_power (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) :
    b.batch s = (power b n).comap Subtype.val := by
  simp only [power,batch,comap_sum,comap_comap,Function.comp_def]

theorem frame_power {d : ℝ} (h : b.FrameLE c d) (n : ℕ) :
    (power b n).FrameLE (power c n) (n*d) := by
  simpa [power] using frame_sum Finset.univ
    (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

theorem Holds.power (h : Holds b c) (n : ℕ) : Holds (power b n) (power c n) := by
  rw [Holds, ← power_add, h.eq]

abbrev word (f : X → Y) (n : ℕ) (x : Fin n → X) := f ∘ x

abbrev words (R : Rows X) (n : ℕ) := Rows.pi (fun _ : Fin n => R)

variable [Finite X]

theorem power_taps (L : PriceModel) (S : Finset Plane) (f : X → Y) (n : ℕ) :
    power (taps L S f) n = taps L S (word f n) := by
  simp only [power,comap_taps]
  exact (taps_split _ (fun _ _ => funext_iff)).symm

theorem power_tap (L : PriceModel) (X : Type) [Finite X] (p : Plane) (n : ℕ) :
    power (tap L p (id : X → X)) n = tap L p id := by
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl

theorem power_backed (b : Body L X) (R : Rows X) (r : ℝ) (n : ℕ) :
    power (b.backed R r) n = (power b n).backed (words R n) r :=
  (backed_pi ..).symm

theorem holds_common (L : PriceModel) (R : Rows X) (r : ℝ) :
    Holds (view L (R.backs r)) (tap L (up (-r)) id) :=
  holds_view.mono (view_mono _ (R.backs_has r).copy_le)

private theorem full_gen (a : Plane) :
    (tap L a (id : X → X)).Gen (Fam.basis (.atom a X) id) :=
  view_gen_basis _ _ _ _ (by apply View.ext; intros; simp)

private theorem full_total (a : Plane) (t : Fam L.K X) (x : X) (j : t.idx) :
    ((Fam.basis (.atom a X) id).tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Fam.total_apply, Fam.tmul,Fam.basis]

variable [Nonempty X]

theorem ord_power (hb : b.Sep) (n : ℕ) : (power b n).ord = n * b.ord := by
  rw [power, ord_pi (fun _ => hb)]; simp

theorem ord_injection [Finite Y] [Nonempty Y] {a : Plane} (h : Holds b (tap L a id))
    {e : Y → X} (he : Function.Injective e) :
    (b.comap e).ord ≤ b.ord := by
  have k : (tap L a id).comap e = tap L a id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => he.eq_iff)
  rw [← h.eq,add_comm b,comap_add,k,← WithBot.coe_le_coe,
    ← val_ord ((full_gen a).add b.out_gen) ((sep_tap _).add_right _),
    ← val_ord ((full_gen a).add (b.out_gen.comap e)) ((sep_tap _).add_right _)]
  apply L.price.val_le_of_pull (f := fun p => (e p.1,p.2))
  · exact fun _ _ _ h => ⟨fun ha => congrArg e (h.1 ha),h.2⟩
  · rintro ⟨x,j⟩
    rw [full_total,full_total]

theorem ord_batch_le (b : Body L X) (R : Rows X) (r : ℝ) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := by
  have := hs.to_subtype
  rw [batch_power,← ord_power (sep_backed ..), power_backed]
  exact ord_injection ((holds_common ..).left _) Subtype.val_injective

private theorem partition {t : Fam L.K X} (hb : b.Sep) (ht : b.Gen t)
    {U : Finset Plane} (hu : U.Nonempty) (hl : t.lay.supp ⊆ U)
    {J : Type} [Fintype J] (c : X → J) :
    ∃ (j : J) (s : Finset X), s.Nonempty ∧ (∀ x ∈ s, c x = j) ∧
      b.ord ≤ (b.comap (Subtype.val : s → X)).ord + Flat.width U * Real.log (Fintype.card J) := by
  let := Fintype.ofFinite X
  let s (j : J) := Finset.univ.filter (fun x => c x = j)
  let T (j : J) : t.idx → L.K := (t.comap (Subtype.val : s j → X)).total
  have es : ∑ j, T j = t.total := by
    funext i
    rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Fam.total_apply ..).trans ((s j).sum_attach (fun x => t.coeff x i))
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl (T := T)
    (by rw [es]; exact total_ne_zero ht hb)
  refine ⟨j,s j,?_,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  · by_contra k
    have : IsEmpty (s j) := ⟨fun x => k ⟨x,x.2⟩⟩
    exact hn (funext fun i => (Fam.total_apply ..).trans (Fintype.sum_empty ..))
  · rw [ord_eq ht,ord_eq (ht.comap _)]
    rw [es] at h; exact h

theorem monochromatic {J : Type} [Fintype J] (hb : b.Sep)
    (c : ∀ n, (Fin n → X) → J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Finset (Fin n → X)) (j : J), 0 < n ∧ s.Nonempty ∧ (∀ w ∈ s, c n w = j) ∧
      n * (b.ord - ε) ≤ (b.batch s).ord := by
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (Flat.width U * Real.log (Fintype.card J) / ε))
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  have hgen := gen_sum (fun (i : Fin n) => b.out_gen.comap (fun x : Fin n → X => x i))
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power b n) (sep_pi (fun _ => hb)) hgen
    (U := U) (Finset.insert_nonempty ..) ((b.out.lay.supp_pow n).trans (by simp [U])) (c n)
  rw [ord_power hb,← batch_power] at h
  refine ⟨n,s,j,Nat.cast_pos.mp hn,hs,hj,?_⟩
  linear_combination h + ((div_lt_iff₀ hε).mp hcost).le

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Shear.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]

private theorem incr (b : Body L X) (R : Rows X) (p : Plane) (ε : ℝ)
    (hz : Holds b (tap L 0 id))
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    (b + tap L p id).cost R.env - b.cost R.env ≤
      (b + tap L p id).ord - b.ord + ε := by
  have hb := hz.sep (sep_tap _)
  refine le_of_tendsto (tendsto_delta R (hb.add_right _) hb) (.of_forall fun r => ?_)
  let d := view L (R.backs r)
  have hd : d.Sep := sep_view (R.backs_separates r)
  have m := mixing (b.sep_backed R r) hz id p
  have h := hshear id _ (hd.prod (sep_tap (L := L) (X := X) p))
  rw [comap_id,comap_id] at h
  have e (y : Body L (X × X)) :
      d.comap Prod.fst + (tap L p id).comap Prod.snd + (b.comap Prod.fst + y) =
      (b.backed R r).comap Prod.fst + y + (tap L p id).comap Prod.snd := by
    rw [show b.backed R r = b+d from rfl,comap_add]; ac_rfl
  rw [e,e, add_assoc _ (b.comap Prod.snd), ← comap_add,
    ord_prod (b.sep_backed R r) (hb.add_right _), comap_tap,Function.id_comp] at h
  have k := m.trans h
  rw [backed, add_right_comm, ← backed]
  linear_combination k

theorem cost_ge_ord (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X) +
      (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε := by
  have he : b + tap L p id = taps L {0,p} id := by
    rw [taps_insert,taps_singleton]
    refine le_antisymm ?_ (add_le_add ((le_add_of_nonneg_left b.nonneg).trans hzero) le_rfl)
    refine (add_le_add hle le_rfl).trans ?_
    rw [add_assoc,tap_add_self]
  have hs : ({0,p} : Finset Plane).Nonempty := Finset.insert_nonempty ..
  have h := incr b (Rows.atom I X) p ε hzero hshear
  rw [he,Rows.env_atom,cost_atom L X I hs, ord_taps L X hs,Flat.Cap.width_pair] at h
  linear_combination h

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Deficit.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

private theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card (R.α i)) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

private theorem deficit_full (L : PriceModel) (R : Rows X)
    {S : Finset Plane} (hs : S.Nonempty) (r : ℝ)
    {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h (i : R.ι) (c : Body L Y) :
      (taps L S id + c + taps L (T i) (f i)).ord ≤ (taps L S id + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log (Nat.card (R.α i)) :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono (taps_mono L Finset.Subset.rfl
        (fun _ _ => congrArg (f i)))) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  have eq : ((taps L S id).backed R r).comap e =
      taps L S id + ∑ i, taps L (T i) (f i) := by
    have e' : taps L S e = taps L S id := taps_congr (fun _ _ => he.eq_iff)
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,e',T,f]
  rw [eq,ord_backed_taps]
  linear_combination k

private theorem deficit_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have eq : (taps L {0,up (-r)} id).backed R r = (tap L 0 id).backed R r := by
    rw [taps_insert,taps_singleton,backed,add_right_comm]
    exact ((holds_common L R r).left _).eq
  have w : Flat.width {0,up (-r)} = r := by
    rw [Flat.Cap.width_pair]
    simp [up, abs_of_nonneg hr]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up (-r)}) r he
  rwa [w,eq] at h

private theorem deficit_frame (R : Rows X) {b : Body L X} {u v : ℝ}
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r : ℝ} (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  have p : ((b.backed R r).comap e).ord ≤ (((tap L 0 id).backed R r).comap e).ord + u := by
    rw [backed,backed,comap_add,comap_add,add_comm (b.comap e),add_comm ((tap ..).comap e)]
    exact h _ _ ((sep_view (R.backs_separates r)).comap he)
  linear_combination deficit_std L R hr he + p + k.stage R r

theorem deficit {b : Body L X} (R : Rows X) (hb : b.Sep) :
    ∃ K : ℝ, ∀ {r : ℝ}, 0 ≤ r → ∀ {n : ℕ} {s : Finset (Fin n → X)}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb (tap L 0 id)
  refine ⟨u+v,?_⟩
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr
    (Subtype.val_injective (p := (· ∈ s)))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power (sep_backed ..)] at p
  rw [batch_power,mul_add _ u]
  exact p

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Concentration.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter
variable {n : ℕ} {X : Type} [Fintype X]

theorem kraft {Z : Type} [Finite Z] [Nonempty Z]
    {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d)
    (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact le_of_eq (by simpa [W] using
      (Fintype.prod_sum (fun (_ : Fin n) x => Real.exp (-c x))).symm)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  calc
    _ = ∑ _z : Z, Real.exp (-B) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ z, W (e z) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      unfold W
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (h z))
    _ = ∑ w ∈ Finset.univ.image e, W w := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ ≤ _ := hw

private def ind (x y : X) : ℝ := if y = x then 1 else 0

private def Bad (ε : ℝ) (w : Fin n → X) (x : X) : Prop :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)

private def color (ε : ℝ) (n : ℕ) (w : Fin n → X) : Option X :=
  if h : ∃ x, Bad ε w x then some h.choose else none

variable {ε : ℝ} {w : Fin n → X}

private theorem color_bad {x : X} (h : color ε n w = some x) : Bad ε w x := by
  unfold color at h
  split at h
  · rename_i k
    rw [← Option.some.inj h]; exact k.choose_spec
  · contradiction

private theorem color_good (h : color ε n w = none)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  have hb (x : X) : ¬ Bad ε w x := by
    intro k
    rw [color, dite_eq_left (show ∃ x, Bad ε w x from ⟨_,k⟩)] at h
    contradiction
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt (hb x)) (hf x)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem small_bad (X : Type) [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (s : Finset (Fin n → X)), s.Nonempty → ∀ x : X,
      (∀ w ∈ s, color ε n w = some x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1+ε)
  have ht : 0 < t := Real.log_pos (by linarith)
  have et : Real.exp t = 1+ε := Real.exp_log (by positivity)
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  · have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,et] at h
    linear_combination h
  intro n s hs x hx
  have := hs.to_subtype
  let c (y : X) := -t * ind x y
  have hc : ∑ y, Real.exp (-c y) ≤ Real.exp (Real.log N + ε/N) := by
    have e (y : X) : Real.exp (-c y) = 1 + (if y = x then ε else 0) := by
      by_cases he : y = x <;> simp [c,ind,he,et]
    have e' : ∑ y, Real.exp (-c y) = N + ε := by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
    rw [e',Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/N)) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N)) := by
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left (le_of_lt (color_bad (hx w w.2))) (neg_nonpos.mpr ht.le)
  change (n:ℝ) * _ ≤ n * Real.log N - _
  linear_combination kraft Subtype.val_injective c hc hc'

variable [Nonempty X] {L : PriceModel}

theorem concentration {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((K+ε)/δ)] with r hr hlarge
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed R r) (color ε) hε
  refine ⟨n,s,hn,hs,hnear,?_⟩
  cases clr with
  | none => exact fun w hw => color_good (hc w hw)
  | some x =>
    exfalso
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
      (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
    apply lt_irrefl (0:ℝ)
    linear_combination h + mul_le_mul_of_nonneg_left (hbad s hs x hc) hr + hK hr hs + hnear

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Entropy.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y Z : Type}
variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

private def diff (I : Sector) (S T : Finset Plane) (r : ℝ) :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)

private theorem diff_nonneg (I : Sector) (S T : Finset Plane) (r : ℝ) : 0 ≤ diff I S T r :=
  sub_nonneg.mpr (width_mono ((tail_ne ..).mono Finset.subset_union_right)
    (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))

private theorem diff_limit (I : Sector) (hs : S.Nonempty) (T : Finset Plane) :
    Tendsto (diff I S T) atTop (𝓝 (I.w (S ∪ T) - I.w S)) :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

private theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := (b.backed R r).comap e
  let d' := d + taps L (tail I r) (f ∘ e)
  have hd : d.Sep := (sep_backed ..).comap he
  have hfree : d'.ord ≤ d.ord := free_rear hr hd ((holds_view.left b).comap e) hf
  have h : Holds d (taps L S (f ∘ e)) := by
    rw [← comap_taps]
    exact (htap.right _).comap e
  have h' : Holds d' (taps L (S ∪ tail I r) (f ∘ e)) :=
    (h.right _).union (holds_taps.left _)
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) h' T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,← backed,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) (add_le_add (d.le_add _) le_rfl)).trans
    (k.trans (add_le_add hfree le_rfl))

theorem cost_taps_eq [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A := by
  refine le_antisymm ?_ (cost_mono A hb (hb.add_right _) (b.le_add _))
  obtain ⟨R,rfl⟩ := A.rows_exists
  have he : I.w (S ∪ T) = I.w S := by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) (ht s hs' a))
      (topTemp_mono hs Finset.subset_union_left s)
  have hl := (diff_limit I hs T).mul_const (Real.log (Nat.card (Set.range f)))
  rw [he,sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using
    ord_diff hf htap T hr Function.injective_id

private theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) := by
  have := hs.to_subtype
  have h : (words R n).env.Typed I (word f n) := by
    rw [words,Rows.env_pi]
    exact fun _ _ k => funext fun i => hf (k i)
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  exact ord_diff h k T hr Subtype.val_injective

private theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b (taps L S f))
    (T : Finset Plane) (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 (y : Y) : 0 ≤ c y :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp (-c y))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y)) hc
  let C := (∑ x, c (f x)) / Nat.card X
  have ht : Tendsto (fun ε => (I.w (S ∪ T) - I.w S) * ((1+ε)*C) + ε)
      (𝓝[>] 0) (𝓝 ((I.w (S ∪ T) - I.w S) * C)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul (I.w (S ∪ T) - I.w S)).add t
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb)
    (((diff_limit I hs T).mul_const ((1+ε)*C)).add_const ε) ?_

  filter_upwards [concentration R (hb.add_right (taps L T f)) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype

  have hbnd : Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) ≤
      n * (1+ε)*C := by
    refine (kraft Subtype.val_injective c (d := 0) (by rwa [Real.exp_zero])
      (B := n * (1+ε)*C) ?_).trans (by rw [mul_zero,add_zero])
    rintro ⟨_,w,rfl⟩
    exact hpay w.val w.2 (fun x => c (f x)) (fun _ => hc0 _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  linear_combination hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left hbnd (diff_nonneg I S T r)

theorem cost_taps_le [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he (S) : taps L S f = taps L S (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [he] at htap ⊢
  have h : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (hf k)
  rw [tsum_fintype]
  apply cost_entropy hb h hs htap T (fun y => c y.val)
  let S' := Finset.univ.image (Subtype.val : Set.range f → Y)
  have k : (S' : Set Y) ⊆ Set.range f := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.2
  have k' := hc S' k
  unfold S' at k'
  rwa [Finset.sum_image Subtype.val_injective.injOn] at k'

theorem free_low [Finite X] (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) (x : X) := V.encode x p.val
  have hg (p : V.supp) : Holds b (taps L {p.val} (g p)) := by
    rw [taps_singleton]
    apply Holds.mono hb
    apply view_mono
    intro a x y k ha
    subst a
    exact (V.rel_layout_encode ..).mpr k
  choose t ht using (fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn)
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  refine le_antisymm ?_ (cost_mono A hc (hc.add_right _) (le_add ..))
  have e (x y : Y) : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hV _ _ (fun a => ?_)⟩
    by_cases ha : a ∈ V.supp
    · exact (V.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact V.rel_of_notMem ha _ _
  rw [taps_split _ e]
  refine price_free_sum (fun v => cost v A) _ (fun p d => ?_)
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _)
    hhold T ?_).le
  intro s hs a ha
  rw [topTemp_singleton]
  exact (hT a ha s hs).trans ((hh p).trans (ht p ⟨s,hs,rfl⟩))

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone.lean -/
section
namespace OAI.NumberTheory.Beal.Cone

theorem costs : Costs where
  ord_eq := Proof.ord_eq
  total_ne_zero := Proof.total_ne_zero
  ord_shift := Proof.ord_shift
  ord_prod := Proof.ord_prod
  ord_pi := Proof.ord_pi
  ord_equiv := Proof.ord_equiv
  ord_mono := Proof.ord_mono
  tendsto_cost := Proof.tendsto_cost
  cost_le_stage R hb r _ := Proof.cost_le_stage R hb r
  cost_shift := Proof.cost_shift
  drift L _ _ _ R := Proof.drift L R
  drift_mix := Proof.drift_mix
  cost_tap_zero L _ _ _ A := Proof.cost_tap_zero L A
  cost_iso := Proof.cost_iso
  cost_prod := Proof.cost_prod
  cost_pi := Proof.cost_pi
  cost_atom := Proof.cost_atom
  cost_taps_le := Proof.cost_taps_le
  cost_taps_eq := Proof.cost_taps_eq
  free_low := Proof.free_low
  cost_slide := Proof.cost_slide
  ord_slide h ht _ _ _ := Proof.slide_ord h ht
  wire hg v hv s hs _ _ hne := Proof.wire hg v hv s hs hne
  leg_discount := Proof.leg_discount
  ord_diag_le M f g d hf hg hd h _ _ hne := Proof.ord_diag_le M f g d hf hg hd h hne
  cost_ge_ord := Proof.cost_ge_ord
  ord_batch_le := Proof.ord_batch_le
  concentration := Proof.concentration

end OAI.NumberTheory.Beal.Cone

end
