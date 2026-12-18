import Conjectures.Erdos.P100.Part005

namespace Diameter100.Cutting
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_cut_exact {ι β : Type*} [DecidableEq ι] [DecidableEq β] (d : ℕ)
    (I : Finset ι) (S : Finset β) (f : ι → Form d) (x : β → Fin d → ℝ) (k : ℕ) (hk : 0 < k) :
    HasCut I S (fun i p => value (f i) (x p))
      ((2*((budget d+1)*k+1))^((3^d-1)/2)) (I.card/k) := by
  classical
  let b := budget d+1
  let s := I.card/k+1
  let J := I ×ˢ Finset.range b
  have hs : 0 < s := Nat.succ_pos _
  have hI : I.card ≤ k*s := by
    have hmod := Nat.mod_lt I.card hk
    have he := Nat.mod_add_div I.card k
    dsimp [s]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hJ : J.card ≤ (b*k)*s := by
    change (I ×ˢ Finset.range b).card ≤ _
    rw [Finset.card_product,Finset.card_range]
    exact (Nat.mul_le_mul_right b hI).trans_eq (by ring)
  obtain ⟨C,hC,hcov,hlim⟩ := affine_cut d J S (fun z => f z.1) x (b*k) s hs hJ
  refine ⟨C,hC.trans (parts_bound _ _),hcov,?_⟩
  intro T hT
  obtain ⟨hst,hc⟩ := hlim T hT
  refine ⟨hst,?_⟩
  let V := conflicts I T (fun i p => value (f i) (x p))
  have hsub : V ×ˢ Finset.range b ⊆ conflicts J T (fun z p => value (f z.1) (x p)) := by
    intro z hz
    obtain ⟨hv,hb⟩ := Finset.mem_product.mp hz
    obtain ⟨hi,hn⟩ := mem_conflicts.mp hv
    exact mem_conflicts.mpr ⟨Finset.mem_product.mpr ⟨hi,hb⟩,hn⟩
  have hsize := (Finset.card_le_card hsub).trans hc
  rw [Finset.card_product,Finset.card_range] at hsize
  by_contra! hh
  have hle : s ≤ V.card := hh
  have hsmall := (Nat.mul_le_mul_right b hle).trans hsize
  dsimp only [b] at hsmall
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s] at hsmall
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coordinates (v : Contacts.Space) : Fin 5 → ℝ :=
  ![v.1 0,v.1 1,v.1 2,v.1 3,v.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def contactForm (a : Label) : Form 5 :=
  (Complex.normSq (src a) - Complex.normSq (tgt a),
   ![-2*(src a).re,-2*(src a).im,2*(tgt a).re,2*(tgt a).im,1])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contact_value (a : Label) (v : Contacts.Space) :
    value (contactForm a) (coordinates v) = Contacts.evaluate a v := by
  simp [contactForm,coordinates,value,Contacts.evaluate,Contacts.linear,Fin.sum_univ_succ]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contact_cut (R B : Finset Label) (k : ℕ) (hk : 0 < k) :
    HasCut R B (fun r b => Contacts.evaluate r (Contacts.lift b)) ((2*(94*k+1))^121) (R.card/k) := by
  have h := affine_cut_exact 5 R B contactForm (fun b => coordinates (Contacts.lift b)) k hk
  simpa only [contact_value, show budget 5+1 = 94 by decide, show (3^5-1)/2 = (121:ℕ) by decide] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_cut {ι β : Type*} [DecidableEq β] (I : Finset ι) (S : Finset β)
    (f : ι → β → ℝ) {m e : ℕ} (h : HasCut I S f m e) :
    ∃ C : Finset (Finset β), C.card ≤ m ∧ (∀ T ∈ C, T ⊆ S ∧ (conflicts I T f).card ≤ e) ∧
      (∀ x ∈ S, ∃! T, T ∈ C ∧ x ∈ T) ∧ (∑ T ∈ C, T.card) = S.card := by
  classical
  obtain ⟨D,hD,hcov,hbound⟩ := h
  choose! a ha hx using hcov
  let piece := fun U => S.filter fun x => a x = U
  let C := D.image piece
  have hsub (U : Finset β) : piece U ⊆ U := by
    intro x h
    obtain ⟨hxs,he⟩ := Finset.mem_filter.mp h
    exact he ▸ hx x hxs
  have huniq (x : β) (hxs : x ∈ S) : ∃! T, T ∈ C ∧ x ∈ T := by
    refine ⟨piece (a x),⟨Finset.mem_image_of_mem _ (ha x hxs),Finset.mem_filter.mpr ⟨hxs,rfl⟩⟩,?_⟩
    rintro T ⟨hT,hxt⟩
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hT
    rw [(Finset.mem_filter.mp hxt).2]
  have hd : (C : Set (Finset β)).PairwiseDisjoint id := by
    intro T hT U hU hn
    apply Finset.disjoint_left.mpr
    intro x hxT hxU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hT
    have hxs := (Finset.mem_filter.mp hxT).1
    exact hn ((huniq x hxs).unique ⟨Finset.mem_image_of_mem _ hV,hxT⟩ ⟨hU,hxU⟩)
  refine ⟨C,Finset.card_image_le.trans hD,?_,huniq,?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨Finset.filter_subset ..,(Finset.card_le_card (conflicts_mono (I := I) (J := I)
      (f := f) (by rfl) (hsub U))).trans (hbound U hU).2⟩
  · have he : C.biUnion id = S := by
      ext x
      constructor
      · intro h
        obtain ⟨U,hU,hxU⟩ := Finset.mem_biUnion.mp h
        obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hU
        exact (Finset.mem_filter.mp hxU).1
      · intro hxs
        obtain ⟨U,hU,hxU⟩ := (huniq x hxs).exists
        exact Finset.mem_biUnion.mpr ⟨U,hU,hxU⟩
    rw [← he, Finset.card_biUnion hd]
    rfl
end Diameter100.Cutting
namespace Diameter100.Cutting
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Selected (R B : Finset Label) (V : Label → Finset Label) (H : ℕ) : Prop where
  sub : ∀ b ∈ B, V b ⊆ R
  contact : ∀ b ∈ B, ∀ r ∈ V b, Contacts.evaluate r (Contacts.lift b) = 0
  ne : ∀ b ∈ B, ∀ r ∈ V b, b ≠ r
  proper : ∀ b ∈ B, ∀ r ∈ V b, (carried R false (motion false b r)).card ≤ 1
  improper : ∀ b ∈ B, ∀ r ∈ V b, (carried R true (motion true b r)).card ≤ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Selected.restrict {R B R' B' : Finset Label} {V W : Label → Finset Label} {H : ℕ}
    (h : Selected R B V H) (hr : R' ⊆ R) (hb : B' ⊆ B) (hv : ∀ b ∈ B', W b ⊆ V b)
    (hs : ∀ b ∈ B', W b ⊆ R') : Selected R' B' W H := by
  refine ⟨hs,fun b hh r hx => h.contact b (hb hh) r (hv b hh hx),fun b hh r hx => h.ne b (hb hh) r (hv b hh hx),?_,?_⟩
  · exact fun b hh r hx => (Finset.card_le_card (carried_mono hr _ _)).trans (h.proper b (hb hh) r (hv b hh hx))
  · exact fun b hh r hx => (Finset.card_le_card (carried_mono hr _ _)).trans (h.improper b (hb hh) r (hv b hh hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_parts {β : Type*} [DecidableEq β] (B : Finset β) (C : Finset (Finset β))
    (hsub : ∀ T ∈ C, T ⊆ B) (huniq : ∀ b ∈ B, ∃! T, T ∈ C ∧ b ∈ T) (f : β → ℕ) :
    ∑ T ∈ C, ∑ b ∈ T, f b = ∑ b ∈ B, f b := by
  classical
  have hd : (C : Set (Finset β)).PairwiseDisjoint id := by
    intro T hT U hU hn
    exact Finset.disjoint_left.mpr fun b hb hb' => hn ((huniq b (hsub T hT hb)).unique ⟨hT,hb⟩ ⟨hU,hb'⟩)
  have he : C.biUnion id = B := by
    ext b
    constructor
    · intro hb
      obtain ⟨T,hT,hh⟩ := Finset.mem_biUnion.mp hb
      exact hsub T hT hh
    · intro hb
      obtain ⟨T,hT,hh⟩ := (huniq b hb).exists
      exact Finset.mem_biUnion.mpr ⟨T,hT,hh⟩
  rw [← he,Finset.sum_biUnion hd]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isolation_of_small_red (A : Finset Plane) (red blue : Finset Label) (hB : blue ⊆ A ×ˢ A)
    (V : Label → Finset Label) {H K k : ℕ} (hk : 0 < k) (h : Selected red blue V H)
    (hcap : Contacts.ConicCap A K) (a d : ℕ)
    (hsmall : ∀ R' ⊆ red, R'.card ≤ red.card/k → ∀ B' ⊆ blue, ∀ W : Label → Finset Label,
      Selected R' B' W H → ∑ b ∈ B', (W b).card ≤ a*B'.card+d) :
    ∑ b ∈ blue, (V b).card ≤
      (2*(max 1 H+1)+a)*blue.card + ((2*(94*k+1))^121)*(2*(K+1)*red.card+d) := by
  classical
  let f := fun r b => Contacts.evaluate r (Contacts.lift b)
  obtain ⟨C,hC,hbound,huniq,hpop⟩ := disjoint_cut red blue f (contact_cut red blue k hk)
  have localbound (T : Finset Label) (hT : T ∈ C) : ∑ b ∈ T, (V b).card ≤
      (2*(max 1 H+1)+a)*T.card + (2*(K+1)*red.card+d) := by
    obtain ⟨hsub,hn⟩ := hbound T hT
    let flat := red.filter fun r => ∀ b ∈ T, f r b = 0
    let cross := conflicts red T f
    let U := fun b => (V b).filter fun r => r ∈ flat
    let W := fun b => (V b).filter fun r => r ∉ flat
    have hflat : flat ⊆ red := Finset.filter_subset _ _
    have hcross : cross ⊆ red := fun _ hh => (mem_conflicts.mp hh).1
    have hU (b : Label) (_ : b ∈ T) : U b ⊆ flat := fun _ hr => (Finset.mem_filter.mp hr).2
    have hW (b : Label) (hb : b ∈ T) : W b ⊆ cross := by
      intro r hr
      obtain ⟨hv,hf⟩ := Finset.mem_filter.mp hr
      have hin := h.sub b (hsub hb) hv
      refine mem_conflicts.mpr ⟨hin,fun hst => hf (Finset.mem_filter.mpr ⟨hin,?_⟩)⟩
      intro y hy
      have hzero : f r b = 0 := h.contact b (hsub hb) r hv
      obtain ⟨hl,hu⟩ := hst y hy b hb
      rw [hzero] at hl hu
      exact le_antisymm (le_of_not_gt (fun hp => (lt_irrefl _) (hu.mp hp))) (le_of_not_gt (fun hp => (lt_irrefl _) (hl.mp hp)))
    have h₁ := Contacts.contained_hyperplanes A flat T (hsub.trans hB)
      (fun b hb r hr => (Finset.mem_filter.mp hr).2 b hb) U hU
      (fun b hb r hr => h.ne b (hsub hb) r (Finset.mem_filter.mp hr).1) (H := max 1 H)
      (by
        intro b hb r hr q
        have hs := Finset.card_le_card (carried_mono hflat q (motion q b r))
        cases q with
        | false => exact hs.trans ((h.proper b (hsub hb) r (Finset.mem_filter.mp hr).1).trans (le_max_left ..))
        | true => exact hs.trans ((h.improper b (hsub hb) r (Finset.mem_filter.mp hr).1).trans (le_max_right ..))) hcap
    have h₂ := hsmall cross hcross hn T hsub W (h.restrict hcross hsub (fun _ _ => Finset.filter_subset ..) hW)
    have he (b : Label) : (V b).card = (U b).card + (W b).card :=
      (Finset.card_filter_add_card_filter_not (s := V b) (fun r => r ∈ flat)).symm
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hle := Nat.mul_le_mul_left (2*(K+1)) (Finset.card_le_card hflat)
    rw [Nat.add_mul]
    omega
  rw [← sum_parts blue C (fun T hT => (hbound T hT).1) huniq]
  apply (Finset.sum_le_sum localbound).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hpop,Finset.sum_const,nsmul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _
end Diameter100.Cutting
namespace Diameter100.Klein
open Module Submodule
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space := Fin 6 → ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def point (a : Label) : Space :=
  ![1,(src a).re,(src a).im,(tgt a).re,(tgt a).im,Complex.normSq (src a)-Complex.normSq (tgt a)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pairValue (x y : Space) : ℝ :=
  x 0*y 5+x 5*y 0-2*(x 1*y 1+x 2*y 2)+2*(x 3*y 3+x 4*y 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def form : LinearMap.BilinForm ℝ Space := LinearMap.mk₂ ℝ pairValue
  (by intro x y z; simp [pairValue]; ring)
  (by intro c x y; simp [pairValue]; ring)
  (by intro x y z; simp [pairValue]; ring)
  (by intro c x y; simp [pairValue]; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_apply (x y : Space) : form x y = pairValue x y := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_symm (x y : Space) : form x y = form y x := by simp only [form_apply,pairValue]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_refl : form.IsRefl := fun x y h => (form_symm y x).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_nondegenerate : form.Nondegenerate := by
  apply form_refl.nondegenerate_iff_separatingLeft.mpr
  intro x h
  have hh (i : Fin 6) := h (Pi.single i 1)
  funext j
  fin_cases j <;>
    first | simpa [form_apply,pairValue,Pi.single_apply] using hh 5
          | simpa [form_apply,pairValue,Pi.single_apply] using hh 0
          | simpa [form_apply,pairValue,Pi.single_apply] using hh 1
          | simpa [form_apply,pairValue,Pi.single_apply] using hh 2
          | simpa [form_apply,pairValue,Pi.single_apply] using hh 3
          | simpa [form_apply,pairValue,Pi.single_apply] using hh 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_point (a b : Label) :
    form (point a) (point b) = Contacts.evaluate a (Contacts.lift b) := by
  simp [form_apply,pairValue,point,Contacts.evaluate,Contacts.linear,Contacts.lift]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem null (a : Label) : form (point a) (point a) = 0 := by
  rw [form_point,Contacts.evaluate_lift]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem point_inj : Function.Injective point := by
  intro a b h
  apply Contacts.label_ext
  · exact Complex.ext (congrFun h 1) (congrFun h 2)
  · exact Complex.ext (congrFun h 3) (congrFun h 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ruling (W : Submodule ℝ Space) : Prop where
  dim : finrank ℝ W = 3
  nd : (form.restrict W).Nondegenerate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.perp {W : Submodule ℝ Space} (hW : Ruling W) : Ruling (form.orthogonal W) := by
  constructor
  · rw [LinearMap.BilinForm.finrank_orthogonal form_nondegenerate,hW.dim]
    norm_num [Space]
  · apply form.nondegenerate_restrict_of_disjoint_orthogonal form_refl
    rw [form.orthogonal_orthogonal form_nondegenerate form_refl]
    exact (form.isCompl_orthogonal_of_restrict_nondegenerate form_refl hW.nd).disjoint.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_independent {W : Submodule ℝ Space} {a b : Label} (ha : point a ∈ W) (hb : point b ∈ W)
    (hne : a ≠ b) : LinearIndependent ℝ (![(⟨point a,ha⟩ : W),⟨point b,hb⟩] : Fin 2 → W) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hg
  have he := congrArg Subtype.val hg
  change g 0 • point a + g 1 • point b = 0 at he
  have hs := congrFun he 0
  simp only [Pi.add_apply,Pi.smul_apply,normalize,smul_eq_mul,point,Matrix.cons_val_zero,mul_one,Pi.zero_apply] at hs
  have h₁ : g 1 = -g 0 := by linarith
  rw [h₁,neg_smul,← sub_eq_add_neg,← smul_sub] at he
  have hn : point a - point b ≠ 0 := sub_ne_zero.mpr (point_inj.ne hne)
  have h₀ := (smul_eq_zero.mp he).resolve_right hn
  fin_cases j <;> simp [h₀,h₁]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.skew {W : Submodule ℝ Space} (hW : Ruling W) {a b : Label}
    (ha : point a ∈ W) (hb : point b ∈ W) (hne : a ≠ b) : form (point a) (point b) ≠ 0 := by
  intro he
  let u : Fin 2 → W := ![⟨point a,ha⟩,⟨point b,hb⟩]
  let U := Submodule.span ℝ (Set.range u)
  let F := form.restrict W
  have hd : finrank ℝ U = 2 := by simpa [U,u] using finrank_span_eq_card (pair_independent ha hb hne)
  have hz (i j : Fin 2) : F (u i) (u j) = 0 := by
    have hr := (form_symm (point b) (point a)).trans he
    fin_cases i <;> fin_cases j
    · change form (point a) (point a) = 0
      exact null a
    · change form (point a) (point b) = 0
      exact he
    · change form (point b) (point a) = 0
      exact hr
    · change form (point b) (point b) = 0
      exact null b
  have horth (i : Fin 2) : u i ∈ F.orthogonal U := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hz j i
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]
  have hle : U ≤ F.orthogonal U := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact horth i)
  have hbad := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hW.nd,hW.dim,hd] at hbad
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_independent {a b c : Label}
    (hab : form (point a) (point b) ≠ 0) (hac : form (point a) (point c) ≠ 0)
    (hbc : form (point b) (point c) ≠ 0) : LinearIndependent ℝ (![point a,point b,point c] : Fin 3 → Space) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  let u := form (point a) (point b)
  let v := form (point a) (point c)
  let w := form (point b) (point c)
  have htail (z : Space) := congrArg (fun y => form z y) hg
  have h₀ : g 1*u+g 2*v = 0 := by simpa [Fin.sum_univ_three,null,u,v] using htail (point a)
  have h₁ : g 0*u+g 2*w = 0 := by simpa [Fin.sum_univ_three,null,u,w,form_symm (point b) (point a)] using htail (point b)
  have h₂ : g 0*v+g 1*w = 0 := by simpa [Fin.sum_univ_three,null,v,w,form_symm (point c) (point a),form_symm (point c) (point b)] using htail (point c)
  have he : g 0 * (2*u*v) = 0 := by linear_combination v*h₁ + u*h₂ - w*h₀
  have hzero := (mul_eq_zero.mp he).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hab) hac)
  rw [hzero,zero_mul,zero_add] at h₁ h₂
  have h1 := (mul_eq_zero.mp h₂).resolve_right hbc
  have h2 := (mul_eq_zero.mp h₁).resolve_right hbc
  fin_cases j <;> assumption
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.three_span {W : Submodule ℝ Space} (hW : Ruling W) {a b c : Label}
    (ha : point a ∈ W) (hb : point b ∈ W) (hc : point c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Submodule.span ℝ (Set.range (![point a,point b,point c] : Fin 3 → Space)) = W := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  · rw [hW.dim,finrank_span_eq_card (triple_independent (hW.skew ha hb hab) (hW.skew ha hc hac) (hW.skew hb hc hbc))]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.perp_of_three {W : Submodule ℝ Space} (hW : Ruling W) {a b c e : Label}
    (ha : point a ∈ W) (hb : point b ∈ W) (hc : point c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : ∀ p ∈ ({a,b,c} : Finset Label), Contacts.evaluate p (Contacts.lift e) = 0) :
    point e ∈ form.orthogonal W := by
  rw [← hW.three_span ha hb hc hab hac hbc]
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    fin_cases i
    · exact (form_point a e).trans (he a (by simp))
    · exact (form_point b e).trans (he b (by simp))
    · exact (form_point c e).trans (he c (by simp))
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul c x _ hx => simp [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.outside {W : Submodule ℝ Space} (hW : Ruling W) (T : Finset Label)
    (ht : ∀ r ∈ T, point r ∈ W) (e : Label) (he : point e ∉ form.orthogonal W)
    (hc : ∀ r ∈ T, Contacts.evaluate r (Contacts.lift e) = 0) : T.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hd,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  apply he (hW.perp_of_three (ht a ha) (ht b hb) (ht c hd) hab hac hbc ?_)
  intro r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> apply hc <;> assumption
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.inside_count {W : Submodule ℝ Space} (hW : Ruling W) (A : Finset Plane)
    (B : Finset Label) (hB : B ⊆ A ×ˢ A) (hperp : ∀ b ∈ B, point b ∈ form.orthogonal W)
    {a b c : Label} (ha : point a ∈ W) (hb : point b ∈ W) (hc : point c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {K : ℕ} (hK : Contacts.ConicCap A K) : B.card ≤ 2*K := by
  apply Contacts.three_contact_bound A B hB hac.symm hbc.symm ?_ ?_ hK
  · intro h
    apply hW.skew ha hb hab
    rw [form_point,Contacts.contact_iff]
    simpa [dist_comm] using h
  · intro e he j hj
    rw [← form_point]
    apply LinearMap.BilinForm.mem_orthogonal_iff.mp (hperp e he)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mass (B : Finset Label) (V : Label → Finset Label) (T : Finset Label) : ℕ :=
  ∑ b ∈ B, (V b ∩ T).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_split (B : Finset Label) (V : Label → Finset Label) {D T : Finset Label} (hD : D ⊆ T) :
    mass B V T = mass B V (T \ D) + mass B V D := by
  classical
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have he : (V b ∩ T) \ (V b ∩ D) = V b ∩ (T \ D) := by ext; simp; tauto
  rw [← he,Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_left hD)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_le (B : Finset Label) (V : Label → Finset Label) (T : Finset Label) (a : ℕ)
    (h : ∀ e ∈ B, (V e ∩ T).card ≤ a) : mass B V T ≤ a*B.card := by
  simpa [mass,Nat.mul_comm] using Finset.sum_le_sum h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.red_cost {W : Submodule ℝ Space} (hW : Ruling W)
    (A : Finset Plane) (B T : Finset Label) (V : Label → Finset Label) (hB : B ⊆ A ×ˢ A)
    (ht : ∀ r ∈ T, point r ∈ W)
    (hc : ∀ b ∈ B, ∀ r ∈ V b, Contacts.evaluate r (Contacts.lift b) = 0)
    {K : ℕ} (hK : Contacts.ConicCap A K) : mass B V T ≤ 2*B.card + 2*K*T.card := by
  classical
  by_cases hs : T.card ≤ 2
  · exact (mass_le B V T 2 (fun _ _ => (Finset.card_le_card Finset.inter_subset_right).trans hs)).trans (by omega)
  obtain ⟨a,b,c,ha,hb,hd,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hs)
  let P := fun e : Label => point e ∈ form.orthogonal W
  let J := B.filter P
  let Y := B.filter fun e => ¬ P e
  have hJ : J.card ≤ 2*K := hW.inside_count A J ((Finset.filter_subset ..).trans hB)
    (fun _ he => (Finset.mem_filter.mp he).2) (ht a ha) (ht b hb) (ht c hd) hab hac hbc hK
  have hY := mass_le Y V T 2 (by
    intro e he
    exact hW.outside _ (fun _ hr => ht _ (Finset.mem_inter.mp hr).2) e (Finset.mem_filter.mp he).2
      (fun _ hr => hc e (Finset.mem_filter.mp he).1 _ (Finset.mem_inter.mp hr).1))
  have hJy := mass_le J V T T.card (fun _ _ => Finset.card_le_card Finset.inter_subset_right)
  have heq : mass B V T = mass J V T + mass Y V T := by
    simpa only [mass,J,Y] using (Finset.sum_filter_add_sum_filter_not B P (fun e => (V e ∩ T).card)).symm
  have h₁ := Nat.mul_le_mul_left T.card hJ
  have h₂ := Nat.mul_le_mul_left 2 (Finset.card_le_card (show Y ⊆ B from Finset.filter_subset ..))
  rw [heq,Nat.mul_comm (2*K)]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shared_improper {g g' : Motion} {D : Finset Label} (h : ∀ r ∈ D, Carries true g r)
    (hn : g' ≠ g) : (carried D true g').card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hne
  obtain ⟨ha₁,ha₂⟩ := mem_carried.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_carried.mp hb
  exact hn ((ha₂.motion hb₂ hne).symm.trans ((h a ha₁).motion (h b hb₁) hne))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem improper_red_cost {R B : Finset Label} {V : Label → Finset Label} {H : ℕ}
    (h : Cutting.Selected R B V H) {D : Finset Label} (hD : D ⊆ R) (hg : H < D.card)
    {g : Motion} (hc : ∀ r ∈ D, Carries true g r) : mass B V D ≤ B.card := by
  apply (mass_le B V D 1 ?_).trans (by simp)
  intro e he
  apply Contacts.isolated_group D (V e ∩ D) e Finset.inter_subset_right
  · intro a ha b hb hn
    exact (hc a (Finset.mem_inter.mp ha).2).matches (hc b (Finset.mem_inter.mp hb).2) hn
  · intro r hr
    have hv := (Finset.mem_inter.mp hr).1
    exact ⟨(Contacts.contact_iff ..).mp (h.contact e he r hv),h.ne e he r hv⟩
  · intro r hr q
    have hv := (Finset.mem_inter.mp hr).1
    cases q with
    | false => exact (Finset.card_le_card (carried_mono hD ..)).trans (h.proper e he r hv)
    | true =>
      apply shared_improper hc
      intro heq
      have hsub : D ⊆ carried R true (motion true e r) := fun x hx => mem_carried.mpr ⟨hD hx,heq ▸ hc x hx⟩
      exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans (h.improper e he r hv))) hg
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Regular (R : Finset Label) (H : ℕ) : Prop :=
  (∀ g, (carried R true g).card ≤ H) ∧
  ∀ (W : Submodule ℝ Space), Ruling W → ∀ T ⊆ R, (∀ r ∈ T, point r ∈ W) → T.card ≤ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Regular.mono {S T : Finset Label} {H : ℕ} (h : Regular T H) (hle : S ⊆ T) : Regular S H :=
  ⟨fun g => (Finset.card_le_card (carried_mono hle true g)).trans (h.1 g),
    fun W hW D hD => h.2 W hW D (hD.trans hle)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem peel {α : Type*} [DecidableEq α] (good : Finset α → Prop) (f : Finset α → ℕ)
    (H u v : ℕ) (S : Finset α)
    (step : ∀ T ⊆ S, ¬good T → ∃ D ⊆ T, H < D.card ∧ f T ≤ f (T \ D) + u + v*D.card) :
    ∃ X ⊆ S, good X ∧ f S ≤ f X + u*(S.card/(H+1)) + v*S.card := by
  classical
  suffices aux : ∀ n, ∀ T ⊆ S, T.card = n →
      ∃ X ⊆ T, good X ∧ f T ≤ f X + u*(T.card/(H+1)) + v*T.card by
    exact aux _ S (Finset.Subset.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT hn
    by_cases hg : good T
    · exact ⟨T,Finset.Subset.refl _,hg,by omega⟩
    obtain ⟨D,hD,hs,hf⟩ := step T hT hg
    let Y := T \ D
    have he : Y.card + D.card = T.card := Finset.card_sdiff_add_card_eq_card hD
    obtain ⟨X,hX,hg',hx⟩ := ih Y.card (by omega) Y (Finset.sdiff_subset.trans hT) rfl
    refine ⟨X,hX.trans Finset.sdiff_subset,hg',?_⟩
    have hd : Y.card+(H+1) ≤ T.card := by omega
    have hq : Y.card/(H+1)+1 ≤ T.card/(H+1) := by
      simpa only [Nat.add_div_right _ (Nat.succ_pos _)] using (show (Y.card+(H+1))/(H+1) ≤ T.card/(H+1) from Nat.div_le_div_right hd)
    have hq' := Nat.mul_le_mul_left u hq
    rw [Nat.mul_add,Nat.mul_one] at hq'
    have hp := congrArg (v*·) he
    rw [Nat.mul_add] at hp
    change f T ≤ f Y + u + v*D.card at hf
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem red_peel {R B : Finset Label} {V : Label → Finset Label} {H : ℕ}
    (h : Cutting.Selected R B V H) (A : Finset Plane) (hB : B ⊆ A ×ˢ A)
    {K : ℕ} (hK : Contacts.ConicCap A K) :
    ∃ X ⊆ R, Regular X H ∧
      mass B V R ≤ mass B V X + 2*B.card*(R.card/(H+1)) + (2*K)*R.card := by
  classical
  apply peel (fun T => Regular T H) (mass B V) H (2*B.card) (2*K) R
  intro T hT hn
  by_cases hi : ∀ g, (carried T true g).card ≤ H
  · have hh : ¬ ∀ W, Ruling W → ∀ D ⊆ T, (∀ r ∈ D, point r ∈ W) → D.card ≤ H :=
      fun hh => hn ⟨hi,hh⟩
    push Not at hh
    obtain ⟨W,hW,D,hD,hw,hs⟩ := hh
    refine ⟨D,hD,hs,?_⟩
    rw [mass_split B V hD]
    have hh := hW.red_cost A B D V hB hw h.contact hK
    omega
  push Not at hi
  obtain ⟨g,hg⟩ := hi
  let D := carried T true g
  have hD : D ⊆ T := fun _ hh => (mem_carried.mp hh).1
  refine ⟨D,hD,hg,?_⟩
  rw [mass_split B V hD]
  have hh := improper_red_cost h (hD.trans hT) hg (fun _ hh => (mem_carried.mp hh).2)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proper_of_two {g : Motion} {a b r : Label} (ha : Carries true g a) (hb : Carries true g b)
    (hab : a ≠ b) (hr : ¬ Carries true g r) (hra : Match a r) (hrb : Match b r) :
    Carries false (motion false a b) r := by
  classical
  have hmatch := ha.matches hb hab
  have hs : Congruent {a,b,r} := by
    intro i hi j hj hij
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (hij rfl).elim | assumption | exact hmatch.symm | exact hra.symm | exact hrb.symm
  obtain ⟨q,f,hf⟩ := Contacts.common_motion hs a (by simp)
  have h₁ := hf a (by simp)
  have h₂ := hf b (by simp)
  have h₃ := hf r (by simp)
  have he := h₁.motion h₂ hab
  cases q
  · rwa [he]
  · have heq := he.symm.trans (ha.motion hb hab)
    exact (hr (heq ▸ h₃)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proper_pair_unique {R B : Finset Label} {V : Label → Finset Label} {H : ℕ}
    (h : Cutting.Selected R B V H) {g : Motion} {a b r s : Label}
    (ha : a ∈ B) (hb : b ∈ B) (hag : Carries true g a) (hbg : Carries true g b)
    (hn : a ≠ b) (hrg : ¬ Carries true g r) (hsg : ¬ Carries true g s)
    (har : r ∈ V a) (hbr : r ∈ V b) (has' : s ∈ V a) (hbs : s ∈ V b) : r = s := by
  have hm (e : Label) (he : e ∈ B) (x : Label) (hx : x ∈ V e) : Match e x :=
    Contacts.match_of_contact ((Contacts.contact_iff ..).mp (h.contact e he x hx)) (h.ne e he x hx)
  have hr := proper_of_two hag hbg hn hrg (hm a ha r har) (hm b hb r hbr)
  have hs := proper_of_two hag hbg hn hsg (hm a ha s has') (hm b hb s hbs)
  have hga := ((hag.matches hbg hn).carried_by false).1
  have heq := hga.motion hr (h.ne a ha r har)
  have hc := h.proper a ha r har
  rw [heq] at hc
  exact Finset.card_le_one.mp hc r (mem_carried.mpr ⟨h.sub a ha har,hr⟩)
    s (mem_carried.mpr ⟨h.sub a ha has',hs⟩)
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_count {α β : Type*} (R : Finset α) (B : Finset β) (F : α → Finset β)
    (hs : ∀ r ∈ R, F r ⊆ B)
    (hu : ∀ r ∈ R, ∀ s ∈ R, ∀ a ∈ F r, ∀ b ∈ F r, a ≠ b → a ∈ F s → b ∈ F s → r = s)
    (m : ℕ) (hm : R.card ≤ m^2) : ∑ r ∈ R, (F r).card ≤ R.card + m*B.card := by
  classical
  let I := ∑ r ∈ R, (F r).card
  have hd : (R : Set α).PairwiseDisjoint (fun r => (F r).offDiag) := by
    intro r hr s hs' hne
    apply Finset.disjoint_left.mpr
    intro p hpr hps
    obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hpr
    obtain ⟨ha',hb',_⟩ := Finset.mem_offDiag.mp hps
    exact hne (hu r hr s hs' _ ha _ hb hn ha' hb')
  have hsub : R.biUnion (fun r => (F r).offDiag) ⊆ B ×ˢ B := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨hs r hr ha,hs r hr hb⟩
  have hp := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd,Finset.card_product] at hp
  have hn (r : α) : (F r).card^2 = (F r).offDiag.card + (F r).card := by
    rw [Finset.offDiag_card,pow_two]
    have h' : (F r).card ≤ (F r).card*(F r).card := Nat.le_mul_self _
    omega
  have hsum : (∑ r ∈ R, (F r).card^2) ≤ B.card^2 + I := by
    simp_rw [hn]
    rw [Finset.sum_add_distrib,pow_two]
    exact Nat.add_le_add_right hp _
  have hCS : I^2 ≤ R.card*(B.card^2+I) :=
    (sq_sum_le_card_mul_sum_sq (s := R) (f := fun r => (F r).card)).trans (Nat.mul_le_mul_left _ hsum)
  by_contra! h
  change R.card+m*B.card < I at h
  have hI : m*B.card ≤ I := by omega
  have hpos : 0 < I := by omega
  have hh : R.card*B.card^2 ≤ (m*B.card)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hm
  have hbad : R.card*(B.card^2+I) < I^2 := calc
    _ ≤ (m*B.card)^2+R.card*I := by rw [Nat.mul_add]; omega
    _ ≤ (m*B.card)*I+R.card*I := Nat.add_le_add_right (by rw [pow_two]; exact Nat.mul_le_mul_left _ hI) _
    _ = (R.card+m*B.card)*I := by ring
    _ < I^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right h hpos
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_columns (B : Finset Label) (V : Label → Finset Label) (T : Finset Label) :
    mass B V T = ∑ r ∈ T, (Overlap.column B V r).card := by
  classical
  unfold mass
  calc
    _ = ∑ b ∈ B, ∑ r ∈ T, if r ∈ V b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_boole]
      congr 1
      ext r
      simp [and_comm]
    _ = ∑ r ∈ T, ∑ b ∈ B, if r ∈ V b then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext e
      exact Finset.mem_filter.trans Overlap.mem_column.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem improper_blue_cost {R B : Finset Label} {V : Label → Finset Label} {H m : ℕ}
    (h : Cutting.Selected R B V H) {D : Finset Label} (hD : D ⊆ B) {g : Motion}
    (hc : ∀ b ∈ D, Carries true g b) (hm : R.card ≤ m^2) (hR : Regular R H) :
    mass D V R ≤ R.card + (m+H)*D.card := by
  classical
  let J := carried R true g
  let T := R \ J
  have hJ : J ⊆ R := fun _ hr => (mem_carried.mp hr).1
  have h₁ := mass_le D V J H fun _ _ => (Finset.card_le_card Finset.inter_subset_right).trans (hR.1 g)
  have h₂ : mass D V T ≤ T.card+m*D.card := by
    rw [mass_columns]
    apply pair_count T D (Overlap.column D V)
      (fun _ _ _ hb => (Overlap.mem_column.mp hb).1) ?_ m ((Finset.card_le_card Finset.sdiff_subset).trans hm)
    intro r hr s hs a har b hbr hn has' hbs
    have hra := Overlap.mem_column.mp har
    have hrb := Overlap.mem_column.mp hbr
    have hneg (x : Label) (hx : x ∈ T) : ¬ Carries true g x := fun hg =>
      (Finset.mem_sdiff.mp hx).2 (mem_carried.mpr ⟨(Finset.mem_sdiff.mp hx).1,hg⟩)
    exact (proper_pair_unique h (hD hra.1) (hD hrb.1) (hc a hra.1) (hc b hrb.1) hn
      (hneg r hr) (hneg s hs) hra.2 hrb.2 (Overlap.mem_column.mp has').2 (Overlap.mem_column.mp hbs).2)
  have ht : T.card ≤ R.card := Finset.card_le_card Finset.sdiff_subset
  rw [mass_split D V hJ,Nat.add_mul]
  change mass D V T + mass D V J ≤ _
  omega
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ruling.blue_cost {W : Submodule ℝ Space} (hW : Ruling W)
    {R B : Finset Label} {V : Label → Finset Label} {H : ℕ} (h : Cutting.Selected R B V H)
    {D : Finset Label} (hD : D ⊆ B) (hw : ∀ b ∈ D, point b ∈ W) (hR : Regular R H) :
    mass D V R ≤ 2*R.card + H*D.card := by
  classical
  let J := R.filter fun r => point r ∈ form.orthogonal W
  let T := R \ J
  have hJ : J ⊆ R := Finset.filter_subset ..
  have hsize : J.card ≤ H := hR.2 _ hW.perp J hJ (fun _ hr => (Finset.mem_filter.mp hr).2)
  have h₁ := mass_le D V J H (fun _ _ => (Finset.card_le_card Finset.inter_subset_right).trans hsize)
  have h₂ : mass D V T ≤ 2*R.card := by
    rw [mass_columns]
    calc
      _ ≤ ∑ _r ∈ T, 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have hn : point r ∉ form.orthogonal W := fun hh =>
          (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,hh⟩)
        apply hW.outside _ (fun _ hb => hw _ (Overlap.mem_column.mp hb).1) r hn
        intro b hb
        obtain ⟨hd,hv⟩ := Overlap.mem_column.mp hb
        rw [← form_point,form_symm,form_point]
        exact h.contact b (hD hd) r hv
      _ ≤ 2*R.card := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 (Finset.card_le_card (show T ⊆ R from Finset.sdiff_subset))
  rw [mass_split D V hJ]
  exact Nat.add_le_add h₂ h₁
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_blue_split (T : Finset Label) (V : Label → Finset Label) {D B : Finset Label} (hD : D ⊆ B) :
    mass B V T = mass (B \ D) V T + mass D V T := by
  classical
  exact (Finset.sum_sdiff hD).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blue_peel {R B : Finset Label} {V : Label → Finset Label} {H m : ℕ}
    (h : Cutting.Selected R B V H) (hm : R.card ≤ m^2) (hR : Regular R H) :
    ∃ Y ⊆ B, Regular Y H ∧
      mass B V R ≤ mass Y V R + 2*R.card*(B.card/(H+1)) + (m+H)*B.card := by
  classical
  apply peel (fun T => Regular T H) (fun T => mass T V R) H (2*R.card) (m+H) B
  intro T hT hn
  by_cases hi : ∀ g, (carried T true g).card ≤ H
  · have hh : ¬ ∀ W, Ruling W → ∀ D ⊆ T, (∀ b ∈ D, point b ∈ W) → D.card ≤ H :=
      fun hh => hn ⟨hi,hh⟩
    push Not at hh
    obtain ⟨W,hW,D,hD,hw,hs⟩ := hh
    refine ⟨D,hD,hs,?_⟩
    rw [mass_blue_split R V hD]
    have hh := hW.blue_cost h (hD.trans hT) hw hR
    rw [Nat.add_mul]
    omega
  push Not at hi
  obtain ⟨g,hg⟩ := hi
  let D := carried T true g
  have hD : D ⊆ T := fun _ hh => (mem_carried.mp hh).1
  refine ⟨D,hD,hg,?_⟩
  rw [mass_blue_split R V hD]
  have hh := improper_blue_cost h (hD.trans hT) (fun _ hh => (mem_carried.mp hh).2) hm hR
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Balanced (C : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (R B : Finset Label) (V : Label → Finset Label),
    R.card ≤ m^2 → B.card ≤ m^2 → Regular R m → Regular B m →
    Cutting.Selected R B V m → mass B V R ≤ C*m^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem batches {α : Type*} [DecidableEq α] (f : Finset α → ℕ) (B : Finset α)
    (l w : ℕ) (hl : 0 < l)
    (small : ∀ D ⊆ B, D.card ≤ l → f D ≤ w*l)
    (split : ∀ T ⊆ B, ∀ D ⊆ T, f T = f (T \ D) + f D) : f B ≤ w*B.card+w*l := by
  classical
  suffices aux : ∀ n, ∀ T ⊆ B, T.card = n → f T ≤ w*T.card+w*l by
    exact aux _ B (Finset.Subset.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT hn
    by_cases hs : T.card ≤ l
    · have hh := small T hT hs
      omega
    obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq (show l ≤ T.card by omega)
    have he := Finset.card_sdiff_add_card_eq_card hD
    have hy := ih (T \ D).card (by omega) (T \ D) (Finset.sdiff_subset.trans hT) rfl
    have hx := small D (hD.trans hT) hd.le
    rw [split T hT D hD,← he,Nat.mul_add,hd]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_batches {C m : ℕ} (hc : Balanced C) (hm : 0 < m) {R B : Finset Label}
    {V : Label → Finset Label} (h : Cutting.Selected R B V m) (hs : R.card ≤ m^2)
    (hR : Regular R m) (hB : Regular B m) :
    mass B V R ≤ (C*m)*B.card+C*m^3 := by
  have he : (C*m)*m^2 = C*m^3 := by ring
  rw [← he]
  apply batches (fun T => mass T V R) B (m^2) (C*m) (by positivity)
  · intro D hD hd
    rw [he]
    exact hc m hm R D V hs hd hR (hB.mono hD)
      (h.restrict (Finset.Subset.refl _) hD (fun _ _ => Finset.Subset.refl _) (fun b hb => h.sub b (hD hb)))
  · intro T _ D hD
    exact mass_blue_split R V hD
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_red_of_balanced {C m K : ℕ} (hc : Balanced C) (hm : 0 < m)
    (A : Finset Plane) {R B : Finset Label} {V : Label → Finset Label} (hB : B ⊆ A ×ˢ A)
    (h : Cutting.Selected R B V m) (hs : R.card ≤ m^2) (hK : Contacts.ConicCap A K) :
    ∑ b ∈ B, (V b).card ≤ (C+6)*m*B.card+C*m^3+2*K*R.card := by
  classical
  obtain ⟨X,hX,hr,hred⟩ := red_peel h A hB hK
  let F := fun b => V b ∩ X
  have hF : Cutting.Selected X B F m := h.restrict hX (Finset.Subset.refl _)
    (fun _ _ => Finset.inter_subset_left) (fun _ _ => Finset.inter_subset_right)
  have hx : X.card ≤ m^2 := (Finset.card_le_card hX).trans hs
  obtain ⟨Y,hY,hb,hblue⟩ := blue_peel hF hx hr
  have hF' := hF.restrict (Finset.Subset.refl _) hY (fun _ _ => Finset.Subset.refl _)
    (fun b hh => hF.sub b (hY hh))
  have hbatch := balanced_batches hc hm hF' hx hr hb
  have hsum : (∑ b ∈ B, (V b).card) = mass B V R := by
    exact Finset.sum_congr rfl (fun b hh => by rw [Finset.inter_eq_left.mpr (h.sub b hh)])
  have hmass : mass B F X = mass B V X := by simp [mass,F,Finset.inter_assoc]
  have hsq : m^2 ≤ m*(m+1) := by nlinarith
  have hq : R.card/(m+1) ≤ m := by
    apply (Nat.div_le_div_right (hs.trans hsq)).trans
    rw [Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have hqr := Nat.mul_le_mul_left (2*B.card) hq
  have hqb : X.card*(B.card/(m+1)) ≤ m*B.card := calc
    _ ≤ (m*(m+1))*(B.card/(m+1)) := Nat.mul_le_mul_right _ (hx.trans hsq)
    _ ≤ m*B.card := by
      rw [Nat.mul_assoc,Nat.mul_comm (m+1)]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hqb' := Nat.mul_le_mul_left 2 hqb
  have hym := Nat.mul_le_mul_left (C*m) (Finset.card_le_card hY)
  rw [← Nat.mul_assoc] at hqb'
  rw [hmass] at hblue
  rw [hsum]
  calc
    _ ≤ (C*m)*B.card+C*m^3+(2*m)*B.card+(m+m)*B.card+
          (2*B.card)*m+2*K*R.card := by
      rw [Nat.mul_assoc 2 m B.card]
      omega
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isolation_of_balanced {C m K k : ℕ} (hc : Balanced C) (hm : 0 < m) (hk : 0 < k)
    (A : Finset Plane) (R B : Finset Label) (V : Label → Finset Label) (hB : B ⊆ A ×ˢ A)
    (hs : R.card/k ≤ m^2) (h : Cutting.Selected R B V m) (hK : Contacts.ConicCap A K) :
    ∑ b ∈ B, (V b).card ≤
      (2*(max 1 m+1)+(C+6)*m)*B.card+
      (2*(94*k+1))^121*(2*(K+1)*R.card+(C*m^3+2*K*(R.card/k))) := by
  apply Cutting.isolation_of_small_red A R B hB V hk h hK
  intro T _ hT Y hY F hF
  have hh := small_red_of_balanced hc hm A (hY.trans hB) hF (hT.trans hs) hK
  have hmul := Nat.mul_le_mul_left (2*K) hT
  omega
end Diameter100.Klein
namespace Diameter100.Klein
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_incidence {R B : Finset Label} {V : Label → Finset Label} {H : ℕ}
    (h : Cutting.Selected R B V H) :
    ∑ b ∈ B, (V b).card ≤
      ∑ g ∈ motionList (R ∪ B) false 2, (carried (R ∪ B) false g).card := by
  classical
  let S := R ∪ B
  let I := motionList S false 2
  have inject (b : Label) (hb : b ∈ B) : Set.InjOn (motion false b) (V b) := by
    intro r hr s hs he
    have hm (x : Label) (hx : x ∈ V b) : Match b x :=
      Contacts.match_of_contact ((Contacts.contact_iff ..).mp (h.contact b hb x hx)) (h.ne b hb x hx)
    have hs' := ((hm s hs).carried_by false).2
    rw [← he] at hs'
    exact Finset.card_le_one.mp (h.proper b hb r hr) _ (mem_carried.mpr ⟨h.sub b hb hr,((hm r hr).carried_by false).2⟩)
      _ (mem_carried.mpr ⟨h.sub b hb hs,hs'⟩)
  calc
    _ ≤ ∑ b ∈ B, ∑ g ∈ I, if b ∈ carried S false g then 1 else 0 := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.sum_boole,← Finset.card_image_of_injOn (inject b hb)]
      apply Finset.card_le_card
      intro g hg
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hg
      have hm := Contacts.match_of_contact ((Contacts.contact_iff ..).mp (h.contact b hb r hr)) (h.ne b hb r hr)
      obtain ⟨ha,hb'⟩ := hm.carried_by false
      have ha' := (mem_carried (S := S)).mpr ⟨Finset.mem_union_right _ hb,ha⟩
      have hb'' := (mem_carried (S := S)).mpr ⟨Finset.mem_union_left _ (h.sub b hb hr),hb'⟩
      have hc : 2 ≤ (carried S false (motion false b r)).card := Finset.one_lt_card.mpr ⟨_,ha',_,hb'',h.ne b hb r hr⟩
      exact Finset.mem_filter.mpr ⟨(mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr (by exact_mod_cast hc),ha'⟩
    _ = ∑ g ∈ I, ∑ b ∈ B, if b ∈ carried S false g then 1 else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro g _
      rw [Finset.sum_boole,Nat.cast_id]
      exact Finset.card_le_card fun _ hb => (Finset.mem_filter.mp hb).2
end Diameter100.Klein
namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_groups {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (f : α → β)
    (k : ℕ) (hk : 0 < k) : ∃ G : Finset (Finset α),
    (∀ U ∈ G, U ⊆ S ∧ U.card = k ∧ ∃ i, ∀ u ∈ U, f u = i) ∧
    (G : Set (Finset α)).PairwiseDisjoint id ∧
    ∀ i, ((S \ G.biUnion id).filter (fun u => f u = i)).card < k := by
  classical
  by_cases all : ∀ i, (S.filter fun u => f u = i).card < k
  · exact ⟨∅,by simp,by simp,by simpa using all⟩
  push Not at all
  obtain ⟨i,hi⟩ := all
  obtain ⟨D,hD,hkD⟩ := Finset.exists_subset_card_eq hi
  have hDS : D ⊆ S := hD.trans (Finset.filter_subset ..)
  have aux := Finset.card_sdiff_add_card_eq_card hDS
  have hlt : (S \ D).card < S.card := by omega
  obtain ⟨G,hG,hdis,hrest⟩ := fiber_groups (S \ D) f k hk
  have hsep (T : Finset α) (hT : T ∈ G) : Disjoint D T := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    exact (Finset.mem_sdiff.mp ((hG T hT).1 hu')).2 hu
  have hn : D ∉ G := by
    intro hh
    have hem := disjoint_self.mp (hsep D hh)
    have : D.card = 0 := Finset.card_eq_zero.mpr hem
    omega
  refine ⟨insert D G,?_,?_,?_⟩
  · intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hu
    · exact ⟨hDS,hkD,i,fun u h => (Finset.mem_filter.mp (hD h)).2⟩
    exact ⟨(hG U hu).1.trans Finset.sdiff_subset,(hG U hu).2⟩
  · intro U hU T hT hne
    rcases Finset.mem_insert.mp hU with rfl | hu <;> rcases Finset.mem_insert.mp hT with rfl | ht
    · exact (hne rfl).elim
    · exact hsep T ht
    · exact (hsep U hu).symm
    · exact hdis hu ht hne
  · intro j
    have he : S \ (insert D G).biUnion id = (S \ D) \ G.biUnion id := by
      rw [Finset.biUnion_insert]
      ext u
      simp only [id_eq,Finset.mem_sdiff,Finset.mem_union]
      tauto
    rw [he]
    exact hrest j
termination_by S.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_population {α β : Type*} [DecidableEq α] (S : Finset α) (f : α → β)
    (J : Finset β) (hj : ∀ x ∈ S, f x ∈ J) (k : ℕ) (hk : 0 < k) :
    ∃ G : Finset (Finset α), (∀ U ∈ G, U ⊆ S ∧ U.card = k ∧ ∃ i, ∀ u ∈ U, f u = i) ∧
    (G : Set (Finset α)).PairwiseDisjoint id ∧ S.card ≤ (G.biUnion id).card + J.card*k := by
  classical
  obtain ⟨G,hG,hd,hr⟩ := fiber_groups S f k hk
  refine ⟨G,hG,hd,?_⟩
  let T := S \ G.biUnion id
  have hsub : G.biUnion id ⊆ S := Finset.biUnion_subset.mpr fun U hu => (hG U hu).1
  have he : T.card+(G.biUnion id).card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  have hh : T.card ≤ J.card*k := calc
    _ = ∑ j ∈ J, (T.filter fun x => f x = j).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => hj x (Finset.mem_sdiff.mp hx).1)
    _ ≤ ∑ _j ∈ J, k := Finset.sum_le_sum fun j _ => (hr j).le
    _ = _ := by simp
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shell (c x : Plane) (r : ℝ) := ⌊dist c x / r⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shell_spec {c x : Plane} {r : ℝ} (hr : 0 < r) :
    (shell c x r : ℝ)*r ≤ dist c x ∧ dist c x ≤ (shell c x r : ℝ)*r+r := by
  refine ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg dist_nonneg hr.le)),?_⟩
  have h := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (dist c x / r))
  simpa [shell,add_mul] using h.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shells (A X : Finset Plane) (hx : X ⊆ A) {c : Plane} (hc : c ∈ A) {r : ℝ}
    (hr : 1 ≤ r) (k : ℕ) (hk : 0 < k) :
    ∃ G : Finset (Finset Plane),
      (∀ U ∈ G, U ⊆ A \ X ∧ U.card = k ∧ ∃ b : ℝ, ∀ u ∈ U, b ≤ dist c u ∧ dist c u ≤ b+r) ∧
      (G : Set (Finset Plane)).PairwiseDisjoint id ∧
      A.card ≤ X.card+(G.biUnion id).card+(⌊D A/r⌋₊+1)*k := by
  classical
  have hp : 0 < r := by linarith
  let J := Finset.range (⌊D A/r⌋₊+1)
  have hJ (x : Plane) (hx' : x ∈ A \ X) : shell c x r ∈ J := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le (Nat.floor_mono ?_)
    exact div_le_div_of_nonneg_right (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hc (Finset.mem_sdiff.mp hx').1) hp.le
  obtain ⟨G,hG,hd,hpop⟩ := grouped_population (A \ X) (fun x => shell c x r) J hJ k hk
  refine ⟨G,?_,hd,?_⟩
  · intro U hU
    obtain ⟨hu,hk',i,hi⟩ := hG U hU
    refine ⟨hu,hk',(i:ℝ)*r,fun u hh => ?_⟩
    simpa only [← hi u hh] using (shell_spec (c := c) (x := u) hp)
  · have he := Finset.card_sdiff_add_card_eq_card hx
    simp only [J,Finset.card_range] at hpop
    omega
end Diameter100.Annular
namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def neighbors (R : Finset Label) (b : Label) : Finset Label :=
  R.filter fun r => Contacts.evaluate r (Contacts.lift b) = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_neighbors {R : Finset Label} {b r : Label} : r ∈ neighbors R b ↔
    r ∈ R ∧ dist b.1 r.1 = dist b.2 r.2 := by
  simp only [neighbors,Finset.mem_filter,Contacts.contact_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision_contacts (X U : Finset Plane) :
    (collisions (X ×ˢ U) crossLength).card =
      ∑ b ∈ U ×ˢ U, (neighbors (X ×ˢ X) b).card := by
  classical
  rw [← Finset.card_sigma]
  let i := fun p : Label × Label => (⟨(p.1.2,p.2.2),(p.1.1,p.2.1)⟩ : Σ _ : Label, Label)
  let j := fun z : (Σ _ : Label, Label) => ((z.2.1,z.1.1),(z.2.2,z.1.2))
  apply Finset.card_nbij' i j
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
    exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hb,hd⟩,
      mem_neighbors.mpr ⟨Finset.mem_product.mpr ⟨ha,hc⟩,by simpa [i,dist_comm,crossLength] using he⟩⟩
  · intro z hz
    obtain ⟨hu,hx⟩ := Finset.mem_sigma.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hu
    obtain ⟨hp,he⟩ := mem_neighbors.mp hx
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc,ha⟩,Finset.mem_product.mpr ⟨hd,hb⟩⟩,
      by simpa [j,crossLength,dist_comm] using he⟩
  · intro p _
    rfl
  · intro z _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square_disjoint {G : Finset (Finset Plane)} (hd : (G : Set (Finset Plane)).PairwiseDisjoint id) :
    (G : Set (Finset Plane)).PairwiseDisjoint (fun U => U ×ˢ U) := by
  intro U hU T hT hne
  apply Finset.disjoint_left.mpr
  intro p hu ht
  exact Finset.disjoint_left.mp (hd hU hT hne) (Finset.mem_product.mp hu).1 (Finset.mem_product.mp ht).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_contacts (A X : Finset Plane) (hs : Separated A) (hx : X ⊆ A)
    {c : Plane} (hc : c ∈ A) {r : ℝ} (hr : 1 ≤ r) (hin : ∀ x ∈ X, dist x c ≤ 2*r)
    (k : ℕ) (hk : 0 < k) : ∃ B : Finset Label,
      B ⊆ (A \ X) ×ˢ (A \ X) ∧
      k*A.card ≤ k*X.card+B.card+k*((⌊D A/r⌋₊+1)*k) ∧ B.card ≤ k*A.card ∧
      (X.card : ℝ)^2*B.card ≤ 6*r*(∑ b ∈ B, ((neighbors (X ×ˢ X) b).card : ℝ)) := by
  classical
  obtain ⟨G,hG,hd,hpop⟩ := shells A X hx hc hr k hk
  let B := G.biUnion fun U => U ×ˢ U
  let Y := G.biUnion id
  have hY : Y ⊆ A := Finset.biUnion_subset.mpr fun U hU => (hG U hU).1.trans Finset.sdiff_subset
  have hcard : B.card = k*Y.card := by
    rw [Finset.card_biUnion (square_disjoint hd),Finset.card_biUnion hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    rw [Finset.card_product,(hG U hU).2.1]
    simp [(hG U hU).2.1]
  have h₁ := Nat.mul_le_mul_left k hpop
  rw [Nat.mul_add,Nat.mul_add,← hcard] at h₁
  refine ⟨B,Finset.biUnion_subset.mpr (fun U hU => Finset.product_subset_product (hG U hU).1 (hG U hU).1),
    h₁,hcard.trans_le (Nat.mul_le_mul_left k (Finset.card_le_card hY)),?_⟩
  have he (U : Finset Plane) (hU : U ∈ G) :
      (X.card : ℝ)^2*(U ×ˢ U).card ≤ 6*r*∑ b ∈ U ×ˢ U, ((neighbors (X ×ˢ X) b).card : ℝ) := by
    obtain ⟨hu,_,b,hb⟩ := hG U hU
    have h := annulus_contacts hs hx (hu.trans Finset.sdiff_subset) hr hin hb
    rw [collision_contacts,Nat.cast_sum] at h
    rw [Finset.card_product,Nat.cast_mul]
    convert h using 1; ring
  change (X.card : ℝ)^2 * (G.biUnion _).card ≤ 6*r*∑ b ∈ G.biUnion _, _
  rw [Finset.card_biUnion (square_disjoint hd),Nat.cast_sum,Finset.mul_sum,Finset.sum_biUnion (square_disjoint hd),Finset.mul_sum]
  exact Finset.sum_le_sum he
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev sameLength (a b : Label) := dist a.1 b.1 = dist a.2 b.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compatible_neighbors {R V : Finset Label} {e a : Label} (hsub : V ⊆ R) (ha : a ∈ V)
    (hm : ∀ r ∈ V, Match e r) {H : ℕ} (hcap : ∀ r ∈ V, ∀ q, (carried R q (motion q e r)).card ≤ H) :
    (V.filter (sameLength a)).card ≤ 2*H := by
  classical
  have hm' := hm a ha
  have hn : e ≠ a := fun h => hm'.1 (congrArg Prod.fst h)
  have h₁ := hm'.carried_by false
  have h₂ := hm'.carried_by true
  have hle : V.filter (sameLength a) ⊆ carried R false (motion false e a) ∪ carried R true (motion true e a) := by
    intro x hx
    obtain ⟨hv,hh⟩ := Finset.mem_filter.mp hx
    by_cases hi : Carries true (motion true e a) x
    · exact Finset.mem_union_right _ (mem_carried.mpr ⟨hsub hv,hi⟩)
    have hax : a ≠ x := fun he => hi (he ▸ h₂.2)
    have hp := Klein.proper_of_two h₂.1 h₂.2 hn hi (hm x hv) (Contacts.match_of_contact hh hax)
    exact Finset.mem_union_left _ (mem_carried.mpr ⟨hsub hv,hp⟩)
  have h := (Finset.card_le_card hle).trans (Finset.card_union_le ..)
  have hf := hcap a ha false
  have hi := hcap a ha true
  omega
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Tag := Bool × Motion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rich (R : Finset Label) (H : ℕ) : Finset Tag := by
  classical exact Finset.univ.biUnion fun q : Bool => (motionList R q (H+1)).image fun g => (q,g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_rich {R : Finset Label} {H : ℕ} (hH : 0 < H) (t : Tag) :
    t ∈ rich R H ↔ H < (carried R t.1 t.2).card := by
  classical
  obtain ⟨q,g⟩ := t
  have ht : (2:ℝ) ≤ (H:ℝ)+1 := by exact_mod_cast (by omega : 2 ≤ H+1)
  simp only [rich,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,hg,rfl,rfl⟩
    have h := (mem_motionList ht).mp hg
    exact_mod_cast (show H+1 ≤ _ from by exact_mod_cast h)
  · intro hg
    refine ⟨q,g,(mem_motionList ht).mpr ?_,rfl,rfl⟩
    exact_mod_cast hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def low (R : Finset Label) (H : ℕ) (e : Label) := by
  classical exact (neighbors R e).filter fun r => ∀ q, (carried R q (motion q e r)).card ≤ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def high (R : Finset Label) (H : ℕ) (e : Label) := neighbors R e \ low R H e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem low_high (R : Finset Label) (H : ℕ) (e : Label) :
    (neighbors R e).card = (high R H e).card+(low R H e).card :=
  (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem high_witness {R : Finset Label} {H : ℕ} (hH : 0 < H) {e r : Label}
    (hr : r ∈ high R H e) (hn : e ≠ r) : ∃ t ∈ rich R H, Carries t.1 t.2 e ∧ r ∈ carried R t.1 t.2 := by
  classical
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hm,hd⟩ := mem_neighbors.mp hin
  have hh : ¬ ∀ q, (carried R q (motion q e r)).card ≤ H := fun h => hout (Finset.mem_filter.mpr ⟨hin,h⟩)
  push Not at hh
  obtain ⟨q,hq⟩ := hh
  obtain ⟨he,hr'⟩ := (Contacts.match_of_contact hd hn).carried_by q
  exact ⟨(q,motion q e r),(mem_rich hH _).mpr hq,he,mem_carried.mpr ⟨hm,hr'⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_charge (R B : Finset Label) (H : ℕ) (hH : 0 < H) (hn : Disjoint B R) :
    ∑ e ∈ B, (high R H e).card ≤
      ∑ t ∈ rich R H, (carried R t.1 t.2).card*(carried B t.1 t.2).card := by
  classical
  let I := rich R H
  let w := fun (e : Label) (t : Tag) => if Carries t.1 t.2 e then (carried R t.1 t.2).card else 0
  calc
    _ ≤ ∑ e ∈ B, ∑ t ∈ I, w e t := by
      apply Finset.sum_le_sum
      intro e he
      let F := fun t : Tag => if Carries t.1 t.2 e then carried R t.1 t.2 else ∅
      have hsub : high R H e ⊆ I.biUnion F := by
        intro r hr
        have hR := (mem_neighbors.mp (Finset.mem_sdiff.mp hr).1).1
        obtain ⟨t,ht,hc,hc'⟩ := high_witness hH hr (fun hh => Finset.disjoint_left.mp hn he (hh ▸ hR))
        exact Finset.mem_biUnion.mpr ⟨t,ht,by simpa [F,hc] using hc'⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl (by
        intro t _
        by_cases h : Carries t.1 t.2 e <;> simp [F,w,h]))
    _ = ∑ t ∈ I, ∑ e ∈ B, w e t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp [w,← Finset.sum_filter,carried,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def linearPart (t : Tag) : Bool × Circle := (t.1,t.2.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_part_sum (R : Finset Label) (I : Finset Tag) (p : Bool × Circle)
    (h : ∀ t ∈ I, linearPart t = p) : ∑ t ∈ I, (carried R t.1 t.2).card ≤ R.card := by
  classical
  have hd : (I : Set Tag).PairwiseDisjoint (fun t => carried R t.1 t.2) := by
    intro t ht u hu hn
    obtain ⟨q,g⟩ := t
    obtain ⟨q',g'⟩ := u
    have he := (h (q,g) ht).trans (h (q',g') hu).symm
    change (q,g.1) = (q',g'.1) at he
    obtain ⟨rfl,hw⟩ := Prod.mk.inj he
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact hn (congrArg (fun x => (q,x)) (MotionIncidence.equal_of_common (mem_carried.mp hr).2 (mem_carried.mp hr').2 hw))
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ _ hr => (mem_carried.mp hr).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_part_charge (R : Finset Label) (I : Finset Tag) :
    ∑ t ∈ I, (carried R t.1 t.2).card ≤ (I.image linearPart).card*R.card := by
  classical
  let P := I.image linearPart
  have hm : ∀ t ∈ I, linearPart t ∈ P := fun _ ht => Finset.mem_image_of_mem _ ht
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _p ∈ P, R.card := Finset.sum_le_sum fun p _ => fixed_part_sum R _ p (fun _ ht => (Finset.mem_filter.mp ht).2)
    _ = _ := by simp [P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem high_charge_bounds (A X B : Finset Plane) (blue : Finset Label) (hB : blue ⊆ A ×ˢ B)
    (H : ℕ) (hH : 0 < H) (hn : Disjoint blue (X ×ˢ X)) :
    let R := X ×ˢ X
    let I := rich R H
    let e := ∑ b ∈ blue, (high R H b).card
    e ≤ I.card*X.card*A.card ∧ e ≤ (I.image linearPart).card*X.card^2*A.card ∧
      e ≤ (∑ t ∈ I, (carried R t.1 t.2).card)*A.card := by
  classical
  dsimp only
  let R := X ×ˢ X
  let I := rich R H
  have hh := rich_charge R blue H hH hn
  have hb (t : Tag) : (carried blue t.1 t.2).card ≤ A.card :=
    (carried_card hB ..).trans (min_le_left ..)
  have hr (t : Tag) : (carried R t.1 t.2).card ≤ X.card :=
    (carried_card (Finset.Subset.refl (X ×ˢ X)) ..).trans (min_le_left ..)
  have h0 : ∑ b ∈ blue, (high R H b).card ≤ (∑ t ∈ I, (carried R t.1 t.2).card)*A.card := by
    rw [Finset.sum_mul]
    exact hh.trans (Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hb t))
  constructor
  · apply h0.trans (Nat.mul_le_mul_right _ ?_)
    simpa using Finset.sum_le_sum (s := I) (fun t _ => hr t)
  refine ⟨?_,h0⟩
  apply h0.trans (Nat.mul_le_mul_right _ ?_)
  simpa [R,pow_two] using linear_part_charge R I
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_of_low_charge (A X B : Finset Plane) (blue : Finset Label) (hblue : blue ⊆ A ×ˢ B)
    (hn : Disjoint blue (X ×ˢ X))
    (r H : ℕ) (hr : 0 < r) (hH : 0 < H)
    (hcnt : X.card^2*blue.card ≤ (6*r)*∑ b ∈ blue, (neighbors (X ×ˢ X) b).card)
    (hl' : (12*r)*(∑ b ∈ blue, (low (X ×ˢ X) H b).card) ≤ X.card^2*blue.card)
    (hpop : 192*r*A.card ≤ blue.card) (hA : 0 < A.card) (hX : 0 < X.card) :
    16*X.card ≤ (rich (X ×ˢ X) H).card ∧ 16 ≤ ((rich (X ×ˢ X) H).image linearPart).card ∧
    16*X.card^2 ≤ ∑ t ∈ rich (X ×ˢ X) H, (carried (X ×ˢ X) t.1 t.2).card := by
  classical
  let R := X ×ˢ X
  let L := ∑ b ∈ blue, (low R H b).card
  let U := ∑ b ∈ blue, (high R H b).card
  have hsplit : (∑ b ∈ blue, (neighbors R b).card) = U+L := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => low_high R H b)
  change (12*r)*L ≤ X.card^2*blue.card at hl'
  change X.card^2*blue.card ≤ 6*r*(∑ b ∈ blue, (neighbors R b).card) at hcnt
  rw [hsplit,Nat.mul_add] at hcnt
  have hi : X.card^2*blue.card ≤ 12*r*U := by
    nlinarith only [hl',hcnt]
  have hweight : 16*X.card^2*A.card ≤ U := by
    apply Nat.le_of_mul_le_mul_left (c := 12*r) ?_ (by positivity)
    calc
      _ = X.card^2*(192*r*A.card) := by ring
      _ ≤ X.card^2*blue.card := Nat.mul_le_mul_left _ hpop
      _ ≤ _ := hi
  obtain ⟨h₁,h₂,h₃⟩ := high_charge_bounds A X B blue hblue H hH hn
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := X.card*A.card) ?_ (by positivity)
    calc
      _ = 16*X.card^2*A.card := by ring
      _ ≤ _ := hweight.trans h₁
      _ = _ := by ring
  · refine ⟨?_,Nat.le_of_mul_le_mul_right (hweight.trans h₃) hA⟩
    apply Nat.le_of_mul_le_mul_right (c := X.card^2*A.card) ?_ (by positivity)
    calc
      _ = 16*X.card^2*A.card := by ring
      _ ≤ _ := hweight.trans h₂
      _ = _ := by ring
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_centers (Y : Finset Plane) {c d : Plane} (hn : c ≠ d) {u v : ℝ}
    (hu : ∀ y ∈ Y, dist y c = u) (hv : ∀ y ∈ Y, dist y d = v) : Y.card ≤ 2 := by
  classical
  rcases Y.eq_empty_or_nonempty with hem | ⟨p,hp⟩
  · simp [hem]
  let T := Y.image fun y => (p,y)
  have hh := Contacts.two_contact_count T {p} (a := (c,c)) (b := (d,d))
    (planeIso.symm.injective.ne hn.symm)
    (by intro e he; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he; simp)
    (by
      intro e he
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
      constructor
      · exact (Contacts.contact_iff _ _).mpr ((hu p hp).trans (hu y hy).symm)
      · exact (Contacts.contact_iff _ _).mpr ((hv p hp).trans (hv y hy).symm))
  have he : T.card = Y.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  simpa [he] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def imagePoint (t : Tag) (c : Plane) : Plane :=
  planeIso ((t.2.1 : ℂ)*flip t.1 (planeIso.symm c)+t.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carries_image (t : Tag) (c : Plane) : Carries t.1 t.2 (c,imagePoint t c) := by
  simp [Carries,imagePoint,src,tgt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_fixed {X : Finset Plane} {c : Plane} {u : ℝ} (hc : ∀ x ∈ X, dist x c = u)
    {t : Tag} (ht : 3 ≤ (carried (X ×ˢ X) t.1 t.2).card) : imagePoint t c = c := by
  classical
  let T := carried (X ×ˢ X) t.1 t.2
  let Y := T.image Prod.snd
  have hi : Set.InjOn Prod.snd (T : Set Label) := by
    intro a ha b hb hh
    by_contra hn
    exact ((mem_carried.mp ha).2.matches (mem_carried.mp hb).2 hn).target_ne hh
  have he : Y.card = T.card := Finset.card_image_of_injOn hi
  change 3 ≤ T.card at ht
  by_contra hn
  apply (Nat.not_lt_of_ge (two_centers Y hn (u := u) (v := u) ?_ ?_)) (by omega)
  · intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hex,heg⟩ := mem_carried.mp he
    have hdist : dist e.1 c = dist e.2 (imagePoint t c) := by
      rw [← norm_vec,← norm_vec]
      have h := heg.difference (carries_image t c)
      change (t.2.1 : ℂ)*flip t.1 (vec e.1 c) = vec e.2 (imagePoint t c) at h
      rw [← h,norm_mul,Circle.norm_coe,one_mul,norm_flip]
    exact hdist.symm.trans (hc e.1 (Finset.mem_product.mp hex).1)
  · intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    exact hc e.2 (Finset.mem_product.mp (mem_carried.mp he).1).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_charge (X : Finset Plane) {c : Plane} {u : ℝ} (hu : 0 < u)
    (hc : ∀ x ∈ X, dist x c = u) (I : Finset Tag)
    (hI : ∀ t ∈ I, 3 ≤ (carried (X ×ˢ X) t.1 t.2).card) :
    ∑ t ∈ I, (carried (X ×ˢ X) t.1 t.2).card ≤ 2*X.card^2 := by
  classical
  let R := X ×ˢ X
  let F := fun t : Tag => carried R t.1 t.2
  have hm : ∀ t ∈ I, F t ⊆ R := fun _ _ _ hr => (mem_carried.mp hr).1
  have he : (∑ r ∈ R, (Overlap.column I F r).card) = ∑ t ∈ I, (F t).card := by
    exact_mod_cast Overlap.sum_column I R F hm
  have htwo (r : Label) (hr : r ∈ R) : (Overlap.column I F r).card ≤ 2 := by
    have hn : r ≠ (c,c) := by
      rintro rfl
      have hh := hc c (Finset.mem_product.mp hr).1
      simp at hh
      linarith
    have hi : Set.InjOn Prod.fst ((Overlap.column I F r : Finset Tag) : Set Tag) := by
      rintro ⟨q,g⟩ hg ⟨q',f⟩ hf hq
      change q = q' at hq
      subst q'
      obtain ⟨hg,hgr⟩ := Overlap.mem_column.mp hg
      obtain ⟨hf,hfr⟩ := Overlap.mem_column.mp hf
      have hg' := carries_image (q,g) c
      have hf' := carries_image (q,f) c
      rw [center_fixed hc (hI (q,g) hg)] at hg'
      rw [center_fixed hc (hI (q,f) hf)] at hf'
      exact congrArg (fun z => (q,z)) (((mem_carried.mp hgr).2.motion hg' hn).symm.trans ((mem_carried.mp hfr).2.motion hf' hn))
    rw [← Finset.card_image_of_injOn hi]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by decide)
  change (∑ t ∈ I, (F t).card) ≤ _
  rw [← he]
  calc
    _ ≤ ∑ _r ∈ R, 2 := Finset.sum_le_sum htwo
    _ = _ := by simp [R,pow_two,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RichCounts (X : Finset Plane) (r : ℕ) : Prop :=
  let H := X.card^2/(256*r)
  16*X.card ≤ (rich (X ×ˢ X) H).card ∧ 16 ≤ ((rich (X ×ˢ X) H).image linearPart).card ∧
    16*X.card^2 ≤ ∑ t ∈ rich (X ×ˢ X) H, (carried (X ×ˢ X) t.1 t.2).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def diskLoss (P : ℝ) := max P (max (4*Direct.captureLoss P*P^2) (8*Direct.angleLoss P^3))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DiskCounts (X : Finset Plane) (r : ℕ) (P : ℝ) := ∀ Y ⊆ X,
    (r:ℝ) ≤ Y.card*diskLoss P → 512*r ≤ Y.card^2 → RichCounts Y r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem not_circular_of_counts (X : Finset Plane) (r : ℕ) (hr : 0 < r)
    (hh' : RichCounts X r) (hsize : 512*r ≤ X.card^2)
    (d : Plane) (u : ℝ) (hu : 0 < u) : ∃ x ∈ X, dist x d ≠ u := by
  classical
  by_contra! hh
  let H := X.card^2/(256*r)
  have hH : 2 ≤ H := (Nat.le_div_iff_mul_le (by positivity : 0 < 256*r)).mpr (by nlinarith only [hsize])
  obtain ⟨_,_,h₃⟩ := (show RichCounts X r from hh')
  have hb := circle_charge X hu hh (rich (X ×ˢ X) H) (fun t ht => by
    have h := (mem_rich (by omega : 0 < H) t).mp ht
    omega)
  change 16*X.card^2 ≤ ∑ t ∈ rich (X ×ˢ X) H, _ at h₃
  omega
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_parity {α : Type*} (I : Finset (Bool × α)) :
    ∃ q : Bool, ∃ S : Finset α, I.card ≤ 2*S.card ∧ ∀ g ∈ S, (q,g) ∈ I := by
  classical
  let P := fun t : Bool × α => t.1 = true
  let J := I.filter P
  let Q := I.filter fun t => ¬ P t
  have hsum : J.card+Q.card = I.card := Finset.card_filter_add_card_filter_not P
  have hf (T : Finset (Bool × α)) (q : Bool) (hT : T ⊆ I) (hq : ∀ t ∈ T, t.1 = q)
      (hs : I.card ≤ 2*T.card) : ∃ S : Finset α, I.card ≤ 2*S.card ∧ ∀ g ∈ S, (q,g) ∈ I := by
    refine ⟨T.image Prod.snd,?_,?_⟩
    · rwa [Finset.card_image_of_injOn (fun t ht u hu he => Prod.ext ((hq t ht).trans (hq u hu).symm) he)]
    · intro g hg
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
      simpa only [← hq t ht,Prod.mk.eta] using hT ht
  by_cases h : Q.card ≤ J.card
  · exact ⟨true,hf J true (Finset.filter_subset ..) (fun _ ht => (Finset.mem_filter.mp ht).2) (by omega)⟩
  refine ⟨false,hf Q false (Finset.filter_subset ..) ?_ (by omega)⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse_pair (I : Finset Tag) (hI : 5 ≤ (I.image linearPart).card) :
    ∃ q : Bool, ∃ g f : Motion, (q,g) ∈ I ∧ (q,f) ∈ I ∧ g.1 ≠ f.1 ∧ (g.1 : ℂ) ≠ -(f.1 : ℂ) := by
  classical
  obtain ⟨q,S,hc,hs⟩ := one_parity (I.image linearPart)
  have hS : 3 ≤ S.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hfound : ∃ u ∈ S, u ≠ v ∧ (u : ℂ) ≠ -(v : ℂ) := by
    by_contra! h
    have hl : S.image (fun u : Circle => (u:ℂ)) ⊆ {(v:ℂ),-(v:ℂ)} := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      rcases eq_or_ne u v with rfl | hn
      · simp
      · simp [h u hu hn]
    have hcard := (Finset.card_le_card hl).trans (Finset.card_insert_le ..)
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun u : Circle => (u:ℂ)) from fun _ _ hh => Subtype.ext hh),Finset.card_singleton] at hcard
    omega
  obtain ⟨u,hu,hne,hn⟩ := hfound
  obtain ⟨⟨q',g⟩,hg,he⟩ := Finset.mem_image.mp (hs u hu)
  obtain ⟨⟨q'',f⟩,hf,he'⟩ := Finset.mem_image.mp (hs v hv)
  change (q',g.1) = (q,u) at he
  change (q'',f.1) = (q,v) at he'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  exact ⟨_,g,f,hg,hf,hne,hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_difference_of_counts (X : Finset Plane) (r : ℕ) (hr : 0 < r) (hsize : 512*r ≤ X.card^2)
    (P : ℝ) (hP : 1 ≤ P) (hs : 512*P^7 ≤ r) (hpop : (r:ℝ)/P ≤ X.card)
    (hupper : (X.card : ℝ) ≤ P*r) (hm : 256*(r:ℝ)^2 ≤ P*(X.card:ℝ)^2)
    (hdisk : DiskCounts X r P) (hcircle : 512*(4*Direct.captureLoss P*P^2)^2 ≤ r) :
    ∃ F ⊆ X, (r:ℝ)/(8*Direct.angleLoss P^3) ≤ F.card ∧
      ((F-F).card : ℝ) ≤ 8*256^2*Direct.angleLoss P^21*r := by
  classical
  let H := X.card^2/(256*r)
  have hH : 0 < H := Nat.div_pos (by omega) (by positivity)
  have hpop' := (div_le_iff₀ (by linarith : 0 < P)).mp hpop
  have hxloss : (r:ℝ) ≤ X.card*diskLoss P :=
    hpop'.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
  obtain ⟨hi,_,_⟩ := hdisk X (Finset.Subset.refl _) hxloss hsize
  obtain ⟨q,T,ht,ht'⟩ := one_parity (rich (X ×ˢ X) H)
  change 16*X.card ≤ (rich (X ×ˢ X) H).card at hi
  obtain ⟨I,hIT,hI⟩ := Finset.exists_subset_card_eq (show X.card ≤ T.card by omega)
  have hpos : 0 < P := by linarith
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hmany (g : Motion) (hg : g ∈ I) : (r:ℝ)/P ≤ (carried (X ×ˢ X) q g).card := by
    have hh := (mem_rich hH _).mp (ht' g (hIT hg))
    change X.card^2/(256*r) < (carried (X ×ˢ X) q g).card at hh
    have he := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 256*r)).mp hh
    have he' : (X.card : ℝ)^2 < (carried (X ×ˢ X) q g).card*(256*(r:ℝ)) := by exact_mod_cast he
    apply (div_le_iff₀ hpos).mpr
    apply le_of_mul_le_mul_right (a := 256*(r:ℝ)) _ (by positivity)
    nlinarith only [hm,mul_le_mul_of_nonneg_left he'.le hpos.le]
  obtain ⟨d,u,hu,hw⟩ | hF := Direct.rich_parity_structure q X X I hP hs (hI ▸ hpop) (hI ▸ hupper) hupper hupper hmany
  · let Y := X.filter fun y => dist y d = u
    have hYX : Y ⊆ X := Finset.filter_subset ..
    let D := 4*Direct.captureLoss P*P^2
    have hD : 0 < D := by dsimp [D,Direct.captureLoss,Direct.quotientLoss]; positivity
    have hpop' : (r:ℝ) ≤ (Y.card:ℝ)*D := (div_lt_iff₀ hD).mp hw |>.le
    have hYsize : 512*r ≤ Y.card^2 := by
      have h1 := mul_le_mul_of_nonneg_right hcircle hr'.le
      have h2 := pow_le_pow_left₀ hr'.le hpop' 2
      have h3 : 512*(r:ℝ)*D^2 ≤ (Y.card:ℝ)^2*D^2 := by
        change 512*D^2*(r:ℝ) ≤ r*r at h1
        nlinarith only [h1,h2]
      exact_mod_cast le_of_mul_le_mul_right h3 (by positivity : 0 < D^2)
    have hy := hdisk Y hYX (hpop'.trans (mul_le_mul_of_nonneg_left
      ((le_max_left ..).trans (le_max_right ..)) (Nat.cast_nonneg _))) hYsize
    obtain ⟨y,hy,hn⟩ := not_circular_of_counts Y r hr hy hYsize d u hu
    exact (hn (Finset.mem_filter.mp hy).2).elim
  · exact hF
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def linear (q : Bool) (u : Circle) (x : Plane) :=
  planeIso ((u:ℂ)*flip q (planeIso.symm x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_inj (q : Bool) (u : Circle) : Function.Injective (linear q u) := by
  intro x y h
  have he := (mul_right_injective₀ (Circle.coe_ne_zero u)) (planeIso.injective h)
  apply planeIso.symm.injective
  cases q with
  | false => exact he
  | true => exact (starRingEnd ℂ).injective he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_sub (q : Bool) (u : Circle) (x y : Plane) :
    linear q u (x-y) = linear q u x-linear q u y := by simp [linear,flip_sub,mul_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_image_card (f : Plane → Plane) (hf : Function.Injective f) (hl : ∀ x y, f (x-y) = f x-f y)
    (X Y : Finset Plane) : ((X.image f)-(Y.image f)).card = (X-Y).card := by
  have he : (X.image f)-(Y.image f) = (X-Y).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨x-y,Finset.sub_mem_sub hx hy,hl x y⟩
    · intro hz
      obtain ⟨z,hmem,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hmem
      rw [hl]
      exact Finset.sub_mem_sub (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
  rw [he,Finset.card_image_of_injective _ hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_matches (X Y : Finset Plane) (q : Bool) (g : Motion) :
    (carried (X ×ˢ Y) q g).card ≤
      (AdditivePacking.shift (planeIso g.2) (X.image (linear q g.1)) ∩ AdditivePacking.shift 0 Y).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hxy,hg⟩ := mem_carried.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have he := congrArg planeIso hg
    change planeIso ((g.1:ℂ)*flip q (src p)+g.2) = planeIso (tgt p) at he
    simp only [map_add,tgt,LinearIsometryEquiv.apply_symm_apply] at he
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
      ⟨_,Finset.mem_image_of_mem (linear q g.1) hx,he⟩,Finset.mem_image.mpr ⟨p.2,hy,add_zero _⟩⟩
  · intro a ha b hb he
    by_contra hn
    exact ((mem_carried.mp ha).2.matches (mem_carried.mp hb).2 hn).target_ne he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def relative (q : Bool) (u v : Circle) : Circle :=
  asUnit (flip q ((v:ℂ)/(u:ℂ))) (by simp [norm_flip])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relative_flip (q : Bool) (u v : Circle) : flip q (relative q u v : ℂ) = (v:ℂ)/(u:ℂ) := by
  cases q <;> simp [relative,asUnit,flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_relative (q : Bool) (u v : Circle) (x : Plane) :
    linear q u (AdditivePacking.scale (relative q u v : ℂ) x) = linear q v x := by
  have hom (z w : ℂ) : flip q (z*w) = flip q z*flip q w := by cases q <;> simp [flip]
  simp only [linear,AdditivePacking.scale,LinearIsometryEquiv.symm_apply_apply,hom,relative_flip]
  congr 1
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relative_transverse {q : Bool} {u v : Circle} (hn : u ≠ v) (hop : (u:ℂ) ≠ -(v:ℂ)) :
    1-(relative q u v : ℂ) ≠ 0 ∧ 1+(relative q u v : ℂ) ≠ 0 := by
  have he := relative_flip q u v
  constructor
  · intro h
    rw [(sub_eq_zero.mp h).symm] at he
    have he' : (1:ℂ) = v/u := by cases q <;> simpa [flip] using he
    exact hn (Subtype.ext (by simpa using (div_eq_iff (Circle.coe_ne_zero u)).mp he'.symm |>.symm))
  · intro h
    have hh : (relative q u v : ℂ) = -1 := by linear_combination h
    rw [hh] at he
    have he' : (-1:ℂ) = v/u := by cases q <;> simpa [flip] using he
    have hv := (div_eq_iff (Circle.coe_ne_zero u)).mp he'.symm
    exact hop (by linear_combination hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotation_bridge_between (X B : Finset Plane) (q : Bool) (g f : Motion) :
    let u := relative q g.1 f.1
    (X-X.image (AdditivePacking.scale (u:ℂ))).card * B.card *
      (carried (X ×ˢ B) q g).card * (carried (X ×ˢ B) q f).card ≤ (X-X).card^2*(B-B).card^2 := by
  let L := linear q g.1
  let M := linear q f.1
  let u := relative q g.1 f.1
  let Y := X.image (AdditivePacking.scale (u:ℂ))
  have hY : Y.image L = X.image M := by
    rw [Finset.image_image]
    apply Finset.image_congr
    exact fun x _ => linear_relative q _ _ x
  have h₁ := mixed_image_card L (linear_inj q _) (linear_sub q _) X Y
  rw [hY] at h₁
  have h₂ := mixed_image_card L (linear_inj q _) (linear_sub q _) X X
  have h₃ := mixed_image_card M (linear_inj q _) (linear_sub q _) X X
  have h := AdditivePacking.bridge_difference (X.image L) B (X.image M) (planeIso g.2) (planeIso f.2)
  rw [h₁,h₂,h₃] at h
  change (X-Y).card*B.card*_ * _ ≤ _
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (shifted_matches X B q g)) (shifted_matches X B q f)
    _ ≤ _ := h.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotation_bridge (X : Finset Plane) (q : Bool) (g f : Motion) :
    let u := relative q g.1 f.1
    (X-X.image (AdditivePacking.scale (u:ℂ))).card * X.card *
      (carried (X ×ˢ X) q g).card * (carried (X ×ˢ X) q f).card ≤ (X-X).card^4 :=
  (rotation_bridge_between X X q g f).trans_eq (by ring)
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_union (F : Finset Plane) (u : Circle) :
    let Y := F.image (AdditivePacking.scale (u:ℂ))
    ((F ∪ Y)-(F ∪ Y)).card ≤ 2*(F-F).card+2*(F-Y).card := by
  let Y := F.image (AdditivePacking.scale (u:ℂ))
  change ((F ∪ Y)-(F ∪ Y)).card ≤ 2*(F-F).card+2*(F-Y).card
  have hy : (Y-Y).card = (F-F).card := mixed_image_card _ (AdditivePacking.scale_inj (Circle.coe_ne_zero u))
    (fun x y => by simp [AdditivePacking.scale,mul_sub]) F F
  have hs : (Y-F).card = (F-Y).card := by
    have he : Y-F = -(F-Y) := by rw [sub_eq_add_neg,sub_eq_add_neg]; simp
    rw [he,Finset.card_neg]
  rw [Finset.union_sub,Finset.sub_union,Finset.sub_union]
  have h₁ := Finset.card_union_le (F-F) (F-Y)
  have h₂ := Finset.card_union_le (Y-F) (Y-Y)
  have h₃ := Finset.card_union_le ((F-F) ∪ (F-Y)) ((Y-F) ∪ (Y-Y))
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotation_of_rich (F : Finset Plane) (H : ℕ) (hH : 0 < H)
    (hI : 5 ≤ ((rich (F ×ˢ F) H).image linearPart).card) :
    ∃ u : Circle, 1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧
      (F-F.image (AdditivePacking.scale (u:ℂ))).card * F.card * (H+1)^2 ≤ (F-F).card^4 := by
  obtain ⟨q,g,f,hg,hf,hn,hop⟩ := transverse_pair _ hI
  let u := relative q g.1 f.1
  obtain ⟨h₁,h₂⟩ := relative_transverse (q := q) hn hop
  refine ⟨u,h₁,h₂,?_⟩
  have hg' := (mem_rich hH _).mp hg
  have hf' := (mem_rich hH _).mp hf
  have hh := rotation_bridge F q g f
  change (F-F.image (AdditivePacking.scale (u:ℂ))).card * F.card *
    (carried (F ×ˢ F) q g).card * (carried (F ×ˢ F) q f).card ≤ _ at hh
  rw [Nat.mul_assoc _ (carried (F ×ˢ F) q g).card] at hh
  exact (Nat.mul_le_mul_left _ (show (H+1)^2 ≤ _ by rw [pow_two]; exact Nat.mul_le_mul hg' hf')).trans hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_growth (F : Finset Plane) (r : ℕ) (hr : 0 < r) {P Q : ℝ} (hP : 0 < P)
    (hsize : (r:ℝ) ≤ F.card*P) (hd : ((F-F).card:ℝ) ≤ Q*r) (hH : 0 < F.card^2/(256*r))
    (hI : 5 ≤ ((rich (F ×ˢ F) (F.card^2/(256*r))).image linearPart).card) :
    ∃ u : Circle, 1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧
      let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
      ((Z-Z).card:ℝ) ≤ (2*Q+2*256^2*P^5*Q^4)*(r:ℝ) := by
  let H := F.card^2/(256*r)
  obtain ⟨u,h₁,h₂,hm⟩ := rotation_of_rich F H hH hI
  let Y := F.image (AdditivePacking.scale (u:ℂ))
  have hmix : ((F-Y).card:ℝ)*F.card*((H:ℝ)+1)^2 ≤ ((F-F).card:ℝ)^4 := by exact_mod_cast hm
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hfloor : F.card^2 < (H+1)*(256*r) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self H)
  have hh : (F.card:ℝ)^2 ≤ ((H:ℝ)+1)*(256*r) := by exact_mod_cast hfloor.le
  have hl : (r:ℝ) ≤ ((H:ℝ)+1)*(256*P^2) := by
    apply le_of_mul_le_mul_right (a := (r:ℝ)) _ hr'
    calc
      _ = (r:ℝ)^2 := by ring
      _ ≤ ((F.card:ℝ)*P)^2 := pow_le_pow_left₀ hr'.le hsize 2
      _ ≤ (((H:ℝ)+1)*(256*r))*P^2 := by rw [mul_pow]; gcongr
      _ = _ := by ring
  have hmul : (r:ℝ)^3 ≤ ((F.card:ℝ)*((H:ℝ)+1)^2)*(256^2*P^5) := calc
    _ = (r:ℝ)*r^2 := by ring
    _ ≤ ((F.card:ℝ)*P)*(((H:ℝ)+1)*(256*P^2))^2 := by gcongr
    _ = _ := by ring
  have bound : ((F-Y).card:ℝ) ≤ 256^2*P^5*Q^4*r := by
    apply le_of_mul_le_mul_right (a := (r:ℝ)^3) _ (by positivity)
    calc
      _ ≤ ((F-Y).card:ℝ)*(((F.card:ℝ)*((H:ℝ)+1)^2)*(256^2*P^5)) := by gcongr
      _ = (((F-Y).card:ℝ)*F.card*((H:ℝ)+1)^2)*(256^2*P^5) := by ring
      _ ≤ (Q*r)^4*(256^2*P^5) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hmix.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4)
      _ = _ := by ring
  have hu : (((F∪Y)-(F∪Y)).card:ℝ) ≤ 2*(F-F).card+2*((F-Y).card:ℝ) := by exact_mod_cast rotated_union F u
  exact ⟨u,h₁,h₂,by change (((F∪Y)-(F∪Y)).card:ℝ) ≤ _; nlinarith only [hu,hd,bound]⟩
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_subset_of_counts (X : Finset Plane) (r : ℕ) (hr : 0 < r) (hsize : 512*r ≤ X.card^2)
    (P : ℝ) (hP : 1 ≤ P) (hs : 512*P^7 ≤ r) (hpop : (r:ℝ)/P ≤ X.card)
    (hupper : (X.card : ℝ) ≤ P*r) (hm : 256*(r:ℝ)^2 ≤ P*(X.card:ℝ)^2)
    (hdisk : DiskCounts X r P) (hcircle : 512*(4*Direct.captureLoss P*P^2)^2 ≤ r)
    (hwindow : 512*(8*Direct.angleLoss P^3)^2 ≤ r) :
    let L := 8*Direct.angleLoss P^3
    let Q := 8*256^2*Direct.angleLoss P^21
    ∃ F ⊆ X, (r:ℝ) ≤ F.card*L ∧ ∃ u : Circle, 1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧
      let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
      ((Z-Z).card:ℝ) ≤ ((2*Q+2*256^2*L^5*Q^4)*L)*Z.card := by
  obtain ⟨F,hFX,hF,hd⟩ := small_difference_of_counts X r hr hsize P hP hs hpop hupper hm hdisk hcircle
  let L := 8*Direct.angleLoss P^3
  let Q := 8*256^2*Direct.angleLoss P^21
  have hp : 0 < P := by linarith
  have hL : 0 < L := by dsimp [L,Direct.angleLoss,Direct.captureLoss,Direct.dirLoss,Direct.quotientLoss]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,Direct.angleLoss,Direct.captureLoss,Direct.dirLoss,Direct.quotientLoss]; positivity
  have hf : (r:ℝ) ≤ F.card*L := (div_le_iff₀ hL).mp hF
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hFs : 512*r ≤ F.card^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hwindow hr'.le
    change 512*L^2*(r:ℝ) ≤ r*r at h₁
    have h₂ := pow_le_pow_left₀ hr'.le hf 2
    have hh : 512*(r:ℝ)*L^2 ≤ (F.card:ℝ)^2*L^2 := by nlinarith only [h₁,h₂]
    exact_mod_cast le_of_mul_le_mul_right hh (by positivity : 0 < L^2)
  obtain ⟨_,hi,_⟩ := hdisk F hFX (hf.trans (mul_le_mul_of_nonneg_left
    ((le_max_right ..).trans (le_max_right ..)) (Nat.cast_nonneg _))) hFs
  have hH : 0 < F.card^2/(256*r) := Nat.div_pos (by omega) (by positivity)
  obtain ⟨u,hu,hv,hz⟩ := rotated_growth F r hr hL hf hd hH (by omega)
  refine ⟨F,hFX,hf,u,hu,hv,?_⟩
  let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
  change ((Z-Z).card:ℝ) ≤ ((2*Q+2*256^2*L^5*Q^4)*L)*Z.card
  have hl : (F.card:ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card (show F ⊆ Z from Finset.subset_union_left)
  have hcost : 0 ≤ 2*Q+2*256^2*L^5*Q^4 := by positivity
  calc
    _ ≤ (2*Q+2*256^2*L^5*Q^4)*r := hz
    _ ≤ (2*Q+2*256^2*L^5*Q^4)*(F.card*L) := mul_le_mul_of_nonneg_left hf hcost
    _ ≤ (2*Q+2*256^2*L^5*Q^4)*(Z.card*L) := by gcongr
    _ = _ := by ring
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shortThreshold (J : ℝ) : ℝ :=
  let P := 256*J^2
  512*(J^2+P^7+(4*Direct.captureLoss P*P^2)^2+(8*Direct.angleLoss P^3)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_disk_of_counts (X : Finset Plane) (r : ℕ) (hr : 0 < r) {J : ℝ} (hJ : 1 ≤ J)
    (hm : (r:ℝ) ≤ X.card*J) (hxsize : X.card ≤ r) (hscale : shortThreshold J ≤ r)
    (hw : DiskCounts X r (256*J^2)) :
    let P := 256*J^2
    let L := 8*Direct.angleLoss P^3
    let Q := 8*256^2*Direct.angleLoss P^21
    ∃ F ⊆ X, (r:ℝ) ≤ F.card*L ∧ ∃ u : Circle, 1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧
      let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
      ((Z-Z).card:ℝ) ≤ ((2*Q+2*256^2*L^5*Q^4)*L)*Z.card := by
  let P := 256*J^2
  have hp : J ≤ P := by dsimp [P]; nlinarith [sq_nonneg (J-1)]
  have hP : 1 ≤ P := hJ.trans hp
  have hJ' : 0 < J := by linarith
  have hP' : 0 < P := by linarith
  have hraw : 512*(J^2+P^7+(4*Direct.captureLoss P*P^2)^2+(8*Direct.angleLoss P^3)^2) ≤ r := hscale
  have hh := pow_nonneg hP'.le 7
  have ha := sq_nonneg (4*Direct.captureLoss P*P^2)
  have hb := sq_nonneg (8*Direct.angleLoss P^3)
  have hj := sq_nonneg J
  have h1 : 512*J^2 ≤ r := by linarith only [hraw,hh,ha,hb]
  have h2 : 512*P^7 ≤ r := by linarith only [hraw,hj,ha,hb]
  have h3 : 512*(4*Direct.captureLoss P*P^2)^2 ≤ r := by linarith only [hraw,hj,hh,hb]
  have h4 : 512*(8*Direct.angleLoss P^3)^2 ≤ r := by linarith only [hraw,hj,hh,ha]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hbound := pow_le_pow_left₀ hr'.le hm 2
  have hsize : 512*r ≤ X.card^2 := by
    have he : 512*(r:ℝ)*J^2 ≤ (X.card:ℝ)^2*J^2 := by
      nlinarith only [hbound,mul_le_mul_of_nonneg_right h1 hr'.le]
    exact_mod_cast le_of_mul_le_mul_right he (by positivity : 0 < J^2)
  apply rotated_subset_of_counts X r hr hsize P hP h2 ?_ ?_ ?_ hw h3 h4
  · exact (div_le_iff₀ hP').mpr (hm.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)))
  · have he : (X.card:ℝ) ≤ r := by exact_mod_cast hxsize
    exact he.trans (le_mul_of_one_le_left hr'.le hP)
  · dsimp only [P]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (show (0:ℝ) ≤ 256 by norm_num)]
end Diameter100.Annular
namespace Diameter100.Annular
open Klein Module Submodule
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def anchorSpace (a b c : Label) : Submodule ℝ Klein.Space :=
  Submodule.span ℝ (Set.range (![point a,point b,point c] : Fin 3 → Klein.Space))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_mem (a b c : Label) : point a ∈ anchorSpace a b c ∧ point b ∈ anchorSpace a b c ∧
    point c ∈ anchorSpace a b c :=
  ⟨Submodule.subset_span ⟨0,rfl⟩,Submodule.subset_span ⟨1,rfl⟩,Submodule.subset_span ⟨2,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incompatible {a b : Label} (h : ¬sameLength a b) : form (point a) (point b) ≠ 0 := by
  intro hz
  rw [form_symm,form_point] at hz
  exact h ((Contacts.contact_iff a b).mp hz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_ruling {a b c : Label} (hab : ¬sameLength a b) (hac : ¬sameLength a c)
    (hbc : ¬sameLength b c) : Ruling (anchorSpace a b c) := by
  let v : Fin 3 → Klein.Space := ![point a,point b,point c]
  let W := anchorSpace a b c
  have hu := incompatible hab
  have hw := incompatible hac
  have hz := incompatible hbc
  refine ⟨?_,form.nondegenerate_restrict_of_disjoint_orthogonal form_refl ?_⟩
  · change finrank ℝ (Submodule.span ℝ (Set.range (![point a,point b,point c] : Fin 3 → Klein.Space))) = 3
    rw [finrank_span_eq_card (triple_independent hu hw hz)]
    rfl
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  change x ∈ Submodule.span ℝ (Set.range v) at hx
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  obtain ⟨ha,hb,hc⟩ := anchor_mem a b c
  have he (p : Label) (hp : point p ∈ W) : form (point p) (∑ i, g i • v i) = 0 := by
    rw [hg]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hy _ hp
  let u := form (point a) (point b)
  let w := form (point a) (point c)
  let z := form (point b) (point c)
  have h₀ : g 1*u+g 2*w = 0 := by simpa [v,Fin.sum_univ_three,null,u,w] using he a ha
  have h₁ : g 0*u+g 2*z = 0 := by simpa [v,Fin.sum_univ_three,null,u,z,form_symm (point b) (point a)] using he b hb
  have h₂ : g 0*w+g 1*z = 0 := by simpa [v,Fin.sum_univ_three,null,w,z,form_symm (point c) (point a),form_symm (point c) (point b)] using he c hc
  have prod : g 0 * (2*u*w) = 0 := by linear_combination w*h₁ + u*h₂ - z*h₀
  have g0 := (mul_eq_zero.mp prod).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hu) hw)
  rw [g0,zero_mul,zero_add] at h₁ h₂
  have g1 := (mul_eq_zero.mp h₂).resolve_right hz
  have g2 := (mul_eq_zero.mp h₁).resolve_right hz
  rw [← hg,Fin.sum_univ_three,g0,g1,g2]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_contacts (T : Finset Label) {a b c d : Label} (hab : ¬sameLength a b) (hac : ¬sameLength a c)
    (hbc : ¬sameLength b c) (hd : point d ∉ anchorSpace a b c)
    (h : ∀ e ∈ T, ∀ r ∈ ({a,b,c,d} : Finset Label), Contacts.evaluate r (Contacts.lift e) = 0) :
    T.card ≤ 2 := by
  let W := anchorSpace a b c
  have hW := anchor_ruling hab hac hbc
  obtain ⟨ha,hb,hc⟩ := anchor_mem a b c
  have hn {i j : Label} (hij : ¬sameLength i j) : i ≠ j := by rintro rfl; exact hij (by simp [sameLength])
  apply hW.perp.outside T ?_ d ?_ ?_
  · intro e he
    apply hW.perp_of_three ha hb hc (hn hab) (hn hac) (hn hbc)
    intro r hr
    apply h e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr ⊢
    tauto
  · rwa [form.orthogonal_orthogonal form_nondegenerate form_refl]
  · intro e he
    rw [← form_point,form_symm,form_point]
    exact h e he d (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RulingCap (R : Finset Label) (H : ℕ) := ∀ (W : Submodule ℝ Klein.Space), Ruling W →
  ∀ T ⊆ R, (∀ r ∈ T, point r ∈ W) → T.card ≤ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem peel_rulings (A : Finset Plane) (R B : Finset Label) (V : Label → Finset Label)
    (hB : B ⊆ A ×ˢ A) (hc : ∀ b ∈ B, ∀ r ∈ V b, Contacts.evaluate r (Contacts.lift b) = 0)
    (H K : ℕ) (hK : Contacts.ConicCap A K) :
    ∃ X ⊆ R, RulingCap X H ∧ mass B V R ≤ mass B V X + 2*B.card*(R.card/(H+1)) + 2*K*R.card := by
  apply peel (fun T => RulingCap T H) (mass B V) H (2*B.card) (2*K) R
  intro T _ hh
  unfold RulingCap at hh
  push Not at hh
  obtain ⟨W,hW,D,hD,hd,hs⟩ := hh
  refine ⟨D,hD,hs,?_⟩
  rw [mass_split B V hD]
  have hcost := hW.red_cost A B D V hB hd hc hK
  omega
end Diameter100.Annular
namespace Diameter100.Annular
open Klein
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Four := Σ _a : Label, Σ _b : Label, Σ _c : Label, Label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourths (R : Finset Label) : Finset Four :=
  R.sigma fun a => (R.filter fun b => ¬sameLength a b).sigma fun b =>
    (R.filter fun c => ¬sameLength a c ∧ ¬sameLength b c).sigma fun c =>
      R.filter fun d => point d ∉ anchorSpace a b c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_fourths {R : Finset Label} (t : Four) : t ∈ fourths R ↔
    t.1 ∈ R ∧ t.2.1 ∈ R ∧ ¬sameLength t.1 t.2.1 ∧ t.2.2.1 ∈ R ∧ ¬sameLength t.1 t.2.2.1 ∧
    ¬sameLength t.2.1 t.2.2.1 ∧ t.2.2.2 ∈ R ∧ point t.2.2.2 ∉ anchorSpace t.1 t.2.1 t.2.2.1 := by
  simp [fourths,and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourths_mono {V R : Finset Label} (h : V ⊆ R) : fourths V ⊆ fourths R := by
  intro t ht
  obtain ⟨ha,hb,h₁,hc,h₂,h₃,hd,hn⟩ := (mem_fourths t).mp ht
  exact (mem_fourths t).mpr ⟨h ha,h hb,h₁,h hc,h₂,h₃,h hd,hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourths_card (R : Finset Label) : (fourths R).card ≤ R.card^4 := by
  classical
  let U : Finset Four := R.sigma fun _ => R.sigma fun _ => R.sigma fun _ => R
  have hsub : fourths R ⊆ U := by
    intro t ht
    obtain ⟨ha,hb,_,hc,_,_,hd,_⟩ := (mem_fourths t).mp ht
    exact Finset.mem_sigma.mpr ⟨ha,Finset.mem_sigma.mpr ⟨hb,Finset.mem_sigma.mpr ⟨hc,hd⟩⟩⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp [U,Finset.card_sigma]; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem many_fourths {R V : Finset Label} {e : Label} (hsub : V ⊆ R)
    (hm : ∀ r ∈ V, Match e r) {H L s : ℕ}
    (hcap : ∀ r ∈ V, ∀ q, (carried R q (motion q e r)).card ≤ H)
    (hW : RulingCap R L) (hdeg : max (4*H) L+s ≤ V.card) : V.card*s^3 ≤ (fourths V).card := by
  classical
  have h₀ := le_max_left (4*H) L
  have h₁ := le_max_right (4*H) L
  have hcmp (a : Label) (ha : a ∈ V) := compatible_neighbors hsub ha hm hcap
  have hsecond (a : Label) (ha : a ∈ V) : s ≤ (V.filter fun b => ¬sameLength a b).card := by
    have he := Finset.card_filter_add_card_filter_not (s := V) (sameLength a)
    have hh := hcmp a ha
    omega
  have hthird (a : Label) (ha : a ∈ V) (b : Label) (hb : b ∈ V) :
      s ≤ (V.filter fun c => ¬sameLength a c ∧ ¬sameLength b c).card := by
    let p := fun c => sameLength a c ∨ sameLength b c
    have hsub' : V.filter p ⊆ V.filter (sameLength a) ∪ V.filter (sameLength b) := by
      intro c hc
      obtain ⟨hc,hh⟩ := Finset.mem_filter.mp hc
      exact hh.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,h⟩))
        (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc,h⟩))
    have hle := ((Finset.card_le_card hsub').trans (Finset.card_union_le ..)).trans (Nat.add_le_add (hcmp a ha) (hcmp b hb))
    have he := Finset.card_filter_add_card_filter_not (s := V) p
    simp only [p,not_or] at he hle
    omega
  have hfourth (a b c : Label) (hab : ¬sameLength a b) (hac : ¬sameLength a c) (hbc : ¬sameLength b c) :
      s ≤ (V.filter fun d => point d ∉ anchorSpace a b c).card := by
    let W := anchorSpace a b c
    let T := V.filter fun d => point d ∈ W
    have hh : T.card ≤ L := hW W (anchor_ruling hab hac hbc) T ((Finset.filter_subset ..).trans hsub)
      (fun _ hd => (Finset.mem_filter.mp hd).2)
    have he : T.card + (V.filter fun d => point d ∉ anchorSpace a b c).card = V.card := Finset.card_filter_add_card_filter_not _
    omega
  rw [fourths,Finset.card_sigma]
  calc
    _ = ∑ _a ∈ V, s^3 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      let B := V.filter fun b => ¬sameLength a b
      rw [Finset.card_sigma]
      calc
        _ ≤ B.card*s^2 := by rw [show s^3 = s*s^2 by ring]; exact Nat.mul_le_mul_right _ (hsecond a ha)
        _ = ∑ _b ∈ B, s^2 := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro b hb
          obtain ⟨hb,hab⟩ := Finset.mem_filter.mp hb
          let C := V.filter fun c => ¬sameLength a c ∧ ¬sameLength b c
          rw [Finset.card_sigma]
          calc
            _ ≤ C.card*s := by rw [pow_two]; exact Nat.mul_le_mul_right _ (hthird a ha b hb)
            _ = ∑ _c ∈ C, s := by simp
            _ ≤ _ := Finset.sum_le_sum fun c hc => hfourth a b c hab (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_count (R B : Finset Label) (V : Label → Finset Label) (hs : ∀ e ∈ B, V e ⊆ R)
    (hm : ∀ e ∈ B, ∀ r ∈ V e, Match e r) {H L : ℕ}
    (hcap : ∀ e ∈ B, ∀ r ∈ V e, ∀ q, (carried R q (motion q e r)).card ≤ H)
    (hW : RulingCap R L) (s : ℕ) :
    (∑ e ∈ B, (V e).card)*s^3 ≤ B.card*((max (4*H) L+s)*s^3) + 2*R.card^4 := by
  classical
  let F := fun e => fourths (V e)
  let J := fourths R
  have hu (t : Four) (ht : t ∈ J) : (Overlap.column B F t).card ≤ 2 := by
    obtain ⟨_,_,h₁,_,h₂,h₃,_,hn⟩ := (mem_fourths t).mp ht
    apply four_contacts _ h₁ h₂ h₃ hn
    intro e he r hr
    obtain ⟨hb,hv⟩ := Overlap.mem_column.mp he
    obtain ⟨ha,hb',_,hc,_,_,hd,_⟩ := (mem_fourths t).mp hv
    apply (Contacts.contact_iff ..).mpr
    apply (hm e hb r ?_).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> assumption
  have hh : (∑ t ∈ J, (Overlap.column B F t).card) = ∑ e ∈ B, (F e).card := by
    exact_mod_cast Overlap.sum_column B J F (fun e he => fourths_mono (hs e he))
  have htot : (∑ e ∈ B, (F e).card) ≤ 2*R.card^4 := by
    rw [← hh]
    exact (Finset.sum_le_sum hu).trans (by simpa [J,Nat.mul_comm] using Nat.mul_le_mul_left 2 (fourths_card R))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ e ∈ B, ((max (4*H) L+s)*s^3+(F e).card) := by
      apply Finset.sum_le_sum
      intro e he
      by_cases h : max (4*H) L+s ≤ (V e).card
      · exact (many_fourths (hs e he) (hm e he) (hcap e he) hW h).trans (Nat.le_add_left ..)
      exact (Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)).trans (Nat.le_add_right ..)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; simpa using Nat.add_le_add_left htot (B.card*((max (4*H) L+s)*s^3))
end Diameter100.Annular
namespace Diameter100.Annular
open Klein Cutting
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_red_four {s K : ℕ} (hs : 0 < s) (A : Finset Plane)
    (R B : Finset Label) (V : Label → Finset Label) (hB : B ⊆ A ×ˢ A)
    (hV : ∀ e ∈ B, V e ⊆ R) (hm : ∀ e ∈ B, ∀ r ∈ V e, Match e r)
    (hcap : ∀ e ∈ B, ∀ r ∈ V e, ∀ q, (carried R q (motion q e r)).card ≤ s)
    (hR : R.card ≤ s^2) (hK : Contacts.ConicCap A K) :
    ∑ e ∈ B, (V e).card ≤ 7*s*B.card+2*s^5+2*K*R.card := by
  classical
  obtain ⟨X,hX,hr,hred⟩ := peel_rulings A R B V hB
    (fun e he r hv => (Contacts.contact_iff ..).mpr (hm e he r hv).2) s K hK
  let F := fun b => V b ∩ X
  have hx := (Finset.card_le_card hX).trans hR
  have hfour := fourth_count X B F (fun _ _ => Finset.inter_subset_right)
    (fun e he r hv => hm e he r (Finset.mem_inter.mp hv).1)
    (fun e he r hv q => (Finset.card_le_card (carried_mono hX q _)).trans
      (hcap e he r (Finset.mem_inter.mp hv).1 q)) hr s
  rw [max_eq_left (by omega : s ≤ 4*s)] at hfour
  have hreg : mass B V X ≤ 5*s*B.card+2*s^5 := by
    apply Nat.le_of_mul_le_mul_right (c := s^3) _ (by positivity)
    exact hfour.trans (calc
      _ ≤ B.card*((4*s+s)*s^3)+2*(s^2)^4 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 4)) _
      _ = _ := by ring)
  have hq : R.card/(s+1) ≤ s := by
    apply (Nat.div_le_div_right (hR.trans (show s^2 ≤ s*(s+1) by nlinarith))).trans
    rw [Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have hqr := Nat.mul_le_mul_left (2*B.card) hq
  have hsum : (∑ b ∈ B, (V b).card) = mass B V R :=
    Finset.sum_congr rfl fun b hh => by rw [Finset.inter_eq_left.mpr (hV b hh)]
  rw [hsum]
  calc
    _ ≤ 5*s*B.card+2*s^5+(2*B.card)*s+2*K*R.card := by omega
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_four {s K k : ℕ} (hs : 0 < s) (hk : 0 < k) (A : Finset Plane)
    (red blue : Finset Label) (V : Label → Finset Label) (hB : blue ⊆ A ×ˢ A)
    (hV : ∀ e ∈ blue, V e ⊆ red) (hm : ∀ e ∈ blue, ∀ r ∈ V e, Match e r)
    (hcap : ∀ e ∈ blue, ∀ r ∈ V e, ∀ q, (carried red q (motion q e r)).card ≤ s)
    (hsq : red.card/k ≤ s^2) (hK : Contacts.ConicCap A K) :
    ∑ e ∈ blue, (V e).card ≤ (9*s+2)*blue.card+(2*(94*k+1))^121*(4*(K+1)*red.card+2*s^5) := by
  classical
  let f := fun r b => Contacts.evaluate r (Contacts.lift b)
  obtain ⟨C,hC,hbound,huniq,hpop⟩ := disjoint_cut red blue f (contact_cut red blue k hk)
  have localbound (T : Finset Label) (hT : T ∈ C) : ∑ b ∈ T, (V b).card ≤
      (9*s+2)*T.card+(4*(K+1)*red.card+2*s^5) := by
    obtain ⟨hsub,hn⟩ := hbound T hT
    let flat := red.filter fun r => ∀ b ∈ T, f r b = 0
    let cross := conflicts red T f
    let U := fun b => (V b).filter fun r => r ∈ flat
    let W := fun b => (V b).filter fun r => r ∉ flat
    have hflat : flat ⊆ red := Finset.filter_subset _ _
    have hcross : cross ⊆ red := fun _ hh => (mem_conflicts.mp hh).1
    have hU (b : Label) (_ : b ∈ T) : U b ⊆ flat := fun _ hr => (Finset.mem_filter.mp hr).2
    have hW (b : Label) (hb : b ∈ T) : W b ⊆ cross := by
      intro r hr
      obtain ⟨hv,hf⟩ := Finset.mem_filter.mp hr
      have hin := hV b (hsub hb) hv
      refine mem_conflicts.mpr ⟨hin,fun hst => hf (Finset.mem_filter.mpr ⟨hin,?_⟩)⟩
      intro y hy
      have hzero : f r b = 0 := (Contacts.contact_iff ..).mpr (hm b (hsub hb) r hv).2
      obtain ⟨hl,hu⟩ := hst y hy b hb
      rw [hzero] at hl hu
      exact le_antisymm (le_of_not_gt (fun hp => (lt_irrefl _) (hu.mp hp))) (le_of_not_gt (fun hp => (lt_irrefl _) (hl.mp hp)))
    have h₁ := Contacts.contained_hyperplanes A flat T (hsub.trans hB)
      (fun b hb r hr => (Finset.mem_filter.mp hr).2 b hb) U hU
      (fun b hb r hr heq => (hm b (hsub hb) r (Finset.mem_filter.mp hr).1).1 (congrArg Prod.fst heq))
      (fun b hb r hr q => (Finset.card_le_card (carried_mono hflat q _)).trans (hcap b (hsub hb) r (Finset.mem_filter.mp hr).1 q)) hK
    have h₂ := small_red_four hs A cross T W (hsub.trans hB) hW
      (fun b hb r hr => hm b (hsub hb) r (Finset.mem_filter.mp hr).1)
      (fun b hb r hr q => (Finset.card_le_card (carried_mono hcross q _)).trans (hcap b (hsub hb) r (Finset.mem_filter.mp hr).1 q))
      (hn.trans hsq) hK
    have he (b : Label) : (V b).card = (U b).card + (W b).card :=
      (Finset.card_filter_add_card_filter_not (s := V b) (fun r => r ∈ flat)).symm
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hf' := Nat.mul_le_mul_left (2*(K+1)) (Finset.card_le_card hflat)
    have hc' := Nat.mul_le_mul_left (2*K) (Finset.card_le_card hcross)
    have hk' : 2*(K+1)*red.card+2*K*red.card ≤ 4*(K+1)*red.card := by nlinarith
    calc
      _ ≤ 2*(s+1)*T.card+7*s*T.card+(2*(K+1)*red.card+2*K*red.card)+2*s^5 := by omega
      _ ≤ _ := by nlinarith
  rw [← sum_parts blue C (fun T hT => (hbound T hT).1) huniq]
  apply (Finset.sum_le_sum localbound).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hpop,Finset.sum_const,nsmul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _
end Diameter100.Annular
namespace Diameter100.Contacts
open Polynomial
open scoped Classical
end Diameter100.Contacts
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_cut_error {C K m n r H : ℕ} (hscale : C*(K+1+r^3) ≤ n) (hpow : H^5 ≤ m^2*r^3) :
    C*(4*(K+1)*m^2+2*H^5) ≤ 4*n*m^2 := calc
  _ ≤ C*(4*(K+1)*m^2+4*(m^2*r^3)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
    ((Nat.mul_le_mul_left 2 hpow).trans (Nat.mul_le_mul_right (m^2*r^3) (by decide : 2 ≤ 4))) _)
  _ = 4*(C*(K+1+r^3))*m^2 := by ring
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem low_charge_budget {r H b n m L E : ℕ}
    (hlow : L ≤ (9*H+2)*b+E) (herr : E ≤ 4*n*m^2)
    (hcoeff : 24*r*(9*H+2) ≤ m^2) (hpop : 192*r*n ≤ b) : 12*r*L ≤ m^2*b := by
  have h : L ≤ (9*H+2)*b+4*n*m^2 := hlow.trans (Nat.add_le_add_left herr _)
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2*(12*r*L) = (24*r)*L := by ring
    _ ≤ (24*r)*((9*H+2)*b+4*n*m^2) := Nat.mul_le_mul_left _ h
    _ = (24*r*(9*H+2))*b+(96*r*n)*m^2 := by ring
    _ ≤ m^2*b+b*m^2 := Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff)
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right n (Nat.mul_le_mul_right r (by decide : 96 ≤ 192))).trans hpop))
    _ = _ := by ring
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical Pointwise
end Diameter100.Annular
namespace Diameter100.Annular
end Diameter100.Annular
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generators_card (T : Finset Plane) (n : ℕ) : (n • T).card ≤ (2*n+1)^T.card := by
  classical
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let L : (Fin T.card → ℤ) →+ Plane :=
    { toFun := fun w => ∑ i, w i • (e i).val
      map_zero' := by simp
      map_add' := by intro v w; simp [add_zsmul,Finset.sum_add_distrib] }
  let N : Fin T.card → ℕ := fun _ => 1
  have hT : T ⊆ prog L N 1 := by
    intro x hx
    let j := e.symm ⟨x,hx⟩
    refine Finset.mem_image.mpr ⟨Pi.single j (1:ℤ),mem_box.mpr (fun i => ?_),?_⟩
    · by_cases hij : j = i
      · subst i; simp [N]
      · simp [hij,N]
    have h : (e j).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
    simpa [L,Pi.single_apply,ite_smul] using h
  have hb := Finset.card_le_card (prog_nsmul L N hT n)
  exact (hb.trans Finset.card_image_le).trans_eq (by simp [box_card,N])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterated_cover (S T : Finset Plane) (h0 : 0 ∈ S) (h : S+S ⊆ T+S) (n : ℕ) :
    n • S ⊆ n • T + S := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    apply (Finset.add_subset_add_right ih).trans
    rw [add_assoc,add_assoc]
    exact Finset.add_subset_add_left h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem difference_polynomial (F Z : Finset Plane) (hZ : Z.Nonempty) (hF : F ⊆ Z) {K : ℝ}
    (hd : ((Z-Z).card:ℝ) ≤ K*Z.card) : ∃ d : ℕ, (d:ℝ) ≤ K^5 ∧ ∀ n : ℕ,
    ((F + n • (Z-Z)).card:ℝ) ≤ (2*(n:ℝ)+1)^d*(K^3*Z.card) := by
  classical
  let S := Z-Z
  obtain ⟨z,hz⟩ := hZ
  have h0 : (0:Plane) ∈ S := by simpa only [sub_self] using Finset.sub_mem_sub hz hz
  have h₁ : (S+S)+Z ⊆ 3 • Z - 2 • Z := by
    intro x hx
    obtain ⟨y,hy,c,hc,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hu
    obtain ⟨a',ha',b',hb',rfl⟩ := Finset.mem_sub.mp hv
    have he : (a-b+(a'-b'))+c = (a+a'+c)-(b+b') := by abel
    rw [he,show (3:ℕ) = 2+1 by decide,succ_nsmul,two_nsmul]
    exact Finset.sub_mem_sub (Finset.add_mem_add (Finset.add_mem_add ha ha') hc) (Finset.add_mem_add hb hb')
  have h₂ : F+S ⊆ 2 • Z - 1 • Z := by
    intro x hx
    obtain ⟨a,ha,y,hy,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_sub.mp hy
    rw [← add_sub_assoc,two_nsmul,one_nsmul]
    exact Finset.sub_mem_sub (Finset.add_mem_add (hF ha) hb) hc
  have hg : (((S+S)+Z).card:ℝ) ≤ K^5*Z.card :=
    (Nat.cast_le.mpr (Finset.card_le_card h₁)).trans (difference_growth Z ⟨z,hz⟩ hd 3 2)
  have hb : ((F+S).card:ℝ) ≤ K^3*Z.card :=
    (Nat.cast_le.mpr (Finset.card_le_card h₂)).trans (difference_growth Z ⟨z,hz⟩ hd 2 1)
  obtain ⟨T,_,ht,hT⟩ := Finset.ruzsa_covering_add (show Z.Nonempty from ⟨z,hz⟩) hg
  refine ⟨T.card,ht,fun n => ?_⟩
  have hin : F + n • S ⊆ n • T + (F+S) := by
    apply (Finset.add_subset_add_left (iterated_cover S T h0 hT n)).trans
    rw [add_left_comm]
  have htot := (Finset.card_le_card hin).trans (Finset.card_add_le.trans (Nat.mul_le_mul_right _ (generators_card T n)))
  calc
    _ ≤ ((2*(n:ℝ)+1)^T.card)*((F+S).card:ℝ) := by exact_mod_cast htot
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
end Diameter100.Scales

