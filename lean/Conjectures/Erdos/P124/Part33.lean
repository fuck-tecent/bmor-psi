import Conjectures.Erdos.P124.Part32
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPGLiftPivot
open Finset Filter Module
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι κ : Type*} {v : ι → E}

noncomputable def epgColRank (v : ι → E) := finrank ℝ (Submodule.span ℝ (Set.range v))

lemma epg_rank_zero : epgColRank v = 0 ↔ ∀ i, v i = 0 := by
  simp [epgColRank,Submodule.finrank_eq_zero,Submodule.span_eq_bot]

lemma epg_sup_rank (U V : Submodule ℝ E) :
    finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ finrank ℝ U + finrank ℝ V := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

lemma epg_indep_pivot (hi : LinearIndependent ℝ v) (i : ι) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ (v i)=1 ∧ ∀ j, j ≠ i → ℓ (v j) = 0 := by
  obtain ⟨f,hf⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp hi.repr)
  have he (j : ι) : f (v j) = (Finsupp.single j (1:ℝ)) i := by
    let x : Submodule.span ℝ (Set.range v) :=
      ⟨v j,Submodule.subset_span (Set.mem_range_self _)⟩
    change (f.comp (Submodule.span ℝ (Set.range v)).subtype) x = _
    rw [hf,LinearMap.comp_apply,hi.repr_eq_single j x rfl]
    rfl
  refine ⟨LinearMap.toContinuousLinearMap f,show f (v i)=1 by simp [he],?_⟩
  intro j hj
  change f (v j)=0
  rw [he,Finsupp.single_eq_of_ne (Ne.symm hj)]

lemma epg_omit_column {u : κ → E} {i : κ}
    (hi : u i ≠ 0) (h : ∀ j, j ≠ i → u j ∈ Set.range v) :
    epgColRank u ≤ epgColRank v + 1 := by
  let V := Submodule.span ℝ (Set.range v)
  let W := Submodule.span ℝ {u i}
  have hh : Submodule.span ℝ (Set.range u) ≤ V ⊔ W := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j,rfl⟩
    by_cases hj : j=i
    · subst j
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left (Submodule.subset_span (h j hj))
  exact (Submodule.finrank_mono hh).trans ((epg_sup_rank V W).trans_eq
    (congrArg (fun r => finrank ℝ V + r) (finrank_span_singleton hi)))

lemma epg_pivot (hv : epgColRank v ≠ 0) :
    ∃ ℓ : E →L[ℝ] ℝ, (∃ i, ℓ (v i) ≠ 0) ∧
      epgColRank v ≤ epgColRank (epgRestrict (fun i => ¬ ℓ (v i) ≠ 0) v) + 1 := by
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ v
  have he : epgColRank (v ∘ a) = epgColRank v := congrArg (fun S : Submodule ℝ E => finrank ℝ S) hs
  have hn : Nonempty κ := by
    by_contra! h
    exact hv (he.symm.trans (epg_rank_zero.mpr (fun k => isEmptyElim k)))
  obtain ⟨i⟩ := hn
  obtain ⟨ℓ,hℓ,h⟩ := epg_indep_pivot hi i
  refine ⟨ℓ,⟨a i, hℓ.trans_ne one_ne_zero⟩,he.ge.trans ?_⟩
  refine epg_omit_column (fun hz => one_ne_zero (hℓ.symm.trans ((congrArg ℓ hz).trans (map_zero ℓ)))) ?_
  exact fun j hj => ⟨⟨a j,not_not.mpr (h j hj)⟩,rfl⟩

end EPGLiftPivot

section EPGLiftColumns
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι α : Type*} [Fintype ι] {v : ι → E} {D : ℝ} {b n : ℕ}

def epgTube (F : α → E) (S : Finset α) (D : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ D

noncomputable def epgColumns (v : ι → E) (x : ι → epgLiftX b n) :=
  ∑ i, (epgXNum (x i):ℝ) • v i

lemma epg_column_split (J : ι → Prop) [DecidablePred J] (v : ι → E) (x : ι → epgLiftX b n) :
    epgColumns v x = epgColumns (epgRestrict J v) (epgRestrict J x) +
      epgColumns (epgRestrict (fun i => ¬J i) v) (epgRestrict (fun i => ¬J i) x) :=
  (Fintype.sum_subtype_add_sum_subtype J (fun i => (epgXNum (x i):ℝ) • v i)).symm

lemma epg_column_right (J : ι → Prop) [DecidablePred J] (v : ι → E)
    {S T : Finset (ι → epgLiftX b n)} (h : epgTube (epgColumns v) S D)
    (ht : T ⊆ S) (hx : ∀ x ∈ T, ∀ y ∈ T, epgRestrict J x = epgRestrict J y) :
    epgTube (epgColumns (epgRestrict (fun i => ¬J i) v))
      (T.image (epgRestrict (fun i => ¬J i))) D := by
  intro x h1 y h2
  obtain ⟨x,hx1,rfl⟩ := mem_image.mp h1
  obtain ⟨y,hx2,rfl⟩ := mem_image.mp h2
  have hh := h x (ht hx1) y (ht hx2)
  rw [epg_column_split J,epg_column_split J v y,hx _ hx1 _ hx2,add_sub_add_left_eq_sub] at hh
  exact hh

lemma epg_column_expose (v : ι → E) (ℓ : E →L[ℝ] ℝ) (x : ι → epgLiftX b n) :
    ℓ (epgColumns v x) = epgRow (epgRestrict (fun i => ℓ (v i) ≠ 0) (ℓ ∘ v)) epgXNum
      (epgRestrict (fun i => ℓ (v i) ≠ 0) x) := by
  rw [epgColumns,map_sum,← Fintype.sum_subtype_add_sum_subtype (fun i => ℓ (v i) ≠ 0)]
  have he (i : {j // ¬ ℓ (v j) ≠ 0}) : ℓ ((epgXNum (x i.val):ℝ) • v i.val)=0 := by
    rw [map_smul,not_not.mp i.property,smul_zero]
  simp only [he,sum_const_zero,add_zero,epgRow,epgRestrict,Function.comp_apply,map_smul,
    smul_eq_mul,mul_comm]

lemma epg_column_left (ℓ : E →L[ℝ] ℝ) {S : Finset (ι → epgLiftX b n)}
    (h : epgTube (epgColumns v) S D) :
    epgDiam (epgRow (epgRestrict (fun i => ℓ (v i) ≠ 0) (ℓ ∘ v)) epgXNum)
      (S.image (epgRestrict (fun i => ℓ (v i) ≠ 0))) (‖ℓ‖*D) := by
  intro x h1 y h2
  obtain ⟨x,hx1,rfl⟩ := mem_image.mp h1
  obtain ⟨y,hx2,rfl⟩ := mem_image.mp h2
  rw [← epg_column_expose,← epg_column_expose,← map_sub,← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h _ hx1 _ hx2) (norm_nonneg ℓ))

end EPGLiftColumns

section EPGLiftDecay
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a g D τ ε : ℝ} {b n d m k k' l r : ℕ}

noncomputable def epgColSave (b : ℕ) (g : ℝ) (k m : ℕ) :=
  k*epfAtom b + (m-2*k:ℝ)*g

lemma epg_save_inc (hg : g=0 ∨ g=epgGap b) (h : k ≤ k') (m : ℕ) :
    epgColSave b g k m ≤ epgColSave b g k' m := by
  obtain ⟨hg',ha⟩ := epg_gap_nn b
  have hh : 2*g ≤ epfAtom b := by rcases hg with rfl|rfl <;> linarith
  have hk : (k:ℝ) ≤ k' := by exact_mod_cast h
  unfold epgColSave
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hh)]

lemma epg_column_join (hg : g=0 ∨ g=epgGap b) (h : k ≤ k'+1)
    (hc : l+r=m) (ε : ℝ) (n : ℕ) :
    Real.exp (-(epfAtom b+(l-2:ℝ)*g-ε/2)*epgLen b n) *
      Real.exp (-(epgColSave b g k' r-ε/2)*epgLen b n) ≤
    Real.exp (-(epgColSave b g k m-ε)*epgLen b n) := by
  subst m
  rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (epg_len_nn b n)
  have hh := epg_save_inc hg h (l+r)
  unfold epgColSave at hh ⊢
  push_cast at hh ⊢
  linarith only [hh]

lemma epg_column_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hD : 0 ≤ D) (hg : g=0 ∨ g=epgGap b)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E)
    (hv : g=0 ∨ ∀ i, v i ≠ 0) (hm : Fintype.card ι ≤ 12) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (ι → epgLiftX b n), epgTube (epgColumns v) S D →
      (∑ x ∈ S, ∏ i, epgXWt p (x i)) ≤
        Real.exp (-(epgColSave b g (epgColRank v) (Fintype.card ι)-ε)*epgLen b n) := by
  generalize heq : Fintype.card ι = m at hm ⊢
  induction m using Nat.strong_induction_on generalizing ι ε with
  | ind m ih =>
    by_cases hz : epgColRank v = 0
    · have h0 : epgColSave b g (epgColRank v) m=0 := by
        rcases hv with h0|h0
        · simp [epgColSave,h0,hz]
        have hi : IsEmpty ι := ⟨fun i => (h0 i) (epg_rank_zero.mp hz i)⟩
        simp [epgColSave,← heq,hz]
      refine Eventually.of_forall (fun n S _ =>
        (epg_all_mass _ (epg_xwt_nonneg hb h) (epg_xwt_sum hb h n) S).trans ?_)
      rw [h0,zero_sub,neg_neg]
      exact Real.one_le_exp (mul_nonneg he.le (epg_len_nn b n))
    obtain ⟨ℓ,⟨i,hi⟩,hr⟩ := epg_pivot hz
    let J (j : ι) := ℓ (v j) ≠ 0
    let R (j : ι) := ¬J j
    have hc : Fintype.card (Subtype J) + Fintype.card (Subtype R) = m :=
      (epg_restrict_card J).trans heq
    have hne : Nonempty (Subtype J) := ⟨⟨i,hi⟩⟩
    have hp : 0 < Fintype.card (Subtype J) := Fintype.card_pos
    have hv' : g=0 ∨ ∀ j, epgRestrict R v j ≠ 0 :=
      hv.imp_right (fun hs j => hs j.val)
    have hright := ih (Fintype.card (Subtype R)) (by omega)
      (epgRestrict R v) hv' (half_pos he) rfl (by omega)
    have hleft := epg_row_decay ht hb h hne (by omega)
      (a:=epgRestrict J (ℓ ∘ v)) (fun j => j.property)
      (mul_nonneg (norm_nonneg ℓ) hD) hg (half_pos he)
    filter_upwards [hleft,hright] with n hl hr'
    intro S hs
    refine le_trans ?_ (epg_column_join hg hr hc ε n)
    exact epg_mass_columns J _ (epg_xwt_nonneg hb h) (Real.exp_pos _).le
      (hl _ (epg_column_left ℓ hs)) (fun T ht hx => hr' _ (epg_column_right J v hs ht hx))

end EPGLiftDecay

section EPGLiftSigned
open Finset Filter Module
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : Fin 12 → E} {s : Fin 12 → ℤ} {b n : ℕ}

def epgCover (s : Fin 12 → ℤ) (v : Fin 12 → E) :=
  ∃ ℓ : E →L[ℝ] ℝ, ∀ i, ℓ (v i)=s i

noncomputable def epgSigned (s : Fin 12 → ℤ) (v : Fin 12 → E) (i : Fin 12) :=
  (v i,(s i:ℝ))

omit [FiniteDimensional ℝ E] in
lemma epg_sign_real (hs : ∀ i, |s i|=1) (i : Fin 12) : (s i:ℝ) ≠ 0 := by
  intro hi
  have hh : s i = 0 := Int.cast_eq_zero.mp hi
  simpa [hh] using hs i

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma epg_sign_nonzero (hs : ∀ i, |s i|=1) (v : Fin 12 → E) (i : Fin 12) :
    epgSigned s v i ≠ 0 := fun h => epg_sign_real hs i (congrArg Prod.snd h)

omit [FiniteDimensional ℝ E] in
lemma epg_cover_nonzero (hs : ∀ i, |s i|=1) (hc : epgCover s v) (i : Fin 12) :
    v i ≠ 0 := by
  obtain ⟨ℓ,hℓ⟩ := hc
  intro h
  exact epg_sign_real hs i ((hℓ i).symm.trans (by rw [h,map_zero]))

lemma epg_cover_rank (h : ¬epgCover s v) :
    epgColRank v + 1 ≤ epgColRank (epgSigned s v) := by
  let W := Submodule.span ℝ (Set.range (epgSigned s v))
  let F := LinearMap.fst ℝ E ℝ
  let f := F.domRestrict W
  have hF : F '' (Set.range (epgSigned s v)) = Set.range v := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  have hr : LinearMap.range f = Submodule.span ℝ (Set.range v) := by
    rw [show f = F.domRestrict W from rfl,LinearMap.range_domRestrict]
    exact (Submodule.map_span F _).trans (congrArg (Submodule.span ℝ) hF)
  have hk : finrank ℝ (LinearMap.ker f) ≠ 0 := by
    intro hz
    obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.mp hz)
    let L := (LinearMap.snd ℝ E ℝ).comp (W.subtype.comp g)
    refine h ⟨LinearMap.toContinuousLinearMap L,?_⟩
    intro i
    let x : W := ⟨epgSigned s v i,Submodule.subset_span (Set.mem_range_self _)⟩
    have hh : g (v i) = x := LinearMap.congr_fun hg x
    change ((g (v i)).val).2 = _
    rw [hh]
    rfl
  change _ ≤ finrank ℝ W
  rw [← f.finrank_range_add_finrank_ker,hr]
  exact Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr hk) _

def epgSignTotal (s : Fin 12 → ℤ) (x : Fin 12 → epgLiftX b n) :=
  ∑ i, s i * epgXNum (x i)

omit [FiniteDimensional ℝ E] in
lemma epg_signed_tube {D : ℝ} (hD : 0 ≤ D) {S : Finset (Fin 12 → epgLiftX b n)}
    (h : epgTube (epgColumns v) S D)
    (ht : ∀ x ∈ S, ∀ y ∈ S, epgSignTotal s x = epgSignTotal s y) :
    epgTube (epgColumns (epgSigned s v)) S D := by
  have he (x : Fin 12 → epgLiftX b n) :
      epgColumns (epgSigned s v) x = (epgColumns v x,(epgSignTotal s x:ℝ)) := by
    ext
    · simp [epgColumns,epgSigned,Prod.fst_sum]
    · simp [epgColumns,epgSigned,Prod.snd_sum,epgSignTotal,mul_comm]
  intro x hx y hy
  rw [he,he,ht x hx y hy,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact max_le (h x hx y hy) (by simpa using hD)

omit [FiniteDimensional ℝ E] in
lemma epg_sign_cover (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ i, ℓ (v i)=s i)
    (x : Fin 12 → epgLiftX b n) : ℓ (epgColumns v x) = epgSignTotal s x := by
  simp [epgColumns,epgSignTotal,hℓ,mul_comm]

end EPGLiftSigned

section EPGLiftLocal
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a s t τ ε : ℝ} {b n d m : ℕ} {aux : Bool}

abbrev epgLocal (aux : Bool) (b n : ℕ) := Fin n → epgLiftDigit aux b
abbrev epgLocalPair (aux : Bool) (b n : ℕ) :=
  (Fin 12 → epgLiftX b n) × (Fin n → epgMaskDigit aux b)

def epgLocalX (x : epgLocal aux b n) (i : Fin 12) (j : Fin n) := (x j).1 i
def epgLocalZ (x : epgLocal aux b n) (j : Fin n) := (x j).2

def epgLocalMap (x : epgLocal aux b n) : epgLocalPair aux b n :=
  (epgLocalX x,epgLocalZ x)

noncomputable def epgLocalWt (p : ℕ → ℕ → ℝ) (x : epgLocal aux b n) :=
  ∏ j, epgLiftProb p (x j)

noncomputable def epgLocalPairWt (p : ℕ → ℕ → ℝ) (x : epgLocalPair aux b n) :=
  (∏ i, epgXWt p (x.1 i)) * epgMaskWt x.2

def epgPairTotal (s : Fin 12 → ℤ) (x : epgLocalPair aux b n) :=
  epgSignTotal s x.1 + epgMaskTotal x.2

lemma epg_local_inj (x y : epgLocal aux b n)
    (hx : epgLocalX x = epgLocalX y) (hz : epgLocalZ x = epgLocalZ y) : x=y := by
  funext j
  exact Prod.ext (funext fun i => congrFun (congrFun hx i) j) (congrFun hz j)

lemma epg_local_map_inj : Function.Injective (epgLocalMap (aux:=aux) (b:=b) (n:=n)) :=
  fun x y h => epg_local_inj x y (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma epg_local_wt (p : ℕ → ℕ → ℝ) (x : epgLocal aux b n) :
    epgLocalWt p x = (∏ i, epgXWt p (epgLocalX x i)) * epgMaskWt (epgLocalZ x) := by
  rw [epgLocalWt]
  simp only [epgLiftProb,prod_mul_distrib,epgMaskWt,epgXWt,epgLocalX,epgLocalZ]
  congr 1
  exact Finset.prod_comm

lemma epg_local_idx (s : Fin 12 → ℤ) (x : epgLocal aux b n) :
    epgLiftIndex s x = epgSignTotal s (epgLocalX x) + epgMaskTotal (epgLocalZ x) := rfl

lemma epg_local_total (s : Fin 12 → ℤ) (x : epgLocal aux b n) :
    epgPairTotal s (epgLocalMap x) = epgLiftIndex s x := rfl

lemma epg_pair_wt_nonneg (hb : epfModel B p) (h : b ∈ B) (x : epgLocalPair aux b n) :
    0 ≤ epgLocalPairWt p x :=
  mul_nonneg (prod_nonneg fun _ _ => epg_xwt_nonneg hb h _) (epg_mask_wt_positive _).le

lemma epg_lift_prob_nonneg (hb : epfModel B p) (h : b ∈ B) (z : epgLiftDigit aux b) :
    0 ≤ epgLiftProb p z :=
  mul_nonneg (prod_nonneg fun _ _ => hb.nonneg _ h _) (epg_mask_prob_positive _).le

lemma epg_local_sum (S : Finset (epgLocal aux b n)) :
    ∑ x ∈ S, epgLocalWt p x = ∑ y ∈ S.image epgLocalMap, epgLocalPairWt p y := by
  rw [sum_image epg_local_map_inj.injOn]
  exact sum_congr rfl fun x _ => epg_local_wt _ _

lemma epg_local_mass (hb : epfModel B p) (h : b ∈ B) (S : Finset (epgLocal aux b n)) :
    ∑ x ∈ S, epgLocalWt p x ≤ 1 := by
  rw [epg_local_sum]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => epg_pair_wt_nonneg hb h x)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [epgLocalPairWt,← mul_sum,epg_mask_wt_sum,mul_one]
  rw [← Fintype.prod_sum (fun _ : Fin 12 => (fun x : epgLiftX b n => epgXWt p x))]
  simp only [epg_xwt_sum hb h,prod_const_one]

end EPGLiftLocal

section EPGLiftRaw
open Finset Filter ComplexConjugate
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a τ ε : ℝ} {b n d m M : ℕ} {aux : Bool}
    [NeZero M] {s : Fin 12 → ℤ}

lemma epg_norm_signed (h : ∀ i, |s i|=1) (i : Fin 12) (k : ZMod M) :
    ‖epgWave (fun x : epgLiftX b n => epgXWt p x) (fun x => s i * epgXNum x) k‖ =
      ‖epgWave (fun x : epgLiftX b n => epgXWt p x) epgXNum k‖ := by
  have hh : s i = 1 ∨ s i = -1 := by
    rcases le_total 0 (s i) with h'|h'
    · exact Or.inl ((abs_of_nonneg h').symm.trans (h i))
    · exact Or.inr (by linarith only [(abs_of_nonpos h').symm.trans (h i)])
  rcases hh with hh|hh <;> simp only [hh,one_mul,neg_mul,epg_wave_neg,RCLike.norm_conj]

lemma epg_norm_signed_prod (h : ∀ i, |s i|=1) (k : ZMod M) :
    ‖epgWave (fun x : Fin 12 → epgLiftX b n => ∏ i, epgXWt p (x i)) (epgSignTotal s) k‖ =
      ‖epgWave (fun x : epgLiftX b n => epgXWt p x) epgXNum k‖ ^ 12 := by
  unfold epgSignTotal
  rw [epg_wave_prod (A:=fun _ : Fin 12 => epgLiftX b n) (fun _ x => epgXWt p x)
    (fun i x => s i * epgXNum x),norm_prod]
  simp only [epg_norm_signed h,prod_const,card_univ,Fintype.card_fin]

lemma epg_norm_lift (h : ∀ i, |s i|=1) (k : ZMod M) :
    ‖epgWave (fun x : epgLocalPair aux b n => epgLocalPairWt p x) (epgPairTotal s) k‖ =
      ∏ j ∈ range n, (‖epfRay b (p b) ((k.val / (M:ℝ)) * (b:ℝ)^j)‖^12 *
        epgMask aux b ((k.val / (M:ℝ)) * (b:ℝ)^j)) := by
  unfold epgLocalPairWt epgPairTotal
  rw [epg_wave_add (fun x : Fin 12 → epgLiftX b n => ∏ i, epgXWt p (x i))
    (fun z : Fin n → epgMaskDigit aux b => epgMaskWt z) (epgSignTotal s) epgMaskTotal,
    norm_mul,epg_norm_signed_prod h,epg_xwave,norm_prod,← prod_pow,epg_mask_grid,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (prod_nonneg fun _ _ => (epg_mask_pos _ _ _).le),prod_mul_distrib]

noncomputable def epgRaw (aux : Bool) (b : ℕ) :=
  if aux then (if b=4 then 0.98663 else epfTwelve b) else epfMasked b

lemma epg_raw_rate (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epfRate b (fun x => ‖epfRay b (p b) x‖^12 * epgMask aux b x) (1-epgRaw aux b) := by
  cases aux
  · exact ht.ordinary b h
  by_cases hh : b=4
  · subst b
    exact ht.auxiliary
  simpa [epgRaw,epgMask,epfVA,hh] using ht.twelve b h

lemma epg_raw_bound (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (aux : Bool) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n), ∀ z : ℤ,
      (∀ x ∈ S, epgLiftIndex s x = z) →
      ∑ x ∈ S, epgLocalWt p x ≤ Real.exp (-(epgRaw aux b-ε)*epgLen b n) := by
  have hp := hb.radix b h
  filter_upwards [epg_grid_bound hp (epg_raw_rate ht h aux) he] with n hn
  intro S z hz
  have hi : NeZero (b^n) := ⟨by positivity⟩
  rw [epg_local_sum]
  have hh (y : epgLocalPair aux b n) (hy : y ∈ S.image epgLocalMap) :
      (epgPairTotal s y : ZMod (b^n)) = z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [epg_local_total,hz x hx]
  refine (epg_mean_le (epg_pair_wt_nonneg hb h) _ _ _ hh).trans ?_
  simp only [epgMean,epg_norm_lift hs]
  exact hn hi

end EPGLiftRaw

section EPGLiftCover
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}
    {v : Fin 12 → E} {s : Fin 12 → ℤ} {aux : Bool}

def epgRetain (aux : Bool) (d b : ℕ) := aux = false ∨ b ≠ d

def epgExact (s : Fin 12 → ℤ) (d : ℕ) (S : Finset (epgLocal aux b n)) :=
  ∀ x ∈ S, ∀ y ∈ S, epgRetain aux d b → epgLiftIndex s x = epgLiftIndex s y

lemma epg_mask_small (ht : epfTriple B p d τ) (h : b ∈ B) (hD : 0 ≤ D)
    {S : Finset (Fin n → epgMaskDigit aux b)}
    (hd : ∀ x ∈ S, ∀ y ∈ S, |(epgMaskTotal x:ℝ)-epgMaskTotal y| ≤ D) :
    ∑ i ∈ S, epgMaskWt i ≤ (D+1)*Real.exp (-epgBeta aux b*epgLen b n) := by
  refine epg_split_int epgMaskTotal _ hD (Real.exp_pos _).le hd ?_
  intro T _ z hz
  rcases T.eq_empty_or_nonempty with hT|⟨x,hx⟩
  · rw [hT,sum_empty]
    exact (Real.exp_pos _).le
  have hh : T={x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => ?_⟩
    exact epg_mask_total_inj (epg_radix3 ht h) n
      (congrArg Int.cast ((hz y hy).trans (hz x hx).symm))
  rw [hh,sum_singleton]
  exact epg_mask_wt_bound ht h x

lemma epg_mask_sub (S : Finset (Fin n → epgMaskDigit aux b)) :
    ∑ i ∈ S, epgMaskWt i ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => (epg_mask_wt_positive x).le)).trans_eq (epg_mask_wt_sum aux b n)

omit [FiniteDimensional ℝ E] in
lemma epg_mask_cover (ht : epfTriple B p d τ) (h : b ∈ B)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ i, ℓ (v i)=s i)
    {S : Finset (epgLocal aux b n)}
    (htube : epgTube (epgColumns v ∘ epgLocalX) S 1) (hz : epgExact s d S) :
    ∑ i ∈ S.image epgLocalZ, epgMaskWt i ≤
      (‖ℓ‖+1)*Real.exp (-epgBeta aux b*epgLen b n) := by
  by_cases hr : epgRetain aux d b
  · refine epg_mask_small ht h (norm_nonneg ℓ) ?_
    intro z h1 z' h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
    have hh := congrArg (Int.cast (R:=ℝ)) (hz x hx y hy hr)
    simp only [epg_local_idx,Int.cast_add,← epg_sign_cover ℓ hℓ] at hh
    have he : (epgMaskTotal (epgLocalZ x):ℝ)-epgMaskTotal (epgLocalZ y) =
        ℓ (epgColumns v (epgLocalX y) - epgColumns v (epgLocalX x)) := by
      rw [map_sub]
      linarith only [hh]
    rw [he,← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (htube _ hy _ hx)
      (norm_nonneg ℓ)).trans_eq (mul_one _))
  have hz : epgBeta aux b=0 := by
    simp only [epgRetain,not_or,ne_eq,not_not] at hr
    rcases hr with ⟨hh,rfl⟩
    cases aux
    · contradiction
    rcases ht.last with rfl|rfl <;> norm_num [epgBeta,epfBetaA]
  rw [hz,neg_zero,zero_mul,Real.exp_zero,mul_one]
  exact (epg_mask_sub _).trans (le_add_of_nonneg_left (norm_nonneg ℓ))

omit [FiniteDimensional ℝ E] in
lemma epg_local_tube_sub {S T : Finset (epgLocal aux b n)}
    (h : epgTube (epgColumns v ∘ epgLocalX) S 1) (ht : T ⊆ S) :
    epgTube (epgColumns v) (T.image epgLocalX) 1 := by
  intro z h1 z' h2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
  exact h _ (ht hx) _ (ht hy)

lemma epg_covered_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (hc : epgCover s v) (aux : Bool) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgColumns v ∘ epgLocalX) S 1 → epgExact s d S →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp (-(epgColSave b (epgGap b) (epgColRank v) 12+epgBeta aux b-ε)*epgLen b n) := by
  let k := epgColSave b (epgGap b) (epgColRank v) 12
  have hX := epg_column_decay ht hb h zero_le_one (Or.inr rfl)
    v (Or.inr (epg_cover_nonzero hs hc)) (by simp) (half_pos he)
  rw [Fintype.card_fin] at hX
  obtain ⟨ℓ,hℓ⟩ := hc
  filter_upwards [hX,epg_absorb_save (hb.radix _ h)
    (show k+epgBeta aux b-ε < k+epgBeta aux b-ε/2 by linarith) (‖ℓ‖+1)] with n hX hn
  intro S htube hz
  refine le_trans ?_ hn
  let A := (‖ℓ‖+1)*Real.exp (-epgBeta aux b*epgLen b n)
  let C := Real.exp (-(k-ε/2)*epgLen b n)
  refine le_trans (b:=A*C) ?_ ?_
  · refine epg_mass_product (l:=epgLocalZ) (r:=epgLocalX)
      (fun x y h1 h2 => epg_local_inj x y h2 h1)
      (a:=fun z => epgMaskWt z) (b:=fun x => ∏ i, epgXWt p (x i))
      (fun _ => (epg_mask_wt_positive _).le) (Real.exp_pos _).le
      (fun x => (epg_local_wt _ _).trans (mul_comm _ _)) (epg_mask_cover ht h ℓ hℓ htube hz)
      (fun T hs _ => hX _ (epg_local_tube_sub htube hs))
  · unfold A C
    rw [mul_assoc,← Real.exp_add]
    exact le_of_eq (congrArg (_*·) (congrArg Real.exp (by ring)))

end EPGLiftCover

section EPGLiftUncovered
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}
    {v : Fin 12 → E} {s : Fin 12 → ℤ} {aux : Bool}

lemma epg_mask_fix {S : Finset (epgLocal aux b n)} (hA : 0 ≤ a)
    (h : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, epgLocalZ x = epgLocalZ y) →
       (∑ x ∈ T.image epgLocalX, ∏ i, epgXWt p (x i)) ≤ a) :
    ∑ x ∈ S, epgLocalWt p x ≤ a := by
  refine le_trans ?_ (one_mul a).le
  exact epg_mass_product (l:=epgLocalZ) (r:=epgLocalX)
    (fun x y h1 h2 => epg_local_inj x y h2 h1)
    (a:=fun z => epgMaskWt z) (b:=fun x => ∏ i, epgXWt p (x i))
    (fun _ => (epg_mask_wt_positive _).le) hA
    (fun x => (epg_local_wt _ _).trans (mul_comm _ _)) (epg_mask_sub _) h

lemma epg_uncovered_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (hc : ¬epgCover s v)
    (hr : epgRetain aux d b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgColumns v ∘ epgLocalX) S 1 → epgExact s d S →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp (-(epgColSave b (epgGap b) (epgColRank v+1) 12-ε)*epgLen b n) := by
  have hX := epg_column_decay ht hb h zero_le_one (Or.inr rfl)
    (epgSigned s v) (Or.inr (epg_sign_nonzero hs v)) (by simp) he
  rw [Fintype.card_fin] at hX
  filter_upwards [hX] with n hn
  intro S htube hz
  refine epg_mask_fix (Real.exp_pos _).le ?_
  intro T ht hw
  have hp : ∀ x ∈ T.image epgLocalX, ∀ y ∈ T.image epgLocalX,
      epgSignTotal s x = epgSignTotal s y := by
    intro x h1 y h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
    have hh := hz x (ht hx) y (ht hy) hr
    rw [epg_local_idx,epg_local_idx,hw _ hx _ hy,add_left_inj] at hh
    exact hh
  refine (hn _ (epg_signed_tube zero_le_one (epg_local_tube_sub htube ht) hp)).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (sub_le_sub_right (epg_save_inc (Or.inr rfl) (epg_cover_rank hc) 12) ε)) (epg_len_nn b n))

lemma epg_dropped_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (v : Fin 12 → E) (aux : Bool) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgColumns v ∘ epgLocalX) S 1 →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp (-(epgColSave b 0 (epgColRank v) 12-ε)*epgLen b n) := by
  have hX := epg_column_decay ht hb h zero_le_one (Or.inl rfl)
    v (Or.inl rfl) (by simp) he
  rw [Fintype.card_fin] at hX
  filter_upwards [hX] with n hn
  exact fun _ htube => epg_mask_fix (Real.exp_pos _).le
    (fun T hs _ => hn _ (epg_local_tube_sub htube hs))

noncomputable def epgLocalSave (aux : Bool) (d b k : ℕ) (cover : Prop) : ℝ :=
  if k=0 then (if epgRetain aux d b then epgRaw aux b else 0)
  else if cover then epgColSave b (epgGap b) k 12 + epgBeta aux b
  else if epgRetain aux d b then epgColSave b (epgGap b) (k+1) 12
  else epgColSave b 0 k 12

lemma epg_local_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (v : Fin 12 → E) (aux : Bool) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgColumns v ∘ epgLocalX) S 1 → epgExact s d S →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp (-(epgLocalSave aux d b (epgColRank v) (epgCover s v)-ε)*epgLen b n) := by
  unfold epgLocalSave
  by_cases hk : epgColRank v=0
  · rw [ite_eq_left hk]
    by_cases hr : epgRetain aux d b
    · rw [ite_eq_left hr]
      filter_upwards [epg_raw_bound ht hb h hs aux he] with n hn
      intro S _ hz
      rcases S.eq_empty_or_nonempty with hS|⟨x,hx⟩
      · rw [hS,sum_empty]
        exact (Real.exp_pos _).le
      exact hn S _ (fun y hy => hz y hy x hx hr)
    rw [ite_eq_right hr,zero_sub,neg_neg]
    exact Eventually.of_forall fun n S _ _ => (epg_local_mass hb h S).trans
      (Real.one_le_exp (mul_nonneg he.le (epg_len_nn b n)))
  rw [ite_eq_right hk]
  by_cases hc : epgCover s v
  · rw [ite_eq_left hc]
    exact epg_covered_decay ht hb h hs hc aux he
  rw [ite_eq_right hc]
  by_cases hr : epgRetain aux d b
  · rw [ite_eq_left hr]
    exact epg_uncovered_decay ht hb h hs hc hr he
  rw [ite_eq_right hr]
  filter_upwards [epg_dropped_decay ht hb h v aux he] with n hn
  exact fun S htube _ => hn S htube

end EPGLiftUncovered

section EPGLiftSavings
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}

lemma epg_save_three (hd : d=6 ∨ d=7) (aux : Bool) (k : ℕ) (cover : Prop) :
    epgDelta aux d+k ≤
      epgLocalSave aux d 81 k cover +
        (epgLocalSave aux d 4 k cover + epgLocalSave aux d d k cover) := by
  by_cases hk : k=0
  · subst k
    rcases hd with rfl|rfl <;> cases aux <;>
      norm_num [epgDelta,epgLocalSave,epgRetain,epgRaw,epfMasked,epfTwelve,epfSel]
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rcases hd with rfl|rfl <;> cases aux <;> by_cases hc : cover <;>
    norm_num [epgDelta,epgLocalSave,epgRetain,hk,hc,epgColSave,epgBeta,epfBetaA,epfBeta,
      epgGap,epfTwelve,epfAtom,epfSel] <;> linarith only [h]

lemma epg_save_total (ht : epfTriple B p d τ) (aux : Bool) (k : ℕ) (cover : Prop) :
    epgDelta aux d+k ≤ ∑ b : B, epgLocalSave aux d b.val k cover := by
  rw [sum_coe_sort B (fun b => epgLocalSave aux d b k cover),ht.radices]
  have h1 : (81:ℕ) ∉ ({4,d} : Finset ℕ) := by rcases ht.last with rfl|rfl <;> decide
  have h2 : (4:ℕ) ∉ ({d} : Finset ℕ) := by rcases ht.last with rfl|rfl <;> decide
  rw [sum_insert h1,sum_insert h2,sum_singleton]
  exact epg_save_three ht.last aux k cover

end EPGLiftSavings

section EPGLiftSeparate
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}
    {v : Fin 12 → E} {s : Fin 12 → ℤ} {aux : Bool} {u : E}

noncomputable def epgPlacedIndex (s : Fin 12 → ℤ) (d : ℕ) (x : epgLocal aux b n) : ℤ :=
  if epgRetain aux d b then epgLiftIndex s x else 0

noncomputable def epgPlaced (s : Fin 12 → ℤ) (d : ℕ) (v : Fin 12 → E) (u : E)
    (x : epgLocal aux b n) :=
  epgColumns v (epgLocalX x) + (epgPlacedIndex s d x : ℝ) • u

noncomputable def epgLiftLoss (v : Fin 12 → E) (u : E) : ℝ :=
  if u ∈ Submodule.span ℝ (Set.range v) then 1 else 0

omit [FiniteDimensional ℝ E] in
lemma epg_col_mem (v : Fin 12 → E) (x : Fin 12 → epgLiftX b n) :
    epgColumns v x ∈ Submodule.span ℝ (Set.range v) :=
  Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

lemma epg_separate {V : Submodule ℝ E} (hu : u ∉ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ V, ∀ t : ℝ, ‖x+t • u‖ ≤ 1 → |t| ≤ C := by
  obtain ⟨r,hr,hV⟩ := Metric.isOpen_iff.mp
    V.closed_of_finiteDimensional.isOpen_compl u (Set.mem_compl hu)
  refine ⟨1/r,by positivity,?_⟩
  intro x hx t ht
  by_contra! h
  have ht0 : t ≠ 0 := abs_pos.mp ((by positivity : 0 < 1/r).trans h)
  have he : t⁻¹ • (x+t • u) = (t⁻¹ • x) + u := by rw [smul_add,inv_smul_smul₀ ht0]
  have hw : -(t⁻¹ • x) ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,neg_sub_left, norm_neg,add_comm,← he,norm_smul,
      Real.norm_eq_abs,abs_inv]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt ?_
    rw [mul_one,← one_div]
    exact (div_lt_iff₀' (abs_pos.mpr ht0)).mpr ((div_lt_iff₀ hr).mp h)
  exact hV hw (V.neg_mem (V.smul_mem _ hx))

lemma epg_mask_abs (hb : 3 ≤ b) (x : Fin n → epgMaskDigit aux b) :
    |(epgMaskTotal x:ℝ)| ≤ (↑(b^n:ℕ):ℝ) := by
  have hb' : 0 < b := by omega
  rw [epg_mask_total_eq hb,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr (epNatRay_lt hb' _).le),(sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr (epNatRay_lt hb' _).le)⟩

lemma epg_sign_abs (hb : 0 < b) (hs : ∀ i, |s i|=1) (x : Fin 12 → epgLiftX b n) :
    |(epgSignTotal s x:ℝ)| ≤ 12*(↑(b^n:ℕ):ℝ) := by
  rw [epgSignTotal,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 12) : |((s i * epgXNum (x i):ℤ):ℝ)| ≤ (↑(b^n:ℕ):ℝ) := by
    rw [Int.cast_mul,abs_mul,← Int.cast_abs,hs,Int.cast_one,one_mul]
    exact epg_xnum_bound hb _
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)

lemma epg_index_abs (hb : 3 ≤ b) (hs : ∀ i, |s i|=1) (d : ℕ) (x : epgLocal aux b n) :
    |(epgPlacedIndex s d x:ℝ)| ≤ 13*(↑(b^n:ℕ):ℝ) := by
  unfold epgPlacedIndex
  split
  · rw [epg_local_idx,Int.cast_add]
    refine (abs_add_le _ _).trans ?_
    linarith only [epg_sign_abs (by omega : 0 < b) hs (epgLocalX x),
      epg_mask_abs hb (epgLocalZ x)]
  rw [Int.cast_zero,abs_zero]
  positivity

end EPGLiftSeparate

section EPGLiftPlaced
open Finset Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}
    {v : Fin 12 → E} {s : Fin 12 → ℤ} {aux : Bool} {u : E}

lemma epg_placed_diam (h : 3 ≤ b) (hs : ∀ i, |s i|=1) (d : ℕ) (v : Fin 12 → E)
    (u : E) (aux : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x y : epgLocal aux b n,
      ‖epgPlaced s d v u x - epgPlaced s d v u y‖ ≤ 1 →
      |(epgPlacedIndex s d x:ℝ)-epgPlacedIndex s d y| ≤
        C*Real.exp (epgLiftLoss v u*epgLen b n) := by
  by_cases hu : u ∈ Submodule.span ℝ (Set.range v)
  · refine ⟨26,by norm_num,?_⟩
    intro n x y _
    have hb : 0 < (b:ℝ) := by positivity
    rw [epgLiftLoss,ite_eq_left hu,one_mul,epgLen,Real.exp_nat_mul,Real.exp_log hb]
    refine (abs_sub _ _).trans ?_
    have h1 := epg_index_abs h hs d x
    have h2 := epg_index_abs h hs d y
    rw [Nat.cast_pow] at h1 h2
    linarith only [h1,h2]
  obtain ⟨C,hC,h'⟩ := epg_separate hu
  refine ⟨C,hC,?_⟩
  intro n x y hh
  rw [epgLiftLoss,ite_eq_right hu,zero_mul,Real.exp_zero,mul_one]
  refine h' _ (Submodule.sub_mem _ (epg_col_mem v (epgLocalX x))
    (epg_col_mem v (epgLocalX y))) _ ?_
  rw [sub_smul,sub_add_sub_comm]
  exact hh

omit [FiniteDimensional ℝ E] in
lemma epg_placed_const {T : Finset (epgLocal aux b n)}
    (ht : epgTube (epgPlaced s d v u) T 1) {z : ℤ}
    (hz : ∀ x ∈ T, epgPlacedIndex s d x = z) :
    epgTube (epgColumns v ∘ epgLocalX) T 1 ∧ epgExact s d T := by
  constructor
  · intro x hx y hy
    have h := ht x hx y hy
    rw [epgPlaced,epgPlaced,hz x hx,hz y hy,add_sub_add_right_eq_sub] at h
    exact h
  intro x hx y hy hr
  simpa only [epgPlacedIndex,ite_eq_left hr] using (hz x hx).trans (hz y hy).symm

noncomputable def epgPlacedRate (s : Fin 12 → ℤ) (d b : ℕ) (v : Fin 12 → E)
    (u : E) (aux : Bool) :=
  epgLiftLoss v u - epgLocalSave aux d b (epgColRank v) (epgCover s v)

omit [FiniteDimensional ℝ E] in
lemma epg_loss_nn (v : Fin 12 → E) (u : E) : 0 ≤ epgLiftLoss v u := by
  unfold epgLiftLoss
  split <;> norm_num

lemma epg_placed_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (v : Fin 12 → E) (u : E) (aux : Bool) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgPlaced s d v u) S 1 →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp ((epgPlacedRate s d b v u aux+ε)*epgLen b n) := by
  obtain ⟨C,hC,hc⟩ := epg_placed_diam (epg_radix3 ht h) hs d v u aux
  filter_upwards [epg_local_decay ht hb h hs v aux (half_pos he),
    epg_absorb (hb.radix _ h) (half_pos he) (C+1)] with n hn hC'
  intro S htube
  let k := epgLocalSave aux d b (epgColRank v) (epgCover s v)
  have he' : C*Real.exp (epgLiftLoss v u*epgLen b n)+1 ≤
      Real.exp (ε/2 * epgLen b n)*Real.exp (epgLiftLoss v u*epgLen b n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
    rw [add_mul,one_mul]
    exact add_le_add_right (Real.one_le_exp (mul_nonneg (epg_loss_nn _ _) (epg_len_nn b n))) _
  refine le_trans (b:=(C*Real.exp (epgLiftLoss v u*epgLen b n)+1)*
    Real.exp (-(k-ε/2)*epgLen b n)) ?_ ?_
  · refine epg_split_int (epgPlacedIndex s d) _ (by positivity) (Real.exp_pos _).le
      (fun x hx y hy => hc n x y (htube x hx y hy)) ?_
    intro T ht z hz
    obtain ⟨h1,h2⟩ := epg_placed_const (v:=v) (u:=u)
      (fun x hx y hy => htube _ (ht hx) _ (ht hy)) hz
    exact hn _ h1 h2
  refine (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,epgPlacedRate]
  unfold k
  exact congrArg Real.exp (by ring)

end EPGLiftPlaced

section EPGLiftAxes
open Finset Filter Module
open scoped Classical
variable {ι : Type*} [Fintype ι] {D e : ℕ}

noncomputable def epgAxis (i : Fin D) : epV D := fun j => if i=j then 1 else 0

noncomputable def epgHead (ι : Type*) [Fintype ι] (i : Fin 12) :=
  epgAxis (i.castAdd (Fintype.card ι))

noncomputable def epgSlot (i : ι) := epgAxis ((Fintype.equivFin ι i).natAdd 12)

lemma epg_axis_expansion (x : epV D) : ∑ i, x i • epgAxis i = x := by
  funext j
  simp [Finset.sum_apply,epgAxis]

lemma epg_axis_sum (x : epV (12+Fintype.card ι)) :
    x = (∑ i, x (i.castAdd (Fintype.card ι)) • epgHead ι i) +
      ∑ i, x ((Fintype.equivFin ι i).natAdd 12) • epgSlot i := by
  refine (epg_axis_expansion x).symm.trans ?_
  rw [Fin.sum_univ_add]
  exact congrArg (_+·) (Fintype.sum_equiv (Fintype.equivFin ι).symm _ _
    (by intro i; simp only [epgSlot,Equiv.apply_symm_apply]))

lemma epg_axis_total (V : Submodule ℝ (epV e))
    (P : epV (12+Fintype.card ι) →L[ℝ] epV e)
    (hp : Function.Surjective P)
    (hh : ∀ i, P (epgHead ι i) ∈ V) (hs : ∀ i : ι, P (epgSlot i) ∈ V) : V = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hp y
  rw [epg_axis_sum x,map_add,map_sum,map_sum]
  exact V.add_mem (V.sum_mem (fun i _ => by rw [map_smul]; exact V.smul_mem _ (hh i)))
    (V.sum_mem (fun i _ => by rw [map_smul]; exact V.smul_mem _ (hs i)))

lemma epg_axis_rank (P : epV (12+Fintype.card ι) →L[ℝ] epV e)
    (hp : Function.Surjective P) :
    (∑ i : ι, epgLiftLoss (P ∘ epgHead ι) (P (epgSlot i))) + (e:ℝ) ≤
      epgColRank (P ∘ epgHead ι) + Fintype.card ι := by
  let V := Submodule.span ℝ (Set.range (P ∘ epgHead ι))
  let J (i : ι) := P (epgSlot i) ∈ V
  let R (i : ι) := ¬J i
  let v (i : Subtype R) := P (epgSlot i.val)
  let W := Submodule.span ℝ (Set.range v)
  have he : V ⊔ W = ⊤ := by
    refine epg_axis_total _ P hp (fun i =>
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))) ?_
    intro i
    by_cases h : J i
    · exact Submodule.mem_sup_left h
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,h⟩,rfl⟩))
  have hw : finrank ℝ W ≤ Fintype.card (Subtype R) := finrank_range_le_card v
  have hh := epg_sup_rank V W
  rw [he,finrank_top,finrank_pi,Fintype.card_fin] at hh
  have hc : Fintype.card (Subtype J) + Fintype.card (Subtype R) = Fintype.card ι :=
    epg_restrict_card J
  have hsum : (∑ i : ι, epgLiftLoss (P ∘ epgHead ι) (P (epgSlot i))) =
      (Fintype.card (Subtype J):ℝ) := by
    change (∑ i : ι, if J i then (1:ℝ) else 0) = _
    rw [← sum_filter,sum_subtype (p:=J) _ (fun i => by simp),sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [hsum]
  have h' : Fintype.card (Subtype J)+e ≤ finrank ℝ V+Fintype.card ι := by omega
  change _ ≤ (finrank ℝ V:ℝ)+Fintype.card ι
  exact_mod_cast h'

end EPGLiftAxes

section EPGLiftExpansion
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m e : ℕ}
    {s : Fin 12 → ℤ} {aux : Bool}

noncomputable def epgSlotDigit (s : Fin 12 → ℤ) (d : ℕ) (z : epgLiftDigit aux b) : ℤ :=
  if epgRetain aux d b then (∑ i, s i * (z.1 i).val) + epgMaskValue z.2 else 0

noncomputable def epgEmbedding (s : Fin 12 → ℤ) (d : ℕ) (b : B)
    (z : epgLiftDigit aux b.val) :=
  (∑ i, ((z.1 i).val:ℝ) • epgHead B i) + (epgSlotDigit s d z:ℝ) • epgSlot b

lemma epg_slot_sum (s : Fin 12 → ℤ) (d : ℕ) (x : epgLocal aux b n) :
    (∑ j, (b:ℝ)^j.val * (epgSlotDigit s d (x j):ℝ)) = epgPlacedIndex s d x := by
  by_cases h : epgRetain aux d b
  · simp only [epgSlotDigit,epgPlacedIndex,ite_eq_left h,epgLiftIndex,epgLiftNum,
      epNatRay,Int.cast_add,Int.cast_sum,Int.cast_pow,Int.cast_natCast,Int.cast_mul,
      Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_add,sum_add_distrib,mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp [epgSlotDigit,epgPlacedIndex,h]

lemma epg_embed_expand (s : Fin 12 → ℤ) (d : ℕ) (b : B)
    (x : epgLocal aux b.val n) :
    epRayVal b.val (epgEmbedding s d b) x =
      epgPlaced s d (epgHead B) (epgSlot b) x := by
  simp only [epRayVal,epgEmbedding,smul_add,Finset.smul_sum,smul_smul,sum_add_distrib,
    epgPlaced,epgColumns,epgXNum,Int.cast_natCast,Int.cast_sum,Int.cast_mul,Int.cast_pow,epNatRay,epgLocalX,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_pow,Finset.sum_smul]
  congr 1
  · rw [sum_comm]
  rw [← Finset.sum_smul,epg_slot_sum]

lemma epg_embed_project (s : Fin 12 → ℤ) (d : ℕ) (b : B)
    (P : epV (12+Fintype.card B) →L[ℝ] epV e)
    (x : epgLocal aux b.val n) :
    P (epRayVal b.val (epgEmbedding s d b) x) =
      epgPlaced s d (P ∘ epgHead B) (P (epgSlot b)) x := by
  simp only [epg_embed_expand,epgPlaced,epgColumns,Function.comp_apply,map_add,map_sum,map_smul]

lemma epg_embed_diff (s : Fin 12 → ℤ) (d : ℕ) (b : B)
    (x y : epgLocal aux b.val n)
    (h : epgRetain aux d b.val → epgLiftIndex s x = epgLiftIndex s y) :
    epRayVal b.val (epgEmbedding s d b) x - epRayVal b.val (epgEmbedding s d b) y =
      ∑ i, ((epgLiftNum x i:ℝ)-epgLiftNum y i) • epgHead B i := by
  have hh : epgPlacedIndex s d x = epgPlacedIndex s d y := by
    unfold epgPlacedIndex
    split
    · exact h (by assumption)
    · rfl
  rw [epg_embed_expand,epg_embed_expand,epgPlaced,epgPlaced,hh,add_sub_add_right_eq_sub]
  simp only [epgColumns,epgXNum,Int.cast_natCast,epgLiftNum,sub_smul,
    sum_sub_distrib]
  rfl

lemma epg_head_bound {r : Fin 12 → ℝ} (B : Finset ℕ)
    (hD : 0 ≤ D) (h : ∀ i, |r i| ≤ D) :
    ‖∑ i, r i • epgHead B i‖ ≤ D := by
  refine (pi_norm_le_iff_of_nonneg hD).mpr ?_
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simpa [Finset.sum_apply,epgHead,epgAxis,Fin.castAdd_inj,Real.norm_eq_abs] using h j
  intro j
  have hh (i : Fin 12) : Fin.castAdd (Fintype.card B) i ≠ j.natAdd 12 := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  simpa [Finset.sum_apply,epgHead,epgAxis,hh] using hD

end EPGLiftExpansion

section EPGLiftTubes
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m e : ℕ}
    {s : Fin 12 → ℤ} {aux : Bool}

noncomputable def epgLiftTable (p : ℕ → ℕ → ℝ) (aux : Bool) (b : ℕ) :
    Set (epgLiftDigit aux b → ℝ) := {epgLiftProb p}

lemma epg_lift_family (hb : epfModel B p) (aux : Bool) :
    epTableFamily (fun b : B => epgLiftTable p aux b.val) := by
  refine ⟨fun _ => Set.finite_singleton _,?_⟩
  intro b w hw
  rw [show w = epgLiftProb p from hw]
  exact epg_lift_prob_nonneg hb b.property

lemma epg_placed_uniform (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hs : ∀ i, |s i|=1) (v : Fin 12 → epV e) (u : epV e) (aux : Bool)
    (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ S : Finset (epgLocal aux b n),
      epgTube (epgPlaced s d v u) S 1 →
      ∑ x ∈ S, epgLocalWt p x ≤
        Real.exp (C+(epgPlacedRate s d b v u aux+ε)*epgLen b n) := by
  let r := epgPlacedRate s d b v u aux+ε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (epg_placed_decay ht hb h hs v u aux he)
  refine ⟨|r| *epgLen b N,?_⟩
  intro n S hS
  rcases le_total N n with h'|h'
  · exact (hN n h' S hS).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left
      (mul_nonneg (abs_nonneg _) (epg_len_nn b N))))
  have hh : epgLen b n ≤ epgLen b N := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h') (Real.log_natCast_nonneg b)
  refine (epg_local_mass hb h S).trans (Real.one_le_exp ?_)
  change 0 ≤ |r| *epgLen b N + r*epgLen b n
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg r),
    mul_le_mul_of_nonneg_right (neg_le_abs r) (epg_len_nn b n)]

lemma epg_lift_ray (ht : epfTriple B p d τ) (hb : epfModel B p)
    (b : B) (hs : ∀ i, |s i|=1) (aux : Bool)
    (P : epV (12+Fintype.card B) →L[ℝ] epV e) :
    epRayTube b.val (epgEmbedding s d b) (epgLiftTable p aux b.val) P
      (epgPlacedRate s d b.val (P ∘ epgHead B) (P (epgSlot b)) aux) := by
  intro ε he
  obtain ⟨C,hC⟩ := epg_placed_uniform ht hb b.property hs
    (P ∘ epgHead B) (P (epgSlot b)) aux he
  refine ⟨C,?_⟩
  intro n w hw S hS
  have hh : w = fun _ => epgLiftProb p := funext fun i => hw i
  rw [hh]
  refine hC n S ?_
  intro x hx y hy
  rw [← epg_embed_project,← epg_embed_project]
  exact hS _ hx _ hy

lemma epg_lift_tubes (ht : epfTriple B p d τ) (hb : epfModel B p)
    (hs : ∀ i, |s i|=1) (aux : Bool) :
    epASTubes (fun b : B => b.val) (fun b => epgEmbedding s d b)
      (fun b => epgLiftTable p aux b.val) (-(12+epgDelta aux d)) := by
  intro e _ P hp
  refine ⟨_,fun b => epg_lift_ray ht hb b hs aux P,?_⟩
  have hh := epg_axis_rank P hp
  have hs := epg_save_total ht aux (epgColRank (P ∘ epgHead B)) (epgCover s (P ∘ epgHead B))
  simp only [epgPlacedRate,sum_sub_distrib,Nat.cast_add,Nat.cast_ofNat]
  linarith only [hh,hs]

lemma epg_lift_bound (ht : epfTriple B p d τ) (hb : epfModel B p)
    (hs : ∀ i, |s i|=1) (aux : Bool) :
    epASBound (fun b : B => b.val) (fun b => epgEmbedding s d b)
      (fun b => epgLiftTable p aux b.val) (-(12+epgDelta aux d)) := by
  have hne : ∀ i : B, Nonempty (epgLiftDigit aux i.val) :=
    fun i => ⟨(fun _ => ⟨0,Nat.zero_lt_of_lt (hb.radix _ i.property)⟩,epgMaskCenter aux i.val)⟩
  refine epAS_bound ?_ (epg_lift_family hb aux) (epg_lift_tubes ht hb hs aux)
  exact ⟨fun b => hb.radix _ b.property,fun a b h =>
    hb.independent _ a.property _ b.property (fun e => h (Subtype.ext e))⟩

end EPGLiftTubes

section EPGLiftResult
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ K : ℝ} {d : ℕ}
    {s : Fin 12 → ℤ} {aux : Bool} {n : B → ℕ}

lemma epg_lift_span (hK : 0 ≤ K) {q : B → ℝ} {x y : epgLiftWord aux B n}
    (h : ∀ i, |∑ b, q b * ((epgLiftNum (x b) i:ℝ)-epgLiftNum (y b) i)| ≤ K)
    (hz : ∀ b : B, epgRetain aux d b.val → epgLiftIndex s (x b) = epgLiftIndex s (y b)) :
    ‖epASVal (fun b : B => b.val) (fun b => epgEmbedding s d b) q (n:=n) x -
      epASVal (fun b : B => b.val) (fun b => epgEmbedding s d b) q (n:=n) y‖ ≤ K := by
  rw [epASVal,epASVal,← sum_sub_distrib]
  simp only [← smul_sub,epg_embed_diff _ _ _ _ _ (hz _),Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul]
  exact epg_head_bound B hK h

lemma epg_lift (hb : epfModel B p) (ht : epfTriple B p d τ) : epgLift B p d := by
  intro aux s hs ε K he hk
  obtain ⟨C,hC⟩ := epg_lift_bound ht hb hs aux ε K he hk
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro L hL n hn q hq S hu hz
  have hh := hC L hL n hn q hq (fun _ _ => epgLiftProb p) (fun _ _ => Set.mem_singleton _)
    S (fun x hx y hy => epg_lift_span (zero_le_one.trans hk) (hu _ hx _ hy) (hz _ hx _ hy))
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  linarith only [le_max_left C 1]

end EPGLiftResult

section EPGAtlasAPI
open Finset
open scoped Classical

def epgFees (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ ε : ℝ) (u v : ℕ)
    (X Y Z : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ b ∈ B, let n := epfQIdx b v - epfQIdx b u
           let y := (epfQ b u:ℝ) * x
           let W := epgWidth u v
           |epgCost p τ u v b x - X b * W| ≤ ε * W ∧
           |epgMaskRow epfVM b n y - Y b * W| ≤ ε * W ∧
           |epgMaskRow epfVA b n y - Z b * W| ≤ ε * W

def epgTile (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ ε : ℝ) (c : Fin 12 → ℕ)
    (u v : ℕ) (R : ℝ → Prop) : Prop :=
  ∃ (X Y Z : ℕ → ℝ) (h : ℝ), (∀ b ∈ B, 0 ≤ X b) ∧ epgActive B X Y Z ε h ∧
    (∀ x, R x → epgFees B p τ ε u v X Y Z x) ∧
    ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
      ((∀ x ∈ S, R x) → (S.card:ℝ) ≤ Real.exp ((h+ε) * epgWidth u v)) ∧
      ((∀ x ∈ S, ∃ y : Fin 12 → ℝ, epgScalar c y = x ∧ ∀ j, R (y j)) →
        (S.card:ℝ) ≤ Real.exp ((12*5.6*(X 81+X 4)+ε) * epgWidth u v))

def epgChart (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ ε C : ℝ) (c : Fin 12 → ℕ)
    (u v : ℕ) (R : ℝ → Prop) : Prop :=
  ∃ (n : ℕ) (w : ℕ → ℕ), Monotone w ∧ w 0 = u ∧ w n = v ∧
    (n:ℝ) ≤ C + ε * epgWidth u v ∧
    ∃ bad : Finset ℕ, bad ⊆ range n ∧
      (∑ j ∈ bad, epgWidth (w j) (w (j+1))) ≤ C + ε * epgWidth u v ∧
      ∀ j < n, j ∉ bad → epgTile B p τ ε c (w j) (w (j+1)) R

def epgAtlas (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : Fin 12 → ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ u v : ℕ, u ≤ v → ∃ (I : Finset ℕ) (R : ℕ → ℝ → Prop),
      (I.card:ℝ) ≤ Real.exp (C + ε * epgWidth u v) ∧
      (∀ x, ∃ i ∈ I, R i x) ∧ ∀ i ∈ I, epgChart B p τ ε C c u v (R i)

end EPGAtlasAPI

section EPGAtlasEnergy
open Finset
open scoped Classical
variable {F : ℕ → ℝ} {H η : ℝ} {u m k n M : ℕ}

def epaPath (H : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ s t : ℕ, s ≤ t → 0 ≤ F t - F s ∧ F t - F s ≤ H*((t:ℝ)-s)

noncomputable def epaMean (F : ℕ → ℝ) (u m : ℕ) := (F (u+m)-F u)/m

noncomputable def epaEdge (F : ℕ → ℝ) (u m : ℕ) := (m:ℝ) * epaMean F u m ^ 2

noncomputable def epaLoss (F : ℕ → ℝ) (u m k : ℕ) :=
  ∑ j ∈ range k, epaEdge F (u+j*m) m - epaEdge F u (k*m)

noncomputable def epaDiff (F : ℕ → ℝ) (A : ℝ) (s t : ℕ) :=
  |F t - F s - A*((t:ℝ)-s)|

lemma epa_mean (F : ℕ → ℝ) (u m : ℕ) :
    (m:ℝ)*epaMean F u m = F (u+m)-F u := by
  by_cases hm : m = 0
  · simp [hm]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hm)

lemma epa_bounds (hh : 0 ≤ H) (hf : epaPath H F) (u m : ℕ) :
    0 ≤ epaMean F u m ∧ epaMean F u m ≤ H := by
  by_cases hm : m = 0
  · simp [hm,epaMean,hh]
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  obtain ⟨hl,hu⟩ := hf u (u+m) (by omega)
  rw [Nat.cast_add,add_sub_cancel_left] at hu
  exact ⟨div_nonneg hl hp.le,(div_le_iff₀ hp).mpr hu⟩

lemma epa_edge_bound (hh : 0 ≤ H) (hf : epaPath H F) (u m : ℕ) :
    0 ≤ epaEdge F u m ∧ epaEdge F u m ≤ m * H^2 := by
  obtain ⟨hl,hu⟩ := epa_bounds hh hf u m
  unfold epaEdge
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (by positivity)⟩

lemma epa_add (F : ℕ → ℝ) (u m k : ℕ) :
    ∑ j ∈ range k, (m:ℝ) * epaMean F (u+j*m) m =
      ((k*m:ℕ):ℝ) * epaMean F u (k*m) := by
  simp only [epa_mean]
  have h := sum_range_sub (fun j => F (u+j*m)) k
  simpa only [add_mul,one_mul,← add_assoc,zero_mul,add_zero] using h

lemma epa_loss_eq (F : ℕ → ℝ) (u m k : ℕ) :
    epaLoss F u m k = ∑ j ∈ range k, (m:ℝ) *
      (epaMean F (u+j*m) m - epaMean F u (k*m))^2 := by
  let A := epaMean F u (k*m)
  have he (j : ℕ) : (m:ℝ)*(epaMean F (u+j*m) m-A)^2 =
      epaEdge F (u+j*m) m - ((m:ℝ)*epaMean F (u+j*m) m)*(2*A) + m*A^2 := by
    unfold epaEdge
    ring
  change _ = ∑ j ∈ range k, (m:ℝ)*(epaMean F (u+j*m) m-A)^2
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,epa_add,sum_const,card_range,nsmul_eq_mul]
  unfold epaLoss epaEdge A
  push_cast
  ring

lemma epa_loss_nn (F : ℕ → ℝ) (u m k : ℕ) :
    0 ≤ epaLoss F u m k := by
  rw [epa_loss_eq]
  exact sum_nonneg fun _ _ => by positivity

lemma epa_loss_l1 (hη : 0 < η) (h : epaLoss F u m k ≤ η^2*((k*m:ℕ):ℝ)) :
    ∑ j ∈ range k, epaDiff F (epaMean F u (k*m)) (u+j*m) (u+(j+1)*m) ≤
      η*((k*m:ℕ):ℝ) := by
  let A := epaMean F u (k*m)
  let d (j : ℕ) := epaDiff F A (u+j*m) (u+(j+1)*m)
  have he (j : ℕ) : 2*η*d j ≤
      (m:ℝ)*(epaMean F (u+j*m) m-A)^2 + m*η^2 := by
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have hd : d j = (m:ℝ)*|epaMean F (u+j*m) m-A| := by
      rw [← abs_of_nonneg hm,← abs_mul,mul_sub,epa_mean]
      simp only [d,epaDiff,add_mul,one_mul,← add_assoc,Nat.cast_add,add_sub_cancel_left,mul_comm A]
    rw [hd]
    have hs := mul_nonneg hm (sq_nonneg (|epaMean F (u+j*m) m-A| - η))
    rw [sub_sq,sq_abs] at hs
    linarith
  have ht := sum_le_sum (s := range k) (fun j _ => he j)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  rw [epa_loss_eq] at h
  change ∑ j ∈ range k, d j ≤ _
  dsimp only [A] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*η by positivity)
  push_cast at h ⊢
  linarith

end EPGAtlasEnergy

section EPGAtlasPartition
open Finset
open scoped Classical
variable {F : ℕ → ℝ} {H A η : ℝ} {u m k n M r : ℕ}

lemma epa_triangle (F : ℕ → ℝ) (A : ℝ) (s t u : ℕ) :
    epaDiff F A s u ≤ epaDiff F A s t + epaDiff F A t u := by
  let G (i : ℕ) := F i - A*i
  have he (a b : ℕ) : epaDiff F A a b = |G b-G a| := by
    unfold G epaDiff
    congr 1
    ring
  simp_rw [he]
  rw [add_comm]
  exact abs_sub_le _ _ _

lemma epa_diff_comm (F : ℕ → ℝ) (A : ℝ) (s t : ℕ) :
    epaDiff F A s t = epaDiff F A t s := by
  unfold epaDiff
  rw [← abs_neg (F t - _ - _)]
  congr 1
  ring

lemma epa_snap (hf : epaPath H F) (ha : 0 ≤ A) (ha' : A ≤ H) (hm : 0 < m)
    {t : ℕ} (ht : u ≤ t) : epaDiff F A (u+(t-u)/m*m) t ≤ H*m := by
  have hs : u+(t-u)/m*m ≤ t := by have := Nat.div_mul_le_self (t-u) m; omega
  have hs' : t ≤ u+(t-u)/m*m + m := by
    have := Nat.lt_mul_div_succ (t-u) hm
    rw [mul_add,mul_one,mul_comm m] at this
    omega
  let s := u+(t-u)/m*m
  obtain ⟨hl,hu⟩ := hf s t hs
  have hn : (0:ℝ) ≤ t - (s:ℝ) := sub_nonneg.mpr (by exact_mod_cast hs)
  have he : (t:ℝ) - s ≤ m := sub_le_iff_le_add'.mpr (by exact_mod_cast hs')
  have hh : 0 ≤ H := ha.trans ha'
  exact abs_le.mpr ⟨by linarith [mul_le_mul ha' he hn hh],
    by linarith [mul_le_mul_of_nonneg_left he hh,mul_nonneg ha hn]⟩

lemma epa_step_chain (F : ℕ → ℝ) (A : ℝ) (s : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    epaDiff F A (s i) (s j) ≤
      ∑ a ∈ range j, epaDiff F A (s a) (s (a+1)) -
      ∑ a ∈ range i, epaDiff F A (s a) (s (a+1)) := by
  induction j,h using Nat.le_induction with
  | base => simp [epaDiff]
  | succ j _ ih =>
    rw [sum_range_succ]
    exact (epa_triangle _ _ _ (s j) _).trans (by linarith)

lemma epa_partition (hh : 0 ≤ H) (hf : epaPath H F) (hm : 0 < m)
    (hη : 0 < η) (h : epaLoss F u m k ≤ η^2*((k*m:ℕ):ℝ))
    (t : ℕ → ℕ) (ht : ∀ i < r, t i ≤ t (i+1)) (h₀ : t 0 = u) (h₁ : t r ≤ u+k*m) :
    ∑ i ∈ range r, epaDiff F (epaMean F u (k*m)) (t i) (t (i+1)) ≤
      η*((k*m:ℕ):ℝ) + (r:ℝ)*(2*H*m) := by
  let A := epaMean F u (k*m)
  obtain ⟨ha,ha'⟩ := epa_bounds hh hf u (k*m)
  let s (j : ℕ) := u+j*m
  let j (i : ℕ) := (t i-u)/m
  let D (a : ℕ) := epaDiff F A (s a) (s (a+1))
  let G (n : ℕ) := ∑ a ∈ range n, D a
  have hs (i : ℕ) (hi : i ≤ r) : u ≤ t i := by
    induction i with
    | zero => exact h₀.ge
    | succ i ih => exact (ih (by omega)).trans (ht i hi)
  have hd (i : ℕ) (hi : i ≤ r) : epaDiff F A (s (j i)) (t i) ≤ H*m :=
    epa_snap hf ha ha' hm (hs i hi)
  have hstep (i : ℕ) (hi : i < r) :
      epaDiff F A (t i) (t (i+1)) ≤ G (j (i+1)) - G (j i) + 2*H*m := by
    have hji : j i ≤ j (i+1) := Nat.div_le_div_right (Nat.sub_le_sub_right (ht i hi) _)
    have he : epaDiff F A (s (j i)) (s (j (i+1))) ≤ G (j (i+1)) - G (j i) :=
      epa_step_chain F A s hji
    have hleft := hd i hi.le
    rw [epa_diff_comm] at hleft
    apply (epa_triangle _ _ _ (s (j i)) _).trans
    apply (add_le_add hleft (epa_triangle _ _ _ (s (j (i+1))) _)).trans
    linarith only [he,hd (i+1) hi]
  have hsum := sum_le_sum (s := range r) (fun i hi => hstep i (mem_range.mp hi))
  rw [sum_add_distrib,sum_range_sub (fun i => G (j i)),sum_const,card_range,nsmul_eq_mul] at hsum
  have hjr : j r ≤ k := by
    unfold j
    apply le_trans (Nat.div_le_div_right (show t r-u ≤ k*m by omega))
    rw [Nat.mul_div_cancel _ hm]
  have hg : G (j r) ≤ G k :=
    sum_le_sum_of_subset_of_nonneg (range_mono hjr) (fun i _ _ => abs_nonneg _)
  have hg' : G k ≤ η*((k*m:ℕ):ℝ) := epa_loss_l1 hη h
  have hg0 : G (j 0) = 0 := by simp [G,j,h₀]
  exact hsum.trans (by linarith)

end EPGAtlasPartition

section EPGAtlasScale
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {F : ι → ℕ → ℝ} {H η : ℝ} {u m k n M r : ℕ}

noncomputable def epaScore (F : ι → ℕ → ℝ) (u m : ℕ) :=
  ∑ i, epaEdge (F i) u m

noncomputable def epaBlock (F : ι → ℕ → ℝ) (u m k : ℕ) :=
  ∑ i, epaLoss (F i) u m k

noncomputable def epaBudget (F : ι → ℕ → ℝ) (u m T : ℕ) :=
  ∑ a ∈ range (T/m), epaScore F (u+a*m) m

def epaStable (F : ι → ℕ → ℝ) (η : ℝ) (u m k : ℕ) : Prop :=
  ∀ i, epaLoss (F i) u m k ≤ η^2*((k*m:ℕ):ℝ)

noncomputable def epaBad (F : ι → ℕ → ℝ) (η : ℝ) (u m k T : ℕ) :=
  (range (T/(k*m))).filter fun j => ¬ epaStable F η (u+j*(k*m)) m k

lemma epa_block (F : ι → ℕ → ℝ) (u m k : ℕ) :
    epaBlock F u m k =
      ∑ j ∈ range k, epaScore F (u+j*m) m - epaScore F u (k*m) := by
  unfold epaBlock epaLoss epaScore
  rw [sum_sub_distrib,sum_comm]

lemma epa_score_bounds (hh : 0 ≤ H) (hf : ∀ i, epaPath H (F i)) (u m : ℕ) :
    0 ≤ epaScore F u m ∧ epaScore F u m ≤ Fintype.card ι * (m * H^2) := by
  exact ⟨sum_nonneg (fun i _ => (epa_edge_bound hh (hf i) u m).1),
    by simpa [nsmul_eq_mul,epaScore] using (sum_le_card_nsmul (univ : Finset ι)
      (fun i => epaEdge (F i) u m) ((m:ℝ) * H^2)
      (fun i _ => (epa_edge_bound hh (hf i) u m).2))⟩

lemma epa_budget_bounds (hh : 0 ≤ H) (hf : ∀ i, epaPath H (F i)) (u m T : ℕ) :
    0 ≤ epaBudget F u m T ∧ epaBudget F u m T ≤ T * (Fintype.card ι * H^2) := by
  refine ⟨sum_nonneg (fun _ _ => (epa_score_bounds hh hf _ _).1),?_⟩
  have he := sum_le_card_nsmul (range (T/m)) (fun a => epaScore F (u+a*m) m)
    ((Fintype.card ι:ℝ)*(m*H^2)) (fun _ _ => (epa_score_bounds hh hf _ _).2)
  rw [card_range,nsmul_eq_mul] at he
  apply he.trans
  have hp : (↑(T/m):ℝ)*m ≤ T := by exact_mod_cast Nat.div_mul_le_self T m
  convert mul_le_mul_of_nonneg_right hp (show 0 ≤ (Fintype.card ι:ℝ)*H^2 by positivity) using 1
  ring

lemma epa_rect (n k : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range n, ∑ j ∈ range k, f (a*k+j) = ∑ t ∈ range (n*k), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,add_mul,one_mul,sum_range_add]

lemma epa_block_sum (F : ι → ℕ → ℝ) (u : ℕ) {T : ℕ} (hm : 0 < m)
    (ht : k*m ∣ T) :
    ∑ j ∈ range (T/(k*m)), epaBlock F (u+j*(k*m)) m k =
      epaBudget F u m T - epaBudget F u (k*m) T := by
  simp_rw [epa_block]
  rw [sum_sub_distrib]
  unfold epaBudget
  have h : T/(k*m)*k = T/m := by
    conv_rhs => lhs;rw [← Nat.div_mul_cancel ht]
    rw [← mul_assoc,Nat.mul_div_cancel _ hm]
  congr 1
  have he := epa_rect (T/(k*m)) k (fun a => epaScore F (u+a*m) m)
  rw [h] at he
  simpa only [add_mul,mul_assoc,add_assoc] using he

lemma epa_bad_sum (F : ι → ℕ → ℝ) (η : ℝ) (u : ℕ) {T : ℕ} (hm : 0 < m)
    (ht : k*m ∣ T) :
    (epaBad F η u m k T).card * (η^2*((k*m:ℕ):ℝ)) ≤
      epaBudget F u m T - epaBudget F u (k*m) T := by
  let f (j : ℕ) := epaBlock F (u+j*(k*m)) m k
  have hn (j : ℕ) : 0 ≤ f j := sum_nonneg (fun _ _ => epa_loss_nn _ _ _ _)
  rw [← epa_block_sum F u hm ht]
  apply le_trans _ (show ∑ j ∈ epaBad F η u m k T, f j ≤ _ from
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hn j))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have ht := (mem_filter.mp hj).2
  unfold epaStable at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  exact hi.le.trans (single_le_sum (f := fun i => epaLoss (F i) _ m k)
    (fun _ _ => epa_loss_nn _ _ _ _) (mem_univ i))

lemma epa_refines {D : ℕ → ℕ} (a : ℕ → ℕ) (he : ∀ i, D (i+1) = a i * D i)
    {i j : ℕ} (h : i ≤ j) : D i ∣ D j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [he]
    exact dvd_mul_of_dvd_right ih _

lemma epa_level (hh : 0 ≤ H) (hf : ∀ i, epaPath H (F i)) (u : ℕ) {T K : ℕ}
    (hK : 0 < K) {ε : ℝ} (hη : 0 < η) (hlarge : Fintype.card ι * H^2 ≤ K * (η^2 * ε))
    {D : ℕ → ℕ} (a : ℕ → ℕ) (he : ∀ i, D (i+1) = a i * D i) (hd : ∀ i, 0 < D i)
    (ht : D K ∣ T) :
    ∃ j < K, (epaBad F η u (D j) (a j) T).card * ((a j * D j : ℕ):ℝ) ≤ ε*T := by
  by_contra! h
  let G (i : ℕ) := epaBudget F u (D i) T
  have hc (i : ℕ) (hi : i < K) : η^2*(ε*T) < G i - G (i+1) := by
    have hdv := (epa_refines a he (show i + 1 ≤ K from hi)).trans ht
    dsimp [G]
    rw [he] at hdv ⊢
    apply lt_of_lt_of_le _ (epa_bad_sum F η u (hd i) hdv)
    convert mul_lt_mul_of_pos_left (h i hi) (show 0 < η^2 by positivity) using 1
    ring
  have hs := sum_lt_sum_of_nonempty (show (range K).Nonempty from ⟨0,mem_range.mpr hK⟩) (fun i hi => hc i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub'] at hs
  have h₀ : G 0 ≤ T * (Fintype.card ι * H^2) := (epa_budget_bounds hh hf _ _ _).2
  have h₁ : 0 ≤ G K := (epa_budget_bounds hh hf _ _ _).1
  linarith only [hs,h₀,h₁,mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) T)]

end EPGAtlasScale

section EPGAtlasChart
open Finset
open scoped Classical
variable {ι α : Type*} [Fintype ι] {F : ℝ → ι → ℕ → ℝ} {η C ε : ℝ}
    {u v m k T P : ℕ} {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {τ : ℝ} {c : Fin 12 → ℕ}
    {paint : ℕ → ℕ → ℝ → α}

noncomputable def epaWord (F : ℝ → ι → ℕ → ℝ) (paint : ℕ → ℕ → ℝ → α)
    (η : ℝ) (u m k : ℕ) (x : ℝ) : Option α :=
  if epaStable (F x) η u m k then some (paint u (k*m) x) else none

def epaReady (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ ε : ℝ) (c : Fin 12 → ℕ)
    (F : ℝ → ι → ℕ → ℝ) (paint : ℕ → ℕ → ℝ → α) (η : ℝ) (m k : ℕ) : Prop :=
  ∀ (u : ℕ) (a : α) (R : ℝ → Prop),
    (∀ x, R x → epaWord F paint η u m k x = some a) →
    epgTile B p τ ε c u (u+k*m) R

lemma epa_chart (hu : u ≤ v) (ht : v-u ≤ T) (hm : 0 < k*m)
    (hp : (v-u)/(k*m) + 1 ≤ P)
    (hP : (P:ℝ) ≤ C + ε*epgWidth u v)
    (hT : (ε*T + ((k*m:ℕ):ℝ))*Real.log 2 ≤ C + ε*epgWidth u v)
    (hr : epaReady B p τ ε c F paint η m k)
    (R : ℝ → Prop) (x : ℝ)
    (hx : (epaBad (F x) η u m k T).card * ((k*m:ℕ):ℝ) ≤ ε*T)
    (hword : ∀ y, R y → ∀ j < P, epaWord F paint η (u+j*(k*m)) m k y =
      epaWord F paint η (u+j*(k*m)) m k x) :
    epgChart B p τ ε C c u v R := by
  let M := k*m
  let q := (v-u)/M
  let w (j : ℕ) := min v (u+j*M)
  have he (j : ℕ) (hj : j ≤ q) : w j = u+j*M := by
    have := (Nat.mul_le_mul_right M hj).trans (Nat.div_mul_le_self (v-u) M)
    exact min_eq_right (by omega)
  have hv : w (q+1) = v := by
    have h := Nat.lt_mul_div_succ (v-u) hm
    rw [mul_comm] at h
    change v-u < (q+1)*M at h
    exact min_eq_left (by omega)
  have hw : Monotone w := fun i j h => min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right M h) _)
  let bad := insert q (epaBad (F x) η u m k (v-u))
  refine ⟨q+1,w,hw,by simpa using he 0 (Nat.zero_le _),hv,
    (show (↑(q+1):ℝ) ≤ P by exact_mod_cast hp).trans hP,bad,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with h|h
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr ((mem_range.mp (mem_filter.mp h).1).trans (Nat.lt_succ_self _))
  · have hs : epaBad (F x) η u m k (v-u) ⊆ epaBad (F x) η u m k T :=
      filter_subset_filter _ (range_mono (Nat.div_le_div_right ht))
    have hc : (bad.card:ℝ) ≤ (epaBad (F x) η u m k T).card + (1:ℝ) := by
      exact_mod_cast (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card hs) 1)
    have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    apply le_trans _ hT
    apply le_trans (sum_le_card_nsmul bad (fun j => epgWidth (w j) (w (j+1)))
      ((M:ℝ)*Real.log 2) ?_)
    · rw [nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h₂
      apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg M)).trans
      rw [add_mul,one_mul]
      exact add_le_add_left hx _
    · intro j _
      have h' : w (j+1) - w j ≤ M := by
        dsimp only [w]
        rw [add_mul,one_mul]
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h') h₂
  · intro j hj hj'
    have hq : j < q := by
      have h := (not_or.mp (mt mem_insert.mpr hj')).1
      omega
    have hgood : epaStable (F x) η (u+j*(k*m)) m k := by
      by_contra h
      exact hj' (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hq,h⟩))
    rw [he j hq.le,he (j+1) hq,add_mul,one_mul,← add_assoc]
    refine hr (u+j*(k*m)) (paint (u+j*(k*m)) (k*m) x) R (fun y hy => ?_)
    rw [hword y hy j (hj.trans_le hp),epaWord,ite_eq_left hgood]

end EPGAtlasChart

section EPGAtlasCode
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] {C ε : ℝ} {u v K P m : ℕ}

abbrev epaTag (α : Type*) (K P : ℕ) := Fin K × (Fin P → Option α)

noncomputable def epaRate (α : Type*) [Fintype α] := 1 + Real.log (Fintype.card (Option α))

lemma epa_rate (α : Type*) [Fintype α] : 1 ≤ epaRate α := by
  have hp : (1:ℝ) ≤ Fintype.card (Option α) := by
    exact_mod_cast Fintype.card_pos (α := Option α)
  exact le_add_of_nonneg_right (Real.log_nonneg hp)

lemma epa_cost (α : Type*) [Fintype α] (hK : 0 < K) (he : 0 ≤ ε)
    (hm : epaRate α ≤ m*(ε*Real.log 2)) (hC : Real.log K + epaRate α ≤ C)
    (u v : ℕ) (hP : P = (v-u)/m + 1) :
    (P:ℝ) ≤ C + ε*epgWidth u v ∧
    (Fintype.card (epaTag α K P):ℝ) ≤ Real.exp (C + ε*epgWidth u v) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have ha : (0:ℝ) < Fintype.card (Option α) := by exact_mod_cast Fintype.card_pos
  have hcost : Real.log K + (P:ℝ)*epaRate α ≤ C + ε*epgWidth u v := by
    have h : (↑((v-u)/m):ℝ)*m ≤ ((v-u:ℕ):ℝ) := by exact_mod_cast Nat.div_mul_le_self (v-u) m
    have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h' : (↑((v-u)/m):ℝ)*epaRate α ≤ ((v-u:ℕ):ℝ)*(ε*Real.log 2) := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg ((v-u)/m))).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h (mul_nonneg he h₂))
    rw [hP,epgWidth,Nat.cast_add,Nat.cast_one]
    linarith
  constructor
  · have hk : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    linarith [mul_le_mul_of_nonneg_left (epa_rate α) (Nat.cast_nonneg (α := ℝ) P)]
  · unfold epaTag
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
      ← Real.log_le_iff_le_exp (by positivity),Real.log_mul hK'.ne' (by positivity),Real.log_pow]
    unfold epaRate at hcost
    linarith [Nat.cast_nonneg (α := ℝ) P]

lemma epa_pack (α : Type*) [Fintype α] (R : α → ℝ → Prop)
    (hR : ∀ x, ∃ i, R i x) (Q : (ℝ → Prop) → Prop)
    (hq : ∀ i x, R i x → Q (R i)) :
    ∃ (I : Finset ℕ) (S : ℕ → ℝ → Prop),
      I.card ≤ Fintype.card α ∧ (∀ x, ∃ i ∈ I, S i x) ∧ ∀ i ∈ I, Q (S i) := by
  let e := Fintype.equivFin α
  let S (i : ℕ) (x : ℝ) := ∃ a : α, (e a).val = i ∧ R a x
  let I := (range (Fintype.card α)).filter fun i => ∃ x, S i x
  refine ⟨I,S, (card_le_card (filter_subset _ _)).trans (card_range _).le,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := hR x
    have h : S (e a).val x := ⟨a,rfl,ha⟩
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (e a).isLt,x,h⟩,h⟩
  · intro i hi
    obtain ⟨x,a,he,ha⟩ := (mem_filter.mp hi).2
    have eq : S i = R a := by
      funext y
      apply propext
      constructor
      · rintro ⟨b,hb,hb'⟩
        rwa [← e.injective (Fin.ext (hb.trans he.symm))]
      · intro h
        exact ⟨a,he,h⟩
    rw [eq]
    exact hq _ _ ha

end EPGAtlasCode

section EPGAtlasCover
open Finset
open scoped Classical
variable {ι α : Type*} [Fintype ι] [Fintype α] {F : ℝ → ι → ℕ → ℝ} {η C H ε : ℝ}
    {u v m k T P : ℕ} {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {τ : ℝ} {c : Fin 12 → ℕ}
    {paint : ℕ → ℕ → ℝ → α}

lemma epa_large {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ C ≤ n*r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/r)
  exact ⟨n+1,by omega,(div_le_iff₀ hr).mp (hn.le.trans (by simp))⟩

lemma epa_scales {m : ℕ} (hm : 0 < m) (Q : ℕ → ℕ → Prop)
    (hq : ∀ s : ℕ, 0 < s → ∃ k : ℕ, 0 < k ∧ Q s k) :
    ∃ (D a : ℕ → ℕ), (∀ i, D (i+1) = a i * D i) ∧ (∀ i, 0 < D i) ∧
      (∀ i, m ≤ D i) ∧ ∀ i, Q (D i) (a i) := by
  have hc : ∀ s : ℕ, ∃ k : ℕ, 0 < k ∧ (0 < s → Q s k) := by
    intro s
    by_cases h : 0 < s
    · obtain ⟨k,hk,hk'⟩ := hq s h
      exact ⟨k,hk,fun _ => hk'⟩
    · exact ⟨1,by decide,fun h' => (h h').elim⟩
  choose f hf hf' using hc
  let D : ℕ → ℕ := Nat.rec m (fun _ s => f s * s)
  let a := fun i => f (D i)
  have he (i : ℕ) : D (i+1) = a i * D i := rfl
  have hd (i : ℕ) : m ≤ D i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [he]
      exact ih.trans (Nat.le_mul_of_pos_left _ (hf _))
  exact ⟨D,a,he,fun i => hm.trans_le (hd i),hd,fun i => hf' _ (hm.trans_le (hd i))⟩

lemma epa_cover (he : 0 < ε) (hh : 0 ≤ H) (hf : ∀ x i, epaPath H (F x i))
    (hη : 0 < η) (hr : ∀ m : ℕ, 0 < m → ∃ k : ℕ,
      0 < k ∧ epaReady B p τ ε c F paint η m k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u v : ℕ, u ≤ v → ∃ (I : Finset ℕ) (R : ℕ → ℝ → Prop),
      (I.card:ℝ) ≤ Real.exp (C + ε * epgWidth u v) ∧
      (∀ x, ∃ i ∈ I, R i x) ∧ ∀ i ∈ I, epgChart B p τ ε C c u v (R i) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K,hK,hK'⟩ := epa_large (show 0 < η^2 * ε by positivity) (Fintype.card ι * H^2)
  obtain ⟨m,hm,hm'⟩ := epa_large (mul_pos he h₂) (epaRate α)
  obtain ⟨D,a,heq,hd,hmin,hready⟩ := epa_scales hm _ hr
  let C := max 1 (max (Real.log K + epaRate α) ((ε*(D K) + D K)*Real.log 2))
  refine ⟨C,le_max_left _ _,?_⟩
  intro u v hu
  let T := ((v-u)/D K+1)*D K
  let P := (v-u)/m+1
  have hdv : D K ∣ T := dvd_mul_left _ _
  have ht : v-u ≤ T := by
    have h := Nat.lt_mul_div_succ (v-u) (hd K)
    rw [mul_comm] at h
    exact h.le
  have ht' : T ≤ (v-u) + D K := by
    unfold T
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hC : Real.log K + epaRate α ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hp,hcost⟩ := epa_cost α hK he.le hm' hC u v (show P = _ from rfl)
  let R (z : epaTag α K P) (x : ℝ) : Prop :=
    let j := z.1.val
    ((epaBad (F x) η u (D j) (a j) T).card * ((a j * D j : ℕ):ℝ) ≤ ε*T) ∧
    ∀ i : Fin P, epaWord F paint η (u+i.val*(a j*D j)) (D j) (a j) x = z.2 i
  have hR (x : ℝ) : ∃ z, R z x := by
    obtain ⟨j,hj,hj'⟩ := epa_level hh (hf x) u hK hη hK' a heq hd hdv
    exact ⟨(⟨j,hj⟩,fun i => epaWord F paint η (u+i.val*(a j*D j)) (D j) (a j) x),
      hj',fun _ => rfl⟩
  have hc (z : epaTag α K P) (x : ℝ) (hx : R z x) :
      epgChart B p τ ε C c u v (R z) := by
    let j := z.1.val
    have hj : j+1 ≤ K := z.1.isLt
    have hle : a j * D j ≤ D K := by
      rw [← heq]
      exact Nat.le_of_dvd (hd K) (epa_refines a heq hj)
    have hT : (ε*T + ((a j*D j:ℕ):ℝ))*Real.log 2 ≤ C + ε*epgWidth u v := by
      have hC' : (ε*(D K) + D K)*Real.log 2 ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      have ht₀ : (T:ℝ) ≤ ((v-u:ℕ):ℝ)+D K := by exact_mod_cast ht'
      have hl : (↑(a j*D j):ℝ) ≤ D K := by exact_mod_cast hle
      have hs := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ht₀ he.le) hl) h₂.le
      unfold epgWidth
      linarith
    have hP : (v-u)/(a j*D j) + 1 ≤ P := by
      rw [← heq]
      exact Nat.add_le_add_right (Nat.div_le_div_left (hmin _) hm) _
    have hm' : 0 < a j*D j := heq j ▸ hd (j+1)
    exact epa_chart hu ht hm' hP hp hT (hready j) (R z) x hx.1
      (fun y hy i hi => (hy.2 ⟨i,hi⟩).trans (hx.2 ⟨i,hi⟩).symm)
  obtain ⟨I,S,hI,hS,hS'⟩ := epa_pack _ R hR _ hc
  exact ⟨I,S,(show (I.card:ℝ) ≤ Fintype.card (epaTag α K P) by exact_mod_cast hI).trans hcost,
    hS,hS'⟩

end EPGAtlasCover

section EPGAtlasClock
open Finset
open scoped Classical
variable {b u v i j k m n L : ℕ} {f : ℝ → ℝ} {x y H : ℝ}

noncomputable def epaFee (b : ℕ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, f ((b:ℝ)^j*x)

noncomputable def epaTrail (b : ℕ) (f : ℝ → ℝ) (x : ℝ) (t : ℕ) :=
  epaFee b f (epfQIdx b t) x

lemma epa_interval (b : ℕ) (f : ℝ → ℝ) (x : ℝ) (hu : u ≤ v) :
    epaTrail b f x v - epaTrail b f x u =
      epaFee b f (epfQIdx b v-epfQIdx b u) (epfQ b u*x) := by
  unfold epaTrail epaFee
  conv_lhs => lhs;arg 1;rw [← Nat.add_sub_of_le (epfQIdx_mono b hu)]
  rw [sum_range_add,add_sub_cancel_left,epfQ_real]
  simp only [pow_add,mul_left_comm,mul_comm]

lemma epa_trail (hb : 2 ≤ b) (hh : 0 ≤ H) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ H)
    (x : ℝ) : epaPath H (epaTrail b f x) := by
  intro u v hu
  rw [epa_interval _ _ _ hu]
  refine ⟨sum_nonneg fun _ _ => (hf _).1,?_⟩
  apply (sum_le_card_nsmul _ _ H (fun _ _ => (hf _).2)).trans
  rw [card_range,nsmul_eq_mul,mul_comm,← Nat.cast_sub hu]
  apply mul_le_mul_of_nonneg_left _ hh
  have he : epfQIdx b v - epfQIdx b u ≤ v-u := by
    induction v,hu using Nat.le_induction with
    | base => simp
    | succ v h ih =>
      have hh := epfQIdx_succ hb v
      omega
  exact_mod_cast he

lemma epa_align (hb : 2 ≤ b) (hu : u ≤ v) (L : ℕ) :
    ∃ t : ℕ → ℕ, Monotone t ∧ t 0 = u ∧ (∀ i, t i ≤ v) ∧
      ∀ i ≤ (epfQIdx b v-epfQIdx b u)/L, epfQIdx b (t i) = epfQIdx b u + L*i := by
  let T (i : ℕ) := epfTime b (epfQIdx b u + L*i)
  let t (i : ℕ) := if i=0 then u else min v (T i)
  have he (i : ℕ) : epfQIdx b (T i) = epfQIdx b u + L*i := epfQIdx_time hb _
  refine ⟨t,?_,by simp [t],?_,?_⟩
  · intro i j h
    by_cases hj : j = 0
    · have h' : i = j := by omega
      rw [h']
    by_cases hi : i = 0
    · simpa only [t,ite_eq_left hi,ite_eq_right hj] using
        (le_min hu ((epfQIdx_le_time hb).mp (Nat.le_add_right _ (L*j))))
    · have hT : T i ≤ T j := (epfTime_strict hb).monotone
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
      simpa only [t,ite_eq_right hi,ite_eq_right hj] using min_le_min (le_refl v) hT
  · intro i
    unfold t
    split
    · exact hu
    · exact min_le_left _ _
  · intro i hi
    by_cases hi0 : i = 0
    · simp [t,hi0]
    have hli := (Nat.mul_le_mul_left L hi).trans (Nat.mul_div_le _ _)
    have hq : epfQIdx b (T i) ≤ epfQIdx b v := by
      rw [he]
      have := epfQIdx_mono b hu
      omega
    simp only [t,ite_eq_right hi0]
    rcases le_total v (T i) with h|h
    · rw [min_eq_left h,le_antisymm (epfQIdx_mono b h) hq,he]
    · rw [min_eq_right h,he]

lemma epa_clock (hb : 2 ≤ b) (hu : u ≤ v) :
    |((v:ℝ)-u)*Real.log 2 - ((epfQIdx b v-epfQIdx b u : ℕ):ℝ)*Real.log b| ≤ Real.log b := by
  have he (s : ℕ) : s * Real.log (2:ℝ) ≤ Real.log (epfQ b s) ∧
      Real.log (epfQ b s) ≤ Real.log b + s * Real.log 2 := by
    have hl := Real.log_le_log (by positivity) (epfQ_ge_real hb s)
    have hl' : (0:ℝ) < epfQ b s := by exact_mod_cast epfQ_pos hb s
    have hh := Real.log_le_log hl' (epfQ_lt_real hb s).le
    rw [Real.log_pow] at hl
    have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at hh
    exact ⟨hl,hh⟩
  have hu' := he u
  have hv' := he v
  rw [epfQ_real,Real.log_pow] at hu' hv'
  rw [Nat.cast_sub (epfQIdx_mono b hu)]
  rw [abs_le]
  constructor <;> linarith

end EPGAtlasClock

section EPGAtlasTransfer
open Finset
open scoped Classical
variable {b u v i j k m n L s t : ℕ} {f : ℝ → ℝ} {x y H X A η : ℝ}

lemma epa_log_half (hb : 2 ≤ b) : 1/2 ≤ Real.log b := by
  have hh : (2:ℝ) ≤ b := by exact_mod_cast hb
  linarith [Real.log_le_log (by norm_num) hh,Real.log_two_gt_d9]

lemma epa_log_two : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

lemma epa_time_fee (hb : 2 ≤ b) (hu : s ≤ t) (hL : epfQIdx b t - epfQIdx b s = L)
    (ha : 0 ≤ A) (ha' : A ≤ H) (hx : |A/Real.log 2 - X| ≤ η) :
    |A*((t:ℝ)-s) - X*(L*Real.log b)| ≤ 2*H*Real.log b + η*(L*Real.log b) := by
  have h := epa_clock hb hu
  rw [hL] at h
  have h₂ : 0 < Real.log 2 := by linarith [epa_log_two]
  have h' : A/Real.log 2 ≤ 2*H := by
    rw [div_le_iff₀ h₂]
    linarith [mul_le_mul_of_nonneg_left epa_log_two (ha.trans ha')]
  have h₃ : 0 ≤ Real.log b := by linarith [epa_log_half hb]
  have he : A*((t:ℝ)-s) - X*(L*Real.log b) =
      A/Real.log 2 * (((t:ℝ)-s)*Real.log 2 - L*Real.log b) +
        (A/Real.log 2-X)*(L*Real.log b) := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ha h₂.le),abs_of_nonneg (mul_nonneg (Nat.cast_nonneg L) h₃)]
  exact add_le_add (mul_le_mul h' h (abs_nonneg _) (by linarith))
    (mul_le_mul_of_nonneg_right hx (by positivity))

noncomputable def epaDev (b : ℕ) (f : ℝ → ℝ) (u L : ℕ) (X x : ℝ) (i : ℕ) :=
  |epaFee b f L ((b:ℝ)^(L*i)*((epfQ b u:ℝ)*x)) - X*(L*Real.log b)|

lemma epa_one_dev (hb : 2 ≤ b) (hu : s ≤ t)
    (hs : epfQIdx b s = epfQIdx b u + L*i)
    (ht : epfQIdx b t = epfQIdx b u + L*(i+1))
    (ha : 0 ≤ A) (ha' : A ≤ H) (hx : |A/Real.log 2 - X| ≤ η)
    (f : ℝ → ℝ) (x : ℝ) :
    epaDev b f u L X x i ≤ epaDiff (epaTrail b f x) A s t +
      (2*H*Real.log b + η*(L*Real.log b)) := by
  have hL : epfQIdx b t - epfQIdx b s = L := by
    rw [hs,ht,mul_add,mul_one]
    omega
  have he : (epfQ b s:ℝ)*x = (b:ℝ)^(L*i)*((epfQ b u:ℝ)*x) := by
    rw [epfQ_real,hs,pow_add,epfQ_real]
    ring
  rw [epaDev,← he,epaDiff,epa_interval b f x hu,hL]
  exact (abs_sub_le _ _ _).trans
    (add_le_add le_rfl (epa_time_fee hb hu hL ha ha' hx))

lemma epa_word_sum (hb : 2 ≤ b) (hh : 0 ≤ H) (hf : epaPath H (epaTrail b f x))
    (hm : 0 < m) (hη : 0 < η) (h : epaLoss (epaTrail b f x) u m k ≤ η^2*((k*m:ℕ):ℝ))
    (hx : |epaMean (epaTrail b f x) u (k*m)/Real.log 2 - X| ≤ η) (L : ℕ) :
    let q := (epfQIdx b (u+k*m)-epfQIdx b u)/L
    ∑ i ∈ range q, epaDev b f u L X x i ≤
      η*((k*m:ℕ):ℝ) + (q:ℝ)*(2*H*m + 2*H*Real.log b + η*(L*Real.log b)) := by
  intro q
  obtain ⟨t,ht,ht₀,ht₁,he⟩ := epa_align hb (show u ≤ u+k*m by omega) L
  let A := epaMean (epaTrail b f x) u (k*m)
  obtain ⟨ha,ha'⟩ := epa_bounds hh hf u (k*m)
  have hc := epa_partition hh hf hm hη h t (fun i _ => ht (Nat.le_succ i)) ht₀ (ht₁ q)
  have hs := sum_le_sum (s := range q) (fun i hi =>
    epa_one_dev hb (ht (Nat.le_succ i)) (he i (mem_range.mp hi).le)
      (he (i+1) (mem_range.mp hi)) ha ha' hx f x)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  exact hs.trans (by linarith)

lemma epa_clock_length (hb : 2 ≤ b) (hL : 0 < L) (u M : ℕ) :
    (M:ℝ) ≤ 4*((((epfQIdx b (u+M)-epfQIdx b u)/L+1:ℕ):ℝ)*(L*Real.log b)) := by
  have ht := (abs_le.mp (epa_clock hb (show u ≤ u+M by omega))).2
  rw [Nat.cast_add,add_sub_cancel_left] at ht
  let d := epfQIdx b (u+M)-epfQIdx b u
  have h : d+1 ≤ L * (d/L+1) := Nat.lt_mul_div_succ _ hL
  have h' : (d:ℝ)+1 ≤ L * ((↑(d/L):ℝ)+1) := by exact_mod_cast h
  have h₁ := mul_le_mul_of_nonneg_right h' (show 0 ≤ Real.log b by linarith [epa_log_half hb])
  dsimp only [d] at h₁
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left epa_log_two (Nat.cast_nonneg (α := ℝ) M)]

end EPGAtlasTransfer

section EPGAtlasVariation
open Finset
open scoped Classical
variable {b u v i j k m n L s t : ℕ} {f : ℝ → ℝ} {x y H X A η δ ε : ℝ}

lemma epa_dev_bound (hb : 2 ≤ b) (hh : 0 ≤ H) (hf : epaPath H (epaTrail b f x))
    (hm : 0 < m) (hη : 0 < η) (h : epaLoss (epaTrail b f x) u m k ≤ η^2*((k*m:ℕ):ℝ))
    (hx : |epaMean (epaTrail b f x) u (k*m)/Real.log 2 - X| ≤ η)
    (hL : 0 < L) (hl : 4*H*m + 2*H ≤ η*L) :
    let q := (epfQIdx b (u+k*m)-epfQIdx b u)/L
    ∑ i ∈ range q, epaDev b f u L X x i ≤ 6*η*(q+1:ℝ)*(L*Real.log b) := by
  intro q
  have hb' : 0 ≤ Real.log b := by linarith [epa_log_half hb]
  have h₁ : 2*H*m + 2*H*Real.log b ≤ η*(L*Real.log b) := by
    have h' := mul_le_mul_of_nonneg_right hl hb'
    have h'' := mul_le_mul_of_nonneg_left (epa_log_half hb) (show (0:ℝ) ≤ H*m by positivity)
    linarith
  have h₂ : (↑(k*m):ℝ) ≤ 4*((q+1:ℝ)*(L*Real.log b)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using epa_clock_length hb hL u (k*m)
  apply (epa_word_sum hb hh hf hm hη h hx L).trans
  change _ + (q:ℝ)*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left h₂ hη.le,show 0 ≤ η*(L*Real.log b) by positivity]

lemma epa_total (hx : |epaMean (epaTrail b f x) u m/Real.log 2 - X| ≤ η)
    (hη : η ≤ ε) :
    |epaFee b f (epfQIdx b (u+m)-epfQIdx b u) (epfQ b u*x)-X*epgWidth u (u+m)| ≤
      ε*epgWidth u (u+m) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw : epgWidth u (u+m) = m*Real.log 2 := by simp [epgWidth]
  have he : epaFee b f (epfQIdx b (u+m)-epfQIdx b u) (epfQ b u*x)-X*epgWidth u (u+m) =
      (epaMean (epaTrail b f x) u m/Real.log 2 - X)*epgWidth u (u+m) := by
    rw [sub_mul,← epa_interval b f x (Nat.le_add_right u m),← epa_mean]
    rw [hw,mul_comm (m:ℝ) (Real.log 2),← mul_assoc (_ / Real.log 2),div_mul_cancel₀ _ h₂.ne',mul_comm (m:ℝ)]
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ epgWidth u (u+m) by rw [hw]; positivity)]
  exact mul_le_mul_of_nonneg_right (hx.trans hη) (by rw [hw];positivity)

lemma epa_markov (q : ℕ) (D : ℕ → ℝ) (P : ℕ → Prop) (hD : ∀ j, 0 ≤ D j)
    (hV : 0 < A) (ht : 0 < δ) (hp : ∀ j, ¬ P j → δ*A ≤ D j)
    (hs : ∑ j ∈ range q, D j ≤ δ^2*((q:ℝ)+1)*A) :
    (((range (q+1)).filter (fun j => ¬ P j)).card:ℝ) ≤ δ*((q:ℝ)+1)+1 := by
  let S := (range q).filter (fun j => ¬ P j)
  have he : (range (q+1)).filter (fun j => ¬ P j) ⊆ insert q S := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    have := mem_range.mp h
    by_cases hi' : i = q
    · exact mem_insert.mpr (.inl hi')
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩))
  have hc : (((range (q+1)).filter (fun j => ¬ P j)).card:ℝ) ≤ S.card+1 := by
    exact_mod_cast (card_le_card he).trans (card_insert_le _ _)
  apply hc.trans
  apply add_le_add_left
  apply le_of_mul_le_mul_right _ (mul_pos ht hV)
  calc
    _ = ∑ _ ∈ S, δ*A := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, D j := sum_le_sum fun j hj => hp j (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range q, D j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hD j
    _ ≤ _ := hs.trans (by apply le_of_eq;ring)

end EPGAtlasVariation

section EPGAtlasFees
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε H η : ℝ}

abbrev epaIndex (B : Finset ℕ) := B × Option Bool
abbrev epaColor (B : Finset ℕ) (n : ℕ) := epaIndex B → Fin (n+1)

noncomputable def epaFunc (p : ℕ → ℕ → ℝ) (τ : ℝ) (b : ℕ)
    (a : Option Bool) (x : ℝ) : ℝ :=
  match a with
  | none => - Real.log (epfFloor b (p b) τ x)
  | some z => - Real.log (epgMask z b x)

noncomputable def epaAlong (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ)
    (x : ℝ) (i : epaIndex B) := epaTrail i.1 (epaFunc p τ i.1 i.2) x

lemma epa_mask_low (a : Bool) (b : ℕ) (x : ℝ) :
    (1/5:ℝ)^4 ≤ epgMask a b x := by
  have hn : epgMultiplicity a b ≤ 4 := by
    unfold epgMultiplicity; split_ifs <;> decide
  rw [epg_mask_prod]
  apply le_trans _ (prod_le_prod₀ (f := fun _ => (1/5:ℝ)) (fun _ _ => by norm_num)
    (fun _ _ => (epg_single_range _ _).1))
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

lemma epa_bounded (hb : epfModel B p) (ht : epfTriple B p d τ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x i, epaPath H (epaAlong B p τ x i) := by
  let H := max (-Real.log τ) (-Real.log ((1/5:ℝ)^4))
  have hh : 0 ≤ H := (neg_nonneg.mpr (Real.log_nonpos ht.floor_pos.le ht.floor_lt.le)).trans
    (le_max_left _ _)
  refine ⟨H,hh,fun x i => epa_trail (hb.radix _ i.1.property) hh ?_ x⟩
  intro t
  unfold epaFunc
  cases i.2 with
  | none =>
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (epf_floor_pos ht.floor_pos _ _ _).le
      (epf_floor_le hb i.1.property ht.floor_lt.le _)),
      (neg_le_neg (Real.log_le_log ht.floor_pos (le_max_left _ _))).trans (le_max_left _ _)⟩
  | some a =>
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (epg_mask_pos _ _ _).le (epg_mask_le _ _ _)),
      (neg_le_neg (Real.log_le_log (by norm_num) (epa_mask_low _ _ _))).trans (le_max_right _ _)⟩

noncomputable def epaPaint (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ η : ℝ)
    (n u m : ℕ) (x : ℝ) : epaColor B n :=
  fun i => ⟨min n ⌊(epaMean (epaAlong B p τ x i) u m/Real.log 2)/η⌋₊,
    Nat.lt_succ_of_le (min_le_left _ _)⟩

noncomputable def epaRead (η : ℝ) (w : epaColor B n) (a : Option Bool) (b : ℕ) : ℝ :=
  if h : b ∈ B then (w (⟨b,h⟩,a)).val * η else 0

lemma epa_read_nn (hη : 0 < η) (w : epaColor B n) (a : Option Bool) (b : ℕ) :
    0 ≤ epaRead η w a b := by
  unfold epaRead
  split <;> positivity

lemma epa_read (hh : 0 ≤ H) (hη : 0 < η) (hn : 2*H ≤ n*η)
    (hf : ∀ x i, epaPath H (epaAlong B p τ x i)) {u : ℕ}
    {w : epaColor B n} (hw : epaPaint B p τ η n u m x = w)
    (hb : b ∈ B) (a : Option Bool) :
    |epaMean (epaTrail b (epaFunc p τ b a) x) u m/Real.log 2 - epaRead η w a b| ≤ η := by
  let i : epaIndex B := (⟨b,hb⟩,a)
  let A := epaMean (epaAlong B p τ x i) u m/Real.log 2
  obtain ⟨hl,hu⟩ := epa_bounds hh (hf x i) u m
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 ≤ A := div_nonneg hl h₂.le
  have ha' : A ≤ 2*H := by
    unfold A
    rw [div_le_iff₀ h₂]
    linarith [mul_le_mul_of_nonneg_left epa_log_two hh]
  have hq : (⌊A/η⌋₊:ℝ) ≤ A/η := Nat.floor_le (div_nonneg ha hη.le)
  have he : ⌊A/η⌋₊ ≤ n := by
    exact_mod_cast hq.trans ((div_le_iff₀ hη).mpr (ha'.trans hn))
  rw [← hw,epaRead,dite_eq_left hb]
  change |A - (min n ⌊A/η⌋₊:ℕ)*η| ≤ η
  rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hη).mp hq))]
  linarith [(div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (A/η))]

end EPGAtlasFees

section EPGAtlasGood
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v k : ℕ} {τ x y δ ε H η : ℝ}

lemma epa_costs (hh : 0 ≤ H) (hη : 0 < η) (hn : 2*H ≤ n*η)
    (hf : ∀ x i, epaPath H (epaAlong B p τ x i))
    {w : epaColor B n} (hw : epaPaint B p τ η n u m x = w)
    (he : η ≤ ε) :
    epgFees B p τ ε u (u+m) (epaRead η w none) (epaRead η w (some false))
      (epaRead η w (some true)) x := by
  intro b hb
  have ha (a : Option Bool) := epa_total (epa_read hh hη hn hf hw hb a) he
  exact ⟨ha none,ha (some false),ha (some true)⟩

lemma epa_good (hb : epfModel B p) (hh : 0 ≤ H) (hη : 0 < η) (hn : 2*H ≤ n*η)
    (hf : ∀ x i, epaPath H (epaAlong B p τ x i))
    {w : epaColor B n} (hw : epaPaint B p τ η n u (k*m) x = w)
    (h : epaStable (epaAlong B p τ x) η u m k)
    (hm : 0 < m) (hL : 0 < L) (hl : 4*H*m + 2*H ≤ η*L) (hd : 0 < δ)
    (he : 18*η ≤ δ^2) :
    epgWordRegular B p τ δ (epaRead η w none) (epaRead η w (some false))
      (epaRead η w (some true)) L u (u+k*m) x := by
  intro b hb'
  have hb₂ := hb.radix b hb'
  have hlog : 0 < Real.log b := by linarith [epa_log_half hb₂]
  let q := (epfQIdx b (u+k*m)-epfQIdx b u)/L
  let W := (L:ℝ)*Real.log b
  let P (i : ℕ) := epgGood p τ δ (epaRead η w none) (epaRead η w (some false))
    (epaRead η w (some true)) L b ((b:ℝ)^(L*i)*((epfQ b u:ℝ)*x))
  let D (a : Option Bool) := epaDev b (epaFunc p τ b a) u L (epaRead η w a b) x
  have hD (a : Option Bool) (i : ℕ) : 0 ≤ D a i := abs_nonneg _
  have hs (a : Option Bool) : ∑ i ∈ range q, D a i ≤ 6*η*((q:ℝ)+1)*W :=
    epa_dev_bound hb₂ hh (hf x (⟨b,hb'⟩,a)) hm hη (h (⟨b,hb'⟩,a))
      (epa_read hh hη hn hf hw hb' a) hL hl
  have hW : 0 < W := mul_pos (by exact_mod_cast hL) hlog
  let E (i : ℕ) := D none i + D (some false) i + D (some true) i
  have hnn (i : ℕ) : 0 ≤ E i := add_nonneg (add_nonneg (hD _ _) (hD _ _)) (hD _ _)
  have he' (i : ℕ) (hi : ¬ P i) : δ*W ≤ E i := by
    by_contra! h'
    unfold E at h'
    have h₀ := hD none i
    have h₁ := hD (some false) i
    have h₂ := hD (some true) i
    exact hi ⟨show D none i ≤ δ*W by linarith,show D (some false) i ≤ δ*W by linarith,
      show D (some true) i ≤ δ*W by linarith⟩
  have hsum : ∑ i ∈ range q, E i ≤ δ^2*((q:ℝ)+1)*W := by
    unfold E
    rw [sum_add_distrib,sum_add_distrib]
    apply (add_le_add (add_le_add (hs none) (hs (some false))) (hs (some true))).trans
    have hp : (0:ℝ) ≤ ((q:ℝ)+1)*W := by positivity
    linarith only [mul_le_mul_of_nonneg_right he hp]
  have hc := epa_markov q E P hnn hW hd he' hsum
  simpa only [epfDepth,Nat.cast_add,Nat.cast_one,q,P] using hc

end EPGAtlasGood

section EPGAtlasResult
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v k : ℕ} {τ x y δ ε H η : ℝ}

lemma epa_active {X Y Z : ℕ → ℝ} (h : epgActive B X Y Z (ε/2) x) (he : 0 < ε) :
    epgActive B X Y Z ε x := by
  refine ⟨h.1,h.2.1,fun hx => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.2 hx
  exact ⟨h₁.trans (by linarith),h₂.trans (by linarith),h₃.trans (by linarith),h₄.trans (by linarith)⟩

lemma epa_tile_exp {C V W : ℝ} (h : C ≤ ε/2*W) :
    Real.exp (C + (V+ε/2)*W) ≤ Real.exp ((V+ε)*W) :=
  Real.exp_le_exp.mpr (by linarith)

lemma epg_atlas (hb : epfModel B p) (ht : epfTriple B p d τ) : epgAtlas B p τ := by
  intro ε he c
  obtain ⟨δ,hd,hδ⟩ := epg_dense hb ht (ε/2) (by positivity) c
  obtain ⟨H,hh,hf⟩ := epa_bounded hb ht
  let η := min ε (δ^2/18)
  have hη : 0 < η := lt_min he (by positivity)
  have he' : η ≤ ε := min_le_left _ _
  have hd' : 18*η ≤ δ^2 := by linarith [show η ≤ δ^2/18 from min_le_right _ _]
  obtain ⟨n,_,hn⟩ := epa_large hη (2*H)
  apply epa_cover (paint := epaPaint B p τ η n) he hh hf hη
  intro m hm
  obtain ⟨N,hN,hN'⟩ := epa_large hη (4*H*m+2*H)
  obtain ⟨L,hL,C,hC,h⟩ := ((eventually_ge_atTop N).and hδ).exists
  have hL' := hN.trans_le hL
  have hl : 4*H*m+2*H ≤ η*L := by
    rw [mul_comm η]
    exact hN'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hη.le)
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k,hk,hk'⟩ := epa_large (show 0 < ε/2*(m*Real.log 2) by positivity) C
  refine ⟨k,hk,?_⟩
  intro u w R hR
  let X := epaRead η w none
  let Y := epaRead η w (some false)
  let Z := epaRead η w (some true)
  have hx (b : ℕ) (_ : b ∈ B) : 0 ≤ X b := epa_read_nn hη _ _ _
  obtain ⟨s,hs,hS⟩ := h X Y Z hx
  have hC' : C ≤ ε/2*epgWidth u (u+k*m) := by
    rw [epgWidth,Nat.add_sub_cancel_left,Nat.cast_mul]
    linarith
  have hword (x : ℝ) (hr : R x) :
      epaStable (epaAlong B p τ x) η u m k ∧ epaPaint B p τ η n u (k*m) x = w := by
    have hc := hR x hr
    unfold epaWord at hc
    split at hc
    · exact ⟨by assumption,Option.some.inj hc⟩
    · contradiction
  have hreg (x : ℝ) (hr : R x) : epgWordRegular B p τ δ X Y Z L u (u+k*m) x :=
    epa_good hb hh hη hn hf (hword x hr).2 (hword x hr).1 hm hL' hl hd hd'
  refine ⟨X,Y,Z,s,hx,epa_active hs he,fun x hr => epa_costs hh hη hn hf (hword x hr).2 he',?_⟩
  intro S hs' hspan
  obtain ⟨h₁,h₂⟩ := hS u (u+k*m) (by omega) S hs' hspan
  constructor
  · intro h'
    exact (h₁ (fun x hx => hreg x (h' x hx))).trans (epa_tile_exp hC')
  · intro h'
    apply le_trans _ (epa_tile_exp hC')
    apply h₂
    intro x hx
    obtain ⟨y,hy,hy'⟩ := h' _ hx
    exact ⟨y,hy,fun j => hreg _ (hy' j)⟩

end EPGAtlasResult
