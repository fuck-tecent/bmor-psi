import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ColorTheory

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
variable {C : Type*}

def scalarAction (b : ℝ → ℝ≥0∞) (G : ℝ → ℕ → ℝ≥0∞) :=
  G 0 0 + ∑' k, ∫⁻ t, listTerm k b t * G t (k+1)

def scalarPin (b : ℝ → ℝ≥0∞) (t : ℝ) (G : ℝ → ℕ → ℝ≥0∞) :=
  ∑' k, listTerm k b t * G t (k+1)

def freeActs (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (H : X → ℝ≥0∞) : List C → X → ℝ≥0∞
  | [], z => H z
  | c::cs,z => scalarAction (b c) (fun t n ↦ freeActs b L v H cs (z+L c t+n•v c))

theorem convExp_zero : convExp (0 : sfMeasures X) = 1 := by
  apply Subtype.ext
  ext s hs
  change (Measure.sum _) s = _
  rw [Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [invFactorial]
  · intro n hn
    simp [zero_pow hn]

def listMeasure (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (cs : List C) : sfMeasures X :=
  (cs.map (fun c ↦ jumpMeasure (jumpWeight (b c)) (θ c))).sum

theorem listMeasure_actions (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (hb : ∀ c, Measurable (b c)) (hL : ∀ c, Measurable (L c))
    {H : X → ℝ≥0∞} (hH : Measurable H) (cs : List C) (z : X) :
    (∫⁻ y, H (z+y) ∂(convExp (listMeasure b (fun c t ↦ L c t + v c) cs)).val) =
      freeActs b L v H cs z := by
  induction cs generalizing z with
  | nil =>
    simp only [listMeasure,List.map_nil,List.sum_nil,convExp_zero,freeActs]
    change (∫⁻ y, H (z+y) ∂Measure.dirac 0) = _
    rw [lintegral_dirac' (f := fun y ↦ H (z+y)) 0 (by fun_prop), add_zero]
  | cons c cs ih =>
    let μ := convExp (listMeasure b (fun c t ↦ L c t + v c) cs)
    have he : listMeasure b (fun c t ↦ L c t + v c) (c::cs) =
        jumpMeasure (jumpWeight (b c)) (fun t ↦ L c t+v c) +
          listMeasure b (fun c t ↦ L c t+v c) cs := by simp [listMeasure]
    let G := fun x : X ↦ ∫⁻ y, H (z+(x+y)) ∂μ.val
    have hG : Measurable G := by
      have hm : Measurable (fun p : X × X ↦ H (z+(p.1+p.2))) := by fun_prop
      exact hm.lintegral_prod_right'
    have hact (x : X) : G x = freeActs b L v H cs (z+x) := by
      simpa only [G,μ,add_assoc] using ih (z+x)
    rw [he,convExp_add]
    change (∫⁻ y, H (z+y) ∂(convExp (jumpMeasure (jumpWeight (b c)) (fun t ↦ L c t+v c))).val ∗ μ.val) = _
    rw [Measure.lintegral_conv (f := fun y ↦ H (z+y)) (hH.comp (measurable_const.add measurable_id))]
    change (∫⁻ x, G x ∂_) = _
    rw [jumpExp_affine (hb c) (L c) (hL c) (v c) hG, freeActs, scalarAction]
    simp only [hact, add_zero, map_zero, zero_smul, add_assoc]

variable [DecidableEq C]

def maskWeight (s : Finset C) (b : C → ℝ → ℝ≥0∞) (c : C) :=
  if c ∈ s then b c else fun _ ↦ 0

def allWords [Fintype C] {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (x : Fin n → ℝ) := ∑ χ : Fin n → C, wordValue b θ H χ x

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem word_mask_split {n : ℕ} (s : Finset C) (c : C) (hc : c ∉ s)
    (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞) (χ : Fin n → C) (x : Fin n → ℝ) :
    wordValue (maskWeight (insert c s) b) θ H χ x =
      (if wordCount c χ = 0 then 0 else wordValue (maskWeight (insert c s) b) θ H χ x) +
        wordValue (maskWeight s b) θ H χ x := by
  by_cases hn : wordCount c χ = 0
  · rw [ite_eq_left hn,zero_add]
    have hidx (i : Fin n) : χ i ≠ c := by
      have hz := Finset.sum_eq_zero_iff_of_nonneg (s := (univ : Finset (Fin n)))
        (fun j _ ↦ Nat.zero_le (if χ j = c then 1 else 0))
      have h := (hz.mp hn) i (mem_univ _)
      split at h <;> simp_all
    have he (i : Fin n) : maskWeight (insert c s) b (χ i) = maskWeight s b (χ i) := by
      simp [maskWeight, hidx i]
    simp only [wordValue, he]
  · rw [ite_eq_right hn]
    obtain ⟨i, hi⟩ : ∃ i, χ i = c := by
      by_contra! h
      exact hn (by simp [wordCount,h])
    have hp : (∏ j, maskWeight s b (χ j) (x j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hi,maskWeight,hc])
    simp [wordValue,hp]

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem allWords_split [Fintype C] {n : ℕ} (s : Finset C) (c : C) (hc : c ∉ s)
    (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞) (x : Fin n → ℝ) :
    allWords (maskWeight (insert c s) b) θ H x =
      withColor (maskWeight (insert c s) b) θ H c x + allWords (maskWeight s b) θ H x := by
  rw [allWords,withColor,allWords,← Finset.sum_add_distrib]
  exact sum_congr rfl (fun χ _ ↦ word_mask_split s c hc b θ H χ x)

omit [DecidableEq C] [AddCommMonoid X] [MeasurableAdd₂ X] in
theorem jumpMeasure_zero {θ : ℝ → X} : jumpMeasure (fun _ ↦ 0) θ = 0 := by
  apply Subtype.ext
  simp [jumpMeasure]

def sumLine (L : ℝ →+ X) : ℝ →+ (X × ℝ) := L.prod (AddMonoidHom.id ℝ)

def jointActs (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X) (H : X → ℝ≥0∞)
    (R : ℝ) : List C → ℝ≥0∞
  | [] => 0
  | c::cs => freeActs b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0))
      (fun z ↦ scalarPin (b c) (R-z.2) (fun t n ↦ H (z.1+L c t+n•v c))) cs 0 +
      jointActs b L v H R cs

omit [AddCommMonoid X] [MeasurableAdd₂ X] in
theorem listMeasure_toFinset (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (cs : List C) (hc : cs.Nodup) : listMeasure b θ cs =
      ∑ c ∈ cs.toFinset, jumpMeasure (jumpWeight (b c)) (θ c) := by
  induction cs with
  | nil => simp [listMeasure]
  | cons c cs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hc
    simp [listMeasure,List.toFinset_cons,hn,← ih ht]

variable [Fintype C]

omit [AddCommMonoid X] [MeasurableAdd₂ X] in
theorem otherMeasure_mask (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (cs : List C)
    (hcs : cs.Nodup) (c : C) (hc : c ∉ cs) :
    otherMeasure c (maskWeight (insert c cs.toFinset) b) θ =
      listMeasure b (fun d t ↦ (θ d t,t)) cs := by
  rw [listMeasure_toFinset _ _ _ hcs, otherMeasure]
  have hsub : cs.toFinset ⊆ univ.erase c := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hc (List.mem_toFinset.mp hd)
  let W := fun d ↦ jumpMeasure (jumpWeight (maskWeight (insert c cs.toFinset) b d))
    (fun t ↦ (θ d t,t))
  change (∑ d ∈ _, W d) = _
  calc
    _ = ∑ d ∈ cs.toFinset, W d := (Finset.sum_subset hsub (by
      intro d hd hds
      have hdc := (Finset.mem_erase.mp hd).1
      have hz : jumpWeight (maskWeight (insert c cs.toFinset) b d) = fun _ ↦ 0 := by
        funext x
        simp [maskWeight,hdc,hds,jumpWeight]
      dsimp only [W]
      rw [hz,jumpMeasure_zero])).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hdi : d ∈ insert c cs.toFinset := Finset.mem_insert_of_mem hd
      simp only [W,maskWeight,ite_eq_left hdi]

theorem withColor_mask (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (hb : ∀ c, Measurable (b c)) (hL : ∀ c, Measurable (L c))
    {H : X → ℝ≥0∞} (hH : Measurable H) (R : ℝ) (c : C) (cs : List C)
    (hc : c ∉ cs) (hcs : cs.Nodup) :
    (∑' k, rankMass (k := k) R (withColor (maskWeight (insert c cs.toFinset) b)
      (fun d t ↦ L d t + v d) H c)) =
    freeActs b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0))
      (fun z ↦ scalarPin (b c) (R-z.2) (fun t n ↦ H (z.1+L c t+n•v c))) cs 0 := by
  let s := insert c cs.toFinset
  have hw (d : C) : Measurable (maskWeight s b d) := by
    by_cases h : d ∈ s <;> simp [maskWeight,h,hb]
  have hθ (d : C) : Measurable (fun t ↦ L d t + v d) := (hL d).add measurable_const
  rw [withColor_block R hw hθ hH c (L c) (hL c) (v c) (fun _ ↦ rfl),otherMeasure_mask _ _ cs hcs c hc]
  let G := fun z : X × ℝ ↦ scalarPin (b c) (R-z.2) (fun t n ↦ H (z.1+L c t+n•v c))
  have hG : Measurable G := by
    apply Measurable.tsum
    intro j
    apply ((listTerm_measurable j (hb c)).comp (measurable_const.sub measurable_snd)).mul
    exact hH.comp ((measurable_fst.add ((hL c).comp (measurable_const.sub measurable_snd))).add measurable_const)
  have hwide (d : C) : Measurable (sumLine (L d)) := (hL d).prodMk measurable_id
  have hap : (fun d t ↦ ((L d t + v d),t)) =
      (fun d t ↦ sumLine (L d) t + (v d,0)) := by funext d t; simp [sumLine]
  have hmc : maskWeight (insert c cs.toFinset) b c = b c := by simp [maskWeight]
  rw [hmc,hap]
  simpa only [zero_add,G,scalarPin] using listMeasure_actions b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0))
    hb hwide hG cs 0

theorem allWords_joint (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (hb : ∀ c, Measurable (b c)) (hL : ∀ c, Measurable (L c))
    {H : X → ℝ≥0∞} (hH : Measurable H) (R : ℝ) (cs : List C) (hcs : cs.Nodup) :
    (∑' k, rankMass (k := k) R (allWords (maskWeight cs.toFinset b)
        (fun d t ↦ L d t+v d) H)) = jointActs b L v H R cs := by
  induction cs with
  | nil =>
    have hz (k : ℕ) : allWords (maskWeight (∅ : Finset C) b) (fun d t ↦ L d t + v d) H =
        fun _ : Fin (k+1) → ℝ ↦ 0 := by
      funext x
      simp [allWords,wordValue,maskWeight]
    simp only [List.toFinset_nil,hz,rankMass_zero,tsum_zero,jointActs]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.nodup_cons.mp hcs
    let θ := fun d t ↦ L d t + v d
    let s := cs.toFinset
    have hc' : c ∉ s := by simpa [s] using hc
    have he (k : ℕ) : allWords (maskWeight (insert c s) b) θ H =
        fun x : Fin (k+1) → ℝ ↦ withColor (maskWeight (insert c s) b) θ H c x +
          allWords (maskWeight s b) θ H x := funext (allWords_split s c hc' b θ H)
    have hw (d : C) : Measurable (maskWeight (insert c s) b d) := by
      by_cases h : d ∈ insert c s <;> simp [maskWeight,h,hb]
    have hm (k : ℕ) : Measurable (withColor (n := k+1) (maskWeight (insert c s) b) θ H c) := by
      apply Finset.measurable_sum
      intro χ _
      by_cases hz : wordCount c χ = 0
      · simp only [hz,ite_true]; exact measurable_const
      · simp only [hz,ite_false]
        exact wordValue_measurable hw (fun d ↦ (hL d).add measurable_const) hH χ
    rw [List.toFinset_cons]
    change (∑' k, rankMass (k := k) R (allWords (maskWeight (insert c s) b) θ H)) = _
    simp only [he,rankMass_add R (hm _),tsum_add,jointActs]
    rw [withColor_mask b L v hb hL hH R c cs hc ht,ih ht]

end AquilaSpline
