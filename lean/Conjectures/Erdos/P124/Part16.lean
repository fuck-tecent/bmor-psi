import Conjectures.Erdos.P124.Part15
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPPhaseCount
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {b : ι → ℕ} {D N h t s : ℕ} {z : ι → ℤ} {M ε : ℝ}

def epApart (b : ι → ℕ) (X : Finset (ι → epV D)) (ε M : ℝ) (N t : ℕ) : Prop :=
  ∀ x ∈ X, ‖epMix b x t‖ ≤ ε → ∀ i, ‖x i‖ ≤ b i * (ε * (epExCost M*N)^Fintype.card ι)

lemma epApart_bad_one (hb : ∀ i, 1 < b i) (hM : 0 < M) (he : 0 ≤ ε) (hN : 0 < N)
    (hd : epSpread b (epWave b N h z) M) (t : ℕ)
    (x : ι → epV D) (w : ι → ℤ) (hw : w ∈ epWraps ι) :
    ((range N).filter (fun j => epWrap b t h z j = w ∧ ‖epMix b x (t+j*h)‖ ≤ ε ∧
       ¬∀ i, ‖x i‖ ≤ b i * (ε * (epExCost M*N)^Fintype.card ι))).card ≤
    2^Fintype.card ι := by
  let U := (range N).filter (fun j => epWrap b t h z j = w ∧ ‖epMix b x (t+j*h)‖ ≤ ε ∧
       ¬∀ i, ‖x i‖ ≤ b i * (ε * (epExCost M*N)^Fintype.card ι))
  change U.card ≤ _
  by_contra! hU
  have ha (j : ℕ) (hj : j ∈ U) :
      ‖epExVec (epMixCoeff b x t w) (epSlope b N h z) ((j:ℝ)/N)‖ ≤ ε := by
    obtain ⟨_,rfl,hx,_⟩ := mem_filter.mp hj
    rw [← epMix_eq hN]
    exact hx
  obtain ⟨j,hj⟩ := card_pos.mp ((by positivity : 0 < 2^Fintype.card ι).trans hU)
  apply (mem_filter.mp hj).2.2.2
  intro i
  exact (epMixCoeff_bound hb x t hw i).trans (mul_le_mul_of_nonneg_left
    (epExVec_points hM he hN (fun l => (hd.2.1 l).le) (fun k l hkl => (hd.2.2 k l hkl).le)
      U (filter_subset _ _) ha hU.le i) (Nat.cast_nonneg _))

noncomputable def epWaveCost (ι : Type*) [Fintype ι] :=
  (epWraps ι).card * 2^Fintype.card ι

lemma epApart_bad (hb : ∀ i, 1 < b i) (hM : 0 < M) (he : 0 ≤ ε) (hN : 0 < N)
    (hd : epSpread b (epWave b N h z) M) (t : ℕ) (X : Finset (ι → epV D)) :
    ((range N).filter (fun j => ¬epApart b X ε M N (t+j*h))).card ≤
      X.card * epWaveCost ι := by
  let V (x : ι → epV D) (w : ι → ℤ) :=
    (range N).filter (fun j => epWrap b t h z j = w ∧ ‖epMix b x (t+j*h)‖ ≤ ε ∧
      ¬∀ i, ‖x i‖ ≤ b i * (ε * (epExCost M*N)^Fintype.card ι))
  let U (x : ι → epV D) := (epWraps ι).biUnion (V x)
  have hu (x : ι → epV D) (_ : x ∈ X) : (U x).card ≤ epWaveCost ι := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s:=epWraps ι)
      (fun w hw => epApart_bad_one hb hM he hN hd t x w hw)
    simpa only [V,sum_const,smul_eq_mul,epWaveCost] using hh
  have hh : (X.biUnion U).card ≤ X.card * epWaveCost ι :=
    card_biUnion_le.trans (by simpa only [sum_const,smul_eq_mul] using sum_le_sum hu)
  refine (card_le_card ?_).trans hh
  intro j hj
  obtain ⟨hj,hbad⟩ := mem_filter.mp hj
  by_contra h'
  apply hbad
  intro x hx hx'
  by_contra he'
  exact h' (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
    ⟨_,epWrap_mem hb hd t (mem_range.mp hj),mem_filter.mpr ⟨hj,rfl,hx',he'⟩⟩⟩)

lemma ep_progression_avg (P : ℕ → Prop) {N h J L : ℕ} (hN : 0 < N)
    (hJ : 4*(L+N*h) ≤ J)
    (hg : ∀ t : ℕ, 4*((range N).filter (fun j => ¬ P (t+j*h))).card ≤ N) :
    J ≤ 2*((range (J-L)).filter P).card := by
  let T := J-(L+N*h)
  let G := (range (J-L)).filter P
  let F (t j : ℕ) := if P (t+j*h) then 1 else 0
  have hh (t : ℕ) (_ : t ∈ range T) : 3*N ≤ 4 * ∑ j ∈ range N, F t j := by
    have hh := card_filter_add_card_filter_not (s:=range N) (fun j => P (t+j*h))
    rw [card_range] at hh
    have ht := hg t
    rw [show (∑ j ∈ range N, F t j) = ((range N).filter fun j => P (t+j*h)).card by
      simp only [F,← sum_filter,sum_const,smul_eq_mul,mul_one]]
    omega
  have hl (j : ℕ) (hj : j ∈ range N) : (∑ t ∈ range T, F t j) ≤ G.card := by
    let V := (range T).filter fun t => P (t+j*h)
    have hV : V.image (fun t => t+j*h) ⊆ G := by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      obtain ⟨ht,hg⟩ := mem_filter.mp ht
      have hh := Nat.mul_le_mul_right h (mem_range.mp hj).le
      have := mem_range.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold T at *; omega),hg⟩
    have he := card_le_card hV
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)] at he
    simpa only [V,F,← sum_filter,sum_const,smul_eq_mul,mul_one] using he
  have h1 := sum_le_sum hh
  have h2 := sum_le_sum hl
  rw [sum_const,card_range,smul_eq_mul,← mul_sum,sum_comm] at h1
  rw [sum_const,card_range,smul_eq_mul] at h2
  have ht : 3*J ≤ 4*T := by unfold T; omega
  have hh' := Nat.mul_le_mul_right N ht
  change J ≤ 2*G.card
  apply le_of_mul_le_mul_right _ hN
  nlinarith only [h1,h2,hh',Nat.zero_le (N*G.card)]

lemma epApart_many (hb : ∀ i, 1 < b i) (hM : 0 < M) (he : 0 ≤ ε) (hN : 0 < N)
    (hd : epSpread b (epWave b N h z) M) {X : Finset (ι → epV D)}
    (hx : 4*(X.card * epWaveCost ι) ≤ N)
    {J L : ℕ} (hJ : 4*(L+N*h) ≤ J) :
    J ≤ 2*((range (J-L)).filter (epApart b X ε M N)).card :=
  ep_progression_avg _ hN hJ (fun t =>
    (Nat.mul_le_mul_left 4 (epApart_bad hb hM he hN hd t X)).trans hx)

end EPPhaseCount

section EPAsyncSlots
open Finset
open scoped Classical
variable {b t n : ℕ}

def epTick (b t : ℕ) : Prop := epIndex b t < epIndex b (t+1)
abbrev epSlots (b t n : ℕ) := {s : Fin n // epTick b (t+s.val)}
noncomputable def epCount (b t n : ℕ) := epIndex b (t+n) - epIndex b t

lemma epCount_add (hb : 1 < b) (t n : ℕ) :
    epIndex b (t+n) = epIndex b t + epCount b t n := by
  have hh := epIndex_mono hb (Nat.le_add_right t n)
  unfold epCount
  omega

lemma epTick_iff (hb : 1 < b) (t : ℕ) :
    epTick b t ↔ epIndex b (t+1) = epIndex b t + 1 := by
  have := epIndex_succ hb t
  unfold epTick
  omega

lemma epTick_diff (hb : 1 < b) (t : ℕ) :
    (if epTick b t then 1 else 0 : ℕ) = epIndex b (t+1) - epIndex b t := by
  have := epIndex_succ hb t
  unfold epTick
  split <;> omega

lemma epSlots_card (hb : 1 < b) (t n : ℕ) :
    Fintype.card (epSlots b t n) = epCount b t n := by
  have hh : ∑ i ∈ range n, (epIndex b (t+(i+1)) - epIndex b (t+i)) = epCount b t n := by
    induction n with
    | zero => simp [epCount]
    | succ n ih =>
      rw [sum_range_succ,ih]
      have h1 := epIndex_mono hb (Nat.le_add_right t n)
      have h2 := epIndex_mono hb (show t+n ≤ t+(n+1) by omega)
      unfold epCount
      omega
  rw [← hh,← Fin.sum_univ_eq_sum_range
    (f:=fun i => epIndex b (t+(i+1)) - epIndex b (t+i))]
  simp only [← Nat.add_assoc,← epTick_diff hb,Fintype.card_subtype,← sum_filter,
    sum_const,smul_eq_mul,mul_one]

lemma epCount_le (hb : 1 < b) (t n : ℕ) : epCount b t n ≤ n := by
  rw [← epSlots_card hb]
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (fun i : epSlots b t n => i.val) Subtype.val_injective

lemma epSlot_le (hb : 1 < b) (s : epSlots b t n) :
    epIndex b t ≤ epIndex b (t+s.val.val) ∧ epIndex b (t+s.val.val) < epIndex b (t+n) :=
  ⟨epIndex_mono hb (by omega),s.property.trans_le (epIndex_mono hb (by omega))⟩

noncomputable def epSlotNum (hb : 1 < b) (t n : ℕ) (s : epSlots b t n) :
    Fin (epCount b t n) :=
  ⟨epIndex b (t+n) - epIndex b (t+s.val.val) - 1,by
    obtain ⟨h1,h2⟩ := epSlot_le hb s
    unfold epCount
    omega⟩

lemma epSlot_eq (hb : 1 < b) (s : epSlots b t n) :
    epIndex b (t+n) = epIndex b (t+s.val.val) + 1 + (epSlotNum hb t n s).val := by
  have hh := (epSlot_le hb s).2
  simp only [epSlotNum]
  omega

lemma epSlotNum_injective (hb : 1 < b) (t n : ℕ) : Function.Injective (epSlotNum hb t n) := by
  intro i j h
  have hi := epSlot_eq hb i
  have hj := epSlot_eq hb j
  rw [h] at hi
  have he : epIndex b (t+i.val.val) = epIndex b (t+j.val.val) := by omega
  apply Subtype.ext
  apply Fin.ext
  rcases lt_trichotomy i.val.val j.val.val with h'|h'|h'
  · exact False.elim ((i.property.trans_le (epIndex_mono hb
      (show t+i.val.val+1 ≤ t+j.val.val by omega))).ne he)
  · exact h'
  · exact False.elim ((j.property.trans_le (epIndex_mono hb
      (show t+j.val.val+1 ≤ t+i.val.val by omega))).ne he.symm)

noncomputable def epSlotsEquiv (hb : 1 < b) (t n : ℕ) :
    epSlots b t n ≃ Fin (epCount b t n) :=
  Equiv.ofBijective (epSlotNum hb t n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨epSlotNum_injective hb t n,by rw [epSlots_card hb,Fintype.card_fin]⟩)

lemma epSlotsEquiv_eq (hb : 1 < b) (s : epSlots b t n) :
    epIndex b (t+n) = epIndex b (t+s.val.val) + 1 + (epSlotsEquiv hb t n s).val :=
  epSlot_eq hb s

lemma epCount_close (hb : 1 < b) (t n : ℕ) :
    |epCount b t n * Real.log b - n * Real.log 2| ≤ Real.log b := by
  have hh := epPhase_mul hb (t+n)
  rw [epCount_add hb,Nat.cast_add,Nat.cast_add] at hh
  have he : epCount b t n * Real.log b - n * Real.log 2 =
      (epPhase b t-epPhase b (t+n)) * Real.log b := by
    linarith only [hh,epPhase_mul hb t]
  rw [he,abs_mul,abs_of_pos (ep_log_pos hb)]
  exact mul_le_of_le_one_left (ep_log_pos hb).le (abs_le.mpr
    ⟨by linarith [epPhase_lt b (t+n),epPhase_nn hb t],
     by linarith [epPhase_lt b t,epPhase_nn hb (t+n)]⟩)

end EPAsyncSlots

section EPAsyncRay
open Finset
open scoped Classical
variable {A : Type*} {D b t n : ℕ}

noncomputable def epRead (hb : 1 < b) (t : ℕ) {n : ℕ} (x : Fin n → A)
    (j : Fin (epCount b t n)) := x ((epSlotsEquiv hb t n).symm j).val

lemma epRead_slot (hb : 1 < b) (x : Fin n → A) (s : epSlots b t n) :
    epRead hb t x (epSlotsEquiv hb t n s) = x s.val := by simp [epRead]

noncomputable def epTickWt (b : ℕ) (u : A) (w : ℕ → A → ℝ) (t : ℕ) (a : A) :=
  if epTick b t then w t a else if a = u then 1 else 0

def epClean (b t : ℕ) (u : A) {n : ℕ} (x : Fin n → A) : Prop :=
  ∀ s : Fin n, ¬epTick b (t+s.val) → x s = u

lemma epRead_inj (hb : 1 < b) {u : A} {x y : Fin n → A} (hx : epClean b t u x)
    (hy : epClean b t u y) (he : epRead hb t x = epRead hb t y) : x = y := by
  ext s
  by_cases hs : epTick b (t+s.val)
  · have hh := congrFun he (epSlotsEquiv hb t n ⟨s,hs⟩)
    rwa [epRead_slot,epRead_slot] at hh
  · exact (hx s hs).trans (hy s hs).symm

lemma epTickWt_prod (hb : 1 < b) (u : A) (w : ℕ → A → ℝ) (x : Fin n → A)
    (hx : epClean b t u x) :
    ∏ s : Fin n, epTickWt b u w (t+s.val) (x s) =
      epRayWt (epRead hb t (fun s : Fin n => w (t+s.val))) (epRead hb t x) := by
  let f (s : Fin n) := epTickWt b u w (t+s.val) (x s)
  let p (s : Fin n) := epTick b (t+s.val)
  have he : ∏ s : {s : Fin n // ¬p s}, f s.val = 1 :=
    prod_eq_one fun s _ => by
      have hh : ¬epTick b (t+s.val.val) := s.property
      simp only [f,epTickWt,ite_eq_right hh,ite_eq_left (hx _ hh)]
  change (∏ s, f s) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype p f,he,mul_one,epRayWt,
    ← Equiv.prod_comp (epSlotsEquiv hb t n)]
  refine prod_congr rfl ?_
  intro s _
  rw [epRead_slot,epRead_slot]
  exact ite_eq_left s.property

noncomputable def epTickVal (b : ℕ) (v : A → epV D) (t : ℕ) (a : A) : epV D :=
  if epTick b t then ((2:ℝ)^t / (b:ℝ)^(epIndex b t+1)) • v a else 0

lemma epPhase_exp (hb : 1 < b) (t : ℕ) :
    Real.exp (epPhase b t * Real.log b) = (2:ℝ)^t / (b:ℝ)^epIndex b t := by
  rw [epPhase_mul hb,Real.exp_sub,← Real.log_pow,← Real.log_pow,
    Real.exp_log (by positivity),Real.exp_log (by positivity)]

lemma epTickVal_scale (hb : 1 < b) (s : epSlots b t n) :
    ((2:ℝ)^s.val.val)⁻¹ * ((2:ℝ)^(t+s.val.val)/(b:ℝ)^(epIndex b (t+s.val.val)+1)) =
    (Real.exp (epPhase b t * Real.log b) * ((b:ℝ)^epCount b t n)⁻¹) *
      (b:ℝ)^(epSlotsEquiv hb t n s).val := by
  have hh : (b:ℝ)^epIndex b t * (b:ℝ)^epCount b t n =
      (b:ℝ)^(epIndex b (t+s.val.val)+1) * (b:ℝ)^(epSlotsEquiv hb t n s).val := by
    rw [← pow_add,← pow_add,← epCount_add hb,← epSlotsEquiv_eq hb]
  rw [epPhase_exp hb,pow_add (2:ℝ)]
  field_simp
  exact hh

lemma epTickVal_sum (hb : 1 < b) (v : A → epV D) (t : ℕ) (x : Fin n → A) :
    ∑ s : Fin n, ((2:ℝ)^s.val)⁻¹ • epTickVal b v (t+s.val) (x s) =
    (Real.exp (epPhase b t * Real.log b) * ((b:ℝ)^epCount b t n)⁻¹) •
      epRayVal b v (epRead hb t x) := by
  let f (s : Fin n) := ((2:ℝ)^s.val)⁻¹ • epTickVal b v (t+s.val) (x s)
  let p (s : Fin n) := epTick b (t+s.val)
  have he : ∑ s : {s : Fin n // ¬p s}, f s.val = 0 :=
    sum_eq_zero fun s _ => by
      have hh : ¬epTick b (t+s.val.val) := s.property
      simp only [f,epTickVal,ite_eq_right hh,smul_zero]
  change (∑ s, f s) = _
  rw [← Fintype.sum_subtype_add_sum_subtype p f,he,add_zero,epRayVal,smul_sum,
    ← Equiv.sum_comp (epSlotsEquiv hb t n)]
  refine sum_congr rfl ?_
  intro s _
  have hs : epTick b (t+s.val.val) := s.property
  rw [epRead_slot]
  unfold f
  rw [epTickVal,ite_eq_left hs,smul_smul,smul_smul,epTickVal_scale hb s]

end EPAsyncRay

section EPAsyncEval
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*} {D d t n : ℕ}
    {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

structure epSchedule (W : ∀ i, Set (A i → ℝ)) (K : ℝ) where
  u : ∀ i, A i
  w : ℕ → ∀ i, A i → ℝ
  q : ι → ℝ
  hw : ∀ t i, w t i ∈ W i
  hq : ∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K

noncomputable def epSchedule.env (S : epSchedule W K) (b : ι → ℕ)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W) : epDig (∀ i, A i) D where
  w := fun t x => ∏ i, epTickWt (b i) (S.u i) (fun s => S.w s i) t (x i)
  nn := by
    intro t x
    apply prod_nonneg
    intro i _
    unfold epTickWt
    split
    · exact hw.2 i _ (S.hw t i) (x i)
    · split <;> norm_num
  v := fun t x => ∑ i, S.q i • epTickVal (b i) (v i) t (x i)

noncomputable def epCounts (b : ι → ℕ) (t n : ℕ) (i : ι) := epCount (b i) t n

noncomputable def epReadAll (hb : ∀ i, 1 < b i) (t : ℕ)
    {n : ℕ} (x : Fin n → ∀ i, A i) : epASWord A (epCounts b t n) :=
  fun i => epRead (hb i) t (fun s : Fin n => x s i)

noncomputable def epSchedule.tab (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (t n : ℕ) (i : ι) : Fin (epCounts b t n i) → A i → ℝ :=
  epRead (hb i) t (fun s : Fin n => S.w (t+s.val) i)

omit [Fintype ι] in
lemma epSchedule.tab_mem (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (t n : ℕ) (i : ι) (j : Fin (epCounts b t n i)) : S.tab hb t n i j ∈ W i :=
  S.hw _ _

def epSchedule.Clean (S : epSchedule W K) (b : ι → ℕ) (t : ℕ)
    {n : ℕ} (x : Fin n → ∀ i, A i) : Prop :=
  ∀ i, epClean (b i) t (S.u i) (fun s : Fin n => x s i)

omit [Fintype ι] in
lemma epSchedule.clean_inj (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    {x y : Fin n → ∀ i, A i} (hx : S.Clean b t x) (hy : S.Clean b t y)
    (h : epReadAll hb t x = epReadAll hb t y) : x = y := by
  ext s i
  exact congrFun (epRead_inj (hb i) (hx i) (hy i) (congrFun h i)) s

lemma epSchedule.clean_pos (S : epSchedule W K)
    {v : ∀ i, A i → epV D} {hw : epTableFamily W}
    {x : Fin n → ∀ i, A i} (hx : 0 < (S.env b v hw).weight t x) :
    S.Clean b t x := by
  intro i s hs
  have hh := ((S.env b v hw).weight_pos_iff t x).mp hx s
  by_contra he
  apply hh.ne'
  exact prod_eq_zero (mem_univ i) (by simp [epTickWt,hs,he])

lemma epSchedule.clean_weight (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    {x : Fin n → ∀ i, A i} (hx : S.Clean b t x) :
    (S.env b v hw).weight t x = epASWt (S.tab hb t n) (epReadAll hb t x) := by
  unfold epDig.weight env
  simp only
  rw [prod_comm,epASWt]
  exact prod_congr rfl fun i _ =>
    epTickWt_prod (hb i) (S.u i) (fun s => S.w s i) (fun s : Fin n => x s i) (hx i)

noncomputable def epSchedule.coeff (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (P : epV D →L[ℝ] epV d)
    (t : ℕ) {n : ℕ} (x : Fin n → ∀ i, A i) (i : ι) : epV d :=
  (S.q i * ((b i:ℝ)^epCount (b i) t n)⁻¹) •
    P (epRayVal (b i) (v i) (epReadAll hb t x i))

lemma epSchedule.out (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    (P : epV D →L[ℝ] epV d) (t : ℕ) (x : Fin n → ∀ i, A i) :
    ((S.env b v hw).project P).out 2 t x = epMix b (S.coeff hb v P t x) t := by
  rw [epDig.project_out]
  simp only [epDig.out,env,Nat.cast_ofNat,smul_sum]
  rw [sum_comm,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_comm _ (S.q i),← smul_sum]
  rw [epTickVal_sum (hb i) (v i) t (fun s : Fin n => x s i)]
  simp only [map_smul,coeff,epReadAll,smul_smul]
  congr 1
  ring

lemma epSchedule.out_sub (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    (P : epV D →L[ℝ] epV d) (t : ℕ) (x y : Fin n → ∀ i, A i) :
    ((S.env b v hw).project P).out 2 t x - ((S.env b v hw).project P).out 2 t y =
      epMix b (S.coeff hb v P t x - S.coeff hb v P t y) t := by
  rw [S.out hb,S.out hb]
  simp only [epMix,Pi.sub_apply,smul_sub,sum_sub_distrib]

end EPAsyncEval

section EPAsyncBounds
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*} {D d t n : ℕ}
    {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma ep_finite_bound (f : ι → ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ i, f i ≤ c := by
  obtain ⟨a,ha⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 a,le_max_left _ _,fun i => (ha (Set.mem_range_self i)).trans (le_max_right _ _)⟩

lemma ep_table_bound [∀ i,Fintype (A i)] (hw : epTableFamily W) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ i, ∀ w ∈ W i, ∀ a, |Real.log (w a)| ≤ c := by
  let : ∀ i, Fintype (W i) := fun i => (hw.1 i).fintype
  let f (z : Σ i, ↥(W i) × A i) := |Real.log (z.2.1.val z.2.2)|
  obtain ⟨c,hc,h⟩ := ep_finite_bound f
  exact ⟨c,hc,fun i w hw a => h ⟨i,⟨w,hw⟩,a⟩⟩

omit [Fintype ι] in
lemma epTickVal_bound {b : ℕ} {A : Type*} (hb : 1 < b) (v : A → epV D) (t : ℕ) (x : A) :
    ‖epTickVal b v t x‖ ≤ ‖v x‖ := by
  unfold epTickVal
  split
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^t / (b:ℝ)^(epIndex b t+1))]
    refine mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr ?_)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
    have hh := mul_le_mul_of_nonneg_right (epPhase_lt b t).le (ep_log_pos hb).le
    rw [epPhase_mul hb] at hh
    linarith only [hh]
  · rw [norm_zero]
    exact norm_nonneg _

noncomputable def epAsync (b : ι → ℕ) (v : ∀ i, A i → epV D)
    (hw : epTableFamily W) (K : ℝ) : Set (epDig (∀ i, A i) D) :=
  Set.range (fun S : epSchedule W K => S.env b v hw)

lemma epAsync_bounded [∀ i,Fintype (A i)] (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W) (hK : 1 ≤ K) :
    ∃ L : ℕ, 1 ≤ L ∧ K ≤ L ∧ ∀ E ∈ epAsync b v hw K, E.Bounded L := by
  obtain ⟨u,hu,h⟩ := ep_table_bound hw
  obtain ⟨c,hc,h'⟩ := ep_finite_bound (fun z : Σ i, A i => ‖v z.1 z.2‖)
  obtain ⟨L,hL⟩ := exists_nat_gt (max K (max (Fintype.card ι * (K*c)) (Fintype.card ι*u)))
  have hK' := (le_max_left _ _).trans hL.le
  have hL' := (le_max_right _ _).trans hL.le
  have hl : (1:ℝ) ≤ L := hK.trans hK'
  refine ⟨L,by exact_mod_cast hl,hK',?_⟩
  rintro _ ⟨S,rfl⟩
  constructor
  · intro t x
    have hh (i : ι) (_ : i ∈ univ) :
        ‖S.q i • epTickVal (b i) (v i) t (x i)‖ ≤ K*c := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (S.hq i).2
        ((epTickVal_bound (hb i) _ _ _).trans (h' ⟨i,x i⟩)) (norm_nonneg _) (zero_le_one.trans hK)
    have hh' := (norm_sum_le _ _).trans (sum_le_sum hh)
    rw [sum_const,nsmul_eq_mul,card_univ] at hh'
    exact hh'.trans ((le_max_left _ _).trans hL')
  · intro t x hx
    let f (i : ι) := epTickWt (b i) (S.u i) (fun s => S.w s i) t (x i)
    change 0 < ∏ i, f i at hx
    have hn (i : ι) (hi : i ∈ univ) : f i ≠ 0 :=
      fun hi' => hx.ne' (prod_eq_zero hi hi')
    have hh (i : ι) (_ : i ∈ univ) : |Real.log (f i)| ≤ u := by
      unfold f epTickWt
      split
      · exact h i _ (S.hw t i) (x i)
      · split <;> simp only [Real.log_one,Real.log_zero,abs_zero] <;> exact zero_le_one.trans hu
    change |Real.log (∏ i, f i)| ≤ _
    rw [Real.log_prod hn]
    have hh' := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)
    rw [sum_const,nsmul_eq_mul,card_univ] at hh'
    exact hh'.trans ((le_max_right _ _).trans hL')

end EPAsyncBounds

section EPAsyncDiff
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i,Fintype (A i)]
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

noncomputable def epOneDiff {α : Type*} [Fintype α] (b : ℕ) (q : ℝ)
    (v : α → epV D) (P : epV D →L[ℝ] epV d) (n : ℕ) : Finset (epV d) :=
  (range (n+1)).biUnion fun l =>
    (univ : Finset ((Fin l → α) × (Fin l → α))).image (fun x =>
      (q * ((b:ℝ)^l)⁻¹) • P (epRayVal b v x.1) - (q * ((b:ℝ)^l)⁻¹) • P (epRayVal b v x.2))

lemma epOneDiff_card {α : Type*} [Fintype α] [Nonempty α] (b : ℕ) (q : ℝ)
    (v : α → epV D) (P : epV D →L[ℝ] epV d) (n : ℕ) :
    (epOneDiff b q v P n).card ≤ (2 * Fintype.card α * Fintype.card α)^n := by
  let a := Fintype.card α
  have ha : 1 ≤ a := Fintype.card_pos
  refine card_biUnion_le.trans ?_
  have h (l : ℕ) (hl : l ∈ range (n+1)) :
      (univ : Finset ((Fin l → α) × (Fin l → α))).card ≤ a^n*a^n := by
    have hh : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right ha hh) (Nat.pow_le_pow_right ha hh)
  refine (sum_le_sum (fun l hl => card_image_le.trans (h l hl))).trans ?_
  rw [sum_const,card_range,smul_eq_mul,mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

noncomputable def epDiffs (b : ι → ℕ) (q : ι → ℝ)
    (v : ∀ i, A i → epV D) (P : epV D →L[ℝ] epV d) (n : ℕ) : Finset (ι → epV d) :=
  Fintype.piFinset fun i => epOneDiff (b i) (q i) (v i) P n

noncomputable def epDiffSize (A : ι → Type*) [∀ i,Fintype (A i)] : ℕ :=
  ∏ i, 2 * Fintype.card (A i) * Fintype.card (A i)

lemma epDiffs_card [∀ i,Nonempty (A i)] (b : ι → ℕ) (q : ι → ℝ)
    (v : ∀ i, A i → epV D) (P : epV D →L[ℝ] epV d) (n : ℕ) :
    (epDiffs b q v P n).card ≤ (epDiffSize A)^n := by
  rw [epDiffs,Fintype.card_piFinset,epDiffSize,← prod_pow]
  exact prod_le_prod (fun i _ => epOneDiff_card _ _ _ _ _)

lemma epSchedule.coeff_sub_mem (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (P : epV D →L[ℝ] epV d) (t : ℕ)
    (x y : Fin n → ∀ i, A i) :
    S.coeff hb v P t x - S.coeff hb v P t y ∈ epDiffs b S.q v P n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_biUnion.mpr ⟨epCount (b i) t n,mem_range.mpr (Nat.lt_succ_iff.mpr (epCount_le (hb i) t n)),
    mem_image.mpr ⟨(epReadAll hb t x i,epReadAll hb t y i),mem_univ _,rfl⟩⟩

omit [Fintype ι] [∀ i,Fintype (A i)] in
lemma epSchedule.coeff_sub_scale (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (hK : 1 ≤ K) (v : ∀ i, A i → epV D) (P : epV D →L[ℝ] epV d)
    (t : ℕ) (x y : Fin n → ∀ i, A i) (i : ι) :
    ‖P (epRayVal (b i) (v i) (epReadAll hb t x i)) -
      P (epRayVal (b i) (v i) (epReadAll hb t y i))‖ ≤
    K * (b i:ℝ)^n * ‖(S.coeff hb v P t x - S.coeff hb v P t y) i‖ := by
  have ha : (1:ℝ) ≤ b i := by exact_mod_cast (hb i).le
  have hK' := zero_lt_one.trans_le hK
  have hl : 1 ≤ |S.q i| * K := (inv_le_iff_one_le_mul₀ hK').mp (S.hq i).1
  have hc := pow_le_pow_right₀ ha (epCount_le (hb i) t n)
  rw [Pi.sub_apply,coeff,coeff,← smul_sub,norm_smul,← mul_assoc,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((b i:ℝ)^epCount (b i) t n)⁻¹)]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact hc.trans (by nlinarith only [
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (b i:ℝ)^n)])

end EPAsyncDiff

section EPAsyncSep
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i,Fintype (A i)]
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma epDiffs_length (A : ι → Type*) [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] :
    ∃ U : ℕ, 0 < U ∧ ∀ n : ℕ, 0 < n → 4*((epDiffSize A)^n * epWaveCost ι) ≤ U^n := by
  let L := 4*epWaveCost ι + 1
  refine ⟨L*(epDiffSize A+1),by unfold L; positivity,?_⟩
  intro n hn
  have hh : 4*epWaveCost ι ≤ L^n :=
    (Nat.le_succ _).trans (le_self_pow₀ (by omega) (by omega))
  rw [mul_pow,mul_comm ((epDiffSize A)^n),← mul_assoc]
  exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (by omega) _)

lemma ep_exponential_choice {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (U d : ℕ) {b : ι → ℕ}
    (_hb : ∀ i, 1 < b i) :
    ∃ R : ℕ, 0 < R ∧ ∀ n : ℕ, 0 < n → ∀ i,
    K*(b i:ℝ)^n * (b i * (((2:ℝ)^(n+R*n))⁻¹ * (C*((U^n:ℕ):ℝ))^d)) ≤ 1 := by
  obtain ⟨B,hB,h⟩ := ep_finite_bound (fun i => (b i:ℝ))
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (K*B*B*(C*U)^d) (show (1:ℝ) < 2 by norm_num)
  refine ⟨R+1,by omega,?_⟩
  intro n hn i
  have h1 : K*(b i:ℝ)^n*b i*(C*(U:ℝ)^n)^d ≤ (K*B*B*(C*U)^d)^n := by
    have hu := le_self_pow₀ hC hn.ne'
    have hv := le_self_pow₀ hK hn.ne'
    have hw := (h i).trans (le_self_pow₀ hB hn.ne')
    rw [mul_pow _ ((C*(U:ℝ))^d),mul_pow _ B,mul_pow K B,← pow_mul,
      mul_comm d n,pow_mul,mul_pow C (U:ℝ)]
    gcongr
    exact h i
  have h2 := pow_le_pow_left₀ (by positivity) hR.le n
  rw [← pow_mul] at h2
  have h3 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show R*n ≤ n+(R+1)*n by rw [Nat.succ_mul]; omega)
  have he := (h1.trans h2).trans h3
  rw [Nat.cast_pow]
  calc
    _ = (K*(b i:ℝ)^n*b i*(C*(U:ℝ)^n)^d) / (2:ℝ)^(n+(R+1)*n) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr he

def epSchedule.Separated (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    (P : epV D →L[ℝ] epV d) (R n t : ℕ) : Prop :=
  ∀ x y : Fin n → ∀ i, A i,
    (2:ℝ)^(n+R*n) * ‖((S.env b v hw).project P).out 2 t x -
      ((S.env b v hw).project P).out 2 t y‖ ≤ 1 →
    ∀ i, ‖P (epRayVal (b i) (v i) (epReadAll hb t x i)) -
      P (epRayVal (b i) (v i) (epReadAll hb t y i))‖ ≤ 1

lemma epSchedule.separated_many [∀ i,Nonempty (A i)] (hb : epIndependentRadices b)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W) (hK : 1 ≤ K)
    (P : epV D →L[ℝ] epV d) :
    ∃ R : ℕ, 0 < R ∧ ∃ L : ℕ → ℕ, ∀ n : ℕ, 0 < n → ∀ J ≥ L n,
    ∀ (S : epSchedule W K) (u : ℕ),
      ∃ G : Finset ℕ, G ⊆ range (J-(n+R*n)) ∧ J ≤ 2*G.card ∧
        ∀ t ∈ G, S.Separated hb.1 v hw P R n (u+t) := by
  obtain ⟨M,hM,h⟩ := epPhases_wave hb
  obtain ⟨U,hU,hu⟩ := epDiffs_length A
  obtain ⟨R,hR,hr⟩ := ep_exponential_choice hK (epExCost_ge (zero_lt_one.trans hM))
    U (Fintype.card ι) hb.1
  have he (n : ℕ) := h (U^n) (by positivity)
  choose H z hz using he
  refine ⟨R,hR,fun n => 4*((n+R*n)+U^n*H n),?_⟩
  intro n hn J hJ S u
  let X := epDiffs b S.q v P n
  let ε := ((2:ℝ)^(n+R*n))⁻¹
  let g (t : ℕ) := epApart b X ε M (U^n) (u+t)
  have hg (t : ℕ) : 4*((range (U^n)).filter (fun j => ¬g (t+j*H n))).card ≤ U^n := by
    have hh := epApart_bad hb.1 (zero_lt_one.trans hM) (show 0 ≤ ε by unfold ε; positivity)
      (by positivity : 0 < U^n) (hz n) (u+t) X
    simp only [g,← Nat.add_assoc]
    exact (Nat.mul_le_mul_left 4 hh).trans
      ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (epDiffs_card b S.q v P n))).trans (hu n hn))
  refine ⟨_,filter_subset g (range (J-(n+R*n))),ep_progression_avg g (by positivity : 0 < U^n) hJ hg,?_⟩
  intro t ht x y hxy i
  have hm := (mem_filter.mp ht).2
  rw [S.out_sub hb.1,mul_comm,← le_div_iff₀ (by positivity),one_div] at hxy
  have hd := hm _ (S.coeff_sub_mem hb.1 v P (u+t) x y) hxy i
  exact (S.coeff_sub_scale hb.1 hK v P (u+t) x y i).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (hr n hn i))

end EPAsyncSep

section EPAsyncMass
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma ep_rect_sum {U : Type*} {B : ι → Type*} [∀ i, DecidableEq (B i)] (p : U → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Y : U → ∀ i, B i) (w : ∀ i, B i → ℝ)
    (hw : ∀ i z, 0 ≤ w i z)
    (hy : ∀ x, 0 < p x → p x = ∏ i, w i (Y x i))
    (hi : ∀ x y, 0 < p x → 0 < p y → Y x = Y y → x = y) (S : Finset U) :
    ∑ x ∈ S, p x ≤ ∏ i, ∑ z ∈ S.image (fun x => Y x i), w i z := by
  let T := S.filter fun x => 0 < p x
  let V (i : ι) := S.image fun x => Y x i
  have ht : ∑ x ∈ T, p x = ∑ x ∈ S, p x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn
    exact (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩)).antisymm (hp _)
  have he : Set.InjOn Y ↑T := fun x hx y hy => hi x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hu : T.image Y ⊆ Fintype.piFinset V := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  rw [← ht,prod_univ_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hu (fun z _ _ =>
    prod_nonneg (fun i _ => hw i (z i))))
  rw [sum_image he]
  exact sum_congr rfl fun x hx => hy x (mem_filter.mp hx).2

lemma epSchedule.rect (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    (t : ℕ) (U : Finset (Fin n → ∀ i, A i)) :
    ∑ x ∈ U, (S.env b v hw).weight t x ≤
    ∏ i, ∑ z ∈ U.image (fun x => epReadAll hb t x i), epRayWt (S.tab hb t n i) z := by
  refine ep_rect_sum ((S.env b v hw).weight t) (fun x => epDig.weight_nn _ _ _) (epReadAll hb t)
    (fun i => epRayWt (S.tab hb t n i)) ?_ ?_ ?_ _
  · exact fun i z => prod_nonneg (fun j _ => hw.2 _ _ (S.tab_mem hb t n i j) _)
  · exact fun x hx => S.clean_weight hb v hw (S.clean_pos hx)
  · exact fun _ _ hx hy => S.clean_inj hb (S.clean_pos hx) (S.clean_pos hy)

def epRawTube {α : Type*} (b : ℕ) (v : α → epV D) (W : Set (α → ℝ))
    (P : epV D →L[ℝ] epV d) (f C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ w : Fin n → α → ℝ, (∀ j, w j ∈ W) → ∀ S : Finset (Fin n → α),
  (∀ x ∈ S, ∀ y ∈ S, ‖P (epRayVal b v x) - P (epRayVal b v y)‖ ≤ 1) →
  ∑ z ∈ S, epRayWt w z ≤ Real.exp (C + f * (n * Real.log b))

lemma epSchedule.separated_cap (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W)
    (P : epV D →L[ℝ] epV d) {f C : ι → ℝ} {R : ℕ}
    (ht : ∀ i, epRawTube (b i) (v i) (W i) P (f i) (C i))
    (hs : S.Separated hb v hw P R n t) :
    ((S.env b v hw).project P).Cap 2 t n (n+R*n) 1
      (-(∑ i, (C i + f i * (epCount (b i) t n * Real.log (b i))))) := by
  intro U hu
  rw [neg_neg,Real.exp_sum]
  refine (S.rect hb v hw t U).trans ?_
  refine prod_le_prod₀ ?_ ?_
  · exact fun i _ => sum_nonneg fun z _ =>
      prod_nonneg (fun j _ => hw.2 _ _ (S.tab_mem hb t n i j) _)
  · intro i _
    apply ht i _ _ (S.tab_mem hb t n i)
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact hs p q (by simpa only [Nat.cast_ofNat] using hu p hp q hq) i

end EPAsyncMass

section EPAsyncFine
open Finset Filter
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma epAsync_tube_cost (hb : ∀ i, 1 < b i) (f C : ι → ℝ) (t n : ℕ) :
    (∑ i, (C i + f i * (epCount (b i) t n * Real.log (b i)))) ≤
    (∑ i, (C i + |f i| * Real.log (b i))) + (∑ i, f i) * Real.log 2 * n := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := epCount_close (hb i) t n
  have he := (le_abs_self (f i * (epCount (b i) t n * Real.log (b i) - n*Real.log 2))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _)))
  linarith only [he]

lemma epAsync_choose_tube (hb : ∀ i, 1 < b i) {v : ∀ i, A i → epV D}
    {P : epV D →L[ℝ] epV d} {f : ι → ℝ}
    (ht : ∀ i, epRayTube (b i) (v i) (W i) P (f i))
    {σ : ℝ} (hs : σ < -(∑ i, f i)*Real.log 2) :
    ∃ g C : ι → ℝ, (∀ i, epRawTube (b i) (v i) (W i) P (g i) (C i)) ∧
    ∃ m : ℕ, ∀ n ≥ m, ∀ t,
      (∑ i, (C i + g i * (epCount (b i) t n * Real.log (b i)))) ≤ -(σ*n) := by
  obtain ⟨η,hη,_,he⟩ := ep_small_factor (sub_pos.mpr hs) (Fintype.card ι * Real.log 2)
  let g (i : ι) := f i + η
  have hg : 0 < -(∑ i, g i)*Real.log 2 - σ := by
    simp only [g,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [he]
  have hh (i : ι) : ∃ C : ℝ, epRawTube (b i) (v i) (W i) P (g i) C := ht i η hη
  choose C hC using hh
  obtain ⟨m,hm⟩ := ep_choose_ceil hg (∑ i, (C i + |g i| * Real.log (b i)))
  refine ⟨g,C,hC,m,?_⟩
  intro n hn t
  have hu := hm.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hg.le)
  exact (epAsync_tube_cost hb g C t n).trans (by linarith only [hu])

variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

lemma epAsync_fine (hb : epIndependentRadices b) (hw : epTableFamily W)
    (hK : 1 ≤ K) {v : ∀ i, A i → epV D} {P : epV D →L[ℝ] epV d} {f : ι → ℝ}
    (ht : ∀ i, epRayTube (b i) (v i) (W i) P (f i))
    {σ : ℝ} (hs : σ < -(∑ i, f i)*Real.log 2) :
    ∃ R : ℕ, 0 < R ∧ epFineRate (epProjected (epAsync b v hw K) P) 2 R σ := by
  obtain ⟨g,C,hC,m,hm⟩ := epAsync_choose_tube hb.1 ht hs
  obtain ⟨R,hR,L,hL⟩ := epSchedule.separated_many hb v hw hK P
  refine ⟨R,hR,m+1,L,?_⟩
  rintro _ ⟨_,⟨S,rfl⟩,rfl⟩ u n hn J hJ
  obtain ⟨G,hG,hg,hsep⟩ := hL n (by omega) J hJ S u
  refine ⟨G,hG,hg,?_⟩
  intro t ht
  rw [epDig.shift_cap]
  exact (S.separated_cap hb.1 v hw P hC (hsep t ht)).mono le_rfl
    (by linarith only [hm n (by omega) (u+t)])

lemma epAsync_all (hb : epIndependentRadices b) (hw : epTableFamily W)
    (hK : 1 ≤ K) {v : ∀ i, A i → epV D} {F : ℝ} (ht : epASTubes b v W F) :
    epFineAll (epAsync b v hw K) 2 (-F*Real.log 2) := by
  intro d hd P hp σ hσ
  obtain ⟨f,hf,h⟩ := ht d hd P hp
  have hh := mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine epAsync_fine hb hw hK hf ?_
  push_cast at hσ
  linarith only [hh,hσ]

lemma epAsync_rate (hb : epIndependentRadices b) (hw : epTableFamily W)
    (hK : 1 ≤ K) {v : ∀ i, A i → epV D} {F : ℝ} (ht : epASTubes b v W F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ S : epSchedule W K, ∀ t n,
      (S.env b v hw).Cap 2 t n n K (-(F+ε)*Real.log 2*n-C) := by
  obtain ⟨L,hL,hK',he⟩ := epAsync_bounded hb.1 v hw hK
  have hh : -(F+ε)*Real.log 2 < -F*Real.log 2 := by
    exact mul_lt_mul_of_pos_right (by linarith) (Real.log_pos (by norm_num))
  obtain ⟨C,hC,h⟩ := epUniformRate.of_fine hL (by decide : 1 < 2) he
    (epAsync_all hb hw hK ht) _ hh
  exact ⟨C,hC,fun S t n => (h _ ⟨S,rfl⟩ t n).mono
    (by linarith only [hK',Nat.cast_nonneg (α:=ℝ) L]) le_rfl⟩

end EPAsyncFine

section EPAsyncJoin
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

noncomputable def epWrite {α : Type*} {b : ℕ} (hb : 1 < b) (t n : ℕ) (u : α)
    (x : Fin (epCount b t n) → α) (s : Fin n) : α :=
  if h : epTick b (t+s.val) then x (epSlotsEquiv hb t n ⟨s,h⟩) else u

lemma epRead_write {α : Type*} {b : ℕ} (hb : 1 < b) (t n : ℕ) (u : α)
    (x : Fin (epCount b t n) → α) :
    epRead hb t (epWrite hb t n u x) = x := by
  ext j
  obtain ⟨s,rfl⟩ := (epSlotsEquiv hb t n).surjective j
  rw [epRead_slot,epWrite,dite_eq_left s.property]

lemma epWrite_clean {α : Type*} {b : ℕ} (hb : 1 < b) (t n : ℕ) (u : α)
    (x : Fin (epCount b t n) → α) : epClean b t u (epWrite hb t n u x) :=
  fun _ h => dite_eq_right h

noncomputable def epJoin (hb : ∀ i, 1 < b i) (t n : ℕ) (u : ∀ i, A i)
    (x : epASWord A (epCounts b t n)) (s : Fin n) (i : ι) :=
  epWrite (hb i) t n (u i) (x i) s

omit [Fintype ι] in
lemma epRead_join (hb : ∀ i, 1 < b i) (t n : ℕ) (u : ∀ i, A i)
    (x : epASWord A (epCounts b t n)) : epReadAll hb t (epJoin hb t n u x) = x :=
  funext fun i => epRead_write (hb i) t n _ _

omit [Fintype ι] in
lemma epJoin_inj (hb : ∀ i, 1 < b i) (t n : ℕ) (u : ∀ i, A i) :
    Function.Injective (epJoin hb t n u) :=
  Function.LeftInverse.injective (epRead_join hb t n u)

omit [Fintype ι] in
lemma epJoin_clean (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (x : epASWord A (epCounts b t n)) : S.Clean b t (epJoin hb t n S.u x) :=
  fun i => epWrite_clean (hb i) t n _ _

noncomputable def epTabFill (hb : ∀ i, 1 < b i) (n : ℕ)
    (u : ∀ i, A i → ℝ) (w : ∀ i, Fin (epCounts b 0 n i) → A i → ℝ)
    (t : ℕ) (i : ι) : A i → ℝ :=
  if h : t < n then epWrite (hb i) 0 n (u i) (w i) ⟨t,h⟩ else u i

omit [Fintype ι] in
lemma epTabFill_mem (hb : ∀ i, 1 < b i) (n : ℕ)
    (u : ∀ i, A i → ℝ) (w : ∀ i, Fin (epCounts b 0 n i) → A i → ℝ)
    (hu : ∀ i, u i ∈ W i) (hw : ∀ i j, w i j ∈ W i)
    (t : ℕ) (i : ι) : epTabFill hb n u w t i ∈ W i := by
  unfold epTabFill
  split
  · unfold epWrite
    split
    · exact hw _ _
    · exact hu _
  · exact hu _

omit [Fintype ι] in
lemma epSchedule_fill [∀ i, Nonempty (A i)] (hb : ∀ i, 1 < b i) (n : ℕ)
    (hW : ∀ i, (W i).Nonempty) (w : ∀ i, Fin (epCounts b 0 n i) → A i → ℝ)
    (hw : ∀ i j, w i j ∈ W i) {q : ι → ℝ} (hq : ∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K) :
    ∃ S : epSchedule W K, S.q = q ∧ S.tab hb 0 n = w := by
  choose u hu using hW
  let S : epSchedule W K := ⟨fun i => Classical.arbitrary (A i),epTabFill hb n u w,q,
    epTabFill_mem hb n u w hu hw,hq⟩
  refine ⟨S,rfl,?_⟩
  funext i
  have hh : (fun s : Fin n => S.w (0+s.val) i) = epWrite (hb i) 0 n (u i) (w i) := by
    funext s
    simp only [S,epTabFill,Nat.zero_add,dite_eq_left s.isLt,Fin.eta]
  rw [epSchedule.tab,hh]
  exact epRead_write (hb i) 0 n (u i) (w i)

omit [Fintype ι] in
lemma epCount_zero {b : ℕ} (n : ℕ) : epCount b 0 n = epIndex b n := by
  simp [epCount,epIndex]

lemma epSchedule.join_out (S : epSchedule W K) (hb : ∀ i, 1 < b i)
    (v : ∀ i, A i → epV D) (hw : epTableFamily W) (q : ι → ℝ)
    (hq : ∀ i, S.q i = q i * ((b i:ℝ)^epCount (b i) 0 n) / (2:ℝ)^n)
    (x : epASWord A (epCounts b 0 n)) :
    (S.env b v hw).out 2 0 (epJoin hb 0 n S.u x) =
      ((2:ℝ)^n)⁻¹ • epASVal b v q x := by
  have he := S.out hb v hw (ContinuousLinearMap.id ℝ (epV D)) 0 (epJoin hb 0 n S.u x)
  rw [epDig.project_out,ContinuousLinearMap.id_apply] at he
  rw [he,epMix,epASVal,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [epPhase_exp (hb i),epSchedule.coeff,epRead_join,ContinuousLinearMap.id_apply,
    smul_smul,smul_smul,hq]
  simp only [epIndex,zero_mul,Nat.cast_zero,Nat.floor_zero,pow_zero,div_one,one_mul]
  have hi := hb i
  congr 1
  field_simp

end EPAsyncJoin

section EPAsyncExact
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma epCount_ratio {b : ℕ} (hb : 1 < b) (n : ℕ) :
    1 ≤ (2:ℝ)^n / (b:ℝ)^epCount b 0 n ∧ (2:ℝ)^n / (b:ℝ)^epCount b 0 n ≤ b := by
  rw [epCount_zero,← epPhase_exp hb]
  constructor
  · exact Real.one_le_exp_iff.mpr (mul_nonneg (epPhase_nn hb n) (ep_log_pos hb).le)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (ep_log_pos hb).le
      (epPhase_lt b n).le)).trans_eq (Real.exp_log (by positivity))

lemma epAsync_q_bounds {b : ℕ} (hb : 1 < b) {B q : ℝ} (hK : 1 ≤ K) (hB : (b:ℝ) ≤ B)
    (hq : K⁻¹ ≤ |q| ∧ |q| ≤ K) (n : ℕ) :
    (K*B)⁻¹ ≤ |q * (b:ℝ)^epCount b 0 n / (2:ℝ)^n| ∧
    |q * (b:ℝ)^epCount b 0 n / (2:ℝ)^n| ≤ K*B := by
  have ha := zero_lt_one.trans_le hK
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hB' := hb'.trans_le hB
  have hh := epCount_ratio hb n
  let R := (2:ℝ)^n / (b:ℝ)^epCount b 0 n
  have hr : 1 ≤ R := hh.1
  have hr' : R ≤ B := hh.2.trans hB
  rw [show q * (b:ℝ)^epCount b 0 n / (2:ℝ)^n = q / R by unfold R; field_simp,
    abs_div,abs_of_pos (zero_lt_one.trans_le hr)]
  constructor
  · rw [mul_inv,← div_eq_mul_inv]
    exact div_le_div₀ (abs_nonneg _) hq.1 (zero_lt_one.trans_le hr) hr'
  · exact (div_le_self (abs_nonneg _) hr).trans
      (hq.2.trans (le_mul_of_one_le_right ha.le hB'.le))

def epExactBound (b : ι → ℕ) (v : ∀ i, A i → epV D)
    (W : ∀ i, Set (A i → ℝ)) (F K C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ q : ι → ℝ, (∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K) →
  ∀ w : ∀ i, Fin (epCounts b 0 n i) → A i → ℝ, (∀ i j, w i j ∈ W i) →
  ∀ S : Finset (epASWord A (epCounts b 0 n)),
  (∀ x ∈ S, ∀ y ∈ S, ‖epASVal b v q x - epASVal b v q y‖ ≤ K) →
  ∑ z ∈ S, epASWt w z ≤ Real.exp (C + F * (n * Real.log 2))

lemma epAsync_exact [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] (hb : epIndependentRadices b)
    (hw : epTableFamily W) (hW : ∀ i, (W i).Nonempty)
    (hK : 1 ≤ K) {v : ∀ i, A i → epV D} {F : ℝ} (ht : epASTubes b v W F)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, epExactBound b v W (F+ε) K C := by
  obtain ⟨B,hB,h⟩ := ep_finite_bound (fun i => (b i:ℝ))
  have hk := le_mul_of_one_le_right (zero_le_one.trans hK) hB
  obtain ⟨C,_,hc⟩ := epAsync_rate hb hw (hK.trans hk) ht hε
  refine ⟨C,?_⟩
  intro n q hq w hw' U hu
  let q' (i : ι) := q i * (b i:ℝ)^epCount (b i) 0 n / (2:ℝ)^n
  have hq' (i : ι) : (K*B)⁻¹ ≤ |q' i| ∧ |q' i| ≤ K*B :=
    epAsync_q_bounds (hb.1 i) hK (h i) (hq i) n
  obtain ⟨S,hS,hS'⟩ := epSchedule_fill hb.1 n hW w hw' hq'
  let J := epJoin hb.1 0 n S.u
  let E := S.env b v hw
  have he (x : epASWord A (epCounts b 0 n)) :
      E.out 2 0 (J x) = ((2:ℝ)^n)⁻¹ • epASVal b v q x :=
    S.join_out hb.1 v hw q (fun i => congrFun hS i) x
  have hs : E.Small 2 0 n (K*B) (U.image J) := by
    intro x hx y hy
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [he,he,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹),
      Nat.cast_ofNat,mul_inv_cancel_left₀ (by positivity : (2:ℝ)^n ≠ 0)]
    exact (hu u hu' z hz).trans hk
  have heq : ∑ x ∈ U.image J, E.weight 0 x = ∑ x ∈ U, epASWt w x := by
    rw [sum_image (epJoin_inj hb.1 0 n S.u).injOn]
    apply sum_congr rfl
    intro x _
    unfold E
    rw [S.clean_weight hb.1 v hw (epJoin_clean S hb.1 x),epRead_join,hS']
  exact heq.symm.le.trans ((hc S 0 n _ hs).trans_eq (by congr 1; ring))

end EPAsyncExact

section EPAsyncSplit
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

def epASFront (m l : ι → ℕ) (x : epASWord A (m+l)) : epASWord A m :=
  fun i => epFront (m i) (l i) (x i)
def epASBack (m l : ι → ℕ) (x : epASWord A (m+l)) : epASWord A l :=
  fun i => epBack (m i) (l i) (x i)

omit [Fintype ι] in
lemma epAS_split_inj {m l : ι → ℕ} {x y : epASWord A (m+l)}
    (hh : epASFront m l x = epASFront m l y) (ht : epASBack m l x = epASBack m l y) : x = y :=
  funext fun i => epFront_back (congrFun hh i) (congrFun ht i)

lemma epASVal_split (m l : ι → ℕ) (b : ι → ℕ) (v : ∀ i, A i → epV D)
    (q : ι → ℝ) (x : epASWord A (m+l)) :
    epASVal b v q x = epASVal b v q (epASFront m l x) +
      epASVal b v (fun i => q i * (b i:ℝ)^(m i)) (epASBack m l x) := by
  rw [epASVal,epASVal,epASVal,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change q i • (∑ j : Fin (m i+l i), (b i:ℝ)^j.val • v i (x i j)) = _
  rw [Fin.sum_univ_add]
  simp only [epASFront,epASBack,epFront,epBack,epRayVal,Fin.val_castAdd,Fin.val_natAdd,
    pow_add,smul_add,smul_sum,smul_smul,mul_assoc]

lemma epASWt_split (m l : ι → ℕ) (w : ∀ i, Fin ((m+l) i) → A i → ℝ)
    (x : epASWord A (m+l)) :
    epASWt w x = epASWt (epASFront m l w) (epASFront m l x) *
      epASWt (epASBack m l w) (epASBack m l x) := by
  rw [epASWt,epASWt,epASWt,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change (∏ j : Fin (m i+l i), w i j (x i j)) = _
  rw [Fin.prod_univ_add]
  rfl

lemma epASWt_nn {m : ι → ℕ} {w : ∀ i, Fin (m i) → A i → ℝ}
    (hw : ∀ i j z, 0 ≤ w i j z) (x : epASWord A m) : 0 ≤ epASWt w x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _ _

lemma epASWt_total [∀ i,Fintype (A i)] {m : ι → ℕ}
    (w : ∀ i, Fin (m i) → A i → ℝ) :
    ∑ x : epASWord A m, epASWt w x = ∏ i, ∏ j, (∑ z, w i j z) := by
  have hh (i : ι) := Fintype.prod_sum (w i)
  simp_rw [hh]
  exact (Fintype.prod_sum (fun i => epRayWt (w i))).symm

lemma epAS_split_bound [∀ i,Fintype (A i)] {F C : ℝ} {v : ∀ i, A i → epV D}
    (hw : epTableFamily W) (he : epExactBound b v W F K C)
    (n : ℕ) (l : ι → ℕ) (q : ι → ℝ) (hq : ∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K)
    (w : ∀ i, Fin ((epCounts b 0 n + l) i) → A i → ℝ) (hW : ∀ i j, w i j ∈ W i)
    (S : Finset (epASWord A (epCounts b 0 n + l)))
    (hs : ∀ x ∈ S, ∀ y ∈ S, ‖epASVal b v q x - epASVal b v q y‖ ≤ K) :
    ∑ z ∈ S, epASWt w z ≤ Real.exp (C+F*(n*Real.log 2)) *
      ∏ i, ∏ j, (∑ x, epASBack (epCounts b 0 n) l w i j x) := by
  let m := epCounts b 0 n
  let f := epASFront (A:=A) m l
  let g := epASBack (A:=A) m l
  let u := epASFront m l w
  let z := epASBack m l w
  have hu (i : ι) (j : Fin (m i)) : u i j ∈ W i := hW _ _
  have hz (y : epASWord A l) : 0 ≤ epASWt z y :=
    epASWt_nn (fun i j a => hw.2 i _ (hW i _) a) y
  have hh (y : epASWord A l) (_ : y ∈ univ) :
      ∑ x ∈ S.filter (fun x => g x = y), epASWt w x ≤
        Real.exp (C+F*(n*Real.log 2)) * epASWt z y := by
    let T := S.filter fun x => g x = y
    have hg (x : epASWord A (m+l)) (hx : x ∈ T) := (mem_filter.mp hx).2
    have hf : Set.InjOn f ↑T := fun x hx y hy h => epAS_split_inj h ((hg x hx).trans (hg y hy).symm)
    have h1 : ∀ x ∈ T.image f, ∀ y ∈ T.image f, ‖epASVal b v q x - epASVal b v q y‖ ≤ K := by
      intro x hx a ha
      obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha₁,rfl⟩ := mem_image.mp ha
      have hh := hs x (mem_filter.mp hx₁).1 a (mem_filter.mp ha₁).1
      rw [epASVal_split m l,epASVal_split m l] at hh
      unfold g at hg
      rw [hg x hx₁,hg a ha₁,add_sub_add_right_eq_sub] at hh
      exact hh
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (he n q hq u hu _ h1) (hz y))
    rw [sum_image hf,sum_mul]
    exact sum_congr rfl fun x hx => (epASWt_split m l w x).trans
      (congrArg (fun y => epASWt u (f x) * epASWt z y) (hg x hx))
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (g i) : ∀ i ∈ S, g i ∈ univ)]
  refine (sum_le_sum hh).trans_eq ?_
  rw [← mul_sum,epASWt_total]

end EPAsyncSplit

section EPAsyncEdges
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma epTableFamily.total [∀ i,Fintype (A i)] (hw : epTableFamily W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ w ∈ W i, ∑ z, w z ≤ Real.exp B := by
  let _ : ∀ i, Fintype (W i) := fun i => (hw.1 i).fintype
  let f (z : Σ i, ↥(W i)) := ∑ x, z.2.val x
  obtain ⟨B,hB,h⟩ := ep_finite_bound f
  exact ⟨B,zero_le_one.trans hB,fun i w hw =>
    (h ⟨i,w,hw⟩).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩

lemma epTableFamily.total_words [∀ i,Fintype (A i)] (hw : epTableFamily W)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ∀ w ∈ W i, ∑ z, w z ≤ Real.exp B) {l : ι → ℕ}
    (w : ∀ i, Fin (l i) → A i → ℝ) (hW : ∀ i j, w i j ∈ W i)
    {m : ι → ℝ} (hm : ∀ i, (l i:ℝ) ≤ m i) :
    ∏ i, ∏ j, (∑ z, w i j z) ≤ Real.exp (∑ i, m i * B) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · exact fun i _ => prod_nonneg (fun j _ => sum_nonneg (fun z _ => hw.2 i _ (hW i j) z))
  · intro i _
    have hh := prod_le_prod₀ (s:=univ) (fun j _ => sum_nonneg (fun z _ => hw.2 i _ (hW i j) z))
      (fun j _ => h i _ (hW i j))
    rw [← Real.exp_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hm i) hB))

noncomputable def epTrim (L K : ℝ) := ⌊(L-K)/Real.log 2⌋₊

lemma epTrim_bounds {L K : ℝ} (hL : 0 ≤ L) (hK : 1 ≤ K) :
    0 ≤ L-epTrim L K * Real.log 2 ∧ L-epTrim L K * Real.log 2 ≤ K+Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((L-K)/Real.log 2))
  unfold epTrim
  constructor
  · rcases le_total L K with h|h
    · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)]
      simpa using hL
    · have he := (le_div_iff₀ hp).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hp.le))
      linarith
  · linarith only [hh]

lemma epTrim_count {b n : ℕ} (hb : 1 < b) {L K : ℝ} (hL : 0 ≤ L) (hK : 1 ≤ K)
    (hn : |n * Real.log b - L| ≤ K) :
    epCount b 0 (epTrim L K) ≤ n ∧
    ((n:ℝ)-epCount b 0 (epTrim L K)) ≤ (2*K+Real.log 2+Real.log b)/Real.log b := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp' := ep_log_pos hb
  have ha := (abs_le.mp hn).1
  have hb' := (abs_le.mp hn).2
  constructor
  · rcases le_total L K with h|h
    · unfold epTrim
      rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)]
      exact (epCount_le hb 0 0).trans (Nat.zero_le _)
    · have he := (le_div_iff₀ hp).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hp.le))
      have hh := mul_nonneg (epPhase_nn hb (epTrim L K)) hp'.le
      rw [epPhase_mul hb] at hh
      rw [epCount_zero]
      apply Nat.cast_le (α:=ℝ) |>.mp
      apply le_of_mul_le_mul_right _ hp'
      unfold epTrim at hh ⊢
      linarith only [ha,he,hh]
  · have hh := (abs_le.mp (epCount_close hb 0 (epTrim L K))).1
    rw [le_div_iff₀ hp']
    linarith only [hh,hb',(epTrim_bounds hL hK).2]

end EPAsyncEdges

section EPAsyncBound
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {D d t n : ℕ} {b : ι → ℕ} {W : ∀ i, Set (A i → ℝ)} {K : ℝ}

lemma epRayTube.zero {α : Type*} {b : ℕ} {v : α → epV D} {W : Set (α → ℝ)}
    {P : epV D →L[ℝ] epV d} {f : ℝ} (h : epRayTube b v W P f) :
    epRayTube b v (insert 0 W) P f := by
  intro ε he
  obtain ⟨C,hC⟩ := h ε he
  refine ⟨C,?_⟩
  intro n w hw S hs
  by_cases hh : ∀ j, w j ∈ W
  · exact hC n w hh S hs
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  have heq : w j = 0 := (Set.mem_insert_iff.mp (hw j)).resolve_right hj
  have hz (x : Fin n → α) (_ : x ∈ S) : epRayWt w x = 0 :=
    prod_eq_zero (mem_univ j) (congrFun heq (x j))
  rw [sum_eq_zero hz]
  exact (Real.exp_pos _).le

lemma epASTubes.zero {v : ∀ i, A i → epV D} {F : ℝ} (ht : epASTubes b v W F) :
    epASTubes b v (fun i => insert 0 (W i)) F := by
  intro d hd P hp
  obtain ⟨f,hf,h⟩ := ht d hd P hp
  exact ⟨f,fun i => (hf i).zero,h⟩

omit [Fintype ι] in
lemma epTableFamily.zero (hw : epTableFamily W) : epTableFamily (fun i => insert 0 (W i)) := by
  refine ⟨fun i => (hw.1 i).insert _,?_⟩
  intro i w h a
  rcases Set.mem_insert_iff.mp h with rfl|hw'
  · exact le_rfl
  · exact hw.2 _ _ hw' _

lemma epASBound.mono {v : ∀ i, A i → epV D} {F G : ℝ}
    (h : epASBound b v W F) (hg : F ≤ G) :
    epASBound b v W G := by
  intro ε K he hk
  obtain ⟨C,hC⟩ := h ε K he hk
  refine ⟨C,?_⟩
  intro L hL n hn q hq w hw S hs
  exact (hC L hL n hn q hq w hw S hs).trans (Real.exp_le_exp.mpr (by gcongr))

variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

lemma epAS_bound_nonempty (hb : epIndependentRadices b) (hw : epTableFamily W)
    (hW : ∀ i, (W i).Nonempty) {v : ∀ i, A i → epV D} {F : ℝ}
    (ht : epASTubes b v W F) : epASBound b v W F := by
  intro ε K he hk
  obtain ⟨C,hC⟩ := epAsync_exact hb hw hW hk ht he
  obtain ⟨B,hB,h⟩ := hw.total
  let m (i : ι) := (2*K+Real.log 2+Real.log (b i))/Real.log (b i)
  refine ⟨C + (∑ i, m i * B) + |F+ε| * (K+Real.log 2),?_⟩
  intro L hL n hn
  let r := epTrim L K
  let a := epCounts b 0 r
  let l := n-a
  have hl (i : ι) : (l i:ℝ) ≤ m i := by
    have hh := epTrim_count (hb.1 i) hL hk (hn i)
    unfold l a epCounts r
    rw [Pi.sub_apply, Nat.cast_sub hh.1]
    exact hh.2
  have heq : n = a+l := by
    ext i
    exact (Nat.add_sub_of_le (epTrim_count (hb.1 i) hL hk (hn i)).1).symm
  rw [heq]
  intro q hq w hW' U hU
  have hw' (i : ι) (j : Fin (l i)) : epASBack a l w i j ∈ W i := hW' _ _
  refine (epAS_split_bound hw hC r l q hq w hW' U hU).trans
    ((mul_le_mul_of_nonneg_left (hw.total_words hB h _ hw' hl) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  have h1 := (epTrim_bounds hL hk).1
  have h2 := (epTrim_bounds hL hk).2
  have hh := (le_abs_self (-(F+ε)*(L-epTrim L K * Real.log 2))).trans
    (by rw [abs_mul,abs_neg,abs_of_nonneg h1])
  unfold r
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (abs_nonneg (F+ε))]

lemma epAS_bound (hb : epIndependentRadices b) (hw : epTableFamily W)
    {v : ∀ i, A i → epV D} {F : ℝ} (ht : epASTubes b v W F) : epASBound b v W F := by
  have h := epAS_bound_nonempty hb hw.zero (fun _ => Set.insert_nonempty _ _) ht.zero
  intro ε K he hk
  obtain ⟨C,hC⟩ := h ε K he hk
  exact ⟨C,fun L hL n hn q hq w hw' => hC L hL n hn q hq w
    (fun i j => Set.mem_insert_of_mem _ (hw' i j))⟩

end EPAsyncBound

section EPScalarTube
open Finset
open scoped Classical
variable {A : Type*} {D d b n : ℕ} {v : A → ℝ} {W : Set (A → ℝ)} {f : ℝ}

def epBinTube (b : ℕ) (v : A → ℝ) (W : Set (A → ℝ)) (f : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∀ w : Fin n → A → ℝ,
  (∀ j, w j ∈ W) → ∀ S : Finset (Fin n → A),
  (∀ x ∈ S, ∀ y ∈ S, ⌊epScalarVal b v x⌋ = ⌊epScalarVal b v y⌋) →
  ∑ z ∈ S, epRayWt w z ≤ Real.exp (C + (f+ε) * (n * Real.log b))

lemma epScalarTube.bin (h : epScalarTube b v W f) : epBinTube b v W f := by
  intro ε he
  obtain ⟨C,hC⟩ := h ε he
  refine ⟨C,?_⟩
  intro n w hw S hs
  apply hC n w hw S
  intro x hx y hy
  have hh := hs x hx y hy
  rw [abs_le]
  constructor
  · have hg := Int.floor_le (epScalarVal b v x)
    rw [hh] at hg
    linarith only [hg,Int.lt_floor_add_one (epScalarVal b v y)]
  · have hg := Int.floor_le (epScalarVal b v y)
    rw [← hh] at hg
    linarith only [hg,Int.lt_floor_add_one (epScalarVal b v x)]

lemma epBinTube.wide (h : epBinTube b v W f) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ w : Fin n → A → ℝ, (∀ j, w j ∈ W) → ∀ S : Finset (Fin n → A),
    (∀ x ∈ S, ∀ y ∈ S, |epScalarVal b v x - epScalarVal b v y| ≤ R) →
    ∑ z ∈ S, epRayWt w z ≤ Real.exp (C + (f+ε) * (n * Real.log b)) := by
  obtain ⟨C,hC⟩ := h ε he
  obtain ⟨K,hK⟩ := exists_nat_ge R
  refine ⟨Real.log (2*K+1:ℝ)+C,?_⟩
  intro n w hw S hs
  rcases S.eq_empty_or_nonempty with hS|⟨z,hz⟩
  · rw [hS,sum_empty]
    exact (Real.exp_pos _).le
  let g (x : Fin n → A) := ⌊epScalarVal b v x⌋
  let T := Icc (g z - (K:ℤ)) (g z + K)
  have ht (x : Fin n → A) (hx : x ∈ S) : g x ∈ T := by
    have hh := abs_le.mp ((hs x hx z hz).trans hK)
    rw [mem_Icc]
    unfold g
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith only [hh.1,Int.floor_le (epScalarVal b v z)]
    · rw [← Int.lt_add_one_iff,Int.floor_lt]
      push_cast
      linarith only [hh.2,Int.lt_floor_add_one (epScalarVal b v z)]
  rw [← sum_fiberwise_of_maps_to ht]
  have hg (k : ℤ) (_ : k ∈ T) := hC n w hw (S.filter fun x => g x=k)
    (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine (sum_le_sum hg).trans_eq ?_
  have hcard : T.card = 2*K+1 := by unfold T; rw [Int.card_Icc]; omega
  rw [sum_const,hcard,nsmul_eq_mul,add_assoc,Real.exp_add (Real.log (2*K+1:ℝ)),Real.exp_log (by positivity)]
  push_cast
  rfl

lemma epBinTube.scalar (h : epBinTube b v W f) : epScalarTube b v W f :=
  fun _ he => h.wide 1 he

noncomputable def epDir (u : epV D) (v : A → ℝ) (x : A) := v x • u

lemma epDir_eval (b : ℕ) (u : epV D) (v : A → ℝ) (x : Fin n → A) :
    epRayVal b (epDir u v) x = epScalarVal b v x • u := by
  simp only [epRayVal,epScalarVal,epDir,smul_smul,sum_smul]

lemma epScalarTube.dir (h : epScalarTube b v W f) {u : epV D}
    {P : epV D →L[ℝ] epV d} (hu : P u ≠ 0) : epRayTube b (epDir u v) W P f := by
  intro ε he
  obtain ⟨C,hC⟩ := h.bin.wide (1/‖P u‖) he
  refine ⟨C,?_⟩
  intro n w hw S hs
  apply hC n w hw S
  intro x hx y hy
  have hh := hs x hx y hy
  rw [epDir_eval,epDir_eval,map_smul,map_smul,← sub_smul,norm_smul,Real.norm_eq_abs] at hh
  exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mpr hh

lemma epRayTube.total [Fintype A] {v : A → epV D} (P : epV D →L[ℝ] epV d)
    (hn : ∀ w ∈ W, ∀ z, 0 ≤ w z) (ht : ∀ w ∈ W, ∑ z, w z ≤ Real.exp (f*Real.log b)) :
    epRayTube b v W P f := by
  intro ε he
  refine ⟨0,?_⟩
  intro n w hw S _
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => show 0 ≤ epRayWt w x from prod_nonneg (fun j _ => hn _ (hw j) _))
  have hs := prod_le_prod₀ (s:=univ) (fun j _ => sum_nonneg (fun z _ => hn _ (hw j) z))
    (fun j _ => ht _ (hw j))
  rw [Fintype.prod_sum,← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hs
  refine (hh.trans hs).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n))
    (Real.log_natCast_nonneg b)]

end EPScalarTube

section EPScalarDigits
open Finset
open scoped Classical
variable {b n : ℕ}

def epNatRay (b : ℕ) {n : ℕ} (x : Fin n → Fin b) : ℕ :=
  ∑ j : Fin n, b ^ j.val * (x j).val

lemma epNatRay_succ (b : ℕ) (x : Fin (n+1) → Fin b) :
    epNatRay b x = (x 0).val + b * epNatRay b (fun j : Fin n => x j.succ) := by
  rw [epNatRay,Fin.sum_univ_succ,epNatRay,mul_sum]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_mul,pow_succ',mul_assoc]

lemma epNatRay_lt (_hb : 0 < b) (x : Fin n → Fin b) : epNatRay b x < b^n := by
  induction n with
  | zero => simp [epNatRay]
  | succ n ih =>
    rw [epNatRay_succ,pow_succ']
    let y := fun j : Fin n => x j.succ
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (ih y))
    rw [Nat.mul_succ] at hh
    exact (by have := (x 0).isLt; omega : (x 0).val + b * epNatRay b y < b*epNatRay b y+b).trans_le hh

lemma epNatRay_inj (hb : 0 < b) (n : ℕ) : Function.Injective (epNatRay b (n:=n)) := by
  induction n with
  | zero => intro x y _; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [epNatRay_succ,epNatRay_succ] at h
    have hh := congrArg (fun u => u % b) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (x 0).isLt,Nat.mod_eq_of_lt (y 0).isLt] at hh
    rw [hh] at h
    have ht := ih (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h))
    funext j
    refine Fin.cases (Fin.ext hh) ?_ j
    intro i
    exact congrFun ht i

noncomputable def epScalarDigit (x : Fin b) : ℝ := x.val

lemma epScalarDigit_val (x : Fin n → Fin b) :
    epScalarVal b epScalarDigit x = (epNatRay b x:ℝ) := by
  unfold epScalarVal epScalarDigit epNatRay
  push_cast
  rfl

lemma epScalarDigit_tube (hb : 1 < b) {W : Set (Fin b → ℝ)}
    (hw : ∀ w ∈ W, ∀ z, 0 ≤ w z) {f : ℝ}
    (hu : ∀ w ∈ W, ∀ z, w z ≤ Real.exp (f*Real.log b)) :
    epScalarTube b epScalarDigit W f := by
  apply epBinTube.scalar
  intro ε he
  refine ⟨0,?_⟩
  intro n w hW S hs
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,sum_empty]
    exact (Real.exp_pos _).le
  have hh : S = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,?_⟩
    intro y hy
    have h := hs y hy x hx
    rw [epScalarDigit_val,epScalarDigit_val,Int.floor_natCast,Int.floor_natCast] at h
    exact epNatRay_inj (Nat.zero_lt_of_lt hb) n (by exact_mod_cast h)
  rw [hh,sum_singleton,epRayWt]
  have hu' := prod_le_prod₀ (s:=univ) (fun j _ => hw _ (hW j) (x j))
    (fun j _ => hu _ (hW j) (x j))
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hu'
  refine hu'.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n))
    (Real.log_natCast_nonneg b)]

end EPScalarDigits

section EPScalarPhysical
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {e : ℕ}

lemma ep_one_span (x : epV 1) : x = x 0 • (1 : epV 1) := by
  ext i
  have he : i = 0 := Subsingleton.elim _ _
  rw [he,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

lemma ep_one_image {P : epV 1 →L[ℝ] epV e} (h : Function.Surjective P) (he : 0 < e) :
    P 1 ≠ 0 := by
  intro hh
  obtain ⟨x,hx⟩ := h (1:epV e)
  rw [ep_one_span x,map_smul,hh,smul_zero] at hx
  have hu := congrFun hx ⟨0,he⟩
  exact zero_ne_one (show (0:ℝ) = 1 from hu)

noncomputable def epBTable (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (b : ↥B) : Set (Fin b.val → ℝ) := {fun z => p b.val z.val}

noncomputable def epBDigit (B : Finset ℕ) (b : ↥B) : Fin b.val → epV 1 :=
  epDir 1 epScalarDigit

lemma epBAdmissible.table (h : epBAdmissible B p) : epTableFamily (epBTable B p) := by
  refine ⟨fun _ => Set.finite_singleton _,?_⟩
  intro b w hw z
  rw [show w = (fun z : Fin b.val => p b.val z.val) from hw]
  exact h.2.1 _ b.property _ z.isLt

lemma epBAdmissible.tubes (h : epBAdmissible B p) :
    epASTubes (fun b : ↥B => b.val) (epBDigit B) (epBTable B p) (-1) := by
  intro e he P hp
  rcases Nat.eq_zero_or_pos e with rfl|he'
  · refine ⟨fun _ => 0,?_,by simp⟩
    intro b
    apply epRayTube.total P (h.table.2 b)
    intro w hw
    rw [show w = (fun z : Fin b.val => p b.val z.val) from hw,
      Fin.sum_univ_eq_sum_range (fun z => p b.val z),h.2.2.1 _ b.property,
      zero_mul,Real.exp_zero]
  · obtain ⟨ζ,hζ,hmax⟩ := h.2.2.2
    refine ⟨fun b => -ζ b.val,?_,?_⟩
    · intro b
      apply epScalarTube.dir _ (ep_one_image hp he')
      apply epScalarDigit_tube (h.1.1 b) (h.table.2 b)
      intro w hw z
      rw [show w = (fun z : Fin b.val => p b.val z.val) from hw]
      exact hmax b.val b.property _ z.isLt
    · rw [sum_neg_distrib,Finset.univ_eq_attach,Finset.sum_attach B ζ,show e=1 by omega,Nat.cast_one]
      linarith only [hζ]

lemma epBAdmissible.bound (h : epBAdmissible B p) :
    epASBound (fun b : ↥B => b.val) (epBDigit B) (epBTable B p) (-1) := by
  let _ : ∀ b : ↥B, Nonempty (Fin b.val) :=
    fun b => ⟨⟨0,Nat.zero_lt_of_lt (h.1.1 b)⟩⟩
  exact epAS_bound h.1 h.table h.tubes

lemma epB_log_edge {b j i : ℕ} (hb : 1 < b) (h : 2^i ≤ b^j ∧ b^j < b*2^i) :
    i * Real.log 2 ≤ j * Real.log b ∧ j * Real.log b ≤ Real.log b + i * Real.log 2 := by
  have hh : (2:ℝ)^i ≤ (b:ℝ)^j := by exact_mod_cast h.1
  have hl : (b:ℝ)^j ≤ b*(2:ℝ)^i := by exact_mod_cast h.2.le
  have ht := Real.log_le_log (by positivity) hh
  have hu := Real.log_le_log (by positivity) hl
  rw [Real.log_pow,Real.log_pow] at ht
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hu
  exact ⟨ht,hu⟩

noncomputable def epBScale (i : ℕ) (lo : ↥B → ℕ) (b : ↥B) :=
  (b.val:ℝ)^(lo b) / (2:ℝ)^i

lemma epBScale_bounds {K : ℝ} (hK : 1 ≤ K) {i : ℕ} (lo : ↥B → ℕ) (b : ↥B)
    (hb : (b.val:ℝ) ≤ K) (h : 2^i ≤ b.val^lo b ∧ b.val^lo b < b.val*2^i) :
    K⁻¹ ≤ |epBScale i lo b| ∧ |epBScale i lo b| ≤ K := by
  rw [epBScale,abs_of_nonneg (by positivity)]
  have he : (2:ℝ)^i ≤ (b.val:ℝ)^(lo b) := by exact_mod_cast h.1
  have ht : (b.val:ℝ)^(lo b) ≤ b.val*(2:ℝ)^i := by exact_mod_cast h.2.le
  exact ⟨(inv_le_one_of_one_le₀ hK).trans ((one_le_div (by positivity)).mpr he),
    ((div_le_iff₀ (by positivity)).mpr ht).trans hb⟩

lemma epB_eval (i : ℕ) (lo : ↥B → ℕ) {n : ↥B → ℕ} (x : epBWord B n) (j : Fin 1) :
    epASVal (fun b : ↥B => b.val) (epBDigit B) (epBScale i lo) x j =
      (epBValue lo x : ℝ) / (2:ℝ)^i := by
  rw [epASVal,Finset.sum_apply,epBValue]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  rw [epBDigit,epDir_eval,Pi.smul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,smul_eq_mul,
    epBScale,epScalarVal,mul_one,mul_sum,sum_div]
  apply sum_congr rfl
  intro l _
  rw [epScalarDigit,pow_add]
  ring

lemma epB_upper (h : epBAdmissible B p) : epBUpper B p := by
  intro ε he
  obtain ⟨K,hK,hB⟩ := ep_finite_bound (fun b : ↥B => (b.val:ℝ))
  obtain ⟨C,hC⟩ := h.bound ε K he hK
  refine ⟨Real.exp C,Real.exp_pos _,?_⟩
  intro i u hi lo n hlo hn S hS
  have ht (b : ↥B) : |n b * Real.log b.val - ((u:ℝ)-i) * Real.log 2| ≤ K := by
    obtain ⟨h1,h2⟩ := epB_log_edge (h.1.1 b) (hlo b)
    obtain ⟨h3,h4⟩ := epB_log_edge (h.1.1 b) (hn b)
    rw [Nat.cast_add] at h3 h4
    have hu := (Real.log_le_self (Nat.cast_nonneg (α:=ℝ) b.val)).trans (hB b)
    rw [abs_le]
    constructor <;> linarith only [h1,h2,h3,h4,hu]
  let w (b : ↥B) (_ : Fin (n b)) (z : Fin b.val) := p b.val z.val
  have hw (b : ↥B) (j : Fin (n b)) : w b j ∈ epBTable B p b := rfl
  have hL : 0 ≤ ((u:ℝ)-i) * Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) (Real.log_nonneg (by norm_num))
  have hs (x : epBWord B n) (hx : x ∈ S) (y : epBWord B n) (hy : y ∈ S) :
      ‖epASVal (fun b : ↥B => b.val) (epBDigit B) (epBScale i lo) x -
        epASVal (fun b : ↥B => b.val) (epBDigit B) (epBScale i lo) y‖ ≤ K := by
    refine le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) hK
    intro j
    rw [Pi.sub_apply,epB_eval,epB_eval,Real.norm_eq_abs,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (2:ℝ)^i),div_le_one (by positivity),abs_le]
    have h1 : (epBValue lo x:ℝ) ≤ epBValue lo y+(2:ℝ)^i := by exact_mod_cast hS x hx y hy
    have h2 : (epBValue lo y:ℝ) ≤ epBValue lo x+(2:ℝ)^i := by exact_mod_cast hS y hy x hx
    constructor <;> linarith only [h1,h2]
  rw [← Real.exp_add]
  exact (hC _ hL n ht (epBScale i lo) (fun b => epBScale_bounds hK lo b (hB b) (hlo b))
    w hw S hs).trans_eq (by congr 1; ring)

end EPScalarPhysical

section EPLineRank
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {d : ℕ}

noncomputable def epLineAxis (l i : ι) (j : Fin (Fintype.card ι)) : ℝ :=
  (if j = Fintype.equivFin ι i then 1 else 0) - (if i = l then 1 else 0)

lemma epLineAxis_apply (l i j : ι) :
    epLineAxis l i (Fintype.equivFin ι j) =
    (if j=i then 1 else 0) - (if i=l then 1 else 0) := by
  simp [epLineAxis]

lemma epLineAxis_extract (l : ι) {U : Finset ι} {j : ι} (hj : j ∉ U)
    (w : ↥U → ℝ) (i : ↥U) :
    (∑ k : ↥U, w k • epLineAxis l k.val) (Fintype.equivFin ι i.val) -
    (∑ k : ↥U, w k • epLineAxis l k.val) (Fintype.equivFin ι j) = w i := by
  rw [Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
  rw [sum_eq_single i]
  · have hh : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,epLineAxis_apply,epLineAxis_apply,
      ite_eq_left rfl,ite_eq_right hh]
    ring
  · intro k _ hki
    have hh : j ≠ k.val := fun h => hj (h.symm ▸ k.property)
    have hh' : i.val ≠ k.val := fun h => hki (Subtype.ext h.symm)
    simp only [Pi.smul_apply,epLineAxis_apply,ite_eq_right hh,ite_eq_right hh',sub_self]
  · simp

lemma epLineAxis_rank (l : ι) {P : epV (Fintype.card ι) →L[ℝ] epV d}
    (hp : Function.Surjective P) {U : Finset ι}
    (hU : ∀ i ∈ U, P (epLineAxis l i) = 0) {j : ι} (hj : j ∉ U) :
    d + U.card ≤ Fintype.card ι := by
  let V := LinearMap.ker P.toLinearMap
  let v (i : ↥U) : V := ⟨epLineAxis l i.val,hU i.val i.property⟩
  have hh : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have he := congrArg V.subtype hw
    rw [map_sum,map_zero] at he
    simp only [map_smul] at he
    change ∑ k : ↥U, w k • epLineAxis l k.val = 0 at he
    have hh' := epLineAxis_extract l hj w i
    rw [he,Pi.zero_apply,Pi.zero_apply,sub_self] at hh'
    exact hh'.symm
  have hr := P.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective P.toLinearMap from hp),
    finrank_top,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hr
  have hc := hh.fintype_card_le_finrank
  rw [Fintype.card_coe] at hc
  exact (Nat.add_le_add_left hc d).trans_eq hr

lemma epLineAxis_sum (l : ι) (P : epV (Fintype.card ι) →L[ℝ] epV d)
    (hp : Function.Surjective P) (ζ η : ι → ℝ) (h : ∀ i, ζ i ≤ 1+η i) :
    (∑ i, if P (epLineAxis l i) = 0 then ζ i else η i) - (Fintype.card ι-d:ℝ) ≤
      max (∑ i, η i) ((∑ i, ζ i)+1-Fintype.card ι) := by
  by_cases hh : ∀ i, P (epLineAxis l i) = 0
  · have h₁ := epLineAxis_rank l hp (U:=univ.erase l) (fun i _ => hh i) (notMem_erase l _)
    rw [card_erase_of_mem (mem_univ l),card_univ] at h₁
    have hd : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    simp only [hh,ite_true]
    exact (by linarith only [hd] : _ ≤ (∑ i, ζ i)+1-Fintype.card ι).trans (le_max_right _ _)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  let U := univ.filter (fun i => P (epLineAxis l i) = 0)
  have hc := epLineAxis_rank l hp (U:=U) (fun i hi => (mem_filter.mp hi).2)
    (by simpa [U] using hj : j ∉ U)
  have hc' : (d:ℝ) + U.card ≤ Fintype.card ι := by exact_mod_cast hc
  have he (i : ι) (_ : i ∈ univ) :
      (if P (epLineAxis l i) = 0 then ζ i else η i) ≤
       (if P (epLineAxis l i) = 0 then (1:ℝ) else 0) + η i := by
    split
    · exact h _
    · simp
  have hs := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  refine le_trans ?_ (le_max_left _ _)
  unfold U at hc'
  linarith only [hs,hc']

end EPLineRank

section EPLineBound
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    {b : ι → ℕ} {v : ∀ i, A i → ℝ} {W : ∀ i, Set (A i → ℝ)} {ζ η : ι → ℝ}

noncomputable def epLineDir (l : ι) (v : ∀ i, A i → ℝ) (i : ι) :=
  epDir (epLineAxis l i) (v i)

lemma epLineDir_eval (l : ι) (v : ∀ i, A i → ℝ) (b : ι → ℕ)
    (q : ι → ℝ) {n : ι → ℕ} (x : epASWord A n) (i : ι) :
    epASVal b (epLineDir l v) q x (Fintype.equivFin ι i) =
    q i * epScalarVal (b i) (v i) (x i) - q l * epScalarVal (b l) (v l) (x l) := by
  simp only [epASVal,Finset.sum_apply,epLineDir,epDir_eval,Pi.smul_apply,smul_eq_mul,
    epLineAxis_apply,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  simp

lemma epLineDir_norm (l : ι) (v : ∀ i, A i → ℝ) (b : ι → ℕ)
    (q : ι → ℝ) {n : ι → ℕ} {x y : epASWord A n} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, |q i * (epScalarVal (b i) (v i) (x i) - epScalarVal (b i) (v i) (y i)) -
       q l * (epScalarVal (b l) (v l) (x l) - epScalarVal (b l) (v l) (y l))| ≤ K) :
    ‖epASVal b (epLineDir l v) q x - epASVal b (epLineDir l v) q y‖ ≤ K := by
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro j
  obtain ⟨i,rfl⟩ := (Fintype.equivFin ι).surjective j
  rw [Pi.sub_apply,epLineDir_eval,epLineDir_eval,Real.norm_eq_abs]
  exact le_trans (le_of_eq (congrArg abs (by ring))) (h i)

lemma epLineData.tubes [∀ i,Fintype (A i)] (hw : epTableFamily W)
    (ht : epLineData b v W ζ η) (l : ι) : epASTubes b (epLineDir l v) W
      (max (∑ i, η i) ((∑ i, ζ i)+1-Fintype.card ι)) := by
  intro d _ P hp
  refine ⟨fun i => if P (epLineAxis l i) = 0 then ζ i else η i,?_,
    epLineAxis_sum l P hp ζ η (fun i => (ht i).2.1)⟩
  intro i
  dsimp only
  split
  · exact epRayTube.total P (hw.2 i) (ht i).2.2.1
  · exact (ht i).2.2.2.dir (by assumption)

lemma epLine_bound [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
    (hb : epIndependentRadices b) (hw : epTableFamily W)
    (ht : epLineData b v W ζ η) :
    epLineBound b v W (max (∑ i, η i) ((∑ i, ζ i)+1-Fintype.card ι)) := by
  intro ε K he hk
  have hh (l : ι) := epAS_bound hb hw (ht.tubes hw l) ε K he hk
  choose C hC using hh
  obtain ⟨c,_,hc⟩ := ep_finite_bound C
  refine ⟨c,?_⟩
  intro L hL n hn q hq w hw' l S hs
  have hu := hC l L hL n hn q hq w hw' S
    (fun x hx y hy => epLineDir_norm l v b q (zero_le_one.trans hk) (hs x hx y hy))
  exact hu.trans (Real.exp_le_exp.mpr (add_le_add (hc l) le_rfl))

lemma epLineBound.mono {F G : ℝ} (h : epLineBound b v W F) (hg : F ≤ G) :
    epLineBound b v W G := by
  intro ε K he hk
  obtain ⟨C,hC⟩ := h ε K he hk
  refine ⟨C,?_⟩
  intro L hL n hn q hq w hw l S hs
  exact (hC L hL n hn q hq w hw l S hs).trans (Real.exp_le_exp.mpr (by gcongr))

lemma epLine_digits {V : ∀ i, Set (Fin (b i) → ℝ)}
    (hb : epIndependentRadices b) (hw : epTableFamily V)
    (ht : epLineDigits b V ζ) :
    epLineBound b (fun _ z => (z.val:ℝ)) V (max 0 ((∑ i, ζ i)+1-Fintype.card ι)) := by
  let _ : ∀ i, Nonempty (Fin (b i)) := fun i => ⟨⟨0,Nat.zero_lt_of_lt (hb.1 i)⟩⟩
  have hd : epLineData b (fun _ => epScalarDigit) V ζ (fun _ => 0) := by
    intro i
    refine ⟨le_rfl,by simpa using (ht i).1,fun w h => ((ht i).2 w h).2,
      epScalarDigit_tube (hb.1 i) (hw.2 i) ?_⟩
    intro w h z
    simpa using ((ht i).2 w h).1 z
  have he := epLine_bound hb hw hd
  simp only [sum_const_zero] at he
  exact he

end EPLineBound

section EPHashGrid
open Finset
open scoped Classical
variable {r N B n m U : ℕ}

def epSwapGrid (i : Fin r) : ((Fin r → Fin N) × Fin N) ≃ ((Fin r → Fin N) × Fin N) where
  toFun := fun x => (Function.update x.1 i x.2, x.1 i)
  invFun := fun x => (Function.update x.1 i x.2, x.1 i)
  left_inv := by intro x; simp [Function.update_idem]
  right_inv := by intro x; simp [Function.update_idem]

lemma epSwapGrid_count (i : Fin r) (S : Finset (Fin r → Fin N)) :
    S.card*N = ∑ x : Fin r → Fin N, (univ.filter (fun a => Function.update x i a ∈ S)).card := by
  let f (z : (Fin r → Fin N) × Fin N) : ℕ := if z.1 ∈ S then 1 else 0
  have hh := Equiv.sum_comp (epSwapGrid (N:=N) i) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  have ht (x : Fin r → Fin N) : (∑ j : Fin N, f (x,j)) = if x ∈ S then N else 0 := by
    by_cases h : x ∈ S <;> simp [f,h]
  rw [sum_congr rfl (fun x _ => ht x),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul] at hh
  simpa only [f,epSwapGrid,Equiv.coe_fn_mk,← sum_filter,sum_const,smul_eq_mul,mul_one] using hh.symm

lemma epSwapGrid_le (_hN : 0 < N) (i : Fin r) (S : Finset (Fin r → Fin N))
    {L : ℕ} (h : ∀ x : Fin r → Fin N, ∀ j k : Fin N,
      Function.update x i j ∈ S → Function.update x i k ∈ S → j.val < k.val+L) :
    S.card*N ≤ N^r * L := by
  rw [epSwapGrid_count i]
  have hh (x : Fin r → Fin N) (_ : x ∈ univ) :
      (univ.filter (fun a => Function.update x i a ∈ S)).card ≤ L := by
    let T := univ.filter (fun a => Function.update x i a ∈ S)
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with hT|hT
    · simp [hT]
    let k := T.min' hT
    have hk : k ∈ T := min'_mem _ _
    have ht : T.image Fin.val ⊆ Ico k.val (k.val+L) := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_Ico.mpr ⟨min'_le _ _ hj,h x j k (mem_filter.mp hj).2 (mem_filter.mp hk).2⟩
    have hh := card_le_card ht
    rwa [card_image_of_injective _ Fin.val_injective,Nat.card_Ico,Nat.add_sub_cancel_left] at hh
  simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul] using sum_le_sum hh

noncomputable def epCube (x : Fin r → Fin N) (i : Fin r) : ℝ := 1 + (x i).val / (N:ℝ)

noncomputable def epForm (z : Fin r → ℝ) (y : Fin r → ℝ) := ∑ i, z i * y i

lemma epForm_update (z : Fin r → ℝ) (x : Fin r → Fin N) (i : Fin r) (j k : Fin N) :
    epForm z (epCube (Function.update x i j)) - epForm z (epCube (Function.update x i k)) =
    z i * ((j.val-k.val:ℝ)/N) := by
  rw [epForm,epForm,← sum_sub_distrib,sum_eq_single i]
  · simp only [epCube,Function.update_self]
    ring
  · intro l _ hl
    simp only [epCube,Function.update_of_ne hl,sub_self]
  · simp

noncomputable def epGridBad (z : Fin r → ℝ) (U n m : ℕ) :=
  univ.filter (fun x : Fin r → Fin (U^n) => |epForm z (epCube x)| < 1/(2*(U:ℝ)^m))

lemma epGridBad_card (hU : 0 < U) (hm : m ≤ n) (z : Fin r → ℝ)
    {i : Fin r} (hi : 1 ≤ |z i|) :
    (epGridBad z U n m).card * U^m ≤ (U^n)^r := by
  have hh (x : Fin r → Fin (U^n)) (j k : Fin (U^n))
      (hj : Function.update x i j ∈ epGridBad z U n m)
      (hk : Function.update x i k ∈ epGridBad z U n m) :
      j.val < k.val + U^(n-m) := by
    have hu := (abs_sub _ _).trans_lt
      (add_lt_add (mem_filter.mp hj).2 (mem_filter.mp hk).2)
    rw [epForm_update,abs_mul] at hu
    have h1 := (le_abs_self ((j.val-k.val:ℝ)/↑(U^n))).trans_lt
      ((le_mul_of_one_le_left (abs_nonneg _) hi).trans_lt hu)
    have h2 : (1:ℝ)/(2*(U:ℝ)^m) + 1/(2*(U:ℝ)^m) = ((U:ℝ)^m)⁻¹ := by field_simp; ring
    rw [h2,div_lt_iff₀ (by positivity),Nat.cast_pow,show (U:ℝ)^n = (U:ℝ)^(n-m+m) by rw [Nat.sub_add_cancel hm],
      pow_add,mul_comm _ ((U:ℝ)^m),inv_mul_cancel_left₀ (by positivity),sub_lt_iff_lt_add'] at h1
    exact_mod_cast h1
  have h := epSwapGrid_le (by positivity : 0 < U^n) i (epGridBad z U n m) hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < U^(n-m))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  exact h

end EPHashGrid

section EPHashSize
open Finset
open scoped Classical
variable {r N B n m U : ℕ}

noncomputable def epHashDiff (x y : Fin r → Fin N) (i : Fin r) : ℝ :=
  (x i).val - ((y i).val:ℝ)

lemma epHashDiff_sep {x y : Fin r → Fin N} (h : x ≠ y) : ∃ i, 1 ≤ |epHashDiff x y i| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh : (x i).val ≠ (y i).val := fun e => hi (Fin.ext e)
  refine ⟨i,?_⟩
  unfold epHashDiff
  rcases lt_or_gt_of_ne hh with h'|h'
  · have hu : ((x i).val:ℝ) + 1 ≤ (y i).val := by exact_mod_cast h'
    exact le_trans (by linarith only [hu] : (1:ℝ) ≤ -_) (neg_le_abs _)
  · have hu : ((y i).val:ℝ) + 1 ≤ (x i).val := by exact_mod_cast h'
    exact le_trans (by linarith only [hu] : (1:ℝ) ≤ _) (le_abs_self _)

noncomputable def epHashBad (r B U n m : ℕ) :=
  ((univ : Finset ((Fin r → Fin (B^m)) × (Fin r → Fin (B^m)))).filter
    (fun z => z.1 ≠ z.2)).biUnion fun z => epGridBad (epHashDiff z.1 z.2) U n m

lemma epHashBad_card (hU : 0 < U) (hm : m ≤ n) (r B : ℕ) :
    (epHashBad r B U n m).card * U^m ≤ (B^r*B^r)^m * (U^n)^r := by
  let V := (Fin r → Fin (B^m)) × (Fin r → Fin (B^m))
  let T : Finset V := univ.filter (fun z => z.1 ≠ z.2)
  have hc : T.card ≤ (B^r*B^r)^m := by
    refine (card_le_univ T).trans_eq ?_
    unfold V
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_pow,
      ← pow_mul,← pow_mul,mul_comm m]
  have hh (z : V) (hz : z ∈ T) : (epGridBad (epHashDiff z.1 z.2) U n m).card * U^m ≤ (U^n)^r := by
    obtain ⟨i,hi⟩ := epHashDiff_sep (mem_filter.mp hz).2
    exact epGridBad_card hU hm _ hi
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  have hg := sum_le_sum hh
  rw [sum_const,smul_eq_mul] at hg
  exact hg.trans (Nat.mul_le_mul_right _ hc)

def epHashU (r B : ℕ) := 4*(B^r*B^r)

lemma epHashBad_frac (r : ℕ) (hb : 0 < B) (hm : m+1 ≤ n) :
    ((epHashBad r B (epHashU r B) n (m+1)).card:ℝ) ≤
      (((epHashU r B:ℝ)^n)^r/4) * (1/2:ℝ)^m := by
  have hu : 0 < epHashU r B := by unfold epHashU; positivity
  have hh : ((epHashBad r B (epHashU r B) n (m+1)).card:ℝ) * (epHashU r B:ℝ)^(m+1) ≤
      ((B:ℝ)^r*B^r)^(m+1) * ((epHashU r B:ℝ)^n)^r := by
    exact_mod_cast epHashBad_card hu hm r B
  rw [← le_div_iff₀ (by positivity)] at hh
  refine hh.trans ?_
  have he : (epHashU r B:ℝ) = 4*((B:ℝ)^r*B^r) := by simp [epHashU]
  rw [he,mul_pow]
  calc
    _ = ((((4*((B:ℝ)^r*B^r))^n)^r)/4) * (1/4:ℝ)^m := by
      rw [mul_pow _ _ (m+1),pow_succ (4:ℝ),div_pow,one_pow]
      field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end EPHashSize

section EPHashSep
open Finset Filter Metric
open scoped Classical Topology
variable {r N B n m U : ℕ}

lemma epHashGood (r : ℕ) (hb : 0 < B) (n : ℕ) :
    ∃ k : Fin r → Fin ((epHashU r B)^n), ∀ m : ℕ, m+1 ≤ n →
      k ∉ epHashBad r B (epHashU r B) n (m+1) := by
  let U := epHashU r B
  have hu : 0 < U := by unfold U epHashU; positivity
  let X := (Fin r → Fin (U^n))
  let T (m : ℕ) := epHashBad r B U n (m+1)
  have hc : ((range n).biUnion T).card ≤ ∑ m ∈ range n, (T m).card := card_biUnion_le
  have ht : (∑ m ∈ range n, ((T m).card:ℝ)) ≤ (((U:ℝ)^n)^r/4) * ∑ m ∈ range n, (1/2:ℝ)^m := by
    rw [mul_sum]
    exact sum_le_sum fun m hm => epHashBad_frac r hb (mem_range.mp hm)
  have hs : (∑ m ∈ range n, ((T m).card:ℝ)) < ((U:ℝ)^n)^r := by
    refine ht.trans_lt ((mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)).trans_lt ?_)
    linarith only [show (0:ℝ) < ((U:ℝ)^n)^r by positivity]
  by_contra! h
  have hh : (univ : Finset X) ⊆ (range n).biUnion T := by
    intro x _
    obtain ⟨m,hm,h'⟩ := h x
    exact mem_biUnion.mpr ⟨m,mem_range.mpr hm,h'⟩
  have he := (card_le_card hh).trans hc
  rw [card_univ,show Fintype.card X=(U^n)^r by simp [X]] at he
  exact hs.not_ge (by exact_mod_cast he)

def epBoxSep (r B U : ℕ) (y : Fin r → ℝ) : Prop :=
  (∀ i, 1 ≤ y i ∧ y i ≤ 2) ∧
  ∀ m : ℕ, 0 < m → ∀ x z : Fin r → Fin (B^m), x ≠ z →
    1/(2*(U:ℝ)^m) ≤ |epForm (epHashDiff x z) y|

lemma epCube_bounds (hN : 0 < N) (k : Fin r → Fin N) (i : Fin r) :
    1 ≤ epCube k i ∧ epCube k i ≤ 2 := by
  unfold epCube
  have hh : ((k i).val:ℝ)/N ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (k i).isLt.le)
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hh]⟩

lemma epBoxSep_exists (r : ℕ) (hb : 0 < B) :
    ∃ y : Fin r → ℝ, epBoxSep r B (epHashU r B) y := by
  choose k hk using epHashGood r hb
  let x (n : ℕ) := epCube (k n)
  have hu : 0 < epHashU r B := by unfold epHashU; positivity
  have hx (n : ℕ) (i : Fin r) := epCube_bounds (by positivity) (k n) i
  have hh (n : ℕ) : x n ∈ closedBall (0 : Fin r → ℝ) 2 := by
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    rw [Real.norm_of_nonneg (zero_le_one.trans (hx n i).1)]
    exact (hx n i).2
  obtain ⟨y,_,f,hf,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hh
  refine ⟨y,?_,?_⟩
  · intro i
    have hi := (continuous_apply i).continuousAt.tendsto.comp hy
    exact ⟨ge_of_tendsto hi (Eventually.of_forall fun n => (hx (f n) i).1),
           le_of_tendsto hi (Eventually.of_forall fun n => (hx (f n) i).2)⟩
  intro m hm a b hab
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hg : Continuous (fun z => |epForm (epHashDiff a b) z|) := by unfold epForm; fun_prop
  refine ge_of_tendsto (hg.continuousAt.tendsto.comp hy) ?_
  filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop (m+1))] with n hn
  by_contra! h
  exact hk _ _ hn (mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end EPHashSep

section EPHashDigits
open Finset
open scoped Classical
variable {r b B t n : ℕ} {w : Fin b → ℝ}

noncomputable def epDirMap (y : epV r) : epV r →L[ℝ] epV 1 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x _ => epForm x y
    map_add' := by
      intro x z
      ext i
      simp only [epForm,Pi.add_apply,add_mul,sum_add_distrib]
    map_smul' := by
      intro t x
      ext i
      simp only [epForm,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_assoc] }

lemma epDirMap_apply (y x : epV r) (i : Fin 1) : epDirMap y x i = epForm x y := rfl

noncomputable def epDirs (r : ℕ) : epV r →L[ℝ] (epV r →L[ℝ] epV 1) :=
  LinearMap.toContinuousLinearMap {
    toFun := epDirMap
    map_add' := by
      intro y z
      ext x i
      simp only [add_apply,epDirMap_apply,epForm,Pi.add_apply,mul_add,
        sum_add_distrib]
    map_smul' := by
      intro t x
      ext z i
      simp only [smul_apply,epDirMap_apply,epForm,Pi.smul_apply,
        RingHom.id_apply,smul_eq_mul,mul_sum,mul_left_comm] }

lemma epRPWeight_sum (w : Fin b → ℝ) (r : ℕ) :
    (∑ z : Fin r → Fin b, epRPWeight w z) = (∑ a, w a)^r := by
  simpa only [epRPWeight,prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun _ : Fin r => w)).symm

lemma epRPWeight_range (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (z : Fin r → Fin b) :
    0 ≤ epRPWeight w z ∧ epRPWeight w z ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (hw _).1,
   prod_le_one₀ (fun _ _ => (hw _).1) (fun _ _ => (hw _).2)⟩

noncomputable def epRPArray (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (r : ℕ) :
    epDig (Fin r → Fin b) r where
  w _ := epRPWeight w
  nn _ z := (epRPWeight_range hw z).1
  v _ z i := (z i).val

def epRPBox (hb : 0 < b) (hB : b ≤ B) (x : Fin n → Fin r → Fin b) (i : Fin r) :
    Fin (B^n) :=
  ⟨epNatRay b (fun j => x (Fin.rev j) i),
    (epNatRay_lt hb _).trans_le (Nat.pow_le_pow_left hB _)⟩

lemma epRPBox_inj (hb : 0 < b) (hB : b ≤ B) :
    Function.Injective (epRPBox (r:=r) (n:=n) hb hB) := by
  intro x y he
  funext j i
  have hh : (fun k => x (Fin.rev k) i) = (fun k => y (Fin.rev k) i) :=
    epNatRay_inj hb n (congrArg Fin.val (congrFun he i))
  simpa only [Fin.rev_rev] using congrFun hh (Fin.rev j)

lemma epRPArray_out (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hB : b ≤ B)
    (t : ℕ) (x : Fin n → Fin r → Fin b) :
    (b:ℝ)^n • (epRPArray hw r).out b t x =
    (b:ℝ) • (fun i => ((epRPBox hb hB x i).val:ℝ)) := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,epDig.out,Finset.sum_apply,epRPArray,epRPBox,epNatRay,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_sum]
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin n => (b:ℝ) * ((b:ℝ)^j.val * (x (Fin.rev j) i).val))]
  apply sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply,Fin.rev_rev]
  have h : (b:ℝ)^n = b * ((b:ℝ)^(Fin.rev j).val * (b:ℝ)^j.val) := by
    rw [← pow_add,← pow_succ',show (Fin.rev j).val + j.val + 1 = n by
      rw [Fin.val_rev]; omega]
  rw [h]
  field_simp

end EPHashDigits

section EPHashFine
open Finset
open scoped Classical
variable {r b B t n U R : ℕ} {w : Fin b → ℝ} {a : epV r}

lemma epDirMap_norm (a x : epV r) : ‖epDirMap a x‖ = |epForm x a| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    rw [epDirMap_apply,Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs,epDirMap_apply] using norm_le_pi_norm (epDirMap a x) 0

lemma epRPArray_dist (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hB : b ≤ B)
    (a : epV r) (t : ℕ) (x y : Fin n → Fin r → Fin b) :
    (b:ℝ)^n * ‖((epRPArray hw r).project (epDirMap a)).out b t x -
      ((epRPArray hw r).project (epDirMap a)).out b t y‖ =
    b * |epForm (epHashDiff (epRPBox hb hB x) (epRPBox hb hB y)) a| := by
  rw [epDig.project_out,epDig.project_out,← map_sub,← Real.norm_of_nonneg
    (by positivity : 0 ≤ (b:ℝ)^n),← norm_smul,← map_smul,smul_sub,
    epRPArray_out hw hb hB,epRPArray_out hw hb hB,← smul_sub,map_smul,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _),epDirMap_norm]
  rfl

lemma epRPArray_single (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hB : b ≤ B)
    (hU : 0 < U) (ha : epBoxSep r B U a) (hR : 2*(U:ℝ) < (b:ℝ)^R) (hn : 1 ≤ n)
    (t : ℕ) (x y : Fin n → Fin r → Fin b)
    (h : (b:ℝ)^(n+R*n) * ‖((epRPArray hw r).project (epDirMap a)).out b t x -
      ((epRPArray hw r).project (epDirMap a)).out b t y‖ ≤ 1) : x = y := by
  by_contra ht
  have hh := ha.2 n hn _ _ ((epRPBox_inj hb hB).ne ht)
  rw [pow_add,pow_mul,mul_comm ((b:ℝ)^n),mul_assoc,epRPArray_dist hw hb hB] at h
  have hl := hh.trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hb : (1:ℝ) ≤ b))
  have hg := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((b:ℝ)^R)^n)).trans h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hg
  have hk : (2:ℝ) ≤ (2:ℝ)^n := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  have hp := pow_lt_pow_left₀ hR (by positivity) (show n ≠ 0 by omega)
  rw [mul_pow] at hp
  exact hp.not_ge (hg.trans (mul_le_mul_of_nonneg_right hk (by positivity)))

lemma epRPArray_cap (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hB : b ≤ B)
    (hU : 0 < U) (ha : epBoxSep r B U a) (hR : 2*(U:ℝ) < (b:ℝ)^R) (hn : 1 ≤ n)
    (t : ℕ) :
    ((epRPArray hw r).project (epDirMap a)).Cap b t n (n+R*n) 1 0 := by
  intro S hs
  rw [neg_zero,Real.exp_zero]
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have hh : S = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,?_⟩
    exact fun y hy => epRPArray_single hw hb hB hU ha hR hn t y x (hs y hy x hx)
  rw [hh,sum_singleton,epDig.project_weight,epDig.weight]
  exact prod_le_one₀ (fun i _ => (epRPWeight_range hw (x i)).1)
    (fun i _ => (epRPWeight_range hw (x i)).2)

end EPHashFine

section EPHashRate
open Finset Filter Metric
open scoped Classical Topology
variable {r b B t n U R K : ℕ} {w : Fin b → ℝ} {a : epV r}

lemma epRPArray_fine (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 1 < b) (hB : b ≤ B)
    (hU : 0 < U) (ha : epBoxSep r B U a) {σ : ℝ} (hσ : σ < 0) :
    ∃ R : ℕ, 0 < R ∧ epFineRate {(epRPArray hw r).project (epDirMap a)} b R σ := by
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (2*(U:ℝ)) (show (1:ℝ) < b by exact_mod_cast hb)
  have hR' : 0 < R := by
    by_contra! h
    rw [show R=0 by omega,pow_zero] at hR
    linarith only [hR,show (1:ℝ) ≤ U by exact_mod_cast hU]
  refine ⟨R,hR',1,fun n => 2*(n+R*n),?_⟩
  rintro E he t n hn J hJ
  change 2*(n+R*n) ≤ J at hJ
  rw [Set.mem_singleton_iff.mp he]
  refine ⟨range (J-(n+R*n)),Subset.rfl,by rw [card_range]; omega,?_⟩
  intro u _
  rw [epDig.shift_cap]
  exact (epRPArray_cap hw (Nat.zero_lt_of_lt hb) hB hU ha hR hn _).mono le_rfl
    (mul_nonpos_of_nonpos_of_nonneg hσ.le (Nat.cast_nonneg _))

lemma epRPArray_rate (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 1 < b) (hB : b ≤ B)
    (hm : (∑ z, w z)^r ≤ b) (hU : 0 < U) (ha : epBoxSep r B U a) (hK : 1 ≤ K)
    (hk : ((epRPArray hw r).project (epDirMap a)).Bounded K) {ρ : ℝ} (hr : ρ < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ((epRPArray hw r).project (epDirMap a)).Rate b K ρ C := by
  let : NeZero b := ⟨by omega⟩
  let E := (epRPArray hw r).project (epDirMap a)
  have hx : ∀ F ∈ ({E} : Set _), F.Bounded K := by simp only [Set.mem_singleton_iff]; rintro _ rfl; exact hk
  have hh : ∀ ρ' < 0-Real.log b, epAxesRate (d:=0) {E} b K ρ' := by
    intro ρ' hρ
    refine ⟨0,?_⟩
    intro F hF j u _ t n S _
    rw [Set.mem_singleton_iff.mp hF]
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun z _ _ => (E.project (epAxis j u)).weight_nn t z)
    refine hs.trans ?_
    change (∑ z : Fin n → Fin r → Fin b, ∏ i : Fin n, epRPWeight w (z i)) ≤ _
    rw [← Fintype.prod_sum (fun _ : Fin n => fun z : Fin r → Fin b => epRPWeight w z),
      prod_const,card_univ,Fintype.card_fin,epRPWeight_sum]
    refine le_trans (pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun z _ => (hw z).1) _) hm n) ?_
    rw [← Real.exp_log (by positivity : 0 < (b:ℝ)^n),Real.log_pow,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hρ.le (Nat.cast_nonneg (α:=ℝ) n)]
  obtain ⟨C,hC,h⟩ := epUniformRate.succ hK hb hx
    (fun _ hs => epRPArray_fine hw hb hB hU ha hs) hh ρ hr
  exact ⟨C,hC,h E rfl⟩

end EPHashRate
