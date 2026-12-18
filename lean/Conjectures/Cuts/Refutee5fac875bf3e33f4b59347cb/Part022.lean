import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part021

section
open Finset
open scoped Classical

section

variable {W X : Type*} [DecidableEq W]

def SqPrCover (V : Finset W → X → Prop) (F : X → Finset W) (cost : X → ℝ)
    (T E : Finset W) : Prop :=
  ∀ x, V T x → ((F x \ E).card:ℝ) ≤ cost x

def SqPrCredit (V : Finset W → X → Prop) (F : X → Finset W) (cost : X → ℝ)
    (U : Finset W) (rate : ℝ) (T : Finset W) (k : ℕ) : Prop :=
  ∀ E, SqPrCover V F cost T E →
    (U.card:ℝ) + 2 * (T ∩ E).card ≤ T.card + k * rate + 2 * E.card

def SqPrDown (V : Finset W → X → Prop) : Prop :=
  ∀ ⦃S T : Finset W⦄, S ⊆ T → ∀ ⦃x⦄, V T x → V S x

variable {V : Finset W → X → Prop} {F : X → Finset W} {cost : X → ℝ}
  {U T S E : Finset W} {rate : ℝ} {k k' : ℕ}

lemma SqPrCover_down (hv : SqPrDown V) (hst : S ⊆ T) (h : SqPrCover V F cost S E) :
    SqPrCover V F cost T E := fun _ hx => h _ (hv hst hx)

lemma SqPrCredit_init (V : Finset W → X → Prop) (F : X → Finset W) (cost : X → ℝ)
    (U : Finset W) (rate : ℝ) : SqPrCredit V F cost U rate U 0 := by
  intro E _
  have h : ((U ∩ E).card:ℝ) ≤ E.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  simp only [Nat.cast_zero,zero_mul,add_zero]
  linarith

lemma SqPrCredit_count (hc : SqPrCredit V F cost U rate T k) (h : SqPrCover V F cost T E) :
    (U.card:ℝ) ≤ T.card + k * rate + 2 * E.card :=
  le_trans (le_add_of_nonneg_right (by positivity)) (hc E h)

lemma SqPrCredit_trim (hv : SqPrDown V) (hc : SqPrCredit V F cost U rate T k)
    (hst : S ⊆ T) (h : (T.card:ℝ) + k * rate ≤ S.card + k' * rate) :
    SqPrCredit V F cost U rate S k' := by
  intro E he
  have hh := hc E (SqPrCover_down hv hst he)
  have he' : ((S ∩ E).card:ℝ) ≤ (T ∩ E).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter hst (Subset.refl _)))
  linarith

lemma SqPr_cut_size (T D : Finset W) :
    ((T \ D).card:ℝ) + (T ∩ D).card = T.card := by
  exact_mod_cast card_sdiff_add_card_inter T D

lemma SqPr_cut_charged (T D E : Finset W) {price : ℝ}
    (h : 2*price < (T ∩ D).card) (he : ((D \ E).card:ℝ) ≤ price) :
    (T ∩ D).card ≤ (2:ℝ) * ((T ∩ D) ∩ E).card := by
  have hs : (((T ∩ D) \ E).card:ℝ) ≤ (D \ E).card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _)))
  linarith [SqPr_cut_size (T ∩ D) E]

lemma SqPrCredit_remove (hv : SqPrDown V) (hc : SqPrCredit V F cost U rate T k)
    {x : X} (hx : V T x) (h : 2*cost x < (T ∩ F x).card) :
    SqPrCredit V F cost U rate (T \ F x) k := by
  intro E he
  have h' := SqPrCover_down hv (sdiff_subset (s := T) (t := F x)) he
  have h1 := hc E h'
  have h2 := SqPr_cut_charged T (F x) E h (h' x hx)
  have h3 := SqPr_cut_size T (F x)
  have h4 := SqPr_cut_size (T ∩ E) (F x)
  rw [show (T ∩ E) \ F x = (T \ F x) ∩ E by ext; simp; tauto,
    inter_right_comm T E (F x)] at h4
  linarith



def SqPrPrefix (level : W → ℕ) (L k : ℕ) (rate : ℝ) (T : Finset W) : Prop :=
  k ≤ L ∧ (∀ w ∈ T, k ≤ level w) ∧
  ∀ j, k < j → j ≤ L →
    (j:ℝ)*rate ≤ (T.filter (fun w => level w < j)).card + (k:ℝ)*rate

lemma SqPrCredit_prefix (hv : SqPrDown V) (hc : SqPrCredit V F cost U rate T k)
    (level : W → ℕ) (j : ℕ)
    (h : ((T.filter (fun w => level w < j)).card:ℝ) + k*rate ≤ j*rate) :
    SqPrCredit V F cost U rate (T.filter fun w => j ≤ level w) j := by
  refine SqPrCredit_trim hv hc (filter_subset _ _) ?_
  have h1 : ((T.filter (fun w => level w < j)).card:ℝ) +
      (T.filter fun w => j ≤ level w).card = T.card := by
    exact_mod_cast (by simpa only [not_lt] using
      card_filter_add_card_filter_not (s := T) (fun w => level w < j))
  linarith

end
end





section
open Finset
open scoped Classical

section

variable {W X : Type*} [DecidableEq W]
  {V : Finset W → X → Prop} {F : X → Finset W} {cost : X → ℝ}
  {U T : Finset W} {rate loss step : ℝ} {k L : ℕ}

def SqPrState (V : Finset W → X → Prop) (F : X → Finset W) (cost : X → ℝ)
    (level : W → ℕ) (L : ℕ) (U : Finset W) (rate : ℝ) (T : Finset W) (k : ℕ) : Prop :=
  T ⊆ U ∧ k ≤ L ∧ (∀ w ∈ T, k ≤ level w) ∧ (U.card:ℝ) ≤ 2*T.card ∧
  SqPrCredit V F cost U rate T k

lemma SqPrState_min (V : Finset W → X → Prop) (F : X → Finset W) (cost : X → ℝ)
    (level : W → ℕ) (L : ℕ) (U : Finset W) (rate : ℝ) :
    ∃ (T : Finset W) (k : ℕ), SqPrState V F cost level L U rate T k ∧
      ∀ S j, SqPrState V F cost level L U rate S j → T.card + L - k ≤ S.card + L - j := by
  let P (n : ℕ) := ∃ T k, SqPrState V F cost level L U rate T k ∧ T.card+L-k = n
  have he : ∃ n, P n :=
    ⟨U.card + L - 0,U,0,⟨Subset.refl _,Nat.zero_le _,fun _ _ => Nat.zero_le _,
      by linarith [Nat.cast_nonneg (α := ℝ) U.card],SqPrCredit_init _ _ _ _ _⟩,rfl⟩
  obtain ⟨T,k,ht,hk⟩ := Nat.find_spec he
  refine ⟨T,k,ht,fun S j h => ?_⟩
  rw [hk]
  exact Nat.find_min' he ⟨S,j,h,rfl⟩

lemma SqPrState_loss {level : W → ℕ} (ht : SqPrState V F cost level L U rate T k)
    (hr : 0 ≤ rate)
    (hc : ∀ S ⊆ U, (U.card:ℝ) ≤ 2*S.card →
      ∃ E, (E.card:ℝ) ≤ loss ∧ SqPrCover V F cost S E) :
    (U.card:ℝ) ≤ T.card + L*rate + 2*loss := by
  obtain ⟨E,he,hE⟩ := hc T ht.1 ht.2.2.2.1
  have h := SqPrCredit_count ht.2.2.2.2 hE
  have hk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.2.1) hr
  linarith

lemma SqPrState_trim {level : W → ℕ} (hv : SqPrDown V) (hr : 0 ≤ rate)
    (ht : SqPrState V F cost level L U rate T k)
    (hm : ∀ S j, SqPrState V F cost level L U rate S j → T.card+L-k ≤ S.card+L-j)
    (hl : (U.card:ℝ) ≤ T.card + L*rate + 2*loss)
    (hsize : 2 * (2*(L*rate) + 2*loss) ≤ U.card) :
    SqPrPrefix level L k rate T := by
  refine ⟨ht.2.1,ht.2.2.1,?_⟩
  intro j hj hjL
  by_contra! h
  let S := T.filter fun w => j ≤ level w
  have hs : S ⊆ T := filter_subset _ _
  have he : ((T.filter fun w => level w < j).card:ℝ) + S.card = T.card := by
    exact_mod_cast (by simpa only [not_lt] using
      card_filter_add_card_filter_not (s := T) (fun w => level w < j))
  have hs' : (U.card:ℝ) ≤ 2*S.card := by
    have hj' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjL) hr
    linarith [mul_nonneg (Nat.cast_nonneg k) hr]
  have hmin := hm S j ⟨hs.trans ht.1,hjL,fun _ hw => (mem_filter.mp hw).2,
    hs',SqPrCredit_prefix hv ht.2.2.2.2 _ _ h.le⟩
  have hcard := card_le_card hs
  omega

lemma SqPrState_done {level : W → ℕ} (hv : SqPrDown V) (hp : ∀ x, 0 ≤ cost x)
    (ht : SqPrState V F cost level L U rate T k)
    (hm : ∀ S j, SqPrState V F cost level L U rate S j → T.card+L-k ≤ S.card+L-j)
    (hl : (U.card:ℝ) ≤ T.card + L*rate + 2*loss)
    (hsize : 2 * (L*rate + 2*loss + step) ≤ U.card)
    (hstep : ∀ S ⊆ U, ∀ x, V S x → ((F x).card:ℝ) ≤ step) :
    ∀ x, V T x → ((T ∩ F x).card:ℝ) ≤ 2*cost x := by
  intro x hx
  by_contra! h
  have hc := SqPr_cut_size T (F x)
  have he : ((T ∩ F x).card:ℝ) ≤ step :=
    le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (hstep T ht.1 x hx)
  have hs : (U.card:ℝ) ≤ 2*(T \ F x).card := by linarith
  have hmin := hm (T \ F x) k ⟨sdiff_subset.trans ht.1,ht.2.1,
    fun w hw => ht.2.2.1 w (mem_sdiff.mp hw).1,hs,
    SqPrCredit_remove hv ht.2.2.2.2 hx h⟩
  have hlt : (T \ F x).card < T.card :=
    Nat.cast_lt (α := ℝ) |>.mp (by linarith [hp x])
  have hk := ht.2.1
  omega




theorem SqPr_interleave (hv : SqPrDown V) (hp : ∀ x, 0 ≤ cost x)
    (hr : 0 ≤ rate) (hstep : ∀ S ⊆ U, ∀ x, V S x → ((F x).card:ℝ) ≤ step)
    (hc : ∀ S ⊆ U, (U.card:ℝ) ≤ 2*S.card →
      ∃ E, (E.card:ℝ) ≤ loss ∧ SqPrCover V F cost S E)
    (hsize : 2 * (2*(L*rate) + 2*loss) ≤ U.card)
    (hsize' : 2 * (L*rate + 2*loss + step) ≤ U.card)
    (level : W → ℕ) :
    ∃ T ⊆ U, ∃ k, SqPrPrefix level L k rate T ∧ (U.card:ℝ) ≤ 2*T.card ∧
      (U.card:ℝ) ≤ T.card + L*rate + 2*loss ∧
      ∀ x, V T x → ((T ∩ F x).card:ℝ) ≤ 2*cost x := by
  obtain ⟨T,k,ht,hm⟩ := SqPrState_min V F cost level L U rate
  have hl := SqPrState_loss ht hr hc
  exact ⟨T,ht.1,k,SqPrState_trim hv hr ht hm hl hsize,ht.2.2.2.1,hl,
    SqPrState_done hv hp ht hm hl hsize' hstep⟩

end
end




section
open Finset
open scoped Classical

section

variable {W A D Z : Type*} [Fintype W] [DecidableEq W] [Fintype A] [Fintype D]
  [Fintype Z] {i : W → D → A} {c : W → D → ℝ} {p : SqPrPlan} {O : W → Z → ℝ}

noncomputable def SqPrNormalize (s : ℝ) (x : A → ℝ) (b : Z → ℝ) (ρ : ℝ) : SqPrTest A Z :=
  ⟨fun a => (s*ρ)⁻¹ * x a,fun z => ρ⁻¹ * b z,ρ⟩

omit [Fintype W] [DecidableEq W] [Fintype A] [Fintype Z] in
lemma SqPrRaw_normalize {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ)
    (x : A → ℝ) (b : Z → ℝ) :
    (fun a => s*ρ*(SqPrNormalize s x b ρ).v a) = x := by
  funext a
  exact mul_inv_cancel_left₀ (by positivity) _

omit [Fintype W] [DecidableEq W] [Fintype A] in
lemma SqPrTestEval_normalize {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ)
    (x : A → ℝ) (b : Z → ℝ) (i : W → D → A) (c : W → D → ℝ) (O : W → Z → ℝ) (w : W) :
    ρ * SqPrTestEval i c s O (SqPrNormalize s x b ρ).v (SqPrNormalize s x b ρ).b w =
      SqPrEval (i w) (c w) x + SqPrOffset O b w := by
  rw [SqPrTestEval,mul_add,← mul_assoc,mul_comm ρ s,← SqPrEval_scale,
    SqPrRaw_normalize hs hρ]
  congr 1
  simp only [SqPrOffset,SqPrNormalize,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_left_comm,mul_inv_cancel_left₀ hρ.ne']

omit [Fintype W] [DecidableEq W] in
lemma SqPr_normalized_test {m ρ : ℝ} {T : Finset W} (hs : 0 < p.s)
    {x : A → ℝ} {b : Z → ℝ} (hρ : 0 < ρ) (hr : ρ ≤ p.ρ)
    (hx : SqPrSq x ≤ (p.s*ρ)^2 * p.M) (hu : ∀ a, |x a| ≤ p.u)
    (he : (∑ w ∈ T, (SqPrEval (i w) (c w) x + SqPrOffset O b w)^2) ≤ m*ρ^2) :
    SqPrAdmissible p i c O m T (SqPrNormalize p.s x b ρ) := by
  refine ⟨hρ,hr,?_,?_,?_⟩
  · simp only [SqPrNormalize,SqPrSq_scale,inv_pow]
    exact (inv_mul_le_iff₀ (by positivity)).mpr hx
  · have hh : SqPrRaw p (SqPrNormalize p.s x b ρ) = x := SqPrRaw_normalize hs hρ x b
    rw [hh]
    exact hu
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hρ)
    rw [SqPrSubSq,mul_sum,mul_comm (ρ^2) m]
    simp_rw [← mul_pow,SqPrTestEval_normalize hs hρ]
    exact he

lemma SqPr_cross_of_done (hs : 0 < p.s) {T : Finset W} {m : ℝ}
    (h : ∀ x, SqPrAdmissible p i c O m T x →
      ((T ∩ SqPrEvents p i c x).card:ℝ) ≤ 2*SqPrCost p x) :
    SqPrCross i c O p.s p.M p.u p.ρ p.δ m p.cross T := by
  intro x b ρ hρ hr hx hu he
  let y := SqPrNormalize p.s x b ρ
  have hh : SqPrRaw p y = x := SqPrRaw_normalize hs hρ x b
  have ht := h y (SqPr_normalized_test hs hρ hr hx hu he)
  have heq : T ∩ SqPrEvents p i c y =
      SqPrSpikes T (fun w => SqPrEval (i w) (c w) x) (3*p.δ) := by
    ext w
    simp [SqPrEvents,SqPrSpikes_mem,hh]
  rw [heq,SqPrCost] at ht
  change _ ≤ 2 * (p.cross*Fintype.card A*ρ^2/2) at ht
  linarith



theorem SqPr_prune_prefix
    (h : SqPrValid p (Fintype.card A) (Fintype.card D) (Fintype.card Z))
    (hr : SqPrReady p i c) (O : W → Z → ℝ) {U : Finset W} (hne : U.Nonempty)
    (hn : 2*p.n ≤ U.card) (level : W → ℕ) {L : ℕ} {rate : ℝ} (hrate : 0 ≤ rate)
    (hsize : 2 * (2*(L*rate) + 2*p.loss (Fintype.card D)) ≤ U.card)
    (hsize' : 2 * (L*rate + 2*p.loss (Fintype.card D) + p.step (Fintype.card D)) ≤ U.card) :
    ∃ T ⊆ U, ∃ k, SqPrPrefix level L k rate T ∧ (U.card:ℝ) ≤ 2*T.card ∧
      (U.card:ℝ) ≤ T.card + L*rate + 2*p.loss (Fintype.card D) ∧
      SqPrCross i c O p.s p.M p.u p.ρ p.δ U.card p.cross T := by
  let V := SqPrAdmissible p i c O U.card
  let F : SqPrTest A Z → Finset W := SqPrEvents p i c
  let cost : SqPrTest A Z → ℝ := SqPrCost p
  have hv : SqPrDown V := fun _ _ hst _ hx => SqPrAdmissible_mono hst hx
  have hp (x : SqPrTest A Z) : 0 ≤ cost x := by
    dsimp only [cost,SqPrCost,SqPrPlan.cross]
    have := h.err0
    positivity
  have he (S : Finset W) (_ : S ⊆ U) (x : SqPrTest A Z) (hx : V S x) :
      ((F x).card:ℝ) ≤ p.step (Fintype.card D) := SqPrEvents_size h hr.2.2.1 hx
  have hc (S : Finset W) (_ : S ⊆ U) (hs : (U.card:ℝ) ≤ 2*S.card) :
      ∃ E, (E.card:ℝ) ≤ p.loss (Fintype.card D) ∧ SqPrCover V F cost S E := by
    have h' : U.card ≤ 2*S.card := by exact_mod_cast hs
    have hpos := card_pos.mpr hne
    exact SqPr_common h hr (card_pos.mp (by omega)) (by omega) hs O
  obtain ⟨T,ht,k,hk,h1,h2,h3⟩ := SqPr_interleave hv hp hrate he hc hsize hsize' level
  exact ⟨T,ht,k,hk,h1,h2,SqPr_cross_of_done h.s0 h3⟩



theorem SqPr_prune
    (h : SqPrValid p (Fintype.card A) (Fintype.card D) (Fintype.card Z))
    (hr : SqPrReady p i c) (O : W → Z → ℝ) {U : Finset W} (hne : U.Nonempty)
    (hn : 2*p.n ≤ U.card)
    (hsize : 2 * (2*p.loss (Fintype.card D) + p.step (Fintype.card D)) ≤ U.card) :
    ∃ T ⊆ U, ((U \ T).card:ℝ) ≤ 2*p.loss (Fintype.card D) ∧
      SqPrCross i c O p.s p.M p.u p.ρ p.δ U.card p.cross T := by
  obtain ⟨T,ht,_,_,_,h2,h3⟩ := SqPr_prune_prefix h hr O hne hn (fun _ => 0)
    (L := 0) (rate := 0) le_rfl (by push_cast; linarith [h.step0]) (by simpa using hsize)
  refine ⟨T,ht,?_,h3⟩
  have hh := SqPr_cut_size U T
  rw [inter_eq_right.mpr ht] at hh
  linarith

end
end





section
open Finset
open scoped Classical

section

variable {W A D Z : Type*} [DecidableEq W] [Fintype A] [Fintype D]
  [Fintype Z] {i : W → D → A} {c : W → D → ℝ} {O : W → Z → ℝ}
  {s M u ρ₀ δ m C B m' : ℝ} {S T : Finset W} {r : ℕ}

omit [DecidableEq W] [Fintype A] [Fintype D] [Fintype Z] in
lemma SqPrSpikes_mono (h : S ⊆ T) (f : W → ℝ) (δ : ℝ) :
    SqPrSpikes S f δ ⊆ SqPrSpikes T f δ :=
  fun _ hw => SqPrSpikes_mem.mpr ⟨h (SqPrSpikes_mem.mp hw).1,(SqPrSpikes_mem.mp hw).2⟩

omit [DecidableEq W] [Fintype Z] in
lemma SqPrLocal_energy (hl : SqPrLocal i c r 2)
    (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card A) (hs : S.card ≤ r)
    {x : A → ℝ} {ρ : ℝ} (hx : SqPrSq x ≤ (s*ρ)^2*M) :
    ∑ w ∈ S, SqPrEval (i w) (c w) x ^ 2 ≤ 2*Fintype.card A*M*ρ^2 := by
  refine (hl _ hs _).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  rw [← hn]
  exact le_of_eq (by ring)

lemma SqPrCross_restore (hp : SqPrCross i c O s M u ρ₀ δ m C T)
    (hl : SqPrLocal i c r 2) (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card A)
    (hs : S ⊆ T) (hcut : (T \ S).card ≤ r)
    (hm : m' + 4*Fintype.card A*M + 2*B ≤ m)
    {x : A → ℝ} {b : Z → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ ρ₀)
    (hx : SqPrSq x ≤ (s*ρ)^2*M) (hu : ∀ a, |x a| ≤ u)
    (he : (∑ w ∈ S, (SqPrEval (i w) (c w) x + SqPrOffset O b w)^2) ≤ m'*ρ^2)
    (hb : (∑ w ∈ T \ S, SqPrOffset O b w ^ 2) ≤ B*ρ^2) :
    ((SqPrSpikes S (fun w => SqPrEval (i w) (c w) x) (3*δ)).card:ℝ) ≤
      C * Fintype.card A * ρ^2 := by
  refine (Nat.cast_le.mpr (card_le_card (SqPrSpikes_mono hs _ _))).trans
    (hp x b ρ hρ hr hx hu ?_)
  let f w := SqPrEval (i w) (c w) x
  let g w := SqPrOffset O b w
  have ha : (∑ w ∈ T \ S, (f w + g w)^2) ≤
      2 * ∑ w ∈ T \ S, f w ^ 2 + 2 * ∑ w ∈ T \ S, g w ^ 2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun w _ => by nlinarith [sq_nonneg (f w - g w)]
  have hl' := SqPrLocal_energy hl hn hcut hx
  dsimp only [f,g] at ha
  rw [← sum_sdiff hs]
  linarith only [he,hb,ha,hl',mul_le_mul_of_nonneg_right hm (sq_nonneg ρ)]



theorem SqPrCross_stable (hp : SqPrCross i c O s M u ρ₀ δ m C T)
    (hl : SqPrLocal i c r 2) (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card A)
    (hs : S ⊆ T) (hcut : (T \ S).card ≤ r)
    (hm : m' + 4*Fintype.card A*M + 2*B ≤ m)
    (hb : ∀ (x : A → ℝ) (b : Z → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
      SqPrSq x ≤ (s*ρ)^2*M → (∀ a, |x a| ≤ u) →
      (∑ w ∈ S, (SqPrEval (i w) (c w) x + SqPrOffset O b w)^2) ≤ m'*ρ^2 →
      (∑ w ∈ T \ S, SqPrOffset O b w ^ 2) ≤ B*ρ^2) :
    SqPrCross i c O s M u ρ₀ δ m' C S := by
  intro x b ρ hρ hr hx hu he
  exact SqPrCross_restore hp hl hn hs hcut hm hρ hr hx hu he (hb x b ρ hρ hr hx hu he)



theorem SqPrCross_main_stable (hp : SqPrCross i c O s M u ρ₀ δ m C T)
    (hl : SqPrLocal i c r 2) (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card A)
    (hs : S ⊆ T) (hcut : (T \ S).card ≤ r)
    (hm : m' + 2*Fintype.card A*M ≤ m) :
    SqPrCross i c (0 : W → Z → ℝ) s M u ρ₀ δ m' C S := by
  intro x b ρ hρ hr hx hu he
  refine (Nat.cast_le.mpr (card_le_card (SqPrSpikes_mono hs _ _))).trans
    (hp x 0 ρ hρ hr hx hu ?_)
  simp only [SqPrOffset,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,add_zero] at he ⊢
  rw [← sum_sdiff hs]
  linarith only [he,SqPrLocal_energy hl hn hcut hx,mul_le_mul_of_nonneg_right hm (sq_nonneg ρ)]

omit [DecidableEq W] [Fintype Z] in


lemma SqPrStrong_restore {E R : ℝ} (h : SqPrStrong i c u E δ C)
    {x : A → ℝ} (hu : ∀ a, |x a| ≤ u) (hx : SqPrSq x ≤ E)
    (he : ∑ w ∈ S with |SqPrEval (i w) (c w) x| < δ,
      SqPrEval (i w) (c w) x ^ 2 ≤ R) :
    ∑ w ∈ S, SqPrEval (i w) (c w) x ^ 2 ≤ R + C * Fintype.card D * SqPrSq x := by
  rw [← sum_filter_add_sum_filter_not S (fun w => |SqPrEval (i w) (c w) x| < δ)]
  exact add_le_add he (h x hu hx _ fun _ hw => not_lt.mp (mem_filter.mp hw).2)

end
end




section
open Finset

variable {ι J T A : Type*} [Fintype ι] [Fintype T] [Fintype A]
  {t m r B n : ℕ} {X Λ ε C G : ℝ} {x : ι → T → SqMdDraw A B}

def SqRdDrawn (t n : ℕ) (X : ℝ) (x : ι → T → SqMdDraw A B) : Prop :=
  SqAnFlatAll (SqRdFlatLength t) x ∧
  SqRdUniform (SqPrLetters x) (SqPrCoeffs SqPrDifference x) n
    ((Real.log t)^3 * (Fintype.card A/(Fintype.card T:ℝ))) (1/200)
    ⌊(Fintype.card A:ℝ)/X^588⌋₊ (1000*(Fintype.card A/(Fintype.card T:ℝ))) (SqRdLength t)

omit [Fintype ι] in
theorem SqRdDrawn.sample (hx : SqRdDrawn t n X x) (m : ℕ) (Λ ε C G : ℝ) :
    SqRdSample (SqRdSchedule t m (Fintype.card A) (Fintype.card T) X Λ ε C G) n x := hx.2

variable [Nonempty A] [Nonempty T] [DecidableEq ι] [DecidableEq T]

theorem SqRd_drawn_probability
    (h : SqRdSize t m (Fintype.card A) (Fintype.card T) r X)
    (hd : Fintype.card A ≤ t^3) (hN : Fintype.card ι ≤ t^3)
    (hn : 64*(Fintype.card A:ℝ)*Real.log (Fintype.card T) ≤ n)
    (hn' : 4 ≤ n) (hb : 2 ≤ B) :
    SqPrProb (fun x : ι → T → SqMdDraw A B => ¬ SqRdDrawn t n X x) ≤ 3/(t:ℝ) := by
  let p := SqRdSchedule t m (Fintype.card A) (Fintype.card T) X 1 1 1 1
  let P (x : ι → T → SqMdDraw A B) := ¬ SqAnFlatAll (SqRdFlatLength t) x
  let Q (x : ι → T → SqMdDraw A B) := ¬ SqRdSample p n x
  have hh : SqRdFlatLength t ≤ Fintype.card A := by
    apply Nat.cast_le (α := ℝ) |>.mp
    have hh := Nat.cast_nonneg (α := ℝ) (SqRdFlatLength t)
    linarith only [h.flat_letters,hh]
  have ht := h.time
  have hp : SqPrProb P ≤ 2/(t:ℝ) := by
    refine (SqAnFlat_probability (by exact_mod_cast (show 0 < B by omega) : 0 < (B:ℝ))
      h.flat_length_pos hh h.flat_draws (h.flat_count hd) (h.flat_count hN)).trans ?_
    have he : (t:ℝ)⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg,Real.exp_log ht]
    rw [div_eq_mul_inv,he]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    linarith only [h.flat_length.1,h.log]
  have hs : SqRdSampled p (Fintype.card ι) n (Fintype.card A) (Fintype.card T) B :=
    h.sampled hn hN hb
  have hq : SqPrProb Q ≤ 1/(t:ℝ) := (SqRd_sample_probability hs).trans (h.failure hN hn')
  have he (x : ι → T → SqMdDraw A B) : ¬ SqRdDrawn t n X x → P x ∨ Q x :=
    fun hx => or_iff_not_imp_left.mpr fun h' h'' => hx ⟨not_not.mp h',h''⟩
  exact (SqPrProb_mono he).trans ((SqPrProb_or P Q).trans
    ((add_le_add hp hq).trans_eq (by ring)))

theorem SqRd_drawn_extra (J : Type*) [Fintype J] [Nonempty J]
    (h : SqRdSize t m (Fintype.card A) (Fintype.card T) r X)
    (hd : Fintype.card A ≤ t^3) (hN : Fintype.card ι ≤ t^3)
    (hn : 64*(Fintype.card A:ℝ)*Real.log (Fintype.card T) ≤ n)
    (hn' : 4 ≤ n) (hb : 2 ≤ B) :
    SqAnProb (fun g : ι → SqAnPop A T J B => ¬ SqRdDrawn t n X (fun i => (g i).1)) ≤
      3/(t:ℝ) := by
  rw [SqRd_prob_product J (fun x : ι → T → SqMdDraw A B => ¬ SqRdDrawn t n X x)]
  exact SqRd_drawn_probability h hd hN hn hn' hb

end




section
open Filter

variable {α β K X : ℝ} {a d q t : ℕ}

theorem SqRd_polylog (hβ : 0 < β) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log t)^n ≤ (t:ℝ)^β := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (n:ℝ) hβ).const_mul_left K).def
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh] with t ht
  change ‖K * (Real.log (t:ℝ))^(n:ℝ)‖ ≤ 1 * ‖(t:ℝ)^β‖ at ht
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),one_mul] at ht
  exact (le_abs_self _).trans ht

theorem SqRd_polylog_time (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log t)^n ≤ (t:ℝ) := by
  simpa only [Real.rpow_one] using SqRd_polylog (by norm_num : (0:ℝ) < 1) K n

theorem SqRd_q_pos (α : ℝ) (hα : 0 < α) (ht : 1 ≤ t) :
    0 < SqTgQ α t := by
  change 1 ≤ ⌊(t:ℝ)^α⌋₊
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast ht) hα.le

theorem SqRd_root_lower (hα : 0 < α) (ht : 1 ≤ t) :
    (t:ℝ)^(α/600) ≤ 2*SqRdRoot (SqTgQ α t) := by
  have hq : (1:ℝ) ≤ SqTgQ α t := by exact_mod_cast (show 1 ≤ SqTgQ α t from SqRd_q_pos α hα ht)
  have he : (t:ℝ)^α < (SqTgQ α t:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : 0 ≤ SqRdRoot (SqTgQ α t) := by unfold SqRdRoot; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (600:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),mul_pow,SqRdRoot_pow]
  rw [show (α/600)*((600:ℕ):ℝ) = α by norm_num]
  have h₂ : (2:ℝ) ≤ 2^600 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1 ≤ 600)
  exact (show (t:ℝ)^α ≤ 2*SqTgQ α t by linarith).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem SqRd_polylog_root (hα : 0 < α) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log t)^n ≤ SqRdRoot (SqTgQ α t) := by
  filter_upwards [SqRd_polylog (by positivity : 0 < α/600) (2*K) n,
    eventually_ge_atTop (1:ℕ)] with t h ht
  linarith only [h,SqRd_root_lower hα ht]

theorem SqRd_log_q (hα : 0 < α) (ht : 1 ≤ t) :
    Real.log (SqTgQ α t) ≤ α*Real.log t := by
  have hq := SqRd_q_pos α hα ht
  have ht' : 0 < (t:ℝ) := by positivity
  rw [← Real.log_rpow ht']
  exact Real.log_le_log (by positivity) (Nat.floor_le (by positivity))

theorem SqRd_q_dom (hα : 0 < α) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log t)^n ≤ (SqTgQ α t:ℝ) := by
  filter_upwards [SqRd_polylog_root hα K n,SqRd_polylog_root hα 1 0] with t ht hh
  simp only [pow_zero,mul_one] at hh
  refine ht.trans ?_
  have he := pow_le_pow_right₀ hh (by decide : 1 ≤ 600)
  rwa [pow_one,SqRdRoot_pow] at he

theorem SqRdSize.root_lt_q {m r : ℕ} (h : SqRdSize t m d q r X) : X ≤ q := by
  rw [← h.root]
  simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 600)

theorem SqRd_root_positive (hq : 0 < q) : 0 < SqRdRoot q := by
  unfold SqRdRoot
  positivity

theorem SqRd_root_exp (hq : 0 < q) (n : ℕ) :
    SqRdRoot q ^ n = Real.exp ((n:ℝ)*Real.log q/600) := by
  rw [SqRdRoot,Real.rpow_def_of_pos (by positivity),← Real.exp_nat_mul]
  congr 1
  ring

theorem SqRd_root_rpow (q n : ℕ) :
    SqRdRoot q ^ n = (q:ℝ)^((n:ℝ)/600) := by
  rw [SqRdRoot,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

end




section
open Filter

structure SqRdFixed (J Λ u ε A G F δ : ℝ) (a : ℕ) (α : ℝ) : Prop where
  dimension : 1 ≤ J
  gain : 1 ≤ Λ
  cut : 0 < u
  high : 0 < ε
  highBound : ε ≤ Λ/128000000
  curvature : Λ^2*ε ≤ 160000*u^2*(Λ/128000000)
  angle : 50000*(27*ε) ≤ 1
  flat : 1 ≤ F
  flatLower : 2*SqRdFlatK ≤ F
  cost : 1 ≤ G
  cap : 10*SqRdFlatK ≤ G
  slope : 1 ≤ A
  flatSlope : 2*SqRdK*F ≤ A
  meshSlope : 4*SqRdK*G ≤ A
  largeGain : 896*A*J ≤ Λ
  amp : 208 ≤ (a:ℝ)
  ampHigh : 8 ≤ a*ε
  threshold : 0 < δ
  small : δ ≤ 1/4
  smallCut : δ ≤ u/Λ
  exponent : 0 < α
  exponentUpper : α ≤ 1/10
  entropy : 1024*(a:ℝ)*J*α ≤ 1

structure SqRdFrame (t m d q r Q B a : ℕ) (J Y : ℝ) : Prop where
  list : (t:ℝ) ≤ 16*(a:ℝ)*m
  upper : m ≤ t^2
  letters : q ≤ d
  rank : (d:ℝ)*Real.log t ≤ J*t
  tags : (r:ℝ) ≤ Real.log t
  range : 2 ≤ B
  rangeUpper : B ≤ q
  scalar : 1 ≤ Y
  ratio : (q:ℝ)^2*Q ≤ Y
  scalarLog : Real.log (1000*Y) ≤ m

variable {t m d q r Q B a n : ℕ} {J Y Λ u ε A G F δ α : ℝ}

theorem SqRdFixed.rate (h : SqRdFixed J Λ u ε A G F δ a α)
    (hd : (d:ℝ)*Real.log t ≤ J*t) (hm : (t:ℝ) ≤ 16*(a:ℝ)*m) :
    56*A*d*Real.log t ≤ a*(Λ*m) := by
  have ha := zero_lt_one.trans_le h.slope
  have hj := zero_lt_one.trans_le h.dimension
  calc
    _ = 56*A*(d*Real.log t) := by ring
    _ ≤ 56*A*(J*t) := by gcongr
    _ ≤ 56*A*(J*(16*a*m)) := by gcongr
    _ = a*((896*A*J)*m) := by ring
    _ ≤ _ := by have := h.largeGain; gcongr

theorem SqRdFixed.log_cost (h : SqRdFixed J Λ u ε A G F δ a α) (ht : 1 ≤ t)
    (hd : (d:ℝ)*Real.log t ≤ J*t) (hn : (t:ℝ) ≤ 16*(a:ℝ)*n) :
    64*(d:ℝ)*Real.log (SqTgQ α t) ≤ n := by
  have hx := h.exponent
  have hj := zero_lt_one.trans_le h.dimension
  have he := SqRd_log_q h.exponent ht
  calc
    _ ≤ 64*(d:ℝ)*(α*Real.log t) := by gcongr
    _ = 64*α*(d*Real.log t) := by ring
    _ ≤ 64*α*(J*t) := by gcongr
    _ ≤ 64*α*(J*(16*a*n)) := by gcongr
    _ = 1024*(a:ℝ)*J*α*n := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h.entropy

theorem SqRdFixed.size (h : SqRdFixed J Λ u ε A G F δ a α) :
    ∀ᶠ t : ℕ in atTop, ∀ m d r : ℕ,
      (t:ℝ) ≤ 16*(a:ℝ)*m → m ≤ t^2 → SqTgQ α t ≤ d → (r:ℝ) ≤ Real.log t →
      SqRdSize t m d (SqTgQ α t) r (SqRdRoot (SqTgQ α t)) := by
  filter_upwards [eventually_ge_atTop (100:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10,
    SqRd_polylog_time 1000000 10,SqRd_polylog_root h.exponent 1000000000 6] with t ht hl hp hx
  intro m d r hm hu hd hr
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hm' : 0 < m := by
    by_contra! hh
    rw [show m = 0 by omega,Nat.cast_zero,mul_zero] at hm
    linarith
  exact ⟨ht',hl,hp,hm',hu,hd,SqRd_q_pos α h.exponent (by omega),
    SqTgQ_le (by linarith [h.exponentUpper]) (by omega),SqRdRoot_pow _,hx,hr⟩


theorem SqRdFixed.dimension_small (h : SqRdFixed J Λ u ε A G F δ a α) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ d m : ℕ, (d:ℝ)*Real.log t ≤ J*t → (t:ℝ) ≤ 16*(a:ℝ)*m → C*d ≤ m := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (C*J*16*a+1)] with t ht
  intro d m hd hm
  have hj := zero_lt_one.trans_le h.dimension
  change C*J*16*a+1 ≤ Real.log t at ht
  have hl : 0 < Real.log t := by linarith [show 0 ≤ C*J*16*a by positivity]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = C*(d*Real.log t) := by ring
    _ ≤ C*(J*t) := by gcongr
    _ ≤ C*(J*(16*a*m)) := by gcongr
    _ = m*(C*J*16*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)

theorem SqRdFixed.tags_small (h : SqRdFixed J Λ u ε A G F δ a α) :
    ∀ᶠ t : ℕ in atTop, ∀ m r : ℕ, (t:ℝ) ≤ 16*(a:ℝ)*m → (r:ℝ) ≤ Real.log t →
      220*(r:ℝ)*Real.log t ≤ m := by
  filter_upwards [SqRd_polylog_time (16*(a:ℝ)*220) 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with t ht hl
  intro m r hm hr
  have ha : 0 < (a:ℝ) := by linarith [h.amp]
  change 1 ≤ Real.log t at hl
  apply le_of_mul_le_mul_left _ (show 0 < 16*(a:ℝ) by positivity)
  have he := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ Real.log t)
  linarith only [mul_le_mul_of_nonneg_left he ha.le,ht,hm]

end



section
open Filter

variable {a : ℕ} {J Λ u ε A G F δ α D I : ℝ}

theorem SqRdFixed.small_error (h : SqRdFixed J Λ u ε A G F δ a α) :
    ∀ᶠ t : ℕ in atTop, 4*(1/(t:ℝ)^150) ≤ δ := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4/δ),
    eventually_ge_atTop (1:ℕ)] with t ht ht'
  have hu : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have hh : (t:ℝ) ≤ (t:ℝ)^150 := by simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 150)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ h.threshold).mp (ht.trans hh)

theorem SqRdFixed.limits (h : SqRdFixed J Λ u ε A G F δ a α) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    ∀ᶠ t : ℕ in atTop, ∀ (m d r Q B : ℕ) (Y : ℝ),
      SqRdFrame t m d (SqTgQ α t) r Q B a J Y →
      SqRdLimits t m d (SqTgQ α t) r Q B a (SqRdRoot (SqTgQ α t)) Y Λ u ε A G F D δ I := by
  have hk := SqRdK_pos
  filter_upwards [h.size,eventually_ge_atTop (1:ℕ),h.small_error,
    h.dimension_small (1024*SqRdK*D) (by positivity),
    h.tags_small,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop Λ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop G,
    SqRd_polylog_root h.exponent ((80*I)^2 * (8*128000000*160)) 3]
    with t hs ht he hd hr hΛ hg hx
  intro m d r Q B Y f
  have hsize := hs m d r f.list f.upper f.letters f.tags
  have hlog := h.log_cost ht f.rank f.list
  have hlog' : 3*(d:ℝ)*Real.log (SqTgQ α t) ≤ m := by
    linarith only [hlog, mul_le_mul_of_nonneg_left hsize.draw_log (Nat.cast_nonneg (α := ℝ) d),
      Nat.cast_nonneg (α := ℝ) d]
  have hpow := pow_le_pow_right₀ hsize.rootOne (by decide : 1 ≤ 288)
  rw [pow_one] at hpow
  exact ⟨hsize,h.gain,hΛ,h.cut,h.high,h.highBound,h.curvature,h.flat,h.cost,hg,h.slope,
    h.flatSlope,h.meshSlope,h.amp,h.ampHigh,h.rate f.rank f.list,f.range,f.rangeUpper,
    f.scalar,f.ratio,f.scalarLog,hr m r f.list f.tags,hlog',hD,hd d m f.rank f.list,
    h.threshold,h.small,h.smallCut,he,hI,hx.trans hpow⟩

theorem SqRdFixed.ready (h : SqRdFixed J Λ u ε A G F δ a α) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    ∀ᶠ t : ℕ in atTop, ∀ (m d r Q B : ℕ) (Y : ℝ),
      SqRdFrame t m d (SqTgQ α t) r Q B a J Y →
      SqRdReady (SqRdSchedule t m d (SqTgQ α t) (SqRdRoot (SqTgQ α t)) Λ ε A G)
        (SqRdCosts t (SqTgQ α t) Y)
        (SqRdTests t d (SqTgQ α t) B (SqRdRoot (SqTgQ α t)) D δ I F G)
        Λ u m d (SqTgQ α t) r Q B a := by
  filter_upwards [h.limits hD hI] with t ht
  exact fun m d r Q B Y hf => (ht m d r Q B Y hf).ready



theorem SqRdFixed.stability (h : SqRdFixed J Λ u ε A G F δ a α) {M : ℝ}
    (hM : 0 ≤ M) (D : ℝ) :
    ∀ᶠ t : ℕ in atTop, D*SqRdK ≤ SqRdRoot (SqTgQ α t) ∧
      ∀ d m : ℕ, (d:ℝ)*Real.log t ≤ J*t → (t:ℝ) ≤ 16*(a:ℝ)*m →
        (m:ℝ)/2 + 2*(d:ℝ)*M ≤ m := by
  filter_upwards [h.dimension_small (4*M) (by positivity),
    SqRd_polylog_root h.exponent (D*SqRdK) 0] with t ht hx
  refine ⟨by simpa using hx,fun d m hd hm => ?_⟩
  linarith only [ht d m hd hm]

end




section
open Finset

variable {ι Γ E A T π : Type*} [AddCommGroup Γ] [Fintype A] [Nonempty A] [Fintype T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : π → A → ℤ} {n : π → ℤ} {Q N B a : ℕ} {r : A → ℝ}
  {v : A → Γ} {e g : Γ} {z : ι → ℤ} {x : ι → T → SqMdDraw A B}
  {U : E →ₗ[ℝ] (Γ →+ ℝ)} {σ L H : ℝ} {S : Finset ι}
  {t : Fin N → ι → ℤ} {y : Fin N → E}
  {p : SqRdPlan} {b : SqRdPrice} {c : SqRdData} {Λ u : ℝ}

noncomputable abbrev SqRdBaseRows (v : A → Γ) (e g : Γ) (x : ι → T → SqMdDraw A B) (z : ι → ℤ) :=
  SqAnRows v e g (SqRdWords x) z

noncomputable abbrev SqRdTaggedRows (v : A → Γ) (e g : Γ) (x : ι → T → SqMdDraw A B)
    (z : ι → ℤ) (t : Fin N → ι → ℤ) (S : Finset ι) :=
  fun i : ↥S => SqTgRows (SqRdBaseRows v e g x z) t i

theorem SqRd_group_cell_test
    (h : SqRdReady p b c Λ u S.card (Fintype.card A) (Fintype.card T) N Q B a)
    (hi : SqRdInputs p b c Λ R n Q r (fun i : ↥S => x i) (fun i : ↥S => z i))
    (hr : SqAnRelations R n Q v e) (hd : SqAnDual R ((Q:ℝ) • r) v e g U σ L)
    (ht : SqTgResidual U (SqRdBaseRows v e g x z) S t y H)
    (hm : (N:ℝ)*Real.sqrt H*p.tagStep ≤ p.error)
    (hl : SqRdLow (SqTgSpace (SqTgAdj U y) (SqTgRows (SqRdBaseRows v e g x z) t) S)
      Λ u p.low p.slope p.jump) :
    ∃ C F, SqCvTest (SqCvGroupSpace (SqRdTaggedRows v e g x z t S)) Λ u a C F := by
  have hf := SqRd_full_tags (SqRd_full hr hi.phase hd (SqRdWords x) z S) t y
  have hb := SqRdBase.of_dual hr hi.phase hd (SqRdWords x) z S
  have he := SqTgDMap_shear U (SqRdBaseRows v e g x z) S t y
  have hmesh := SqTgDMap_mesh ht h.valid.tagStep.le hm
  have h' : SqRdReady p b c Λ u (Fintype.card ↥S) (Fintype.card A) (Fintype.card T)
      (Fintype.card (Fin N)) Q B a := by
    rwa [Fintype.card_coe,Fintype.card_fin]
  exact SqRd_group_test hf (SqRd_cell_test h' hi hb he hmesh hl)



theorem SqRd_group_round
    (h : SqRdReady p b c Λ u S.card (Fintype.card A) (Fintype.card T) N Q B a)
    (hi : SqRdInputs p b c Λ R n Q r (fun i : ↥S => x i) (fun i : ↥S => z i))
    (hr : SqAnRelations R n Q v e) (hd : SqAnDual R ((Q:ℝ) • r) v e g U σ L)
    (ht : SqTgResidual U (SqRdBaseRows v e g x z) S t y H)
    (hm : (N:ℝ)*Real.sqrt H*p.tagStep ≤ p.error)
    (hl : SqRdLow (SqTgSpace (SqTgAdj U y) (SqTgRows (SqRdBaseRows v e g x z) t) S)
      Λ u p.low p.slope p.jump)
    (hp : ∀ C F, SqCvTest (SqCvGroupSpace (SqRdTaggedRows v e g x z t S)) Λ u a C F →
      SqCvGroupRound (SqRdTaggedRows v e g x z t S) a) :
    SqCvFull (SqRdTaggedRows v e g x z t S) (SqTgAdj U y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z t S) a := by
  obtain ⟨C,F,hc⟩ := SqRd_group_cell_test h hi hr hd ht hm hl
  exact ⟨SqRd_full_tags (SqRd_full hr hi.phase hd (SqRdWords x) z S) t y,hp C F hc⟩

theorem SqRd_group_criterion (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ u : ℝ, 0 < u ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ∀ {ι Γ E A T π : Type*} [AddCommGroup Γ] [IsAddTorsionFree Γ] [Fintype A] [Nonempty A]
        [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {R : π → A → ℤ} {n : π → ℤ} {Q N B : ℕ} {r : A → ℝ}
        {v : A → Γ} {e g : Γ} {z : ι → ℤ} {x : ι → T → SqMdDraw A B}
        {U : E →ₗ[ℝ] (Γ →+ ℝ)} {σ L H : ℝ} {S : Finset ι}
        {t : Fin N → ι → ℤ} {y : Fin N → E} {p : SqRdPlan} {b : SqRdPrice} {c : SqRdData},
      SqRdReady p b c Λ u S.card (Fintype.card A) (Fintype.card T) N Q B a →
      SqRdInputs p b c Λ R n Q r (fun i : ↥S => x i) (fun i : ↥S => z i) →
      SqAnRelations R n Q v e → SqAnDual R ((Q:ℝ) • r) v e g U σ L →
      SqTgResidual U (SqRdBaseRows v e g x z) S t y H →
      (N:ℝ)*Real.sqrt H*p.tagStep ≤ p.error →
      SqRdLow (SqTgSpace (SqTgAdj U y) (SqTgRows (SqRdBaseRows v e g x z) t) S)
        Λ u p.low p.slope p.jump →
      SqCvFull (SqRdTaggedRows v e g x z t S) (SqTgAdj U y) ∧
        SqCvGroupRound (SqRdTaggedRows v e g x z t S) a := by
  obtain ⟨u,hu,a₀,hp⟩ := SqCv_group_criterion Λ hΛ
  refine ⟨u,hu,a₀,fun a ha => ?_⟩
  intro ι Γ E A T π _ _ _ _ _ _ _ R n Q N B r v e g z x U σ L H S t y p b c
    h hi hr hd ht hm hl
  exact SqRd_group_round h hi hr hd ht hm hl (hp a ha _)

end




section

def SqRdCurve (Λ u : ℝ) (a : ℕ) : Prop :=
  ∀ {I Γ : Type*} [Fintype I] [AddCommGroup Γ] [IsAddTorsionFree Γ]
    (w : I → Γ) (S : Finset (I → ℤ)) (E : (I → ℤ) → ℝ),
    SqCvTest (SqCvGroupSpace w) Λ u a S E → SqCvGroupRound w a

theorem SqRd_pick_cut {Λ u : ℝ} (hΛ : 1 ≤ Λ) (hu : 0 < u) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ Λ/128000000 ∧
      Λ^2*ε ≤ 160000*u^2*(Λ/128000000) ∧ 50000*(27*ε) ≤ 1 ∧
      0 < δ ∧ δ ≤ 1/4 ∧ δ ≤ u/Λ := by
  let ε := min (Λ/128000000) (min (160000*u^2*(Λ/128000000)/Λ^2) (1/1350000))
  have hl := zero_lt_one.trans_le hΛ
  refine ⟨ε,min (1/4) (u/Λ),by unfold ε; positivity,min_le_left _ _,?_,?_,
    by positivity,min_le_left _ _,min_le_right _ _⟩
  · rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · have hh : ε ≤ 1/1350000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith

theorem SqRd_pick_slope (C : ℝ) :
    ∃ A G F : ℝ, 1 ≤ F ∧ 2*SqRdFlatK ≤ F ∧ 1 ≤ G ∧ 10*SqRdFlatK ≤ G ∧
      1 ≤ A ∧ 2*SqRdK*F ≤ A ∧ 4*SqRdK*G ≤ A ∧ 40*C ≤ A := by
  let F := max 1 (2*SqRdFlatK)
  let G := max 1 (10*SqRdFlatK)
  let A := max (max 1 (2*SqRdK*F)) (max (4*SqRdK*G) (40*C))
  exact ⟨A,G,F,le_max_left _ _,le_max_right _ _,le_max_left _ _,le_max_right _ _,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

theorem SqRd_pick {J : ℝ} (hJ : 1 ≤ J) (C : ℝ) :
    ∃ A G F Λ u ε δ : ℝ, 40*C ≤ A ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      SqRdCurve Λ u a ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        SqRdFixed J Λ u ε A G F δ a α := by
  obtain ⟨A,G,F,hF,hF',hG,hG',hA,hA',hA'',hc⟩ := SqRd_pick_slope C
  let Λ := max 1 (896*A*J)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  obtain ⟨u,hu,H,hp⟩ := SqCv_group_criterion Λ hΛ
  obtain ⟨ε,δ,he,hb,hc',hang,hd,hsm,hcut⟩ := SqRd_pick_cut hΛ hu
  refine ⟨A,G,F,Λ,u,ε,δ,hc,max H (max 208 ⌈8/ε⌉₊),fun a ha => ?_⟩
  obtain ⟨hh,ha'⟩ := max_le_iff.mp ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha'
  have ha'' : (208:ℝ) ≤ a := by exact_mod_cast h₁
  have hh' : 8 ≤ a*ε := (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr h₂))
  have ha0 : 0 < (a:ℝ) := by linarith
  have hj := zero_lt_one.trans_le hJ
  refine ⟨hp a hh,min (1/10) (1/(1024*a*J)),by positivity,fun α hα hs => ?_⟩
  obtain ⟨hsmall,hprice⟩ := le_min_iff.mp hs
  have hprice' : 1024*(a:ℝ)*J*α ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hprice
  exact ⟨hJ,hΛ,hu,he,hb,hc',hang,hF,hF',hG,hG',hA,hA',hA'',le_max_right _ _,ha'',hh',
    hd,hsm,hcut,hα,hsmall,hprice'⟩

theorem SqRd_pick_power {J : ℝ} (hJ : 1 ≤ J) (C : ℝ) (aMin : ℕ) :
    ∃ (k : ℕ) (A G F Λ u ε δ : ℝ), aMin ≤ 2^k ∧ 40*C ≤ A ∧
      SqRdCurve Λ u (2^k) ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        SqRdFixed J Λ u ε A G F δ (2^k) α := by
  obtain ⟨A,G,F,Λ,u,ε,δ,hc,a₀,h⟩ := SqRd_pick hJ C
  let k := max aMin a₀
  have hk : max aMin a₀ < 2^k := Nat.lt_two_pow_self
  obtain ⟨hmin,h₀⟩ := max_le_iff.mp hk.le
  exact ⟨k,A,G,F,Λ,u,ε,δ,hmin,hc,h _ h₀⟩

end




section
open Finset

variable {ι T A Z π : Type*} [Fintype ι] [Fintype T] [Fintype A] [Fintype Z]
  {t n N B Q a l : ℕ} {S U : Finset ι} {O : ι → Z → ℝ}
  {X Y Λ u ε C G F D δ I s M μ P : ℝ} {x : ι → T → SqMdDraw A B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : ι → ℤ}

def SqRdObserved (t n l : ℕ) (X δ I : ℝ) (x : ι → T → SqMdDraw A B) : Prop :=
  SqRdDrawn t n X x ∧
  SqPrInc (SqPrLetters x) (X^60) (X^60) I ∧
  SqPrStrong (SqPrLetters x) (SqPrCoeffs SqPrDifference x) (1/X^100)
    ((Fintype.card A/(Fintype.card T:ℝ))/X^840) δ 1024 ∧
  SqPrLocal (SqPrLetters x) (SqPrCoeffs SqPrDifference x) l 2

def SqRdAnglesOn (p : SqRdPlan) (R : π → A → ℤ) (b : π → ℤ) (Q : ℕ) (r : A → ℝ)
    (w : ι → A → ℤ) (z : ι → ℤ) (S : Finset ι) (B : ℕ) : Prop :=
  ∀ E, p.low < E → E < p.high → ∃ (N : ℕ) (u G γ δ : ℝ),
    (N:ℝ) ≤ Real.exp (E/2) ∧ B*u ≤ p.sup ∧ (B:ℝ)^2*G ≤ p.norm*E ∧
    (∀ i ∈ S, |(z i:ℝ)+SqAnDot (w i) ((Q:ℝ) • r)| * γ + δ ≤ p.error) ∧
    SqAnAngular R b Q r w z S (27*E) u G γ δ N

variable [DecidableEq ι]

theorem SqRdObserved.inputs
    (h : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I)
    (ho : SqRdObserved t n l X δ I x)
    (hf : 2*SqRdFlatK ≤ F) (hg : 10*SqRdFlatK ≤ G) (hD : D*SqRdK ≤ X)
    (hs : Fintype.card T*s^2 = (Fintype.card A:ℝ)) (hM : D*SqRdK ≤ 40*M)
    (hP : 40*P ≤ C) (hm : (S.card:ℝ)/2 + 2*(Fintype.card A:ℝ)*M ≤ μ)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      s M (1/X^120) (1/X^450) (1/60) μ P U)
    (hS : S ⊆ U) (hn : n ≤ S.card) (hl : (U \ S).card ≤ l)
    (hr : ∀ j, SqAnDot (R j) r = (b j : ℝ)) (hb : ∀ j, |r j| ≤ 1)
    (hw : ∀ j, SqAnLength (R j) ≤ (Fintype.card T:ℝ)^2)
    (hz : ∀ i ∈ S, |(z i:ℝ)| ≤ 2*Y)
    (hd : SqAnRobust R ⌊(Fintype.card A:ℝ)/X^150⌋₊ D)
    (ha : SqRdAnglesOn (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G)
      R b Q r (SqRdWords x) z S B) :
    SqRdInputs (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G)
      (SqRdCosts t (Fintype.card T) Y)
      (SqRdTests t (Fintype.card A) (Fintype.card T) B X D δ I F G) Λ R b Q r
      (fun i : ↥S => x i) (fun i : ↥S => z i) := by
  obtain ⟨he,hi,ht,hlocal⟩ := ho
  have hc := SqPrCross_main_stable hp hlocal hs hS hl hm
  have hcb := h.cross hs hM (by linarith : (S.card:ℝ) ≤ 2*((S.card:ℝ)/2)) hP
  have hcross := SqRd_cross_of_prune hcb hc
  have hflat := SqRd_flat_of_all h.size h.ready.scale hf hg he.1
  have hstrong := SqRd_strong_mono ht (h.size.sup (Λ := Λ) (ε := ε) (A := C) (G := G))
    (h.strong_cap hD) le_rfl le_rfl
  exact SqRdInputs.restrict hr hb hw hz hd hstrong hi hflat he.2 hn hcross ha

end




section
open Finset

variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I c s M μ P : ℝ}

theorem SqRdSize.tag_power (h : SqRdSize t m d q r X) :
    5*(Real.log t)^10 ≤ X^2 := by
  have hh : 5*(Real.log t)^5 ≤ X := by
    linarith only [h.growth,pow_le_pow_right₀ h.logOne (by decide : 5 ≤ 6),
      one_le_pow₀ (n := 5) h.logOne]
  have hl := zero_lt_one.trans_le h.logOne
  have he := pow_le_pow_left₀ (by positivity) hh 2
  linarith only [he,one_le_pow₀ (n := 10) h.logOne]

set_option maxRecDepth 16384 in
theorem SqRdSize.tag_flat (h : SqRdSize t m d q r X) (hΛ : 1 ≤ Λ)
    (hs : q*s^2 = (d:ℝ)) (hc : (d:ℝ) ≤ c) :
    s^2*(5/2*(Real.log t)^10) ≤ Λ*c*(1/X^120)^2 := by
  have hx := zero_lt_one.trans_le h.rootOne
  have hh : (d:ℝ) ≤ Λ*c := hc.trans
    (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hc) hΛ)
  apply le_of_mul_le_mul_right _ (show 0 < X^240 by positivity)
  have he : (1/X^120)^2*X^240 = 1 := by field_simp
  rw [mul_assoc (Λ*c),he,mul_one]
  calc
    _ ≤ s^2*X^2*X^240 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [h.tag_power,sq_nonneg X]) (sq_nonneg _)) (by positivity)
    _ = X^242*s^2 := by ring
    _ ≤ X^600*s^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.rootOne (by decide)) (sq_nonneg _)
    _ ≤ _ := by rwa [h.root,hs]

theorem SqRdSize.tag_scale (h : SqRdSize t m d q r X) (hΛ : 1 ≤ Λ)
    (hq : q^2 ≤ d) (hd : (d:ℝ) ≤ μ) :
    5*(Real.log t)^10 ≤ Λ*μ*(1/X^450)^2 := by
  have hx := zero_lt_one.trans_le h.rootOne
  have he : (q:ℝ)^2 ≤ d := by exact_mod_cast hq
  have hh := he.trans (hd.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hd) hΛ))
  have hi : X^902 ≤ Λ*μ := by
    refine le_trans (pow_le_pow_right₀ h.rootOne (by decide : 902 ≤ 600*2)) ?_
    rwa [pow_mul,h.root]
  apply h.tag_power.trans
  calc
    _ = X^902*(1/X^450)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (sq_nonneg _)

theorem SqRdLimits.tag_cross (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I)
    (hs : q*s^2 = (d:ℝ)) (hc : (d:ℝ) ≤ c) (hq : q^2 ≤ d)
    (hd : (d:ℝ) ≤ μ) (hm : (m:ℝ) ≤ μ) (hM : μ ≤ 2*c*M) (hP : 40*P ≤ A) :
    SqTgCrossBudget s M (1/X^120) (1/X^450) (1/60) μ P c Λ
      ((Real.log t)^10) (A*d/(Λ*m)) d := by
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hp := h.size.main.trans_le hd
  have hΛ := zero_lt_one.trans_le h.gain
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have ha := zero_lt_one.trans_le h.slope
  refine ⟨h.size.main.trans_le hc,hΛ,hp,by positivity,by positivity,hM,
    h.size.tag_flat h.gain hs hc,h.size.tag_scale h.gain hq hd,by norm_num,?_⟩
  have hh : 5*P ≤ A := by linarith
  calc
    _ ≤ A*d/(Λ*μ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ ≤ _ := by gcongr

end



section
open Finset
variable {ι T A : Type*} [Fintype A] [Fintype T]
  {t Q B : ℕ} {Y c : ℝ} {S : Finset ι}
  {r : A → ℝ} {z : ι → ℤ} {x : ι → T → SqMdDraw A B}

theorem SqRd_scalar_dot (x : T → SqMdDraw A B) (hr : ∀ j, |r j| ≤ 1) (hB : B ≤ Fintype.card T)
    (Q : ℕ) :
    |SqAnDot (SqAnWord x) ((Q:ℝ) • r)| ≤ (Fintype.card T:ℝ)^2*Q := by
  rw [← Real.norm_eq_abs]
  have hh : ∀ j, ‖((Q:ℝ) • r) j‖ ≤ Q := fun j =>
    (Real.norm_eq_abs _).trans_le (SqRd_scaled_bound hr Q j)
  refine (SqAnDot_norm _ _ hh).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [pow_two]
  exact (SqAnWord_length x).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (by positivity))

theorem SqRd_scalar_word (x : ι → T → SqMdDraw A B) (hr : ∀ j, |r j| ≤ 1)
    (hB : B ≤ Fintype.card T) (hQ : (Fintype.card T:ℝ)^2*Q ≤ Y)
    (hz : ∀ i ∈ S, |(z i:ℝ)| ≤ 2*Y) :
    ∀ i ∈ S, |(z i:ℝ)+SqAnDot (SqAnWord (x i)) ((Q:ℝ) • r)| ≤ 3*Y := by
  intro i hi
  exact (abs_add_le _ _).trans (by linarith only [hz i hi,hQ,SqRd_scalar_dot (x i) hr hB Q])

omit [Fintype A] in
theorem SqRd_scalar_ratio {m : ℕ} (ht : 100 ≤ (t:ℝ)) (hS : m ≤ t^2)
    (hc : 1 ≤ c) : (m:ℝ)*(1/(t:ℝ)^2)^2 ≤ c/50 := by
  have ht' : 0 < (t:ℝ) := by linarith
  have hm : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hS
  calc
    _ ≤ (t:ℝ)^2*(1/(t:ℝ)^2)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = 1/(t:ℝ)^2 := by field_simp
    _ ≤ 1/50 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    _ ≤ _ := by gcongr

theorem SqRd_scalar_error (x : ι → T → SqMdDraw A B)
    (ht : 100 ≤ (t:ℝ)) (hS : S.card ≤ t^2) (hc : 1 ≤ c)
    (hr : ∀ j, |r j| ≤ 1) (hB : B ≤ Fintype.card T)
    (hY : 0 < Y) (hQ : (Fintype.card T:ℝ)^2*Q*t^2 ≤ Y) :
    SqTgEnergy S (fun i => SqAnDot (SqAnWord (x i)) ((Q:ℝ) • r) / Y) ≤ c/50 := by
  refine SqTgModel_offset_bound ?_ (SqRd_scalar_ratio ht hS hc)
  intro i _
  have ht' : 0 < (t:ℝ) := by linarith
  rw [abs_div,abs_of_pos hY,div_le_div_iff₀ hY (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (SqRd_scalar_dot (x i) hr hB Q) (sq_nonneg _)).trans hQ

end





section
open Finset
variable {ι : Type*} {V : Submodule ℝ (ι → ℝ)}
    {n m : ι → ℤ} {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} {N : ℕ}

theorem SqRd_cell_subset (h : SqCvSame V n m) : SqCvCell V n ⊆ SqCvCell V m := by
  intro y hy
  refine ⟨?_,hy.2⟩
  convert V.sub_mem hy.1 h using 1
  funext i
  simp only [Pi.sub_apply]
  ring

theorem SqRd_cell_congr (h : SqCvSame V n m) : SqCvCell V n = SqCvCell V m :=
  Set.Subset.antisymm (SqRd_cell_subset h) (SqRd_cell_subset (SqRdSame_symm h))

theorem SqRd_cell_meet {y : ι → ℝ} (hn : y ∈ SqCvCell V n) (hm : y ∈ SqCvCell V m) :
    SqCvSame V n m := by
  unfold SqCvSame
  convert V.sub_mem hn.1 hm.1 using 1
  ext i
  simp

def SqRdNoncentral (V : Submodule ℝ (ι → ℝ)) : Set (Set (ι → ℝ)) :=
  {C | C.Nonempty ∧ ∃ n, SqCvCell V n = C ∧ ¬ SqCvSame V n 0}

theorem SqRdFamily.inj (h : SqRdFamily V S x) :
    Set.InjOn (SqCvCell V) (↑S) := by
  intro n hn m hm he
  have hx := (h n hn).1
  exact (h n hn).2.2 m hm (SqRd_cell_meet hx (he ▸ hx))

theorem SqRd_cells_choose {T : Finset (Set (ι → ℝ))} (ht : (↑T : Set _) ⊆ SqRdNoncentral V) :
    ∃ S x, SqRdFamily V S x ∧ SqCvCell V '' (S : Set (ι → ℤ)) = ↑T ∧ S.card = T.card := by
  classical
  choose! f hf hn using fun C (hC : C ∈ T) => (ht hC).2
  let S := T.image f
  have h (n : ι → ℤ) (hn' : n ∈ S) :
      (SqCvCell V n).Nonempty ∧ ¬ SqCvSame V n 0 := by
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hn'
    exact ⟨by rw [hf C hC]; exact (ht hC).1,hn C hC⟩
  choose! x hx using fun n hn' => (h n hn').1
  refine ⟨S,x,fun n h₁ => ⟨hx n h₁,(h n h₁).2,?_⟩,?_,?_⟩
  · intro m h₂ he
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h₁
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h₂
    exact congrArg f ((hf C hC).symm.trans ((SqRd_cell_congr he).trans (hf D hD)))
  · ext C
    constructor
    · rintro ⟨n,hn',rfl⟩
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hn'
      rw [hf D hD]
      exact hD
    · exact fun hC => ⟨f C,mem_image_of_mem f hC,hf C hC⟩
  · refine card_image_of_injOn ?_
    intro C hC D hD he
    rw [← hf C hC,← hf D hD,he]

theorem SqRdGlobal.finite (h : SqRdGlobal V N) :
    (SqRdNoncentral V).Finite ∧ (SqRdNoncentral V).ncard ≤ N := by
  have hb (T : Finset (Set (ι → ℝ))) (ht : (↑T : Set _) ⊆ SqRdNoncentral V) : T.card ≤ N := by
    obtain ⟨_,_,hf,_,he⟩ := SqRd_cells_choose ht
    exact he ▸ h _ _ hf
  have hf : (SqRdNoncentral V).Finite := by
    by_contra hi
    obtain ⟨T,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hi (N+1)
    exact Nat.not_succ_le_self _ (hc ▸ hb T ht)
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hb _ (by rw [hf.coe_toFinset])

theorem SqRdGlobal.all_closed (h : SqRdGlobal V N) :
    let D := {C : Set (ι → ℝ) | C.Nonempty ∧ ∃ n, SqCvCell V n = C}
    D.Finite ∧ D.ncard ≤ N+1 := by
  classical
  have he : {C : Set (ι → ℝ) | C.Nonempty ∧ ∃ n, SqCvCell V n = C} =
      insert (SqCvCell V 0) (SqRdNoncentral V) := by
    ext C
    constructor
    · rintro ⟨hc,n,rfl⟩
      by_cases hn : SqCvSame V n 0
      · exact Or.inl (SqRd_cell_congr hn)
      exact Or.inr ⟨hc,n,rfl,hn⟩
    · rintro (rfl | ⟨hc,n,rfl,_⟩)
      · exact ⟨⟨0,by simp [SqCvCell]; exact V.zero_mem⟩,0,rfl⟩
      · exact ⟨hc,n,rfl⟩
  dsimp only
  rw [he]
  exact ⟨h.finite.1.insert _,(Set.ncard_insert_le _ _).trans (Nat.add_le_add_right h.finite.2 1)⟩

theorem SqRdGlobal.exhaust (h : SqRdGlobal V N) :
    ∃ S x, SqRdFamily V S x ∧ SqCvCell V '' (S : Set (ι → ℤ)) = SqRdNoncentral V ∧
      S.card ≤ N := by
  obtain ⟨hf,_⟩ := h.finite
  obtain ⟨S,x,hx,he,_⟩ := SqRd_cells_choose (V := V) (T := hf.toFinset)
    (by rw [hf.coe_toFinset])
  exact ⟨S,x,hx,he.trans hf.coe_toFinset,h _ _ hx⟩

theorem SqRd_exhaust_cover (h : SqCvCell V '' (S : Set (ι → ℤ)) = SqRdNoncentral V) :
    SqCvCover V S := by
  rintro n ⟨y,hy,hz⟩
  by_cases hn : SqCvSame V n 0
  · exact .inl hn
  have he : (fun i => y i - (n i:ℝ)) ∈ SqCvCell V n :=
    ⟨by simpa using hy,fun i => (hz i).le⟩
  have hc : SqCvCell V n ∈ SqRdNoncentral V := ⟨⟨_,he⟩,n,rfl,hn⟩
  rw [← h] at hc
  obtain ⟨m,hm,hm'⟩ := hc
  exact .inr ⟨m,hm,SqRd_cell_meet he (by rw [hm']; exact he)⟩

end




section
open Finset
variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
    {Λ u L A P : ℝ} {a U N : ℕ}

theorem SqRd_shifted_weight {r e b : ℝ} (hb : 0 < b) (hr : 1 ≤ r)
    (he : 2*r ≤ Real.exp (e/2)) (hg : 2*b ≤ Real.exp (e/2)) :
    Real.exp (-e) ≤ 1/(b+(r-1)) - 1/(b+r) := by
  have hr0 : 0 < r := by linarith
  have hx : 0 < b+(r-1) := by linarith
  have hh : (b+(r-1))*(b+r) ≤ Real.exp e := by
    have hu : b+r ≤ Real.exp (e/2) := by linarith
    have hv : b+(r-1) ≤ Real.exp (e/2) := by linarith
    rw [show e = (e/2)+(e/2) by ring,Real.exp_add]
    exact mul_le_mul hv hu (by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg,← one_div,
    show 1/(b+(r-1)) - 1/(b+r) = 1/((b+(r-1))*(b+r)) by field_simp; ring]
  exact one_div_le_one_div_of_le (by positivity) hh

theorem SqRd_shifted_sum {α : Type*} (p : α → ℝ) (s : Finset α) {b : ℝ} (hb : 0 < b)
    (hg : ∀ i ∈ s, 2*b ≤ Real.exp (p i/2))
    (h : ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, p j ≤ p i) →
      2 * (t.card : ℝ) ≤ Real.exp (p i / 2)) :
    ∑ i ∈ s, Real.exp (-p i) ≤ 1/b - 1/(b+s.card) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i,hi,hm⟩ := exists_max_image s p hs
    have hr : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    have hw := SqRd_shifted_weight hb hr (h s (Subset.refl _) i hi hm) (hg i hi)
    have ht := ih _ (erase_ssubset hi) (fun j hj => hg j (erase_subset _ _ hj))
      (fun t hts => h t (hts.trans (erase_subset _ _)))
    rw [← add_sum_erase _ _ hi]
    have hc : ((s.erase i).card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one hi
    rw [sub_eq_iff_eq_add.mpr hc.symm] at hw
    linarith only [hw,ht]

theorem SqRdLow.gap (h : SqRdLow V Λ u L A U) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (hc : (1+P)*A ≤ (a:ℝ)/2) (hl : P ≤ a*L/2)
    {n : ι → ℤ} {y : ι → ℝ} (hy : y ∈ SqCvCell V n) (hn : ¬ SqCvSame V n 0) :
    P ≤ (a:ℝ)*SqRdEnergy Λ u y/2 := by
  classical
  by_cases he : SqRdEnergy Λ u y ≤ L
  · have hf : SqRdFamily V {n} (fun _ => y) := by
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨hy,hn,fun _ hj _ => (mem_singleton.mp hj).symm⟩
    have hh := (h.count ha hf (singleton_nonempty _) (fun _ _ => le_rfl) he).1
    have hpos : 0 ≤ SqRdEnergy Λ u y := by
      by_contra! hneg
      exact absurd hh (not_le.mpr ((mul_nonpos_of_nonneg_of_nonpos ha hneg.le).trans_lt zero_lt_one))
    linarith only [mul_le_mul_of_nonneg_right hc hpos,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+P)]
  have he' := le_of_not_ge he
  exact hl.trans (by gcongr)

theorem SqRdCounts.decay (hc : SqRdCounts V Λ u a) (ha : 0 < (a:ℝ))
    {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} (hf : SqRdFamily V S x)
    (hg : ∀ n ∈ S, P ≤ (a:ℝ)*SqRdEnergy Λ u (x n)/2) :
    ∑ n ∈ S, Real.exp (-(a:ℝ)*SqRdEnergy Λ u (x n)) < 2/Real.exp P := by
  let b := Real.exp P/2
  have hb : 0 < b := by unfold b; positivity
  have hh := SqRd_shifted_sum (fun n => (a:ℝ)*SqRdEnergy Λ u (x n)) S hb
    (fun n hn => (by unfold b; linarith only [Real.exp_le_exp.mpr (hg n hn)])) (by
      intro T hT n hn hm
      exact hc _ _ (hf.mono hT) ⟨n,hn⟩ _ fun i hi => le_of_mul_le_mul_left (hm i hi) ha)
  simp only [neg_mul]
  have he : 1/b = 2/Real.exp P := by unfold b; field_simp
  exact hh.trans_lt ((sub_lt_self _ (by positivity)).trans_eq he)

end




section
open Finset
variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
    {t m d q r Q B a N : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

structure SqRdMinima (V : Submodule ℝ (ι → ℝ)) (Λ u : ℝ) (a t : ℕ)
    (S : Finset (ι → ℤ)) (x : (ι → ℤ) → ι → ℝ) : Prop where
  family : SqRdFamily V S x
  exactCells : SqCvCell V '' (S : Set (ι → ℤ)) = SqRdNoncentral V
  minimum : ∀ n ∈ S, ∀ z ∈ SqCvCell V n, SqRdEnergy Λ u (x n) ≤ SqRdEnergy Λ u z
  gap : ∀ n ∈ S, 6*Real.log t ≤ (a:ℝ)*SqRdEnergy Λ u (x n)/2
  weight : ∑ n ∈ S, Real.exp (-(a:ℝ)*SqRdEnergy Λ u (x n)) < 2/(t:ℝ)^6

theorem SqRdMinima.test {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ}
    (h : SqRdMinima V Λ u a t S x) (ht : 2 ≤ (t:ℝ)) :
    SqCvTest V Λ u a S (fun n => SqRdEnergy Λ u (x n)) := by
  refine ⟨SqRd_exhaust_cover h.exactCells,h.minimum,h.weight.trans_le ?_⟩
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 6
  rw [div_le_one (by have := zero_lt_two.trans_le ht; positivity)]
  exact le_trans (by norm_num) hp

omit [Fintype ι] in
theorem SqRdLimits.log_price (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    6*Real.log t ≤ a*(Real.log t)^10/2 := by
  have hp := h.size.logOne
  have hh : Real.log t ≤ (Real.log t)^10 := by
    simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 10)
  linarith only [mul_le_mul_of_nonneg_right h.amp (show 0 ≤ (Real.log t)^10 by positivity),hh,
    zero_le_one.trans hp]

theorem SqRdLimits.minima (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I)
    (hg : SqRdGlobal V N) (hc : SqRdCounts V Λ u a)
    (hl : SqRdLow V Λ u ((Real.log t)^10) (A*d/(Λ*m)) (t^2)) :
    ∃ S x, S.card ≤ N ∧ SqRdMinima V Λ u a t S x := by
  obtain ⟨S,y,hy,he,hn⟩ := hg.exhaust
  obtain ⟨x,hx,hmin⟩ := hy.minimize Λ u
  have hh : 0 ≤ 6*Real.log t := by linarith [h.size.log]
  have hgap (n : ι → ℤ) (hn : n ∈ S) :
      6*Real.log t ≤ (a:ℝ)*SqRdEnergy Λ u (x n)/2 :=
    hl.gap h.ready.valid.slope hh h.rates.1 h.log_price (hx n hn).1 (hx n hn).2.1
  have hd := hc.decay (by linarith only [h.amp]) hx hgap
  have hp := SqRd_exp_pow h.size.time 6
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at hp
  rw [hp] at hd
  exact ⟨S,x,hn,hx,he,hmin,hgap,hd⟩

end




section
open Finset
variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
    {t m d q r Q B a N : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

def SqRdAllCells (V : Submodule ℝ (ι → ℝ)) : Set (Set (ι → ℝ)) :=
  {C | C.Nonempty ∧ ∃ n, SqCvCell V n = C}

structure SqRdCellBounds (V : Submodule ℝ (ι → ℝ)) (Λ u : ℝ) (a t : ℕ) : Prop where
  counts : SqRdCounts V Λ u a
  finite : (SqRdAllCells V).Finite
  total : ((SqRdAllCells V).ncard:ℝ) ≤ Real.exp (4*Fintype.card ι)
  minima : ∃ S x, SqRdMinima V Λ u a t S x

omit [Fintype ι] in
theorem SqRdLimits.capacity (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    2*(SqRdCapacity (SqRdSchedule t m d q X Λ ε A G) (SqRdCosts t q Y) m d r:ℝ) ≤
      Real.exp (4*m) := by
  have hh : r*(220*Real.log t)+d*(3*Real.log q)+Real.log (1000*Y)+m ≤
      ((8:ℕ):ℝ)*m/2 := by
    norm_num
    linarith only [h.scalarLog,h.tagLog,h.gridLog]
  have he := SqRd_global_price (a := 8) h.priced.tagLog h.priced.gridLog h.priced.scalarLog hh
  norm_num only [Nat.cast_ofNat] at he
  exact he.trans_eq (by congr 1; ring)

theorem SqRdLimits.cell_bounds (h : SqRdLimits t (Fintype.card ι) d q r Q B a
      X Y Λ u ε A G F D δ I)
    (hg : SqRdGlobal V (SqRdCapacity (SqRdSchedule t (Fintype.card ι) d q X Λ ε A G)
      (SqRdCosts t q Y) (Fintype.card ι) d r))
    (hc : SqRdCounts V Λ u a)
    (hl : SqRdLow V Λ u ((Real.log t)^10) (A*d/(Λ*Fintype.card ι)) (t^2)) :
    SqRdCellBounds V Λ u a t := by
  obtain ⟨S,x,_,hx⟩ := h.minima hg hc hl
  obtain ⟨hf,hn⟩ := hg.all_closed
  refine ⟨hc,hf,?_,S,x,hx⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_add,Nat.cast_one] at hcard
  have hm : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast h.size.mass
  refine hcard.trans ?_
  linarith only [h.capacity,hm,Real.add_one_le_exp (4*(Fintype.card ι:ℝ))]

theorem SqRdCellBounds.test (h : SqRdCellBounds V Λ u a t) (ht : 2 ≤ (t:ℝ)) :
    ∃ S E, SqCvTest V Λ u a S E := by
  obtain ⟨S,x,hx⟩ := h.minima
  exact ⟨S,_,hx.test ht⟩

end




section
open Finset
variable {ι Γ E A T π : Type*} [AddCommGroup Γ] [Fintype A] [Nonempty A] [Fintype T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : π → A → ℤ} {n : π → ℤ} {Q N B a t : ℕ} {r : A → ℝ}
    {v : A → Γ} {e g : Γ} {z : ι → ℤ} {x : ι → T → SqMdDraw A B}
    {U : E →ₗ[ℝ] (Γ →+ ℝ)} {σ L H : ℝ} {S : Finset ι}
    {tags : Fin N → ι → ℤ} {y : Fin N → E}
    {X Y Λ u ε C G F D δ I : ℝ}

set_option maxRecDepth 16384 in
theorem SqRd_group_bounds
    (h : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I)
    (hi : SqRdInputs (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G)
      (SqRdCosts t (Fintype.card T) Y)
      (SqRdTests t (Fintype.card A) (Fintype.card T) B X D δ I F G) Λ R n Q r
      (fun i : ↥S => x i) (fun i : ↥S => z i))
    (hr : SqAnRelations R n Q v e) (hd : SqAnDual R ((Q:ℝ) • r) v e g U σ L)
    (ht : SqTgResidual U (SqRdBaseRows v e g x z) S tags y H)
    (hm : (N:ℝ)*Real.sqrt H*(1/(t:ℝ)^220) ≤ 1/(t:ℝ)^150)
    (hl : SqRdLow (SqTgSpace (SqTgAdj U y) (SqTgRows (SqRdBaseRows v e g x z) tags) S)
      Λ u ((Real.log t)^10) (C*Fintype.card A/(Λ*S.card)) (t^2)) :
    SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj U y) ∧
      SqRdCellBounds (SqCvGroupSpace (SqRdTaggedRows v e g x z tags S)) Λ u a t := by
  let p := SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G
  let b := SqRdCosts t (Fintype.card T) Y
  let c := SqRdTests t (Fintype.card A) (Fintype.card T) B X D δ I F G
  have hf := SqRd_full_tags (SqRd_full hr hi.phase hd (SqRdWords x) z S) tags y
  have hb := SqRdBase.of_dual hr hi.phase hd (SqRdWords x) z S
  have he := SqTgDMap_shear U (SqRdBaseRows v e g x z) S tags y
  have hmesh := SqTgDMap_mesh ht h.ready.valid.tagStep.le hm
  have h' : SqRdReady p b c Λ u (Fintype.card ↥S) (Fintype.card A) (Fintype.card T)
      (Fintype.card (Fin N)) Q B a := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h.ready
  obtain ⟨hg,hc⟩ := SqRd_cell_counts h' hi hb he hmesh hl
  have h₀ : SqRdLimits t (Fintype.card ↥S) (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I := by rwa [Fintype.card_coe]
  refine ⟨hf,?_⟩
  rw [← hf.space (V := SqTgSpace (SqTgAdj U y) (SqTgRows (SqRdBaseRows v e g x z) tags) S)
    (fun _ => SqTgSpace_iff)]
  refine h₀.cell_bounds ?_ hc ?_
  · rw [Fintype.card_coe]
    rwa [Fintype.card_coe,Fintype.card_fin] at hg
  · rwa [Fintype.card_coe]

end




section
open Finset

universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A Z π : Type*} [Fintype ι] [Fintype T] [Fintype A] [Nonempty A]
  [Fintype Z] [AddCommGroup Γ]
  {t n N B Q a l j k f : ℕ} {S U : Finset ι} {O : ι → Z → ℝ}
  {X Y Λ u ε C G F D δ I s M μ P : ℝ} {x : ι → T → SqMdDraw A B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : ι → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
  {p : SqTgParams} {q : SqTgPlan} {y : Fin N → SqAnSpace R} {tags : Fin N → ι → ℤ}

omit [Fintype ι] in
theorem SqRd_chosen_low
    (h : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I)
    (hs : Fintype.card T*s^2 = (Fintype.card A:ℝ))
    (hcut : (Fintype.card A:ℝ) ≤ p.cutoff) (hq : Fintype.card T ^ 2 ≤ Fintype.card A)
    (hd : (Fintype.card A:ℝ) ≤ μ) (hm : (S.card:ℝ) ≤ μ) (hM : μ ≤ 2*p.cutoff*M)
    (hP : 40*P ≤ C) (hU : U.card ≤ t^2)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      s M (1/X^120) (1/X^450) (1/60) μ P U)
    (hoff : SqTgOffsets O U z Y) (hz : ∀ i ∈ U, |(z i:ℝ)| ≤ 2*Y)
    (hQ : (Fintype.card T:ℝ)^2*Q*t^2 ≤ Y) (hb : ∀ j, |r j| ≤ 1)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W (s/B) Y)
    (hvalid : SqTgValid p q) (hl : SqTgLowBudget p q ((Real.log t)^10) Λ u)
    (hi : SqTgInputs p W (SqRdBaseRows v e g x z) U)
    (ht : SqTgChosen p q W (SqRdBaseRows v e g x z) U S tags y) :
    SqRdLow (SqTgSpace (SqTgAdj W y) (SqTgRows (SqRdBaseRows v e g x z) tags) S)
      Λ u ((Real.log t)^10) (C*Fintype.card A/(Λ*S.card)) (t^2) := by
  have hc : 1 ≤ p.cutoff := le_trans (by exact_mod_cast Fintype.card_pos (α := A)) hcut
  have hY := zero_lt_one.trans_le h.scalar
  have he := SqRd_scalar_error x h.size.large hU hc hb h.rangeUpper hY hQ
  have hrow := SqRd_scalar_word x hb h.rangeUpper h.scalarRatio hz
  have hcross := h.tag_cross hs hcut hq hd hm hM hP
  exact SqTgChosen_model_low hw (Nat.cast_pos.mpr h.ready.scale) hY hvalid hi ht hl hcross hp
    hoff hrow he h.cut h.size.jump

variable [DecidableEq ι] [IsAddTorsionFree Γ]

theorem SqRd_chosen_bounds
    (h : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I)
    (hcurve : SqRdCurve.{uι,uΓ} Λ u a) (ho : SqRdObserved t n l X δ I x)
    (hf : 2*SqRdFlatK ≤ F) (hg : 10*SqRdFlatK ≤ G) (hD : D*SqRdK ≤ X)
    (hs : Fintype.card T*s^2 = (Fintype.card A:ℝ))
    (hcut : (Fintype.card A:ℝ) ≤ p.cutoff) (hq : Fintype.card T ^ 2 ≤ Fintype.card A)
    (hd : (Fintype.card A:ℝ) ≤ μ) (hm : (S.card:ℝ) ≤ μ) (hM : μ ≤ 2*p.cutoff*M)
    (hM' : D*SqRdK ≤ 40*M) (hm' : (S.card:ℝ)/2 + 2*(Fintype.card A:ℝ)*M ≤ μ)
    (hP : 40*P ≤ C) (hU : U.card ≤ t^2)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      s M (1/X^120) (1/X^450) (1/60) μ P U)
    (hoff : SqTgOffsets O U z Y) (hz : ∀ i ∈ U, |(z i:ℝ)| ≤ 2*Y)
    (hQ : (Fintype.card T:ℝ)^2*Q*t^2 ≤ Y) (hb : ∀ j, |r j| ≤ 1)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W (s/B) Y)
    (hscale : SqTgScaleInput p t j k f)
    (hl : SqTgLowBudget p (SqTgSchedule p t j k f) ((Real.log t)^10) Λ u)
    (hi : SqTgInputs p W (SqRdBaseRows v e g x z) U)
    (ht : SqTgChosen p (SqTgSchedule p t j k f) W (SqRdBaseRows v e g x z) U S tags y)
    (hn : n ≤ S.card) (hbudget : p.budget ≤ l)
    (hr : ∀ j, SqAnDot (R j) r = (b j : ℝ)) (hrel : SqAnRelations R b Q v e)
    (hwidth : ∀ j, SqAnLength (R j) ≤ (Fintype.card T:ℝ)^2)
    (hrob : SqAnRobust R ⌊(Fintype.card A:ℝ)/X^150⌋₊ D)
    (ha : SqRdAnglesOn (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G)
      R b Q r (SqRdWords x) z S B) :
    SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z tags S) a ∧
      SqRdCellBounds (SqCvGroupSpace (SqRdTaggedRows v e g x z tags S)) Λ u a t := by
  have hv := SqTgSchedule_valid hscale
  have hthin := SqTgThin_mono ht.thin (hv.total.trans hbudget)
  have he : (U \ S).card ≤ l := by
    rw [card_sdiff_of_subset hthin.1]
    exact Nat.sub_le_iff_le_add'.mpr hthin.2
  have hr' := ho.inputs h hf hg hD hs hM' hP hm' hp hthin.1 hn he hr hb hwidth
    (fun i hi => hz i (hthin.1 hi)) hrob ha
  have hl' := SqRd_chosen_low h hs hcut hq hd hm hM hP hU hp hoff hz hQ hb hw hv hl hi ht
  have htime := h.size.time
  have hmesh := (SqTgScale_mesh hscale ht.few.le).trans (one_div_le_one_div_of_le
    (by positivity : 0 < (t:ℝ)^150) (pow_le_pow_right₀ h.size.one (by decide)))
  have hb' : (B:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.ready.scale).ne'
  have hy := zero_lt_one.trans_le h.scalar
  have hs' : s ≠ 0 := by
    intro heq
    have := h.size.main
    rw [heq,pow_two,zero_mul,mul_zero] at hs
    linarith
  have hd' := SqAnModel_dual hw (div_ne_zero hs' hb') hy.ne'
  obtain ⟨hfull,hbounds⟩ := SqRd_group_bounds h hr' hrel hd' ht.residual hmesh hl'
  obtain ⟨J,E,hj⟩ := hbounds.test (by linarith only [h.size.large])
  exact ⟨hfull,hcurve _ J E hj,hbounds⟩

theorem SqRd_chosen
    (h : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      X Y Λ u ε C G F D δ I)
    (hcurve : SqRdCurve.{uι,uΓ} Λ u a) (ho : SqRdObserved t n l X δ I x)
    (hf : 2*SqRdFlatK ≤ F) (hg : 10*SqRdFlatK ≤ G) (hD : D*SqRdK ≤ X)
    (hs : Fintype.card T*s^2 = (Fintype.card A:ℝ))
    (hcut : (Fintype.card A:ℝ) ≤ p.cutoff) (hq : Fintype.card T ^ 2 ≤ Fintype.card A)
    (hd : (Fintype.card A:ℝ) ≤ μ) (hm : (S.card:ℝ) ≤ μ) (hM : μ ≤ 2*p.cutoff*M)
    (hM' : D*SqRdK ≤ 40*M) (hm' : (S.card:ℝ)/2 + 2*(Fintype.card A:ℝ)*M ≤ μ)
    (hP : 40*P ≤ C) (hU : U.card ≤ t^2)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      s M (1/X^120) (1/X^450) (1/60) μ P U)
    (hoff : SqTgOffsets O U z Y) (hz : ∀ i ∈ U, |(z i:ℝ)| ≤ 2*Y)
    (hQ : (Fintype.card T:ℝ)^2*Q*t^2 ≤ Y) (hb : ∀ j, |r j| ≤ 1)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W (s/B) Y)
    (hscale : SqTgScaleInput p t j k f)
    (hl : SqTgLowBudget p (SqTgSchedule p t j k f) ((Real.log t)^10) Λ u)
    (hi : SqTgInputs p W (SqRdBaseRows v e g x z) U)
    (ht : SqTgChosen p (SqTgSchedule p t j k f) W (SqRdBaseRows v e g x z) U S tags y)
    (hn : n ≤ S.card) (hbudget : p.budget ≤ l)
    (hr : ∀ j, SqAnDot (R j) r = (b j : ℝ)) (hrel : SqAnRelations R b Q v e)
    (hwidth : ∀ j, SqAnLength (R j) ≤ (Fintype.card T:ℝ)^2)
    (hrob : SqAnRobust R ⌊(Fintype.card A:ℝ)/X^150⌋₊ D)
    (ha : SqRdAnglesOn (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T) X Λ ε C G)
      R b Q r (SqRdWords x) z S B) :
    SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z tags S) a := by
  obtain ⟨hfull,hround,_⟩ := SqRd_chosen_bounds h hcurve ho hf hg hD hs hcut hq hd hm hM
    hM' hm' hP hU hp hoff hz hQ hb hw hscale hl hi ht hn hbudget hr hrel hwidth hrob ha
  exact ⟨hfull,hround⟩

end





section
open Finset
open scoped Classical BigOperators

section



structure SqPrSample where
  v : ℝ
  a : ℝ
  e : ℝ
  bins : ℕ
  R : ℝ
  C : ℝ
  repeats : ℕ
  r : ℕ

structure SqPrSampling (p : SqPrPlan) (l : SqPrSample) (d q N : ℕ) : Prop where
  scale : 0 < p.s
  normal : q * p.s^2 = (d:ℝ)
  h : 1 ≤ p.h
  k : p.k = Real.exp l.v
  v : 2 ≤ l.v
  limit : (q:ℝ) ≤ Real.exp (10*l.v)
  positions : (N:ℝ) ≤ Real.exp (p.h*l.v/8)
  a : 0 < l.a
  e : 0 < l.e
  cut : p.h * p.U ≤ l.e
  rare : p.k * q * p.E ≤ l.e * d * l.a
  bins : p.U < SqPrDya l.a l.bins
  error : q * l.a + l.bins * (2 * l.e) ≤ p.δ/2
  K : 10000000 ≤ p.K
  flat : p.L * p.r ≤ 100
  radius : 0 < l.R
  length : q * p.H ≤ l.R^2
  grid : 2*(1+l.R) ≤ Real.exp (l.C-1)
  list : (N:ℝ) ≤ Real.exp (p.L/8)
  entropy : d * l.C ≤ p.n/16
  few : 6 * (l.r:ℝ) * (l.r * (2 * (l.repeats:ℝ)))^2 ≤ q

noncomputable def SqPrFailure (p : SqPrPlan) (l : SqPrSample) (d q N : ℕ) : ℝ :=
  d * (N:ℝ) * Real.exp (-(p.h*l.v/8)) +
  (N:ℝ)^2 * (((2:ℝ)*q)^2 / d)^l.repeats +
  (N + (1:ℝ)) * Real.exp (-(p.L * (p.n:ℝ))/16)

variable {W A D Ω X : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype Ω] [Nonempty Ω]

def SqPrSplit (W D A Ω : Type*) :
    (W → D → A × Ω) ≃ ((W → D → A) × (W → D → Ω)) where
  toFun g := (SqPrLetters g,fun w j => (g w j).2)
  invFun v w j := (v.1 w j,v.2 w j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma SqPrProb_letters (P : (W → D → A) → Prop) :
    SqPrProb (fun g : W → D → A × Ω => P (SqPrLetters g)) = SqPrProb P := by
  let f (z : (W → D → A) × (W → D → Ω)) := if P z.1 then (1:ℝ) else 0
  trans 𝔼 z, f z
  · exact Fintype.expect_equiv (SqPrSplit W D A Ω) _ _ fun _ => rfl
  rw [SqPrExpect_pair]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [f,hx]

omit [Fintype A] [Fintype D] [DecidableEq D] in


lemma SqPrProb_extra [Fintype X] (P : (W → X) → Prop) :
    SqPrProb (fun x : W → X × Ω => P (fun w => (x w).1)) = SqPrProb P := by
  let f (z : (W → X) × (W → Ω)) := if P z.1 then (1:ℝ) else 0
  let e : (W → X × Ω) ≃ ((W → X) × (W → Ω)) :=
    ⟨fun x => (fun w => (x w).1,fun w => (x w).2),fun z w => (z.1 w,z.2 w),
      fun _ => rfl,fun _ => rfl⟩
  trans 𝔼 z, f z
  · exact Fintype.expect_equiv e _ _ fun _ => rfl
  rw [SqPrExpect_pair]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [f,hx]

variable {p : SqPrPlan} {l : SqPrSample}

def SqPrGood (p : SqPrPlan) (l : SqPrSample) (c : Ω → ℝ) (g : W → D → A × Ω) : Prop :=
  SqPrReady p (SqPrLetters g) (SqPrCoeffs c g) ∧
  SqPrLocal (SqPrLetters g) (SqPrCoeffs c g) l.r 2

omit [Fintype Ω] [Nonempty Ω] [DecidableEq D] in
lemma SqPrGood_of_events
    (h : SqPrSampling p l (Fintype.card A) (Fintype.card D) (Fintype.card W))
    {c : Ω → ℝ} (hc : ∀ x, |c x| ≤ 1) {g : W → D → A × Ω}
    (hi : SqPrInc (SqPrLetters g) p.h (Real.exp l.v) 64)
    (hf : SqPrFew (SqPrLetters g) l.repeats)
    (hu : SqPrU (SqPrLetters g) (SqPrCoeffs c g) p.s p.r p.K p.H p.n p.L) :
    SqPrGood p l c g := by
  rw [← h.k] at hi
  have hc' : ∀ w j, |SqPrCoeffs c g w j| ≤ 1 := fun _ _ => hc _
  refine ⟨⟨hc',hi,?_,hu⟩,SqPr_local_of_few hc' hf h.few⟩
  have hk : 0 ≤ p.k := h.k.symm ▸ (Real.exp_pos _).le
  have hs := SqPr_strong_of_inc hi hc' (zero_le_one.trans h.h) hk (by norm_num)
    h.a h.e h.cut h.rare h.bins h.error
  norm_num at hs
  exact hs

variable [Nonempty A] [Nonempty D] [DecidableEq A]

theorem SqPr_sampling_probability
    (h : SqPrSampling p l (Fintype.card A) (Fintype.card D) (Fintype.card W))
    {c : Ω → ℝ} (hc : ∀ x, |c x| ≤ 1) (hl : SqPrLaw c) :
    SqPrProb (fun g : W → D → A × Ω => ¬ SqPrGood p l c g) ≤
      SqPrFailure p l (Fintype.card A) (Fintype.card D) (Fintype.card W) := by
  let I (i : W → D → A) := ¬ SqPrInc i p.h (Real.exp l.v) 64
  let F (i : W → D → A) := ¬ SqPrFew i l.repeats
  let U (g : W → D → A × Ω) :=
    ¬ SqPrU (SqPrLetters g) (SqPrCoeffs c g) p.s p.r p.K p.H p.n p.L
  refine (SqPrProb_mono ?_).trans
    ((SqPrProb_or (fun g => I (SqPrLetters g) ∨ F (SqPrLetters g)) U).trans ?_)
  · intro g hg
    by_contra! h'
    exact hg (SqPrGood_of_events h hc (not_not.mp h'.1.1) (not_not.mp h'.1.2)
      (not_not.mp h'.2))
  rw [SqPrProb_letters (fun i => I i ∨ F i)]
  refine add_le_add ((SqPrProb_or I F).trans (add_le_add ?_ ?_)) ?_
  · exact SqPr_incidence_probability h.h h.v h.limit h.positions
  · exact SqPr_few_probability _
  · exact SqPr_uniform_probability hl h.scale h.normal h.K h.flat h.radius h.length
      h.grid h.list h.entropy


theorem SqPr_smooth_probability
    (h : SqPrSampling p l (Fintype.card A) (Fintype.card D) (Fintype.card W))
    {b : ℕ} (hb : 2 ≤ b) :
    SqPrProb (fun g : W → D → A × Fin b × Fin b => ¬ SqPrGood p l SqPrDifference g) ≤
      SqPrFailure p l (Fintype.card A) (Fintype.card D) (Fintype.card W) := by
  have : NeZero b := ⟨by omega⟩
  exact SqPr_sampling_probability h SqPrDifference_bound (SqPr_smooth_law hb)

theorem SqPr_smooth_exists
    (h : SqPrSampling p l (Fintype.card A) (Fintype.card D) (Fintype.card W))
    {b : ℕ} (hb : 2 ≤ b)
    (hc : SqPrFailure p l (Fintype.card A) (Fintype.card D) (Fintype.card W) < 1) :
    ∃ g : W → D → A × Fin b × Fin b, SqPrGood p l SqPrDifference g := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨g,hg⟩ := SqPrProb_exists ((SqPr_smooth_probability h hb).trans_lt hc)
  exact ⟨g,not_not.mp hg⟩

end
end





section
open Real

section

structure SqPrSizes where
  x : ℝ
  s : ℝ
  M : ℝ
  H : ℝ
  d : ℕ
  q : ℕ
  N : ℕ
  a : ℕ
  n : ℕ
  L : ℕ





structure SqPrSized (c : SqPrSizes) : Prop where
  large : 30 ≤ c.x
  norm : 0 < c.s
  draws : (c.q:ℝ) = exp (1000*c.x)
  scale : (c.q:ℝ)*c.s^2 = c.d
  mass : 0 ≤ c.M
  small : c.M ≤ exp c.x
  half : c.M ≤ c.H/2
  positive : 0 < c.H
  radius : c.H ≤ c.q
  minimum : (c.q:ℝ)^7 ≤ c.d
  maximum : (c.d:ℝ) ≤ exp (exp c.x)
  count : (c.N:ℝ) ≤ (c.d:ℝ)^3
  list : (c.N:ℝ) ≤ exp (c.L/8)
  length : 0 < c.L
  rank : (c.a:ℝ)+c.L ≤ exp c.x
  entropy : c.d * (1000*c.x+3) ≤ (c.n:ℝ)/16

noncomputable def SqPrSizes.plan (c : SqPrSizes) : SqPrPlan where
  s := c.s
  r := exp (-2*c.x)
  K := 10000000
  H := c.H
  t := c.s * exp (8*c.x)
  B := exp (-10*c.x)/c.s^2
  M := c.M
  η := exp (-c.x)
  n := c.n
  L := c.L
  R := c.a + c.L
  N := ⌊exp (6*c.x)⌋₊
  h := exp (100*c.x)
  k := exp (100*c.x)
  z := c.d * exp (-988*c.x)
  y := exp (160*c.x)
  u := exp (-200*c.x)
  ρ := exp (-750*c.x)
  δ := 1/60
  U := exp ((-1000/6)*c.x)
  E := c.s^2 * exp (-1400*c.x)
  F := exp (2*c.x)

noncomputable def SqPrSizes.sample (c : SqPrSizes) : SqPrSample where
  v := 100*c.x
  a := exp (-1002*c.x)
  e := exp (-40*c.x)
  bins := ⌊exp c.x⌋₊
  R := c.q
  C := 1000*c.x+3
  repeats := 10
  r := ⌊exp (100*c.x)⌋₊

lemma SqPrSized.base {x : ℝ} (h : 30 ≤ x) : 1000000000 ≤ exp x := by
  have he : (2:ℝ)^30 ≤ exp ((30:ℕ) * (1:ℝ)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  norm_num at he
  exact le_trans (by linarith only [he] : (1000000000:ℝ) ≤ exp 30) (exp_le_exp.mpr h)

variable {c : SqPrSizes}

lemma SqPrSized.x0 (h : SqPrSized c) : 0 < c.x := by linarith [h.large]

lemma SqPrSized.X (h : SqPrSized c) : 1000000000 ≤ exp c.x := SqPrSized.base h.large

lemma SqPrSized.q1 (h : SqPrSized c) : 1 ≤ (c.q:ℝ) := by
  rw [h.draws]
  exact one_le_exp (by linarith [h.x0])

lemma SqPrSized.d1 (h : SqPrSized c) : 1 ≤ (c.d:ℝ) :=
  (one_le_pow₀ h.q1).trans h.minimum

lemma SqPrSized.rank' (h : SqPrSized c) : (c.plan.R:ℝ) ≤ exp c.x := by
  simpa only [SqPrSizes.plan,Nat.cast_add] using h.rank

lemma SqPrSized.dirs (c : SqPrSizes) : (c.plan.N:ℝ) ≤ exp (6*c.x) :=
  Nat.floor_le (exp_pos _).le

lemma SqPrSized.L (h : SqPrSized c) : (c.L:ℝ) ≤ exp c.x :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.rank

lemma SqPrSized.P (h : SqPrSized c) : c.plan.P ≤ exp c.x := by
  simp only [SqPrPlan.P,SqPrSizes.plan]
  linarith only [h.X]

lemma SqPrSized.err (h : SqPrSized c) : c.plan.err ≤ exp c.x := by
  simp only [SqPrPlan.err,SqPrPlan.P,SqPrSizes.plan]
  linarith only [h.X]

lemma SqPrSizes.cross (c : SqPrSizes) : c.plan.cross = 1179648103219200 := by
  norm_num [SqPrPlan.cross,SqPrPlan.err,SqPrPlan.P,SqPrSizes.plan]

lemma SqPrSizes.threshold (c : SqPrSizes) : 3*c.plan.δ = 1/20 := by
  norm_num [SqPrSizes.plan]

lemma SqPrSized.log (h : SqPrSized c) : Real.log c.q = 1000*c.x := by
  rw [h.draws,log_exp]

lemma SqPrSized.rpow (h : SqPrSized c) (u : ℝ) :
    (c.q:ℝ)^u = exp ((1000*u)*c.x) := by
  rw [h.draws,← Real.exp_mul]
  congr 1
  ring

end
end





section
open Real

section

variable {c : SqPrSizes}

lemma SqPr_exp_sq (x : ℝ) : exp x ^ 2 = exp (2*x) := by
  rw [pow_two,← exp_add,two_mul]

lemma SqPrSized.sign (h : SqPrSized c) :
    SqPrSignBudget c.d c.plan.s c.plan.r c.plan.K c.plan.H c.plan.t c.plan.B := by
  have hs := h.norm
  refine ⟨hs,exp_pos _,h.positive,by norm_num [SqPrSizes.plan],?_,?_⟩
  · simp only [SqPrSizes.plan]
    positivity
  simp only [SqPrSizes.plan]
  have h1 : (c.s * exp (8*c.x))^2 * (exp (-10*c.x)/c.s^2) / 2 -
      c.s * exp (8*c.x) * (exp (-2*c.x)/c.s) = -(exp (6*c.x)/2) := by
    have e1 : exp (8*c.x)^2 * exp (-10*c.x) = exp (6*c.x) := by
      rw [SqPr_exp_sq,← exp_add]
      congr 1
      ring
    have e2 : exp (8*c.x) * exp (-2*c.x) = exp (6*c.x) := by
      rw [← exp_add]
      congr 1
      ring
    calc
      _ = exp (8*c.x)^2 * exp (-10*c.x)/2 - exp (8*c.x)*exp (-2*c.x) := by
        field_simp
      _ = _ := by linarith only [e1,e2]
  rw [h1]
  have hh : exp c.x * exp c.x ≤ exp (6*c.x) := by
    rw [← exp_add,exp_le_exp]
    linarith [h.x0]
  have hbig : exp c.x - exp (6*c.x)/2 ≤ -c.x := by
    nlinarith only [hh,h.X,add_one_le_exp c.x]
  refine (mul_le_mul_of_nonneg_right h.maximum (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add,← sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hbig) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [h.X])

lemma SqPrSized.eta (h : SqPrSized c) : c.plan.η^2 * c.plan.M ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left h.small (sq_nonneg c.plan.η)).trans ?_
  simp only [SqPrSizes.plan,SqPr_exp_sq,← exp_add]
  exact exp_le_one_iff.mpr (by linarith [h.x0])

lemma SqPrSized.pivots (h : SqPrSized c) :
    c.plan.P * c.plan.R * (c.plan.R * c.plan.M) < c.plan.N := by
  have hp : 0 ≤ c.plan.P := by norm_num [SqPrSizes.plan,SqPrPlan.P]
  have hm : 0 ≤ c.plan.M := h.mass
  have hb : c.plan.P * c.plan.R * (c.plan.R*c.plan.M) ≤ exp (4*c.x) := by
    trans exp c.x * exp c.x * (exp c.x * exp c.x)
    · have hM : c.plan.M ≤ exp c.x := h.small
      gcongr <;> first | exact h.P | exact h.rank'
    simp only [← exp_add,exp_le_exp]
    linarith
  have h1 : exp (4*c.x) * exp c.x ≤ exp (6*c.x) := by
    rw [← exp_add,exp_le_exp]
    linarith [h.x0]
  have h2 : 1 ≤ exp (4*c.x) := one_le_exp (by linarith [h.x0])
  refine hb.trans_lt ?_
  change exp _ < (⌊exp (6*c.x)⌋₊:ℝ)
  nlinarith only [Nat.lt_floor_add_one (exp (6*c.x)),h1,h2,h.X]

lemma SqPrSized.coeff (h : SqPrSized c) : c.plan.P * c.plan.R ≤ c.plan.F^2 := by
  refine (mul_le_mul h.P h.rank' (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  simp only [SqPrSizes.plan,SqPr_exp_sq,← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.omitted (h : SqPrSized c) :
    c.plan.M ≤ c.plan.z * c.plan.η * c.plan.B := by
  have hs := h.norm
  refine h.small.trans (le_of_eq ?_)
  simp only [SqPrSizes.plan,← h.scale,h.draws]
  field_simp
  simp only [← exp_add]
  congr 1
  ring

lemma SqPrSized.density (h : SqPrSized c) :
    c.plan.k * c.q * c.plan.z ≤ c.plan.y * c.d := by
  simp only [SqPrSizes.plan,h.draws]
  rw [mul_comm (c.d:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.spike (h : SqPrSized c) : c.plan.y * c.plan.u ≤ c.plan.δ := by
  simp only [SqPrSizes.plan,← exp_add]
  trans exp (-c.x)
  · rw [exp_le_exp]
    linarith [h.x0]
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.X])

lemma SqPrSized.sup (h : SqPrSized c) : 2*c.plan.u ≤ c.plan.U := by
  simp only [SqPrSizes.plan]
  refine (mul_le_mul_of_nonneg_right (by linarith only [h.X] : 2 ≤ exp c.x)
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.scale_bound (h : SqPrSized c) : c.plan.scale^2 ≤ c.s^2 * exp (-1484*c.x) := by
  have hs := h.norm
  have h0 : 0 ≤ c.plan.scale := by
    simp only [SqPrPlan.scale,SqPrSizes.plan]
    positivity
  have h1 : c.plan.scale ≤ c.s * exp (-742*c.x) := by
    unfold SqPrPlan.scale
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (SqPrSized.dirs c) (exp_pos _).le)
      (mul_nonneg hs.le (exp_pos _).le)).trans ?_
    rw [mul_left_comm,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hs.le
  refine (pow_le_pow_left₀ h0 h1 2).trans ?_
  rw [mul_pow,SqPr_exp_sq,show 2*(-742*c.x) = -1484*c.x by ring]

lemma SqPrSized.dir_sup (h : SqPrSized c) :
    c.plan.scale^2 * (c.plan.R*c.plan.B) ≤ c.plan.u^2 := by
  have hs := h.norm
  have hb : 0 ≤ c.plan.B := by simp only [SqPrSizes.plan]; positivity
  refine (mul_le_mul h.scale_bound (mul_le_mul_of_nonneg_right h.rank' hb)
    (by positivity) (by positivity)).trans ?_
  simp only [SqPrSizes.plan]
  field_simp
  simp only [SqPr_exp_sq,← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.dir_sq (h : SqPrSized c) :
    c.plan.scale^2 * (c.plan.R*c.plan.M) ≤ c.s^2 * exp (-1482*c.x) := by
  have hm : 0 ≤ c.plan.M := h.mass
  refine (mul_le_mul h.scale_bound (mul_le_mul h.rank' h.small hm (exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) hm) (by positivity)).trans ?_
  rw [mul_assoc]
  simp only [← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  linarith

lemma SqPrSized.orig_sq (_h : SqPrSized c) {M : ℝ} (hm : M ≤ exp c.x) :
    (c.plan.s*c.plan.ρ)^2 * M ≤ c.s^2 * exp (-1499*c.x) := by
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  simp only [SqPrSizes.plan,mul_pow,SqPr_exp_sq,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  linarith

theorem SqPrSized.valid (h : SqPrSized c) : SqPrValid c.plan c.d c.q c.a := by
  have hs := h.norm
  have hl := h.length
  have hx := h.x0
  refine ⟨h.scale,h.sign,h.half,h.mass,?_,exp_pos _,h.eta,?_,le_rfl,h.pivots,
    (exp_pos _).le,h.coeff,h.omitted,(exp_pos _).le,exp_pos _,?_,h.density,h.spike,
    (exp_pos _).le,exp_pos _,?_,h.sup,h.dir_sup,h.dir_sq.trans ?_,
    (h.orig_sq h.err).trans ?_,(h.orig_sq h.small).trans ?_⟩
  · simp only [SqPrSizes.plan]
    positivity
  · simp only [SqPrSizes.plan]
    omega
  · exact exp_le_exp.mpr (by linarith)
  · norm_num [SqPrSizes.plan]
  all_goals
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact exp_le_exp.mpr (by linarith)

end
end
