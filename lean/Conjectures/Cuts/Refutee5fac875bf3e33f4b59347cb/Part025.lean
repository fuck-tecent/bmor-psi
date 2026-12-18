import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part024

section
open Real Filter Finset
open scoped Classical

section

variable {W A D : Type*} [Fintype W] [DecidableEq W] [Fintype A] [Fintype D]
  {c : SqPrSizes} {B : ℕ} {t α b M C ε K : ℝ} {a d N : ℕ}




def SqPrLayer (c : SqPrSizes) (t α b ε K : ℝ) (g : W → D → A × Fin B × Fin B) : Prop :=
  SqPrComplete c g ∧
  ∀ (U : Finset W), b*t ≤ U.card → ∀ (J V : ℕ), (J:ℝ)+V ≤ K*t^(1/10:ℝ) →
  ∀ level : W → ℕ, (∀ w ∈ U, level w < J) → ∀ O : W → Fin c.a → ℝ,
  ∃ T ⊆ U, ∃ k < J, SqPrPrefix level J k (2*SqPrRate t α) T ∧
    (U.card:ℝ) ≤ T.card + 2*(J*SqPrRate t α) + c.d*(c.q:ℝ)^(-(11/10:ℝ)) ∧
    SqPrCross (SqPrLetters g) (SqPrCoeffs SqPrDifference g) O c.s c.M c.plan.u c.plan.ρ
      c.plan.δ U.card c.plan.cross T ∧
    ∀ S ⊆ T, (T \ S).card ≤ c.sample.r →
      SqPrSurvive c (SqPrLetters g) (SqPrCoeffs SqPrDifference g) level J V k
        (SqPrRate t α) ε U S (Fin c.a)

theorem SqPrLarge.layer (h : SqPrLarge t α b M C a)
    (hs : SqPrSized (SqPrAt t α b M d N a))
    (hd : Fintype.card A = d) (hq : Fintype.card D = ⌊t^α⌋₊)
    (hl : ∀ (J V : ℕ) (m : ℝ), (J:ℝ)+V ≤ K*t^(1/10:ℝ) → b*t ≤ m →
      SqPrSlack (SqPrAt t α b M d N a) J V (SqPrRate t α) ε m)
    {g : W → D → A × Fin B × Fin B} (hg : SqPrComplete (SqPrAt t α b M d N a) g) :
    SqPrLayer (SqPrAt t α b M d N a) t α b ε K g := by
  refine ⟨hg,?_⟩
  intro U hu J V hj level he O
  exact SqPr_select hs hd hq (Fintype.card_fin a) hg.1.1 hg.1.2 O
    (h.n_high hu) he (hl _ _ _ hj hu)

variable [Nonempty A] [Nonempty D] [DecidableEq A] [DecidableEq D]

theorem SqPrLarge.layer_probability (h : SqPrLarge t α b M C a)
    (hs : SqPrSized (SqPrAt t α b M d N a))
    (hd : Fintype.card A = d) (hq : Fintype.card D = ⌊t^α⌋₊)
    (hN : Fintype.card W = N) (hB : 2 ≤ B)
    (hl : ∀ (J V : ℕ) (m : ℝ), (J:ℝ)+V ≤ K*t^(1/10:ℝ) → b*t ≤ m →
      SqPrSlack (SqPrAt t α b M d N a) J V (SqPrRate t α) ε m) :
    SqPrProb (fun g : W → D → A × Fin B × Fin B =>
      ¬ SqPrLayer (SqPrAt t α b M d N a) t α b ε K g) ≤ 3/d :=
  by
    have hb := SqPr_complete_probability (c := SqPrAt t α b M d N a)
      hs (A := A) (D := D) (W := W) (B := B) hd hq hN hB
    rw [show (SqPrAt t α b M d N a).d = d from rfl] at hb
    refine le_trans ?_ hb
    apply SqPrProb_mono
    intro g hf hg
    exact hf (h.layer hs hd hq hl hg)


theorem SqPrLarge.extra_probability {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : SqPrLarge t α b M C a) (hs : SqPrSized (SqPrAt t α b M d N a))
    (hd : Fintype.card A = d) (hq : Fintype.card D = ⌊t^α⌋₊)
    (hN : Fintype.card W = N) (hB : 2 ≤ B)
    (hl : ∀ (J V : ℕ) (m : ℝ), (J:ℝ)+V ≤ K*t^(1/10:ℝ) → b*t ≤ m →
      SqPrSlack (SqPrAt t α b M d N a) J V (SqPrRate t α) ε m) :
    SqPrProb (fun g : W → (D → A × Fin B × Fin B) × Ω =>
      ¬ SqPrLayer (SqPrAt t α b M d N a) t α b ε K (fun w => (g w).1)) ≤ 3/d := by
  rw [SqPrProb_extra (fun g => ¬ SqPrLayer (SqPrAt t α b M d N a) t α b ε K g)]
  exact h.layer_probability hs hd hq hN hB hl

end

section

noncomputable def SqPrLayerFailure (t α b M ε K : ℝ) (d N a : ℕ) : ℝ :=
  SqPrProb (fun g : SqPrPopulation t α d N =>
    ¬ SqPrLayer (SqPrAt t α b M d N a) t α b ε K g)

variable {α b C M ε : ℝ}




theorem SqPr_layer_eventually (hC : 0 < C) (ha : 0 < α) (hα : α ≤ 1/10)
    (hb : 0 < b) (hcost : 64*C*α ≤ b) (hm : 0 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/4)
    (K D₀ : ℝ) (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (d N : ℕ), (C/2)*t ≤ (d:ℝ)*log t →
      (d:ℝ)*log t ≤ (4/3*C)*t → (N:ℝ) ≤ D₀*t^2 →
      SqPrLayerFailure t α b M ε K d N a ≤ 3/d := by
  filter_upwards [SqPr_large_eventually ha hb M (4/3*C) a,
    SqPr_envelope_eventually hC D₀,SqPr_slack_eventually ha hα hb hm he he' (4/3*C) K a]
    with t hl he hs
  intro d N hd hd' hn
  have hen := he d N hd hd' hn
  have h : 48*(4/3*C)*α ≤ b := by linarith only [hcost]
  have : NeZero d := ⟨(Nat.cast_pos.mp hen.d0).ne'⟩
  have : NeZero ⌊t^α⌋₊ := ⟨(Nat.cast_pos.mp hl.q).ne'⟩
  exact hl.layer_probability (hl.sized hen ha hα h hm)
    (Fintype.card_fin d) (Fintype.card_fin ⌊t^α⌋₊) (Fintype.card_fin N) hl.base
    (fun J V m => hs d N J V m hen)

end
end




section
open Filter Finset
variable {α b K F κ ε M C J Λ w L m : ℝ} {a d D N t Q j k H : ℕ} {c : SqPrSizes}



structure SqTgWindow (b K F κ ε M : ℝ) : Prop where
  lower : 0 < b
  robust : 1 ≤ K
  cut : 0 < κ
  cut' : κ ≤ 1
  energy : 0 < ε
  energy' : ε ≤ 1
  main : 10000000*K*κ ≤ b
  coarse : 1000000*ε ≤ b
  cap : 10000000*K ≤ M
  mass : F ≤ 2*κ*M

theorem SqTgWindow_exists (hb : 0 < b) (hK : 1 ≤ K) (F m : ℝ) :
    ∃ κ ε M : ℝ, SqTgWindow b K F κ ε M ∧ m ≤ M := by
  let κ := min 1 (b/(10000000*K))
  let ε := min 1 (b/1000000)
  let M := max m (max (10000000*K) (F/(2*κ)))
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < κ := by unfold κ; positivity
  have hm : 10000000*K ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : F/(2*κ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨κ,ε,M,⟨hb,hK,hc,min_le_left _ _,by unfold ε; positivity,min_le_left _ _,
    ?_,?_,hm,(div_le_iff₀' (by positivity)).mp he⟩,le_max_left _ _⟩
  · exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  · exact (le_div_iff₀' (by norm_num)).mp (min_le_right _ _)

lemma SqTgWindow_cut (h : SqTgWindow b K F κ ε M)
    (hn : 2/5*(b*t) ≤ (c.n:ℝ)) :
    10000000*K*(κ*t) ≤ 10*c.n := by
  linarith only [hn,mul_le_mul_of_nonneg_right h.main (Nat.cast_nonneg (α := ℝ) t),
    Nat.cast_nonneg (α := ℝ) c.n]

lemma SqTgWindow_energy (h : SqTgWindow b K F κ ε M)
    (hn : 2/5*(b*t) ≤ (c.n:ℝ)) (ht : c.n ≤ N) (hr : (c.sample.r:ℝ) ≤ ε*t) :
    50000*(ε*t+c.sample.r) ≤ N := by
  linarith only [hn,mul_le_mul_of_nonneg_right h.coarse (Nat.cast_nonneg (α := ℝ) t),
    Nat.cast_le (α := ℝ) |>.mpr ht,hr,Nat.cast_nonneg (α := ℝ) c.n]

lemma SqTgWindow_mass (h : SqTgWindow b K F κ ε M) (hm : m ≤ F*t) :
    m ≤ 2*(SqTgList c t H κ).cutoff*M := by
  change m ≤ 2*(κ*t)*M
  linarith only [hm,mul_le_mul_of_nonneg_right h.mass (Nat.cast_nonneg (α := ℝ) t)]

lemma SqTgScalar_base (hs : SqPrSized c) (h : (c.q:ℝ)^2*Q ≤ L) :
    (c.q:ℝ)*SqPrBase c.q*Q ≤ L ∧ (Q:ℝ) ≤ L := by
  have hb : (SqPrBase c.q:ℝ) ≤ c.q := Nat.cast_le.mpr (SqTgDraw_le (by exact_mod_cast hs.q1))
  refine ⟨le_trans ?_ h,le_trans ?_ h⟩
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hs.q1)

lemma SqTgLength_at (h : SqPrLarge t α b M C a) :
    (⌈20*Real.log t⌉₊:ℝ) ≤ 21*Real.log t := by
  have hl := h.log0
  linarith only [h.log1,Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*Real.log t)]




theorem SqTgCalibrate_at (hα : 0 < α) (hα' : α ≤ 1/10) (hw : SqTgWindow b K F κ ε M)
    (hcost : 48*C*α ≤ b) (hΛ : 0 < Λ) (hw' : 0 < w)
    (hj : (1111:ℝ) ≤ α*j) (J : ℝ) (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (D N a Q : ℕ) (L : ℝ),
      SqPrLarge t α b M C a → SqPrEnvelope t C D N →
      (t:ℝ) ≤ J*D*Real.log t → ((⌊(t:ℝ)^α⌋₊):ℝ)^2*Q ≤ L → 0 < L →
      let c := SqPrAt t α b M D N a
      SqPrSized c ∧
        SqTgCalibrated t d j (SqTgPrice j k) (SqPrBase c.q) Q c κ α K ε L Λ w := by
  let G := max 21 (max C J)
  have hg : (21:ℝ) ≤ G := le_max_left _ _
  have hgC : C ≤ G := le_trans (le_max_left _ _) (le_max_right _ _)
  have hgJ : J ≤ G := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨d,hd⟩ := SqTgCalibrate hα (by linarith) hw.cut hw.cut' (show 1 ≤ G by linarith)
    hw.robust hw.energy hw.energy' hΛ hw' hj (SqTgPrice j k)
  refine ⟨d,?_⟩
  filter_upwards [hd] with t ht
  intro D N a Q L h he hl hQ hL
  let c := SqPrAt t α b M D N a
  have hs : SqPrSized c := h.sized he hα hα' hcost (by linarith only [hw.cap,hw.robust])
  have hb : 0 < SqPrBase c.q := lt_of_lt_of_le (by decide : 0 < 2) h.base
  refine ⟨hs,ht c (SqPrBase c.q) Q L hs rfl
    ((SqTgLength_at h).trans (mul_le_mul_of_nonneg_right hg h.log0.le))
    (he.max.trans (mul_le_mul_of_nonneg_right hgC h.pos.le)) ?_
    (Nat.cast_pos.mpr hb) (SqTgDraw_le (by exact_mod_cast hs.q1)) (SqTgScalar_base hs hQ).2 hL⟩
  exact hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgJ (Nat.cast_nonneg _)) h.log0.le)

end




section
open Finset
variable {ι π I D Ω Γ : Type*} [Fintype ι] [Fintype D] [Fintype Ω] [AddCommGroup Γ]
    {R : π → ι → ℤ} {l : π → ℤ} {r : ι → ℝ}
    {t d j B Q V M h n k : ℕ} {K H κ α b F ε Λ w : ℝ} {c : SqPrSizes}
    {X : I → SqAnPop ι D Ω B} {z : Ω → ℤ} {T : Finset I}
    {mask : ℕ → Ω → Prop} {U : ℕ → ℕ} {Y : ℕ → ℝ}
    {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

noncomputable abbrev SqTgBase (v : ι → Γ) (e g : Γ) (X : I → SqAnPop ι D Ω B) (z : Ω → ℤ) :=
  SqAnRows v e g (fun i => SqAnWord (X i).1) (fun i => z (X i).2)

theorem SqTgObserved_inputs
    (hs : SqPrSized c) (hD : Fintype.card ι = c.d) (hq : Fintype.card D = c.q)
    (hα : c.q = SqTgQ α t) (hα' : α ≤ 1/4) (hl : 1 ≤ Real.log t)
    (hwin : SqTgWindow b K F κ ε c.M) (hn : 2/5*(b*t) ≤ (c.n:ℝ))
    (hf : SqTgCalibrated t d j (SqTgPrice j k) B Q c κ α K ε (Y 0) Λ w)
    (hmodel : SqAnModel R ((Q:ℝ) • r) v e g A (c.s/B) (Y 0))
    (hrel : SqAnRelations R l Q v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hQ : (c.q:ℝ)*B*Q ≤ Y 0)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) K)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ))
    (hg : SqPrGood c.plan c.sample SqPrDifference (fun i => (X i).1))
    (ht : c.n+c.sample.r ≤ T.card)
    (ho : SqAnObserved n h z mask U Y V M (SqPrRate t α) X)
    (he : SqAnEntropy c.d c.q B n h z U Y V M (SqPrRate t α) H)
    (hp : SqAnProgressions z mask U Y V h)
    (hpfx : SqAnPrefix T (fun j i => mask j (X i).2) V (SqPrRate t α))
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t) (hn' : 2*n ≤ T.card)
    (hm : 1 ≤ M) (hk : V+1 ≤ M^k) :
    SqTgInputs (SqTgList c t (SqTgPrice j k) κ) A (SqTgBase v e g X z) T := by
  have ht1 : 1 ≤ t := by have := hf.scale.order; have := hf.scale.scale; omega
  have hen := SqTgWindow_energy hwin hn (Nat.le_of_add_right_le ht) hf.reserve
  have hc := SqTgCoarse_priced (W:=fun i => (X i).1) (w:=fun i => z (X i).2)
    hD hq ht1 hh hh' (ho.1 T hn' _ hen)
  have hc' := SqTgScalar_priced hs hα hf.scale hα' (SqTgPrefixRate_lower hα' ht1)
    he.stagger ho.2 hp hpfx hl hh hh' hm hk
  have hN := SqTgStride_count (j:=j) (C:=SqTgPrice j k) ht1
    (le_refl (t^110)) (le_refl (t^(250*k+103))) le_rfl
  refine SqTgPruned_inputs (W:=fun i => (X i).1) (z:=fun i => z (X i).2)
    hs hD hq hα hf.scale hf.dilation hmodel hrel hgen hr hb
    (SqAnStagger_pos he.stagger (Nat.zero_le _)) hQ ?_ hrob hlen hc hc' hN hg
    hwin.cap ht (SqTgWindow_cut hwin hn)
  intro i _
  simpa only [Int.norm_eq_abs] using he.bound (X i).2

end




section
open Finset

structure SqRdPatchSlack (t k : ℕ) (H a₀ G F : ℝ) : Prop where
  fixed : 16*(250*(k:ℝ)+203) ≤ (Real.log t)^9
  growth : 1600*H*100000000*(F+G)*(Real.log t)^4 ≤ a₀

variable {ι Ω A T : Type*} [Fintype Ω] {S : Finset ι}
    {t k h M V B n : ℕ} {a₀ H G F : ℝ} {Y : ℕ → ℝ} {q : ℕ → ℕ}
    {z : Ω → ℤ} {mask : ℕ → Ω → Prop} {x : ι → Ω}

theorem SqRd_scalar_priced
    (hs : SqAnStagger q Y V H) (hc : SqAnChainGood z mask q Y V M h a₀ x)
    (hp : SqAnProgressions z mask q Y V h)
    (ht : SqAnPrefix S (fun j => mask j ∘ x) V a₀)
    (hu : 1 ≤ t) (hl : 1 ≤ Real.log t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (hm : 1 ≤ M) (ha : 0 < a₀) (hk : V+1 ≤ M^k) :
    SqRdPatch (z ∘ x) S t (Y 0) (250*(k:ℝ)+203) H a₀ := by
  intro s _
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast hu
  have ht0 : (0:ℝ) < t := zero_lt_one.trans_le ht1
  have hu' : 1/(t:ℝ)^200 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht1)
  have he : 1/(1/(t:ℝ)^200) ≤ Real.exp (((200:ℕ):ℝ)*Real.log t) := by
    rw [Real.exp_nat_mul,Real.exp_log ht0,one_div,one_div,inv_inv]
  obtain ⟨N,hn,hN⟩ := SqAnScalar_price hs hc hp ht hh hm ha hk (by positivity) hu' he s
  refine ⟨N,hN.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · push_cast
    linarith only [hl,mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) k)]
  · rw [SqRdBandGamma,mul_comm (Y 0),← div_div]
    exact hn

variable [Fintype A] [Fintype T] {c : SqPrSizes} {X : ι → SqAnPop A T Ω B}

omit [Fintype Ω] in
theorem SqRd_coarse_priced
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hu : 1 ≤ t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (ho : SqAnCoarseAll z n h X) (hn : 2*n ≤ S.card) :
    SqAnCoarse (SqRdWords (fun i => (X i).1)) (fun i => z (X i).2) S B
      (SqRdBandH t c.d c.q) (SqRdBandE S.card) (t^110) := by
  have hs : 50000*SqRdBandE S.card ≤ S.card := by unfold SqRdBandE; linarith
  apply SqAnCover_mono (ho S hn _ hs) (SqTgTest_price hu hh hh')
  intro _ _ he
  apply he.trans
  rw [hd,hq,SqAnCoarseH,SqRdBandH,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) c.d)]

theorem SqRdPatchSlack.band (hb : SqRdPatchSlack t k H a₀ G F)
    (ho : SqAnObserved n h z mask q Y V M a₀ X)
    (he : SqAnEntropy c.d c.q B n h z q Y V M a₀ H)
    (hp : SqAnProgressions z mask q Y V h)
    (ht : SqAnPrefix S (fun j i => mask j (X i).2) V a₀)
    (hu : 1 ≤ t) (hl : 1 ≤ Real.log t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (hm : 1 ≤ M) (ha : 0 < a₀) (hk : V+1 ≤ M^k) (hg : 0 ≤ G) (hf : 0 ≤ F) :
    SqRdBandScalar (fun i => z (X i).2) S t (Y 0) G F := by
  have hr := SqRd_scalar_priced he.stagger ho.2 hp ht hu hl hh hh' hm ha hk
  exact hr.band hl ha he.stagger.budget hg hf hb.fixed hb.growth

end





section
open Finset

structure SqRdSetup where
  a : ℕ
  K : ℕ
  j : ℕ
  k : ℕ
  β : ℝ
  f : ℝ
  κ : ℝ
  ξ : ℝ
  α : ℝ
  Λ : ℝ
  u : ℝ
  ε : ℝ
  C : ℝ
  G : ℝ
  F : ℝ
  D : ℝ
  δ : ℝ

abbrev SqRdSetup.colors (p : SqRdSetup) := SqTgPrice p.j p.k

structure SqRdStage (p : SqRdSetup) (c : SqPrSizes) (t B n h : ℕ) (H : ℝ) : Prop where
  calibration : SqRdCalibration c t p.a p.K B p.κ p.Λ p.u p.ε p.C p.G p.F p.D p.δ
  draws : c.q = SqTgQ p.α t
  small : p.α ≤ 1/4
  window : SqTgWindow p.β p.D p.f p.κ p.ξ c.M
  sample : 2/5*(p.β*t) ≤ c.n
  count : 2*n ≤ c.n
  length : 1 ≤ h
  lengthUpper : (h:ℝ) ≤ 10*Real.log t
  upper : p.f ≤ t
  patch : SqRdPatchSlack t p.k H (SqPrRate t p.α) p.G p.F
  tags : ∀ (Q : ℕ) (L : ℝ), (c.q:ℝ)^2*Q ≤ L → 0 < L →
    SqTgCalibrated t p.K p.j p.colors B Q c p.κ p.α p.D p.ξ L p.Λ p.u

variable {p : SqRdSetup} {c : SqPrSizes} {t B n h m Q : ℕ} {H L : ℝ}

theorem SqRdStage.time (hs : SqRdStage p c t B n h H) : 1 ≤ t :=
  Nat.cast_pos (α := ℝ) |>.mp hs.calibration.size.time

theorem SqRdStage.rate (hs : SqRdStage p c t B n h H) : 0 < SqPrRate t p.α :=
  Real.rpow_pos_of_pos hs.calibration.size.time _

theorem SqRdStage.mass (hs : SqRdStage p c t B n h H) (hm : (m:ℝ) ≤ p.f*t) :
    m ≤ t^2 ∧ (m:ℝ) ≤ 2*(p.κ*t)*c.M := by
  refine ⟨?_,SqTgWindow_mass (c := c) (H := p.colors) hs.window hm⟩
  have hh : (m:ℝ) ≤ (t:ℝ)^2 :=
    hm.trans ((mul_le_mul_of_nonneg_right hs.upper (Nat.cast_nonneg _)).trans_eq (pow_two _).symm)
  exact_mod_cast hh

theorem SqRdStage.tagFit (hs : SqRdStage p c t B n h H)
    (ht : SqTgCalibrated t p.K p.j p.colors B Q c p.κ p.α p.D p.ξ L p.Λ p.u) :
    SqRdTagFit c t p.K p.colors p.κ p.α p.Λ p.u p.D :=
  ⟨hs.draws,ht.scale,ht.low,SqTgWindow_cut hs.window hs.sample⟩

theorem SqRdStage.fees (hs : SqRdStage p c t B n h H) :
    0 ≤ p.G ∧ 0 ≤ p.F := by
  have hk := SqRdFlatK_pos
  exact ⟨(by positivity : 0 ≤ 10*SqRdFlatK).trans hs.calibration.cap,
    (by positivity : 0 ≤ 2*SqRdFlatK).trans hs.calibration.flat⟩

end




section
open Filter

noncomputable def SqRdStep (α : ℝ) (t : ℕ) : ℝ :=
  (t:ℝ)^(1-1/10-(α/1000)/3)

noncomputable abbrev SqRdStepCost (α : ℝ) (t : ℕ) := 2*SqRdStep α t

noncomputable abbrev SqRdAt (p : SqRdSetup) (M : ℝ) (t d N : ℕ) :=
  SqPrAt t p.α p.β M d N 2

def SqRdStageAt (p : SqRdSetup) (M : ℝ) (t d N : ℕ) : Prop :=
  let c := SqRdAt p M t d N
  SqRdStage p c t (SqPrBase c.q) (c.n/2) (SqRdFlatLength t) (SqRdStepCost p.α t)

variable {a k j d N t : ℕ} {κ J Λ u ε C G F D δ α M β ξ f : ℝ}

theorem SqRd_stage_size (h : SqPrLarge t α β M J 2)
    (hβ : β ≤ t) (hb : 1 ≤ 4*(a:ℝ)*β) :
    (t:ℝ) ≤ 16*(a:ℝ)*⌊β*t/2⌋₊ ∧ ⌊β*t/2⌋₊ ≤ t^2 := by
  constructor
  · have hh := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) t)
    linarith only [hh,mul_le_mul_of_nonneg_left h.n_low (Nat.cast_nonneg (α := ℝ) a),h.pos]
  · have hz : 0 ≤ β*t/2 := by linarith only [h.words]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    linarith only [Nat.floor_le hz,mul_le_mul_of_nonneg_right hβ h.pos.le,sq_nonneg (t:ℝ)]

theorem SqRd_step_slack (hα : 0 < α) (F G : ℝ) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqRdPatchSlack t k (SqRdStepCost α t) (SqPrRate t α) G F := by
  filter_upwards [SqRd_patch_gap (by positivity : 0 < α/1000) (250*(k:ℝ)+203) F G (1/10)]
    with t ht
  exact ⟨ht.1,ht.2⟩

theorem SqRdFixed.stages (h : SqRdFixed J Λ u ε C G F δ a α)
    (hc : 40*SqRdCrossConstant ≤ C) (hw : SqTgWindow β D f κ ξ M)
    (hm : D*SqRdK ≤ 40*M) (hb : 1 ≤ 4*(a:ℝ)*β)
    (he : 48*J*α ≤ β) (hj : (1111:ℝ) ≤ α*j) (J' : ℝ) (k : ℕ) :
    ∃ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ,
      SqPrLarge t α β M J 2 → SqPrEnvelope t J d N → (t:ℝ) ≤ J'*d*Real.log t →
      SqRdStageAt ⟨a,K,j,k,β,f,κ,ξ,α,Λ,u,ε,C,G,F,D,δ⟩ M t d N := by
  obtain ⟨K,hK⟩ := SqTgCalibrate_at h.exponent h.exponentUpper hw he
    (zero_lt_one.trans_le h.gain) h.cut hj J' k
  refine ⟨K,?_⟩
  filter_upwards [hK,h.calibrate hc hw.cut hw.robust hm K,
    SqRd_step_slack h.exponent F G k,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop β,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop f] with t ht hl hs hβ hf
  intro d N hlarge henv hr
  let c := SqPrAt t α β M d N 2
  obtain ⟨hn,hn'⟩ := SqRd_stage_size hlarge hβ hb
  have hc' : SqPrSized c := hlarge.sized henv h.exponent h.exponentUpper he
    (by linarith only [hw.cap,hw.robust])
  have hd := hl c (SqPrBase c.q) hc' rfl rfl henv.max hn hn' hlarge.base
    (SqTgDraw_le (by exact_mod_cast hc'.q1))
  have h' := hd.size
  exact ⟨hd,rfl,by linarith [h.exponentUpper],hw,hlarge.n_low,Nat.mul_div_le c.n 2,
    h'.flat_length_pos,by linarith only [h'.flat_length.2,h'.log],hf,hs,
    fun Q L hQ hL => (ht d N 2 Q L hlarge henv hr hQ hL).2⟩

end




section
open Filter

noncomputable def SqRdStride (α : ℝ) (t : ℕ) : ℕ := ⌊(t:ℝ)^(α/10000)⌋₊

variable {α Z : ℝ} {k t V : ℕ}

theorem SqRd_stride_pick (hα : 0 < α) : ∃ k : ℕ, (20000:ℝ) ≤ α*k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (20000/α)
  exact ⟨k,((div_lt_iff₀' hα).mp hk).le⟩

theorem SqRd_stride_size (hα : 0 < α) (hk : (20000:ℝ) ≤ α*k) :
    ∀ᶠ t : ℕ in atTop, 1 ≤ SqRdStride α t ∧ t ≤ SqRdStride α t ^ k := by
  filter_upwards [SqRd_polylog (by positivity : 0 < α/20000) 2 0,
    eventually_ge_atTop (1:ℕ)] with t hx ht
  simp only [pow_zero,mul_one] at hx
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hy : (t:ℝ)^(α/20000) ≤ (SqRdStride α t:ℝ) := by
    have he : (t:ℝ)^(α/10000) = ((t:ℝ)^(α/20000))^2 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    have hh : (t:ℝ)^(α/10000) < (SqRdStride α t:ℝ)+1 := Nat.lt_floor_add_one _
    rw [he] at hh
    nlinarith
  refine ⟨by exact_mod_cast (show (1:ℝ) ≤ SqRdStride α t by linarith),?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hy k)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht'
    (by linarith : 1 ≤ α/20000 * k)

theorem SqRd_stride_levels (Z : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ V : ℕ, (V:ℝ) ≤ Z*(t:ℝ)^(1/10:ℝ) → V+1 ≤ t := by
  filter_upwards [SqRd_polylog (by norm_num : (0:ℝ) < 9/10) (Z+1) 0,
    eventually_ge_atTop (1:ℕ)] with t hx ht
  simp only [pow_zero,mul_one] at hx
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hy := Real.one_le_rpow ht' (by norm_num : (0:ℝ) ≤ 1/10)
  have he : (t:ℝ)^(9/10:ℝ)*(t:ℝ)^(1/10:ℝ) = t := by
    rw [← Real.rpow_add (zero_lt_one.trans_le ht')]
    norm_num
  intro V hv
  have hh : (V:ℝ)+1 ≤ t := by
    linarith only [hv,hy,he,mul_le_mul_of_nonneg_right hx (zero_le_one.trans hy)]
  exact_mod_cast hh

theorem SqRd_stride_upper (α : ℝ) (t : ℕ) :
    (SqRdStride α t:ℝ) ≤ (t:ℝ)^(α/10000) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem SqRd_stride_entropy (hα : 0 < α) (ha : α ≤ 1/10) :
    ∀ᶠ t : ℕ in atTop,
      200*(40+SqRdStepCost α t*SqRdStride α t)+2 ≤ SqPrRate t α/2 := by
  let x := 1-1/10-(α/1000)/10
  let y := 1-1/10-(α/1000)/3+α/10000
  have hx : 0 < x := by unfold x; linarith
  have hy : 0 < x-y := by unfold x y; linarith
  filter_upwards [SqRd_polylog hx 40000 0,SqRd_polylog hy 2000 0,
    eventually_ge_atTop (1:ℕ)] with t ht ht' hn
  simp only [pow_zero,mul_one] at ht ht'
  have hn' : 0 < (t:ℝ) := by positivity
  have he : 2000*(t:ℝ)^y ≤ (t:ℝ)^x := by
    refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (t:ℝ)^y)).trans_eq ?_
    rw [← Real.rpow_add hn',sub_add_cancel]
  have hh : SqRdStepCost α t*SqRdStride α t ≤ 2*(t:ℝ)^y := by
    unfold SqRdStepCost SqRdStep
    refine (mul_le_mul_of_nonneg_left (SqRd_stride_upper α t) (by positivity :
      0 ≤ 2*(t:ℝ)^(1-1/10-(α/1000)/3))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add hn']
  change 200*(40+SqRdStepCost α t*SqRdStride α t)+2 ≤ (t:ℝ)^x/2
  linarith only [he,hh,ht]

end




section
open Finset
universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π Ω : Type*} [Fintype T] [Fintype A] [Fintype Ω]
  [AddCommGroup Γ] {p : SqRdSetup} {c : SqPrSizes} {t B Q n h V M : ℕ} {S U : Finset ι}
  {H : ℝ} {X : ι → SqAnPop A T Ω B} {mask : ℕ → Ω → Prop} {q : ℕ → ℕ} {Y : ℕ → ℝ}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : Ω → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

omit [Fintype T] [Fintype A] [Fintype Ω] [AddCommGroup Γ] in
theorem SqRdStage.price (s : SqRdStage p c t B n h H)
    (he : SqAnEntropy c.d c.q B n h z q Y V M (SqPrRate t p.α) H) :
    Real.log (1000*Y 0) ≤ c.n := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := s.calibration.range; omega)
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le s.calibration.sized.q1 hb)
  have hx : Real.log 500 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 500)]
    have hh := SqAnExp_pow 10
    norm_num at hh
    linarith
  have hy := SqAnStagger_pos he.stagger (Nat.zero_le _)
  rw [show (1000:ℝ)*Y 0 = 500*(2*Y 0) by ring,Real.log_mul (by norm_num) (by positivity)]
  have hn : (n:ℝ) ≤ c.n := Nat.cast_le.mpr (by have := s.count; omega)
  linarith only [hx,hn,he.main,Nat.cast_nonneg (α := ℝ) c.n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c.d) (by linarith : 0 ≤ 11+Real.log (c.q*(B:ℝ)))]

omit [Fintype Ω] [Fintype T] in
theorem SqRdStage.model (s : SqRdStage p c t B n h H)
    (he : SqAnEntropy c.d c.q B n h z q Y V M (SqPrRate t p.α) H)
    (hQ : (c.q:ℝ)^2*Q*t^2 ≤ Y 0)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W (c.s/B) (Y 0))
    (hrel : SqAnRelations R b Q v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (b i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ))
    (X : ι → SqAnPop A T Ω B) (U : Finset ι) :
    SqRdModel c t B Q p.D (Y 0) R b r (fun i => z (X i).2) U v e g W := by
  refine ⟨hw,hrel,hgen,hr,hb,SqAnStagger_one he.stagger (Nat.zero_le _),hQ,s.price he,
    ?_,hrob,hlen⟩
  intro i _
  simpa only [Int.norm_eq_abs] using he.bound (X i).2

end




section
open Finset
universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π Ω : Type*} [Fintype T] [Fintype A] [Fintype Ω]
  [AddCommGroup Γ] {p : SqRdSetup} {c : SqPrSizes} {t B Q n h V M : ℕ} {S U : Finset ι}
  {H : ℝ} {X : ι → SqAnPop A T Ω B} {mask : ℕ → Ω → Prop} {q : ℕ → ℕ} {Y : ℕ → ℝ}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : Ω → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

theorem SqRdStage.inputs (s : SqRdStage p c t B n h H)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hw : SqRdModel c t B Q p.D (Y 0) R b r (fun i => z (X i).2) U v e g W)
    (ho : SqRdPrepared c t p.δ (fun i => (X i).1))
    (ht : c.n+c.sample.r ≤ U.card)
    (he : SqAnEntropy c.d c.q B n h z q Y V M (SqPrRate t p.α) H)
    (ha : SqAnObserved n h z mask q Y V M (SqPrRate t p.α) X)
    (hp : SqAnProgressions z mask q Y V h)
    (hpfx : SqAnPrefix U (fun j i => mask j (X i).2) V (SqPrRate t p.α))
    (hm : 1 ≤ M) (hk : V+1 ≤ M^p.k) :
    SqRdTagFit c t p.K p.colors p.κ p.α p.Λ p.u p.D ∧
      SqTgInputs (SqTgList c t p.colors p.κ) W (SqTgBase v e g X z) U := by
  obtain ⟨hl,hu⟩ := s.calibration.scalar hw.ratio
  have hf := s.tags _ _ hl (zero_lt_one.trans_le hw.scalar)
  have hn := s.count.trans (Nat.le_of_add_right_le ht)
  exact ⟨s.tagFit hf,SqTgObserved_inputs s.calibration.sized hd hq s.draws s.small
    s.calibration.size.logOne s.window s.sample hf hw.model hw.relations hw.generate
    hw.phase hw.bound hu hw.robust hw.length ho.1 ht ha he hp hpfx s.length s.lengthUpper hn hm hk⟩

variable [Fintype ι] [DecidableEq ι] [Nonempty A] [IsAddTorsionFree Γ]
    {Z : Type*} [Fintype Z] {O : ι → Z → ℝ} {m : ℕ}

theorem SqRdStage.select (s : SqRdStage p c t B n h H)
    (hcurve : SqRdCurve.{uι,uΓ} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hw : SqRdModel c t B Q p.D (Y 0) R b r (fun i => z (X i).2) U v e g W)
    (ho : SqRdPrepared c t p.δ (fun i => (X i).1))
    (ht : c.n+c.sample.r ≤ U.card) (hu : U.card ≤ m) (hmass : (m:ℝ) ≤ p.f*t)
    (hcross : SqPrCross (SqPrLetters (fun i => (X i).1))
      (SqPrCoeffs SqPrDifference (fun i => (X i).1)) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ m c.plan.cross U)
    (hoff : SqTgOffsets O U (fun i => z (X i).2) (Y 0))
    (he : SqAnEntropy c.d c.q B n h z q Y V M (SqPrRate t p.α) H)
    (ha : SqAnObserved n h z mask q Y V M (SqPrRate t p.α) X)
    (hp : SqAnProgressions z mask q Y V h)
    (hpfx : ∀ S ⊆ U, (U \ S).card ≤ c.sample.r →
      SqAnPrefix S (fun j i => mask j (X i).2) V (SqPrRate t p.α))
    (hm : 1 ≤ M) (hk : V+1 ≤ M^p.k) :
    ∃ S ⊆ U, c.n ≤ S.card ∧ (U \ S).card ≤ c.sample.r ∧
      SqRdRounded c t p.a p.K p.colors p.κ p.α
        (fun i => (X i).1) (fun i => z (X i).2) U S v e g W := by
  have hpu := hpfx U (Subset.refl _) (by simp)
  obtain ⟨hf,hi⟩ := s.inputs hd hq hw ho ht he ha hp hpu hm hk
  obtain ⟨ht',hm'⟩ := s.mass hmass
  refine hw.select (P := t^110) s.calibration hf hcurve hd hq ho (hu.trans ht') (Nat.cast_le.mpr hu) hm'
    hcross hoff hi ht ?_ le_rfl ?_
  · intro S _ hn _
    exact SqRd_coarse_priced hd hq s.time s.length s.lengthUpper ha.1 (s.count.trans hn)
  · intro S hs _ hl
    exact s.patch.band ha he hp (hpfx S hs hl) s.time s.calibration.size.logOne
      s.length s.lengthUpper hm s.rate hk s.fees.1 s.fees.2

end




section
open Finset
variable {ι π I D Ω Γ : Type*} [Fintype ι] [Fintype D] [Fintype Ω] [AddCommGroup Γ]
    [DecidableEq I] {R : π → ι → ℤ} {l : π → ℤ} {r : ι → ℝ}
    {t d j B Q V V₀ M h n k J i₀ : ℕ} {K H κ α b F ε Λ w δ : ℝ} {c : SqPrSizes}
    {X : I → SqAnPop ι D Ω B} {z : Ω → ℤ} {T S U : Finset I}
    {mask : ℕ → Ω → Prop} {P : ℕ → ℕ} {Y : ℕ → ℝ}
    {level : I → ℕ} {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

omit [Fintype Ω] [DecidableEq I] in
lemma SqTgSurvivor_prefix
    (hs : SqPrSurvive c (SqPrLetters (fun i => (X i).1))
      (SqPrCoeffs SqPrDifference (fun i => (X i).1)) level J V₀ i₀
      (SqPrRate t α) δ U S (Fin c.a))
    (hst : S ⊆ T) (hv : V ≤ V₀)
    (hmask : ∀ j < V, ∀ i ∈ T, level i < i₀+j+1 → mask j (X i).2) :
    SqAnPrefix S (fun j i => mask j (X i).2) V (SqPrRate t α) := by
  classical
  let m := fun j i => if j < V then mask j (X i).2 else True
  have hm : ∀ j < V₀, ∀ i ∈ S, level i < i₀+j+1 → m j i := by
    intro j _ i hi hl
    unfold m
    split
    · exact hmask _ ‹_› i (hst hi) hl
    · trivial
  intro j hj
  have hsub (p q : I → Prop) [DecidablePred p] [DecidablePred q] (he : ∀ i, p i → q i) :
      ((S.filter p).card:ℝ) ≤ (S.filter q).card := by
    refine Nat.cast_le.mpr (card_le_card (fun i hi => ?_))
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,he i hp⟩
  refine (hs.virtual m hm j (hj.trans_le hv)).trans ?_
  refine @hsub _ _ (fun i => Classical.propDecidable _) (fun i => Classical.propDecidable _) ?_
  intro i hi
  simpa [m,hj] using hi

theorem SqTgApply
    (hs : SqPrSized c) (hD : Fintype.card ι = c.d) (hq : Fintype.card D = c.q)
    (hα : c.q = SqTgQ α t) (hα' : α ≤ 1/4) (hl : 1 ≤ Real.log t)
    (hwin : SqTgWindow b K F κ ε c.M) (hn : 2/5*(b*t) ≤ (c.n:ℝ))
    (hf : SqTgCalibrated t d j (SqTgPrice j k) B Q c κ α K ε (Y 0) Λ w)
    (hmodel : SqAnModel R ((Q:ℝ) • r) v e g A (c.s/B) (Y 0))
    (hrel : SqAnRelations R l Q v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hQ : (c.q:ℝ)*B*Q ≤ Y 0)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) K)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ))
    (hg : SqPrComplete c (fun i => (X i).1))
    (ht : ∀ S ⊆ T, (T \ S).card ≤ c.sample.r →
      SqPrSurvive c (SqPrLetters (fun i => (X i).1))
        (SqPrCoeffs SqPrDifference (fun i => (X i).1)) level J V₀ i₀
        (SqPrRate t α) δ U S (Fin c.a))
    (ho : SqAnObserved n h z mask P Y V M (SqPrRate t α) X)
    (he : SqAnEntropy c.d c.q B n h z P Y V M (SqPrRate t α) H)
    (hp : SqAnProgressions z mask P Y V h)
    (hv : V ≤ V₀)
    (hmask : ∀ j < V, ∀ i ∈ T, level i < i₀+j+1 → mask j (X i).2)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t) (hn' : 2*n ≤ c.n)
    (hm : 1 ≤ M) (hk : V+1 ≤ M^k) :
    let b' := SqTgList c t (SqTgPrice j k) κ
    let p' := SqTgSchedule b' t (SqTgScale α d t) d (SqTgPrice j k)
    SqTgInputs b' A (SqTgBase v e g X z) T ∧
    ∃ (f : ℕ) (S : Finset I) (tags : Fin f → I → ℤ) (y : Fin f → SqAnSpace R),
      SqTgChosen b' p' A (SqTgBase v e g X z) T S tags y ∧
      SqPrSurvive c (SqPrLetters (fun i => (X i).1))
        (SqPrCoeffs SqPrDifference (fun i => (X i).1)) level J V₀ i₀
        (SqPrRate t α) δ U S (Fin c.a) ∧
      SqAnPrefix S (fun j i => mask j (X i).2) V (SqPrRate t α) ∧
      S ⊆ T ∧ (T \ S).card ≤ c.sample.r ∧ c.n ≤ S.card ∧
      b'.budget ≤ c.sample.r ∧ f < d ∧ (f:ℝ) ≤ Real.log t := by
  have hT := ht T Subset.rfl (by simp)
  have hpfx := SqTgSurvivor_prefix hT Subset.rfl hv hmask
  have hi := SqTgObserved_inputs hs hD hq hα hα' hl hwin hn hf hmodel hrel hgen hr hb
    hQ hrob hlen hg.1 hT.tests ho he hp hpfx hh hh' (hn'.trans (Nat.le_of_add_right_le hT.tests)) hm hk
  obtain ⟨f,S,tags,y,hc,hnS,hcard,hbudget,hf'⟩ := SqTgPruned_select hs hT.tests hf.scale hi
  have hS := hc.thin.1
  have hcut : (T \ S).card ≤ c.sample.r := by
    rw [card_sdiff_of_subset hS]
    omega
  have hs' := ht S hS hcut
  exact ⟨hi,f,S,tags,y,hc,hs',SqTgSurvivor_prefix hs' hS hv hmask,hS,hcut,hnS,hbudget,
    hf',(Nat.cast_le.mpr hf'.le).trans hf.tags⟩

end




section
open Finset
universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π Ω : Type*} [Fintype T] [Fintype A] [Fintype Ω]
  [AddCommGroup Γ] {p : SqRdSetup} {c : SqPrSizes} {t B Q n h V M : ℕ} {S U : Finset ι}
  {H : ℝ} {X : ι → SqAnPop A T Ω B} {mask : ℕ → Ω → Prop} {q : ℕ → ℕ} {Y : ℕ → ℝ}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : Ω → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    [Fintype ι] [DecidableEq ι] [Nonempty A] [IsAddTorsionFree Γ]
    {Z : Type*} [Fintype Z] {O : ι → Z → ℝ} {I : Finset ι}
    {level : ι → ℕ} {J V₀ i₀ : ℕ} {loss : ℝ}

abbrev SqRdSurvives (p : SqRdSetup) (c : SqPrSizes) (t : ℕ) (x : ι → T → SqMdDraw A B)
    (level : ι → ℕ) (J V₀ i₀ : ℕ) (loss : ℝ) (I S : Finset ι) :=
  SqPrSurvive c (SqPrLetters x) (SqPrCoeffs SqPrDifference x) level J V₀ i₀
    (SqPrRate t p.α) loss I S (Fin c.a)

structure SqRdWitness {N : ℕ} (p : SqRdSetup) (c : SqPrSizes) (t : ℕ)
    (x : ι → T → SqMdDraw A B) (z : ι → ℤ) (U S : Finset ι) (v : A → Γ) (e g : Γ)
    (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R) :
    Prop where
  chosen : SqTgChosen (SqTgList c t p.colors p.κ) (SqRdTagPlan c t p.K p.colors p.κ p.α)
    W (SqRdBaseRows v e g x z) U S tags y
  cap : N < p.K
  full : SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y)
  rounding : SqCvGroupRound (SqRdTaggedRows v e g x z tags S) p.a
  bounds : SqRdCellBounds (SqCvGroupSpace (SqRdTaggedRows v e g x z tags S)) p.Λ p.u p.a t

structure SqRdApplied (p : SqRdSetup) (c : SqPrSizes) (t : ℕ) (x : ι → T → SqMdDraw A B)
    (z : ι → ℤ) (U S : Finset ι) (v : A → Γ) (e g : Γ)
    (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) : Prop where
  inputs : SqTgInputs (SqTgList c t p.colors p.κ) W (SqRdBaseRows v e g x z) U
  sub : S ⊆ U
  thin : (U \ S).card ≤ c.sample.r
  witness : ∃ (N : ℕ) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R),
    SqRdWitness p c t x z U S v e g W tags y

omit [Fintype Ω] [Fintype Z] [Fintype ι] [Nonempty A] [IsAddTorsionFree Γ] in
theorem SqRdApplied.rounded {x : ι → T → SqMdDraw A B} {z : ι → ℤ}
    (h : SqRdApplied p c t x z U S v e g W) :
    SqRdRounded c t p.a p.K p.colors p.κ p.α x z U S v e g W := by
  obtain ⟨N,tags,y,hc⟩ := h.witness
  exact ⟨N,tags,y,hc.chosen,hc.cap,hc.full,hc.rounding⟩

theorem SqRdStage.apply (s : SqRdStage p c t B n h H)
    (hcurve : SqRdCurve.{uι,uΓ} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hw : SqRdModel c t B Q p.D (Y 0) R b r (fun i => z (X i).2) U v e g W)
    (hg : SqPrComplete c (fun i => (X i).1))
    (ho : SqRdDrawn t c.n (SqRdRoot c.q) (fun i => (X i).1))
    (hu : U ⊆ I) (hmass : (I.card:ℝ) ≤ p.f*t)
    (hcross : SqPrCross (SqPrLetters (fun i => (X i).1))
      (SqPrCoeffs SqPrDifference (fun i => (X i).1)) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ I.card c.plan.cross U)
    (hoff : SqTgOffsets O U (fun i => z (X i).2) (Y 0))
    (ht : ∀ S ⊆ U, (U \ S).card ≤ c.sample.r →
      SqRdSurvives p c t (fun i => (X i).1) level J V₀ i₀ loss I S)
    (he : SqAnEntropy c.d c.q B n h z q Y V M (SqPrRate t p.α) H)
    (ha : SqAnObserved n h z mask q Y V M (SqPrRate t p.α) X)
    (hp : SqAnProgressions z mask q Y V h)
    (hv : V ≤ V₀)
    (hmask : ∀ j < V, ∀ i ∈ U, level i < i₀+j+1 → mask j (X i).2)
    (hm : 1 ≤ M) (hk : V+1 ≤ M^p.k) :
    ∃ S, SqRdApplied p c t (fun i => (X i).1) (fun i => z (X i).2) U S v e g W ∧
      SqRdSurvives p c t (fun i => (X i).1) level J V₀ i₀ loss I S ∧
      SqAnPrefix S (fun j i => mask j (X i).2) V (SqPrRate t p.α) := by
  obtain ⟨hl,hu'⟩ := s.calibration.scalar hw.ratio
  have hf := s.tags _ _ hl (zero_lt_one.trans_le hw.scalar)
  have hc := s.calibration
  obtain ⟨hi,N,S,tags,y,hc',hs,hpfx,hsub,hthin,hn,_,hN,_⟩ := SqTgApply hc.sized hd hq
    s.draws s.small hc.size.logOne s.window s.sample hf hw.model hw.relations hw.generate
    hw.phase hw.bound hu' hw.robust hw.length hg ht ha he hp hv hmask s.length s.lengthUpper
    s.count hm hk
  have hco := SqRd_coarse_priced hd hq s.time s.length s.lengthUpper ha.1 (s.count.trans hn)
  have hsc := s.patch.band ha he hp hpfx s.time hc.size.logOne s.length s.lengthUpper
    hm s.rate hk s.fees.1 s.fees.2
  obtain ⟨ht',hm'⟩ := s.mass hmass
  have h₀ := card_le_card hu
  obtain ⟨hfull,hround,hbounds⟩ := hw.bounds hc (s.tagFit hf) hcurve hd hq (SqRd_prepared hc hd hq hg.1 ho)
    (h₀.trans ht') (Nat.cast_le.mpr h₀) hm' hcross hoff hi hc' hn hco
    le_rfl hsc
  exact ⟨S,⟨hi,hsub,hthin,N,tags,y,hc',hN,hfull,hround,hbounds⟩,hs,hpfx⟩

end




section
open Finset

variable {ι T A : Type*} [Fintype T] [Fintype A] [DecidableEq ι]
    {p : SqRdSetup} {c : SqPrSizes} {t B n h J V s : ℕ} {S U I : Finset ι}
    {level : ι → ℕ} {x : ι → T → SqMdDraw A B} {z₀ z : ι → ℤ}
    {H loss K : ℝ} {a : ℕ}

def SqRdOffsetChoice (O : ι → Fin a → ℝ) (z₀ : ι → ℤ) : Prop :=
  ∀ (T : Finset ι) (z : ι → ℤ) (k : ℤ), k ≠ 0 → (∀ i ∈ T, z₀ i = k*z i) →
    ∀ L : ℝ, SqTgOffsets O T z L

omit [Fintype T] [Fintype A] [DecidableEq ι] in
theorem SqRd_offsets (ha : a = 2) (z₀ : ι → ℤ) :
    ∃ O : ι → Fin a → ℝ, SqRdOffsetChoice O z₀ := by
  subst a
  exact ⟨SqTgOffsetPair (fun i => (z₀ i:ℝ)),fun _ _ _ hk hz => SqTgOffsets_trim hk hz⟩

structure SqRdTrim (p : SqRdSetup) (c : SqPrSizes) (t : ℕ)
    (x : ι → T → SqMdDraw A B) (z₀ : ι → ℤ) (level : ι → ℕ) (J V s : ℕ)
    (loss : ℝ) (I U : Finset ι) : Prop where
  sub : U ⊆ I
  start : s < J
  prefixes : SqPrPrefix level J s (2*SqPrRate t p.α) U
  mass : (I.card:ℝ) ≤ U.card + 2*(J*SqPrRate t p.α) + c.d*(c.q:ℝ)^(-(11/10:ℝ))
  offsets : ∃ O : ι → Fin c.a → ℝ, SqRdOffsetChoice O z₀ ∧
    SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ I.card c.plan.cross U
  survive : ∀ S ⊆ U, (U \ S).card ≤ c.sample.r → SqRdSurvives p c t x level J V s loss I S

theorem SqRd_trim (hp : SqPrLayer c t p.α p.β loss K x) (ha : c.a = 2) (z₀ : ι → ℤ)
    (hI : p.β*t ≤ I.card) (hJ : (J:ℝ)+V ≤ K*(t:ℝ)^(1/10:ℝ))
    (hl : ∀ i ∈ I, level i < J) :
    ∃ (s : ℕ) (U : Finset ι), SqRdTrim p c t x z₀ level J V s loss I U := by
  obtain ⟨O,hO⟩ := SqRd_offsets ha z₀
  obtain ⟨U,hu,s,hs,hprefix,hm,hcross,hsub⟩ := hp.2 I hI J V hJ level hl O
  exact ⟨s,U,hu,hs,hprefix,hm,⟨O,hO,hcross⟩,hsub⟩

theorem SqRdTrim.initial (h : SqRdTrim p c t x z₀ level J V s loss I U) :
    SqRdSurvives p c t x level J V s loss I U :=
  h.survive U Subset.rfl (by simp)

theorem SqRdTrim.start_le (h : SqRdTrim p c t x z₀ level J V s loss I U)
    (i : ι) (hi : i ∈ U) : s ≤ level i :=
  h.prefixes.2.1 i hi

end




section
open Finset
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}

abbrev SqRdPopMain (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) := fun i => (X i).1
abbrev SqRdPopLevel (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) := fun i => w (X i).2.1
abbrev SqRdPopRaw (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) :=
  fun i => SqAnRawScalar Q L w (X i).2
abbrev SqRdPopNorm (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (s : ℕ) :=
  fun i => SqAnNormScalar Q L w s (X i).2
abbrev SqRdPopScalarPrefix (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (s : ℕ) :=
  fun j i => SqAnMask Q L w s j (X i).2

structure SqRdSurvey (p : SqRdSetup) (c : SqPrSizes) (t B n h : ℕ)
    (Q L : ℕ → ℕ) (V M : ℕ) (H : ℝ) : Prop where
  survey : SqAnSurvey c.d c.q B n h Q L V M (SqPrRate t p.α) H
  jumps : 1 ≤ M
  depth : V+1 ≤ M^p.k
  ratio : ∀ s < V, (c.q:ℝ)^2*SqAnSteps Q s (V-s)*t^2 ≤ SqAnScales Q L s 0

def SqRdPopulation (p : SqRdSetup) (c : SqPrSizes) (t n h V M : ℕ) (loss Z : ℝ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) : Prop :=
  SqPrLayer c t p.α p.β loss Z (SqRdPopMain X) ∧
  SqRdDrawn t c.n (SqRdRoot c.q) (SqRdPopMain X) ∧
  SqAnPopulation Q L w V n h M (SqPrRate t p.α) X

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] [Fintype A] [Fintype T] in
theorem SqRdSurvey.make {F : ℕ}
    (hs : SqRdStage p c t B n h H)
    (ha : SqAnSurvey c.d c.q B n h Q (SqAnLevelScales Q V F) V M (SqPrRate t p.α) H)
    (hm : 1 ≤ M) (hk : V+1 ≤ M^p.k) (hf : t^4 ≤ F) :
    SqRdSurvey p c t B n h Q (SqAnLevelScales Q V F) V M H := by
  refine ⟨ha,hm,hk,?_⟩
  intro i hi
  have hh : 1 ≤ F := (one_le_pow₀ hs.time).trans hf
  have ht : (c.q:ℝ) ≤ t := Nat.cast_le.mpr hs.calibration.size.drawsUpper
  have hr : (t:ℝ)^4 ≤ F := by exact_mod_cast hf
  refine le_trans ?_ (SqAnNormalize_separate ha.levels hi hh)
  calc
    _ = (SqAnSteps Q i (V-i):ℝ)*((c.q:ℝ)^2*t^2) := by ring
    _ ≤ (SqAnSteps Q i (V-i):ℝ)*((t:ℝ)^2*t^2) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdTrim.raw (ht : SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X)
    J V s loss I U) (ha : SqAnIntegerLevels Q L V H) (hw : ∀ i, w i ≤ V)
    (i : ι) (hi : i ∈ U) :
    SqRdPopRaw X i = (Q s:ℤ)*SqRdPopNorm X s i :=
  (SqAnNormScalar_mul ha (X i).2 (ht.start_le i hi) (hw _)).symm

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdTrim.mask (ht : SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X)
    J V s loss I U) (j : ℕ) (_ : j < V-s)
    (i : ι) (hi : i ∈ U) (hl : SqRdPopLevel X i < s+j+1) :
    SqAnMask Q L w s j (X i).2 :=
  ⟨ht.start_le i hi,Nat.le_of_lt_succ hl⟩

end




section
open Filter

structure SqRdLadder (α : ℝ) (t V : ℕ) (Q : ℕ → ℕ) : Prop where
  start : Q 0 = 1
  positive : ∀ i, i ≤ V → 0 < Q i
  divides : ∀ i j, i ≤ j → j ≤ V → Q i ∣ Q j
  jump : ∀ j, j < V → (Q (j+1):ℝ) ≤ Real.exp (SqRdStep α t) * Q j

variable {α β H J Z : ℝ} {Q L : ℕ → ℕ} {t V q F : ℕ}

theorem SqRdLadder.power (hα : α ≤ 1/10) (F : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (V : ℕ) (Q : ℕ → ℕ), SqRdLadder α t V Q →
      SqAnIntegerLevels Q (SqAnLevelScales Q V (t^F)) V (SqRdStepCost α t) := by
  have hp : 0 < 1-1/10-(α/1000)/3 := by linarith
  filter_upwards [SqRd_polylog hp (2*F) 1,eventually_ge_atTop (1:ℕ)] with t ht ht'
  intro V Q h
  have hs : 0 < (t:ℝ) := by positivity
  have hx : 0 < SqRdStep α t := Real.rpow_pos_of_pos hs _
  refine SqAnLevelScales_build h.start h.positive h.divides (one_le_pow₀ ht')
    (by unfold SqRdStepCost; positivity) ?_ h.jump
  have hh : ((t^F:ℕ):ℝ)^2 = Real.exp (2*(F:ℝ)*Real.log t) := by
    rw [Nat.cast_pow,mul_assoc,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hs]
  rw [hh,← Real.exp_add,Real.exp_le_exp]
  rw [pow_one] at ht
  change _ ≤ SqRdStep α t at ht
  unfold SqRdStepCost
  linarith only [ht]

theorem SqRd_stagger_price (h : SqAnIntegerLevels Q L V H) :
    Real.log (L 0) ≤ H*V := by
  have hh := SqAnStagger_entropy (R := fun j => (L j:ℝ)) h.stagger (le_refl V)
  have he : (L V:ℝ) = Q V := h.stagger.last
  rw [he,mul_comm (Real.exp _)] at hh
  have hp : 0 < (Q V:ℝ) := by exact_mod_cast h.stagger.pos V le_rfl
  have hp' : 0 < (L 0:ℝ) := SqAnStagger_pos (R := fun j => (L j:ℝ)) h.stagger (Nat.zero_le V)
  exact (Real.log_le_iff_le_exp hp').mpr (le_of_mul_le_mul_left hh hp)

theorem SqRd_tower_small (hα : 0 < α) (hβ : 0 < β) (Z : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ V : ℕ, (V:ℝ) ≤ Z*(t:ℝ)^(1/10:ℝ) →
      100000*(SqRdStepCost α t*V) ≤ β*t := by
  filter_upwards [SqRd_polylog (by positivity : 0 < (α/1000)/3) (200000*Z/β) 0,
    eventually_ge_atTop (1:ℕ)] with t ht ht'
  simp only [pow_zero,mul_one] at ht
  have ht0 : 0 < (t:ℝ) := by positivity
  intro V hv
  have hr : 0 < SqRdStep α t := Real.rpow_pos_of_pos ht0 _
  have hx : (t:ℝ)^((α/1000)/3)*(t:ℝ)^(1/10:ℝ)*SqRdStep α t = t := by
    unfold SqRdStep
    rw [← Real.rpow_add ht0,← Real.rpow_add ht0]
    convert Real.rpow_one (t:ℝ) using 2
    ring
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hβ).mp ht)
    (by positivity : 0 ≤ (t:ℝ)^(1/10:ℝ)*SqRdStep α t)
  unfold SqRdStepCost
  linarith only [hh,mul_le_mul_of_nonneg_right hv hr.le,congrArg (β * ·) hx]

end


section
open Finset

open Filter
open scoped Classical BigOperators

noncomputable def SqAnTower.plan (α : ℝ) (t J K F : ℕ) : SqAnTower :=
  ⟨t,J,K,F,sqMJumpBase α t,sqMJumpTop α t⟩

noncomputable def SqAnTower.actual (α : ℝ) (t J F : ℕ) : SqAnTower :=
  SqAnTower.plan α t J (⌈(t:ℝ)^(1/10:ℝ)⌉₊-1) F

variable {α D : ℝ} {T : SqAnTower} {t J K F j : ℕ}

theorem SqAnTower.plan_ladder (h : sqMJumpScale α D t) (hd : 1 ≤ D)
    (J K F : ℕ) :
    let T := SqAnTower.plan α t J K F
    SqRdLadder α t T.V T.Q := by
  let T := SqAnTower.plan α t J K F
  refine ⟨T.Q_zero,fun i _ => T.Q_pos i,fun _ _ h _ => T.Q_dvd h,?_⟩
  intro i _
  have hx : Real.log (sqMJump T.base T.cut i) ≤ SqRdStep α t := by
    refine (h.jump i).trans ?_
    rw [SqRdStep,show 1-1/10-α/1000/3 = 9/10-α/3000 by ring]
    exact div_le_self (by positivity) hd
  have hp : (0:ℝ) < sqMJump T.base T.cut i := Nat.cast_pos.mpr (sqMJump_pos _ _ _)
  change (T.Q (i+1):ℝ) ≤ _ * T.Q i
  rw [T.Q_succ,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hp).mp hx) (Nat.cast_nonneg _)

theorem SqAnTower.plan_total (h : sqMJumpScale α D t) (J K F : ℕ) (i : ℕ) :
    Real.log ((SqAnTower.plan α t J K F).Q i) ≤ i*(SqRdStep α t/D) := by
  rw [SqRdStep,show 1-1/10-α/1000/3 = 9/10-α/3000 by ring]
  exact h.total i

theorem SqAnTower.actual_L (α : ℝ) (ht : 1 ≤ t) (J F : ℕ) :
    (SqAnTower.actual α t J F).L = ⌈(t:ℝ)^(1/10:ℝ)⌉₊ := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hp _))

theorem SqAnTower.actual_L_bounds (α : ℝ) (ht : 1 ≤ t) (J F : ℕ) :
    let L := (SqAnTower.actual α t J F).L
    (t:ℝ)^(1/10:ℝ) ≤ L ∧ (L:ℝ) ≤ 2*(t:ℝ)^(1/10:ℝ) := by
  dsimp only
  rw [SqAnTower.actual_L α ht]
  have hw : (1:ℝ) ≤ (t:ℝ)^(1/10:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast ht) (by norm_num)
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

theorem SqAnTower.actual_V (α : ℝ) (ht : 1 ≤ t) (J F : ℕ) :
    ((SqAnTower.actual α t J F).V:ℝ) ≤ 2*(J:ℝ)*(t:ℝ)^(1/10:ℝ) := by
  rw [SqAnTower.V,Nat.cast_mul]
  change (J:ℝ)*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (SqAnTower.actual_L_bounds α ht J F).2
    (Nat.cast_nonneg (α:=ℝ) J)]

theorem SqAnTower.actual_height (α : ℝ) (ht : 1 ≤ t) (F : ℕ) (hj : j < J) :
    let T := SqAnTower.actual α t J F
    (T.endLevel j:ℝ)+T.V ≤ 4*(J:ℝ)*(t:ℝ)^(1/10:ℝ) := by
  let T := SqAnTower.actual α t J F
  have hu : (T.endLevel j:ℝ) ≤ T.V := Nat.cast_le.mpr (SqAnTower.end_le (T:=T) hj)
  dsimp only
  linarith only [hu,SqAnTower.actual_V α ht J F]

theorem SqAnTower.actual_total (h : sqMJumpScale α D t) (ht : 1 ≤ t)
    (hd : 0 < D) (hJ : 2*(J:ℝ) ≤ D) (F : ℕ) :
    let T := SqAnTower.actual α t J F
    Real.log (T.Q T.V) ≤ (t:ℝ)^(1-α/3000) := by
  let T := SqAnTower.actual α t J F
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hv : (T.V:ℝ) ≤ D*(t:ℝ)^(1/10:ℝ) :=
    (SqAnTower.actual_V α ht J F).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  refine (SqAnTower.plan_total h J T.K F T.V).trans ?_
  unfold SqRdStep
  rw [← mul_div_assoc,div_le_iff₀ hd]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc,← Real.rpow_add hp,show 1/10+(1-1/10-α/1000/3) = 1-α/3000 by ring,mul_comm]

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {α D U C C' : ℝ} {a d n t k J F : ℕ}

theorem SqAnTower.sample_size (hα : 0 < α) (ha : α ≤ 1) (hC : 1 ≤ C)
    (C' : ℝ) (hk : 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∀ a d : ℕ, (a:ℝ)*Real.log t ≤ C*t →
    (t:ℝ) ≤ C'*a*Real.log t → d ≤ a →
      (t:ℝ) ≤ a*(Real.log (t:ℝ))^2 ∧ a ≤ t^k ∧ SqMdQ α t ≤ t ∧
        ((d:ℝ)+1)*Real.log t ≤ (2*C)*t := by
  filter_upwards [SqMdLog_eventually 1,SqMdLog_eventually C',SqMdQ_bounds hα,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with t h₁ h₂ hq ht ht'
  intro a d ha' hu hd
  have hp := zero_lt_one.trans_le h₁
  have h₃ : (1:ℝ) ≤ t := by exact_mod_cast ht'
  refine ⟨hu.trans ?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a*Real.log t by positivity)]
  · have hw : (a:ℝ) ≤ (t:ℝ)^2 :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans
        (ha'.trans ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (pow_two _).ge))
    exact (by exact_mod_cast hw : a ≤ t^2).trans (Nat.pow_le_pow_right ht' (by omega))
  · have he := hq.2.2.trans (Real.rpow_le_rpow_of_exponent_le h₃ ha)
    rw [Real.rpow_one] at he
    exact_mod_cast he
  have hv := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hp.le).trans ha'
  have he := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₃))
  linarith only [hv,he,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)]


structure SqAnTower.TestScale (T : SqAnTower) (α D U C C' : ℝ) (k : ℕ) : Prop where
  time : 2 ≤ T.t
  order : T.base ≤ T.cut
  size : ∀ a d n : ℕ, (a:ℝ)*Real.log T.t ≤ C*T.t →
    (T.t:ℝ) ≤ C'*a*Real.log T.t → d ≤ a → (n:ℝ) ≤ D*(T.t:ℝ)^2 →
    SqMdSampleScale α D U 4 1 T.t n T.L a (SqMdQ α T.t) d k

theorem SqAnTower.test_scale (hα : 0 < α) (ha : α ≤ 1) (hC : 1 ≤ C)
    (hr : 2*C*(α/1000) ≤ 1/100000) (hD : 0 ≤ D) (U C' : ℝ) (hk : 5 ≤ k)
    (J F : ℕ) : ∀ᶠ t : ℕ in atTop, (SqAnTower.actual α t J F).TestScale α D U C C' k := by
  filter_upwards [SqAnTower.sample_size hα ha hC C' hk,
    SqMdSampleScale_eventually hα hr hD U 4 1 2 hk,
    sqMJumpEventually hα ha (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (2:ℕ)] with t hs hu hj ht
  let T := SqAnTower.actual α t J F
  refine ⟨ht,hj.order,?_⟩
  intro a d n h₁ h₂ hd hn
  obtain ⟨hl,ha,hq,hw⟩ := hs a d h₁ h₂ hd
  obtain ⟨hv,hv'⟩ := SqAnTower.actual_L_bounds α (by omega : 1 ≤ t) J F
  have hv'' : (t:ℝ)^(1/10:ℝ) ≤ 2*T.L :=
    hv.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  exact hu n T.L a _ d hn hv'' hv' hl ha hq hw

end




section
open Filter

variable {α β H J Z : ℝ} {Q L : ℕ → ℕ} {t V q F B : ℕ} {c : SqPrSizes} {p : SqRdSetup}

theorem SqRd_tower_letters (h : SqPrSized c) (hb : 2 ≤ B) (hb' : B ≤ c.q) :
    c.d*(11+Real.log (c.q*(B:ℝ))) ≤ 3*c.d*Real.log c.q := by
  have hh : (11:ℝ) ≤ Real.log c.q := by
    rw [h.draws,Real.log_exp]
    linarith only [h.large]
  have hB : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have he := Real.log_le_log hB (Nat.cast_le.mpr hb')
  rw [Real.log_mul (zero_lt_one.trans_le h.q1).ne' hB.ne']
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) c.d),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) c.d)]

theorem SqRd_tower_main (h : SqPrSized c) (hb : 2 ≤ B) (hb' : B ≤ c.q)
    (ht : 1 ≤ t) (ha : 0 < α) (hq : c.q = SqTgQ α t)
    (he : 100000*J*α ≤ β) (hd : (c.d:ℝ)*Real.log t ≤ J*t) :
    100000*(c.d*(11+Real.log (c.q*(B:ℝ)))) ≤ 3*(β*t) := by
  have hl := SqRd_log_q ha ht
  rw [← hq] at hl
  have hx := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) c.d)
  have hy := mul_le_mul_of_nonneg_left hd ha.le
  have hz := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) t)
  linarith only [SqRd_tower_letters h hb hb',hx,hy,hz]

theorem SqRd_tower_price (h : SqRdStage p c t B (c.n/2) (SqRdFlatLength t) H)
    (hh : SqAnIntegerLevels Q L V H) (ha : 0 < p.α)
    (he : 100000*J*p.α ≤ p.β) (hd : (c.d:ℝ)*Real.log t ≤ J*t)
    (hr : 100000*(H*V) ≤ p.β*t) (ht : 100000 ≤ p.β*t) :
    c.d*(11+Real.log (c.q*(B:ℝ)))+21+Real.log (2*(L 0:ℝ)) ≤ ((c.n/2:ℕ):ℝ)/200 := by
  have hc := h.calibration
  have hm := SqRd_tower_main hc.sized hc.range hc.rangeUpper h.time ha h.draws he hd
  have hl : 0 < (L 0:ℝ) := SqAnStagger_pos (R := fun j => (L j:ℝ)) hh.stagger (Nat.zero_le V)
  have hn : (c.n:ℝ) ≤ 2*((c.n/2:ℕ):ℝ)+1 := by exact_mod_cast
    (show c.n ≤ 2*(c.n/2)+1 by omega)
  rw [Real.log_mul (by norm_num) hl.ne']
  linarith only [hm,SqRd_stagger_price hh,hr,ht,h.sample,hn,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem SqRd_stage_survey (hα : 0 < p.α) (hs : p.α ≤ 1/10) (hb : 0 < p.β)
    (he : 100000*J*p.α ≤ p.β) (hk : (20000:ℝ) ≤ p.α*p.k) (Z : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (c : SqPrSizes) (B V : ℕ) (Q L : ℕ → ℕ),
      SqRdStage p c t B (c.n/2) (SqRdFlatLength t) (SqRdStepCost p.α t) →
      (c.d:ℝ)*Real.log t ≤ J*t → (V:ℝ) ≤ Z*(t:ℝ)^(1/10:ℝ) →
      SqAnIntegerLevels Q L V (SqRdStepCost p.α t) →
      SqAnSurvey c.d c.q B (c.n/2) (SqRdFlatLength t) Q L V (SqRdStride p.α t)
        (SqPrRate t p.α) (SqRdStepCost p.α t) ∧
        1 ≤ SqRdStride p.α t ∧ V+1 ≤ SqRdStride p.α t ^ p.k := by
  filter_upwards [SqRd_stride_size hα hk,SqRd_stride_levels Z,SqRd_stride_entropy hα hs,
    SqRd_tower_small hα hb Z,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (100000/p.β)]
    with t ht hl hcost hprice hh
  intro c B V Q L h hd hv hQ
  have hv' := hl V hv
  have hv'' : V ≤ t^3 := (Nat.le_of_succ_le hv').trans
    (by simpa using Nat.pow_le_pow_right h.time (by decide : 1 ≤ 3))
  exact ⟨⟨hQ,SqRd_tower_price h hQ hα he hd (hprice V hv) ((div_le_iff₀' hb).mp hh),
    hcost,h.calibration.size.flat_count hv''⟩,ht.1,hv'.trans ht.2⟩

end




section
open Filter

noncomputable abbrev SqRdDigits (p : SqRdSetup) (t : ℕ) := SqPrBase (SqTgQ p.α t)

variable {p : SqRdSetup} {α β κ ξ Λ u ε C G F D δ M J f : ℝ}
    {t a d N k j : ℕ}



structure SqRdRegime (p : SqRdSetup) (M J J' : ℝ) : Prop where
  fixed : SqRdFixed J p.Λ p.u p.ε p.C p.G p.F p.δ p.a p.α
  slope : 40*SqRdCrossConstant ≤ p.C
  window : SqTgWindow p.β p.D p.f p.κ p.ξ M
  mass : p.D*SqRdK ≤ 40*M
  list : 1 ≤ 4*(p.a:ℝ)*p.β
  entropy : 100000*J*p.α ≤ p.β
  dilation : (1111:ℝ) ≤ p.α*p.j
  jumps : (20000:ℝ) ≤ p.α*p.k
  stages : ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ,
    SqPrLarge t p.α p.β M J 2 → SqPrEnvelope t J d N → (t:ℝ) ≤ J'*d*Real.log t →
    SqRdStageAt p M t d N

theorem SqRdFixed.regime (h : SqRdFixed J Λ u ε C G F δ a α)
    (hc : 40*SqRdCrossConstant ≤ C) (hD : 1 ≤ D)
    (hb : 1 ≤ 4*(a:ℝ)*β) (he : 100000*J*α ≤ β) (f J' : ℝ) :
    ∃ (p : SqRdSetup) (M : ℝ), p.a = a ∧ p.α = α ∧ p.β = β ∧ p.f = f ∧ p.D = D ∧
      p.Λ = Λ ∧ p.u = u ∧ SqRdRegime p M J J' := by
  have ha := h.exponent
  have hJ := zero_lt_one.trans_le h.dimension
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) he
  obtain ⟨κ,ξ,M,hw,hm⟩ := SqTgWindow_exists hβ hD f (D*SqRdK/40)
  have hm' : D*SqRdK ≤ 40*M := (div_le_iff₀' (by norm_num : (0:ℝ) < 40)).mp hm
  obtain ⟨j,hj⟩ := SqTgStride_depth_exists ha
  obtain ⟨k,hk⟩ := SqRd_stride_pick ha
  have he' : 48*J*α ≤ β := by linarith only [he,mul_pos hJ ha]
  obtain ⟨K,hK⟩ := h.stages hc hw hm' hb he' hj J' k
  exact ⟨⟨a,K,j,k,β,f,κ,ξ,α,Λ,u,ε,C,G,F,D,δ⟩,M,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    h,hc,hw,hm',hb,he,hj,hk,hK⟩

theorem SqRd_count_at (h : SqPrEnvelope t J d N) (ht : 1 ≤ t) : N ≤ t^3 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh := zero_lt_one.trans_le ht'
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← SqRd_exp_pow hh]
  apply h.count.trans
  rw [Real.exp_le_exp]
  push_cast
  linarith only [Real.log_nonneg ht']

end




section
open Filter

noncomputable abbrev SqRdTrial (p : SqRdSetup) (M : ℝ) (t d N : ℕ) :=
  (SqRdAt p M t d N).n/2

structure SqRdEventAt (p : SqRdSetup) (M J loss Z : ℝ) (t d N : ℕ) : Prop where
  large : SqPrLarge t p.α p.β M J 2
  stage : SqRdStageAt p M t d N
  count : N ≤ t^3
  slack : ∀ (j V : ℕ) (m : ℝ), (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ) → p.β*t ≤ m →
    SqPrSlack (SqRdAt p M t d N) j V (SqPrRate t p.α) loss m
  survey : ∀ (V : ℕ) (Q L : ℕ → ℕ), (V:ℝ) ≤ Z*(t:ℝ)^(1/10:ℝ) →
    SqAnIntegerLevels Q L V (SqRdStepCost p.α t) →
    SqAnSurvey d (SqTgQ p.α t) (SqRdDigits p t) (SqRdTrial p M t d N)
      (SqRdFlatLength t) Q L V (SqRdStride p.α t) (SqPrRate t p.α) (SqRdStepCost p.α t) ∧
      1 ≤ SqRdStride p.α t ∧ V+1 ≤ SqRdStride p.α t ^ p.k

variable {p : SqRdSetup} {M J J' loss Z : ℝ} {t d N j V A : ℕ} {Q L : ℕ → ℕ}

theorem SqRdRegime.events (h : SqRdRegime p M J J') (hl : 0 < loss) (hu : loss ≤ 1/4) (Z : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ, SqPrEnvelope t J d N →
      (t:ℝ) ≤ J'*d*Real.log t → SqRdEventAt p M J loss Z t d N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hα := h.fixed.exponent
  have ha := h.fixed.exponentUpper
  have hb := h.window.lower
  have hm : 0 ≤ M := by linarith only [h.window.cap,h.window.robust]
  filter_upwards [h.stages,ht.eventually (SqPr_large_eventually hα hb M J 2),
    ht.eventually (SqPr_slack_eventually hα ha hb hm hl hu J Z 2),
    SqRd_stage_survey hα ha hb h.entropy h.jumps Z,
    eventually_ge_atTop (1:ℕ)] with t hs hlarge hslack hsurvey ht'
  intro d N henv hr
  have he := hs d N hlarge henv hr
  refine ⟨hlarge,he,SqRd_count_at henv ht',fun j V m => hslack d N j V m henv,?_⟩
  exact fun V Q L => hsurvey (SqRdAt p M t d N) (SqRdDigits p t) V Q L he henv.max

theorem SqRdEventAt.test (h : SqRdEventAt p M J loss Z t d N) :
    SqRdStage p (SqRdAt p M t d N) t (SqRdDigits p t) (SqRdTrial p M t d N)
      (SqRdFlatLength t) (SqRdStepCost p.α t) := h.stage

theorem SqRdEventAt.minimum (h : SqRdEventAt p M J loss Z t d N) :
    2 ≤ SqRdTrial p M t d N := by
  have hh := h.test.calibration.arity.2.1
  unfold SqRdTrial
  omega

theorem SqRdEventAt.power (h : SqRdEventAt p M J loss Z t d N)
    (hj : (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ))
    (hQ : SqAnIntegerLevels Q (SqAnLevelScales Q V (t^A)) V (SqRdStepCost p.α t))
    (hA : 4 ≤ A) :
    SqRdSurvey p (SqRdAt p M t d N) t (SqRdDigits p t) (SqRdTrial p M t d N)
      (SqRdFlatLength t) Q (SqAnLevelScales Q V (t^A)) V (SqRdStride p.α t)
      (SqRdStepCost p.α t) := by
  have hv : (V:ℝ) ≤ Z*(t:ℝ)^(1/10:ℝ) := by
    linarith only [hj,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨hs,hm,hk⟩ := h.survey V Q _ hv hQ
  exact SqRdSurvey.make h.test hs hm hk (Nat.pow_le_pow_right h.test.time hA)

end




section
open Finset
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}
  [Fintype ι] [Nonempty A] [AddCommGroup Γ] [IsAddTorsionFree Γ]
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

theorem SqRdStage.start (d : SqRdStage p c t B n h H)
    (hcurve : SqRdCurve.{uι,uΓ} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hy : SqRdSurvey p c t B n h Q L V M H) (hw : ∀ i, w i ≤ V)
    (ho : SqRdPopulation p c t n h V M loss Z X)
    (hI : (I.card:ℝ) ≤ p.f*t) (hJ : J ≤ V)
    (ht : SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X) J V s loss I U)
    (hm : SqAnModel R ((SqAnSteps Q s (V-s):ℝ) • r) v e g W
      (c.s/B) (SqAnScales Q L s 0))
    (hrel : SqAnRelations R b (SqAnSteps Q s (V-s)) v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (b i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ)) :
    ∃ S, SqRdApplied p c t (SqRdPopMain X) (SqRdPopNorm X s) U S v e g W ∧
      SqRdSurvives p c t (SqRdPopMain X) (SqRdPopLevel X) J V s loss I S ∧
      SqAnPrefix S (SqRdPopScalarPrefix X s) (V-s) (SqPrRate t p.α) := by
  have hs := ht.start.trans_le hJ
  have he := SqAnSurvey_entropy hy.survey hw ⟨s,hs⟩
  have ha := ho.2.2.2 ⟨s,hs⟩
  have hp := SqAnLevel_progressions hy.survey.levels hs.le w h
  have hmodel := d.model he (hy.ratio s hs) hm hrel hgen hr hb hrob hlen X U
  have hk : V-s+1 ≤ M^p.k := (Nat.add_le_add_right (Nat.sub_le V s) 1).trans hy.depth
  obtain ⟨O,hO,hcross⟩ := ht.offsets
  have hq' : (Q s:ℤ) ≠ 0 := by exact_mod_cast (hy.survey.levels.stagger.pos _ hs.le).ne'
  have hoff := hO U _ _ hq' (ht.raw hy.survey.levels hw) (SqAnScales Q L s 0)
  exact d.apply hcurve hd hq hmodel ho.1.1 ho.2.1 ht.sub hI hcross hoff
    ht.survive he ha hp (Nat.sub_le V s) ht.mask hy.jumps hk

end




section
open Finset
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}
  [Fintype ι] [Nonempty A]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] [Fintype ι] [Nonempty A] [Fintype T] in
theorem SqRd_image_torsion (R : π → A → ℤ) (b : A → ℝ) (σ Y : ℝ) :
    IsAddTorsionFree (SqAnImage R b σ Y) := by
  constructor
  intro n hn x y _ h
  apply Subtype.ext
  ext z
  change SqAnAction R b σ Y z x = SqAnAction R b σ Y z y
  apply nsmul_right_injective hn
  dsimp only at h ⊢
  rw [← map_nsmul,← map_nsmul,h]

def SqRdCanonical (p : SqRdSetup) (c : SqPrSizes) (t V s : ℕ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (U S : Finset ι)
    (R : π → A → ℤ) (r : A → ℝ) : Prop :=
  let b := (SqAnSteps Q s (V-s):ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales Q L s 0
  SqRdApplied p c t (SqRdPopMain X) (SqRdPopNorm X s) U S
    (SqAnLetter R b σ Y) (SqAnUnit R b σ Y) (SqAnGrade R b σ Y) (SqAnAction R b σ Y)

def SqRdList (p : SqRdSetup) (c : SqPrSizes) (t J V : ℕ) (loss : ℝ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (R : π → A → ℤ) (r : A → ℝ)
    (I : Finset ι) : Prop :=
  ∃ (s : ℕ) (U S : Finset ι),
    SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X) J V s loss I U ∧
    SqRdCanonical p c t V s X U S R r ∧
    SqRdSurvives p c t (SqRdPopMain X) (SqRdPopLevel X) J V s loss I S ∧
    SqAnPrefix S (SqRdPopScalarPrefix X s) (V-s) (SqPrRate t p.α)

theorem SqRdStage.layer (d : SqRdStage p c t B n h H)
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q) (ha : c.a = 2)
    (hy : SqRdSurvey p c t B n h Q L V M H) (hw : ∀ i, w i ≤ V)
    (ho : SqRdPopulation p c t n h V M loss Z X)
    (hJ : J ≤ V) (hj : (J:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ))
    (hr : ∀ i, SqAnDot (R i) r = (b i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ))
    (hI : p.β*t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*t)
    (hl : ∀ i ∈ I, SqRdPopLevel X i < J) :
    SqRdList p c t J V loss X R r I := by
  obtain ⟨s,U,ht⟩ := SqRd_trim (p := p) ho.1 ha (SqRdPopRaw X) hI hj hl
  let b₀ := (SqAnSteps Q s (V-s):ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales Q L s 0
  have : IsAddTorsionFree (SqAnImage R b₀ σ Y) := SqRd_image_torsion R b₀ σ Y
  have hm := SqAnImage_model R b₀ σ Y
  have hrel := SqAnImage_relations (SqAnSteps Q s (V-s)) σ Y hr
  have hg := SqAnImage_generate R b₀ σ Y
  obtain ⟨S,hs⟩ := d.start hcurve hd hq hy hw ho hI' hJ ht hm hrel hg hr hb hrob hlen
  exact ⟨s,U,S,ht,hs⟩

end




section
open Finset
open scoped Classical
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}
  [Fintype ι] [Nonempty A] [Nonempty T]

theorem SqRdStage.pop_probability
    (d : SqRdStage p c t B n (SqRdFlatLength t) H)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q) (hN : Fintype.card ι ≤ t^3)
    (hn : 2 ≤ n) (hy : SqRdSurvey p c t B n (SqRdFlatLength t) Q L V M H)
    (hw : ∀ i, w i ≤ V) :
    SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B =>
      ¬ SqAnPopulation Q L w V n (SqRdFlatLength t) M (SqPrRate t p.α) X) ≤ 4/(t:ℝ) := by
  have hh := d.calibration
  have hs : SqRdSize t c.n (Fintype.card A) (Fintype.card T) 0 (SqRdRoot c.q) := by
    rw [hd,hq]
    exact hh.size
  have hdf := hd.trans_le hh.arity.2.2
  have hd' : SqRdFlatLength t ≤ Fintype.card A := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [hs.flat_letters,Nat.cast_nonneg (α := ℝ) (SqRdFlatLength t)]
  have he : SqAnSurvey (Fintype.card A) (Fintype.card T) B n (SqRdFlatLength t)
      Q L V M (SqPrRate t p.α) H := by rw [hd,hq]; exact hy.survey
  have ha := SqAnPopulation_probability (I := ι) (ι := A) (D := T) (J := Ω) (Q := Q) (R := L)
    (v := w) hh.range d.length hn (hs.flat_count hN) (hs.flat_count hdf) hd' hs.flat_draws he hw
  have hh' : (t:ℝ)⁻¹ = Real.exp (-(Real.log t)) := by rw [Real.exp_neg,Real.exp_log hs.time]
  refine ha.trans ?_
  rw [div_eq_mul_inv,hh']
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hs.flat_length.1,hs.log])) (by norm_num)

theorem SqRdStage.probability
    (d : SqRdStage p c t B n (SqRdFlatLength t) H)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q) (hN : Fintype.card ι ≤ t^3)
    (hn : 2 ≤ n) (hy : SqRdSurvey p c t B n (SqRdFlatLength t) Q L V M H)
    (hw : ∀ i, w i ≤ V)
    (hp : SqPrProb (fun x : ι → T → SqMdDraw A B =>
      ¬ SqPrLayer c t p.α p.β loss Z x) ≤ 3/(c.d:ℝ)) :
    SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B =>
      ¬ SqRdPopulation p c t n (SqRdFlatLength t) V M loss Z X) ≤ 3/(c.d:ℝ)+7/(t:ℝ) := by
  let Ω' := SqAnLevelDraw Q L w
  let E := ι → SqAnPop A T Ω' B
  let f (X : E) := SqPrLayer c t p.α p.β loss Z (SqRdPopMain X)
  let g (X : E) := SqRdDrawn t c.n (SqRdRoot c.q) (SqRdPopMain X)
  let a (X : E) := SqAnPopulation Q L w V n (SqRdFlatLength t) M (SqPrRate t p.α) X
  have hh := d.calibration
  have hs : SqRdSize t c.n (Fintype.card A) (Fintype.card T) 0 (SqRdRoot c.q) := by
    rw [hd,hq]
    exact hh.size
  have hdf := hd.trans_le hh.arity.2.2
  have hf : SqAnProb (fun X => ¬ f X) ≤ 3/(c.d:ℝ) := by
    rw [← SqRd_prob_product Ω' (fun x : ι → T → SqMdDraw A B =>
      ¬ SqPrLayer c t p.α p.β loss Z x)] at hp
    exact hp
  have hg : SqAnProb (fun X => ¬ g X) ≤ 3/(t:ℝ) :=
    SqRd_drawn_extra Ω' hs hdf hN (by rw [hd,hq]; exact hh.entropy) hh.arity.2.1 hh.range
  have ha := d.pop_probability hd hq hN hn hy hw
  refine (SqAnProb_and f (fun X => g X ∧ a X)).trans ?_
  refine (add_le_add hf ((SqAnProb_and g a).trans (add_le_add hg ha))).trans_eq ?_
  ring

end




section
open Finset
open scoped Classical
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}
  [Fintype ι] [Nonempty A]

def SqRdEvery (p : SqRdSetup) (c : SqPrSizes) (t J V : ℕ) (loss : ℝ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) : Prop :=
  ∀ {π : Type*} (R : π → A → ℤ) (b : π → ℤ) (r : A → ℝ),
    (∀ i, SqAnDot (R i) r = (b i:ℝ)) → (∀ i, |r i| ≤ 1) →
    SqAnRobust R (SqTgErase c.q c.d) p.D →
    (∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ)) →
    ∀ I : Finset ι, p.β*t ≤ I.card → (I.card:ℝ) ≤ p.f*t →
    (∀ i ∈ I, SqRdPopLevel X i < J) → SqRdList p c t J V loss X R r I

theorem SqRdStage.every (d : SqRdStage p c t B n h H)
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q) (ha : c.a = 2)
    (hy : SqRdSurvey p c t B n h Q L V M H) (hw : ∀ i, w i ≤ V)
    (ho : SqRdPopulation p c t n h V M loss Z X)
    (hJ : J ≤ V) (hj : (J:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ)) :
    SqRdEvery p c t J V loss X := by
  intro π R b r hr hb hrob hlen I hI hI' hl
  exact d.layer hcurve hd hq ha hy hw ho hJ hj hr hb hrob hlen hI hI' hl

variable [Nonempty T]

theorem SqRdStage.every_probability
    (d : SqRdStage p c t B n (SqRdFlatLength t) H)
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q) (ha : c.a = 2)
    (hN : Fintype.card ι ≤ t^3) (hn : 2 ≤ n)
    (hy : SqRdSurvey p c t B n (SqRdFlatLength t) Q L V M H) (hw : ∀ i, w i ≤ V)
    (hJ : J ≤ V) (hj : (J:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ))
    (hp : SqPrProb (fun x : ι → T → SqMdDraw A B =>
      ¬ SqPrLayer c t p.α p.β loss Z x) ≤ 3/(c.d:ℝ)) :
    SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B =>
      ¬ SqRdEvery p c t J V loss X) ≤ 3/(c.d:ℝ)+7/(t:ℝ) := by
  refine (SqAnProb_mono ?_).trans (d.probability hd hq hN hn hy hw hp)
  exact fun _ hx ho => hx (d.every hcurve hd hq ha hy hw ho hJ hj)

end




section
open Filter
open scoped Classical
universe uι uA
variable {ι : Type uι} {A : Type uA} {T Ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T] [Fintype A] [Nonempty A]
  [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {p : SqRdSetup}
  {t d N j V F : ℕ} {Q L : ℕ → ℕ} {w : Ω → ℕ} {M J J' loss Z : ℝ}

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdEventAt.layer_probability (h : SqRdEventAt p M J loss Z t d N)
    (hd : Fintype.card A = d) (hq : Fintype.card T = SqTgQ p.α t) (hN : Fintype.card ι = N) :
    SqPrProb (fun x : ι → T → SqMdDraw A (SqRdDigits p t) =>
      ¬ SqPrLayer (SqRdAt p M t d N) t p.α p.β loss Z x) ≤ 3/(d:ℝ) :=
  h.large.layer_probability h.test.calibration.sized hd hq hN h.test.calibration.range h.slack

theorem SqRdEventAt.population_probability (h : SqRdEventAt p M J loss Z t d N)
    (hd : Fintype.card A = d) (hq : Fintype.card T = SqTgQ p.α t) (hN : Fintype.card ι = N)
    (hy : SqRdSurvey p (SqRdAt p M t d N) t (SqRdDigits p t) (SqRdTrial p M t d N)
      (SqRdFlatLength t) Q L V (SqRdStride p.α t) (SqRdStepCost p.α t))
    (hw : ∀ i, w i ≤ V) :
    SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q L w) (SqRdDigits p t) =>
      ¬ SqRdPopulation p (SqRdAt p M t d N) t (SqRdTrial p M t d N) (SqRdFlatLength t)
        V (SqRdStride p.α t) loss Z X) ≤ 3/(d:ℝ)+7/(t:ℝ) :=
  h.test.probability hd hq (hN.trans_le h.count) h.minimum hy hw (h.layer_probability hd hq hN)

theorem SqRdEventAt.every_probability (h : SqRdEventAt p M J loss Z t d N)
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a)
    (hd : Fintype.card A = d) (hq : Fintype.card T = SqTgQ p.α t) (hN : Fintype.card ι = N)
    (hy : SqRdSurvey p (SqRdAt p M t d N) t (SqRdDigits p t) (SqRdTrial p M t d N)
      (SqRdFlatLength t) Q L V (SqRdStride p.α t) (SqRdStepCost p.α t))
    (hw : ∀ i, w i ≤ V) (hj : j ≤ V) (hz : (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ)) :
    SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q L w) (SqRdDigits p t) =>
      ¬ SqRdEvery p (SqRdAt p M t d N) t j V loss X) ≤ 3/(d:ℝ)+7/(t:ℝ) :=
  h.test.every_probability hcurve hd hq rfl (hN.trans_le h.count) h.minimum hy hw hj hz
    (h.layer_probability hd hq hN)

theorem SqRdRegime.every_probability (h : SqRdRegime p M J J')
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a)
    (hl : 0 < loss) (hu : loss ≤ 1/4) (Z : ℝ) (hF : 4 ≤ F) :
    ∀ᶠ t : ℕ in atTop, ∀ (d N : ℕ), SqPrEnvelope t J d N →
      (t:ℝ) ≤ J'*d*Real.log t → ∀ {ι : Type uι} {A : Type uA} {T Ω : Type*}
      [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [Fintype T] [Nonempty T]
      [Fintype Ω] [DecidableEq Ω] [Nonempty Ω],
      Fintype.card A = d → Fintype.card T = SqTgQ p.α t → Fintype.card ι = N →
      ∀ (j V : ℕ) (Q : ℕ → ℕ) (w : Ω → ℕ), SqRdLadder p.α t V Q → (∀ i, w i ≤ V) →
      j ≤ V → (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ) →
      SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q (SqAnLevelScales Q V (t^F)) w)
        (SqRdDigits p t) => ¬ SqRdEvery p (SqRdAt p M t d N) t j V loss X) ≤
          3/(d:ℝ)+7/(t:ℝ) := by
  filter_upwards [h.events hl hu Z,SqRdLadder.power h.fixed.exponentUpper F] with t hs ht
  intro d N he hr ι A T Ω _ _ _ _ _ _ _ _ _ hd hq hN j V Q w hQ hw hj hz
  have hh := hs d N he hr
  exact hh.every_probability hcurve hd hq hN (hh.power hz (ht V Q hQ) hF) hw hj hz

end




section

universe uι uA
variable {J J' β f D α : ℝ} {a : ℕ}

noncomputable def SqRdMinMass (a : ℕ) : ℝ := 1/(4*(a:ℝ))

theorem SqRd_mass_bound (ha : 0 < (a:ℝ)) (hb : SqRdMinMass a ≤ β) :
    1 ≤ 4*(a:ℝ)*β :=
  (div_le_iff₀' (by positivity)).mp hb

theorem SqRd_choose_exponent (hJ : 1 ≤ J) (ha : 0 < (a:ℝ)) (hα : 0 < α) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ α ∧ 100000*J*α₀ ≤ SqRdMinMass a := by
  have hj := zero_lt_one.trans_le hJ
  have hb : 0 < SqRdMinMass a := by unfold SqRdMinMass; positivity
  exact ⟨min α (SqRdMinMass a/(100000*J)),by positivity,min_le_left _ _,
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩

def SqRdAdmits (J : ℝ) (a : ℕ) (α : ℝ) : Prop :=
  ∀ (β f D J' : ℝ), SqRdMinMass a ≤ β → 1 ≤ D →
    ∃ (p : SqRdSetup) (M : ℝ), p.a = a ∧ p.α = α ∧ p.β = β ∧ p.f = f ∧ p.D = D ∧
      SqRdCurve.{uι,uA} p.Λ p.u p.a ∧ SqRdRegime p M J J'

theorem SqRd_regime_pick (hJ : 1 ≤ J) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → 208 ≤ a ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → SqRdAdmits.{uι,uA} J a α := by
  obtain ⟨C,G,F,Λ,u,ε,δ,hc,n,hh⟩ := SqRd_pick.{uι,uA} hJ SqRdCrossConstant
  refine ⟨max 208 n,fun a ha => ?_⟩
  obtain ⟨ha',hn⟩ := max_le_iff.mp ha
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨hcurve,α₁,hα,hf⟩ := hh a hn
  obtain ⟨α₀,hα₀,he,hprice⟩ := SqRd_choose_exponent hJ ha0 hα
  refine ⟨ha',α₀,hα₀,fun α hα' hle β f D J' hb hd => ?_⟩
  have hj := zero_lt_one.trans_le hJ
  have hcost := (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ 100000*J)).trans (hprice.trans hb)
  obtain ⟨p,M,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hr⟩ := (hf α hα' (hle.trans he)).regime hc hd
    (SqRd_mass_bound ha0 hb) hcost f J'
  exact ⟨p,M,h₁,h₂,h₃,h₄,h₅,by rwa [h₆,h₇,h₁],hr⟩

theorem SqRd_regime_power (hJ : 1 ≤ J) (aMin : ℕ) :
    ∃ k : ℕ, aMin ≤ 2^k ∧ 208 ≤ 2^k ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → SqRdAdmits.{uι,uA} J (2^k) α := by
  obtain ⟨a₀,h⟩ := SqRd_regime_pick.{uι,uA} hJ
  have hh : max aMin a₀ < 2^(max aMin a₀) := Nat.lt_two_pow_self
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh.le
  exact ⟨max aMin a₀,h₁,h _ h₂⟩

end




section
open Finset Filter

variable {ι T A : Type*} [Fintype T] [Fintype A] [DecidableEq ι]
  {p : SqRdSetup} {c : SqPrSizes} {t B j V s d N : ℕ} {S U I : Finset ι}
  {level : ι → ℕ} {x : ι → T → SqMdDraw A B} {z : ι → ℤ}
  {M J J' loss ε Z : ℝ}

theorem SqRdTrim.total (h : SqRdTrim p c t x z level j V s loss I U)
    (hs : S ⊆ U) (ht : (U \ S).card ≤ c.sample.r) (hc : SqPrSized c) :
    (I.card:ℝ) ≤ S.card + 2*(j*SqPrRate t p.α) + 2*c.d := by
  rw [card_sdiff_of_subset hs] at ht
  have hh : (U.card:ℝ) ≤ S.card + c.sample.r := by
    exact_mod_cast (show U.card ≤ S.card + c.sample.r by omega)
  linarith only [h.mass,hh,hc.r_le,hc.rate_loss]

omit [Fintype T] [Fintype A] [DecidableEq ι] in
theorem SqRdRegime.total_loss (h : SqRdRegime p M J J') (he : 0 < ε) (Z : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (d N j V : ℕ) (m : ℝ), SqPrEnvelope t J d N →
      (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ) → p.β*t ≤ m →
      2*(j*SqPrRate t p.α)+2*d ≤ ε*m := by
  have hm : 0 ≤ M := by linarith only [h.window.cap,h.window.robust]
  have hs := SqPr_slack_eventually h.fixed.exponent h.fixed.exponentUpper h.window.lower
    hm (by positivity : 0 < min ε (1/4)) (min_le_right _ _) J Z 2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs] with t ht
  intro d N j V m henv hj hh
  have hb := h.window.lower
  have hm' : 0 ≤ m := le_trans (by positivity) hh
  exact ((ht d N j V m henv hj hh).budgets hm').2.2.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hm')

theorem SqRdTrim.retained (h : SqRdTrim p c t x z level j V s loss I U)
    (hs : S ⊆ U) (ht : (U \ S).card ≤ c.sample.r) (hc : SqPrSized c)
    (he : 2*(j*SqPrRate t p.α)+2*c.d ≤ ε*I.card) :
    (1-ε)*I.card ≤ (S.card:ℝ) := by
  linarith only [h.total hs ht hc,he]

end




section
open Filter
open scoped Classical
universe uι uA
variable {p : SqRdSetup} {M J J' γ loss : ℝ} {F : ℕ}

theorem SqRd_envelope (h : 0 < J') (J W : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ, (d:ℝ)*Real.log t ≤ J*t →
      (t:ℝ) ≤ J'*d*Real.log t → (N:ℝ) ≤ W*(t:ℝ)^2 → SqPrEnvelope t J d N := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (SqPr_log_small (r := 1/5) (c := 1/J') (by norm_num)
    (by positivity)),hn.eventually_gt_atTop 1,
    hn.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 2/5 by norm_num)).eventually_ge_atTop W)]
    with t hl ht hk
  intro d N hd hd' hN
  have ht' : 0 < (t:ℝ) := zero_lt_one.trans ht
  refine ⟨?_,hd,hN.trans ?_⟩
  · have hh : 1/J'*t ≤ d*Real.log t := by
      rw [one_div,inv_mul_le_iff₀ h]
      linarith only [hd']
    apply le_of_mul_le_mul_right _ (Real.log_pos ht)
    refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans (le_trans ?_ hh)
    rw [mul_left_comm,← Real.exp_add,show 4/5*Real.log t+1/5*Real.log t = Real.log t by ring,
      Real.exp_log ht']
  · refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_
    have he : (t:ℝ)^2 = Real.exp (2*Real.log t) := by
      rw [← SqPr_exp_sq,Real.exp_log ht']
    rw [Real.rpow_def_of_pos ht',he,← Real.exp_add,Real.exp_le_exp]
    linarith

theorem SqRd_failure_small (hγ : 0 < γ) (J : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ, SqPrEnvelope t J d N → 3/(d:ℝ)+7/(t:ℝ) ≤ γ := by
  filter_upwards [SqRd_polylog (by norm_num : (0:ℝ) < 4/5) (10/γ) 0,
    eventually_ge_atTop (1:ℕ)] with t ht ht'
  simp only [pow_zero,mul_one] at ht
  intro d N h
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have h₂ := zero_lt_one.trans_le h₁
  have hd : 10/γ ≤ d := by
    refine ht.trans ?_
    rw [Real.rpow_def_of_pos h₂,mul_comm]
    exact h.min
  have ht'' : 10/γ ≤ t := ht.trans
    ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (4/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hp : (0:ℝ) < 10/γ := by positivity
  refine (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hp hd)
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 7) hp ht'')).trans_eq ?_
  field_simp
  ring

theorem SqRdRegime.high_probability (h : SqRdRegime p M J J')
    (hcurve : SqRdCurve.{uι,uA} p.Λ p.u p.a) (hj' : 0 < J')
    (hl : 0 < loss) (hu : loss ≤ 1/4) (hγ : 0 < γ) (Z W : ℝ) (hF : 4 ≤ F) :
    ∀ᶠ t : ℕ in atTop, ∀ d N : ℕ, (d:ℝ)*Real.log t ≤ J*t →
      (t:ℝ) ≤ J'*d*Real.log t → (N:ℝ) ≤ W*(t:ℝ)^2 →
      ∀ {ι : Type uι} {A : Type uA} {T Ω : Type*}
        [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [Fintype T] [Nonempty T]
        [Fintype Ω] [DecidableEq Ω] [Nonempty Ω],
      Fintype.card A = d → Fintype.card T = SqTgQ p.α t → Fintype.card ι = N →
      ∀ (j V : ℕ) (Q : ℕ → ℕ) (w : Ω → ℕ), SqRdLadder p.α t V Q → (∀ i, w i ≤ V) →
      j ≤ V → (j:ℝ)+V ≤ Z*(t:ℝ)^(1/10:ℝ) →
      SqAnProb (fun X : ι → SqAnPop A T (SqAnLevelDraw Q (SqAnLevelScales Q V (t^F)) w)
        (SqRdDigits p t) => ¬ SqRdEvery p (SqRdAt p M t d N) t j V loss X) ≤ γ := by
  filter_upwards [h.every_probability hcurve hl hu Z hF,SqRd_envelope hj' J W,
    SqRd_failure_small hγ J] with t hp he hf
  intro d N h₁ h₂ h₃ ι A T Ω _ _ _ _ _ _ _ _ _ hd hq hN j V Q w hQ hw hj hz
  have hh := he d N h₁ h₂ h₃
  exact (hp d N hh h₂ hd hq hN j V Q w hQ hw hj hz).trans (hf d N hh)

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {A W : Type} [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A]
    {T : SqAnTower} {p : SqRdSetup} {q B d N J F j : ℕ} {M C C' loss γ : ℝ}


def SqAnTower.Round (T : SqAnTower) (p : SqRdSetup) (M loss : ℝ) (d N : ℕ)
    (hj : j < T.J) (x : W → T.Sample A q B j) : Prop :=
  SqRdEvery.{0,0,0,0,0} p (SqRdAt p M T.t d N) T.t (T.endLevel j) T.V loss
    (fun k => T.shuffle hj A q B (x k))

omit [Nonempty A] in
theorem SqAnTower.round_transfer (T : SqAnTower) (hj : j < T.J)
    (hh : SqAnProb (fun x : W → T.Pop A q B j =>
      ¬ SqRdEvery.{0,0,0,0,0} p (SqRdAt p M T.t d N) T.t (T.endLevel j) T.V loss x) ≤ γ) :
    SqAnProb (fun x : W → T.Sample A q B j => ¬ T.Round p M loss d N hj x) ≤ γ := by
  let P (X : W → T.Pop A q B j) :=
    ¬ SqRdEvery.{0,0,0,0,0} p (SqRdAt p M T.t d N) T.t (T.endLevel j) T.V loss X
  exact (T.shuffle_probability hj P).le.trans hh

def SqAnTower.RoundBound (T : SqAnTower) (p : SqRdSetup) (M C C' loss γ W₀ : ℝ) : Prop :=
  ∀ d N : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t →
    (T.t:ℝ) ≤ C'*d*Real.log T.t → (N:ℝ) ≤ W₀*(T.t:ℝ)^2 →
    ∀ {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A],
    Fintype.card A = d → Fintype.card W = N → ∀ j : ℕ, ∀ hj : j < T.J,
    SqAnProb (fun x : W → T.Sample A (SqTgQ p.α T.t) (SqRdDigits p T.t) j =>
      ¬ T.Round p M loss d N hj x) ≤ γ

theorem SqAnRound_instance {Ω : Type} {D E : Fintype Ω} {P : Ω → Prop} {r : ℝ}
    (h : @SqAnProb Ω D P ≤ r) : @SqAnProb Ω E P ≤ r := by
  rwa [Subsingleton.elim E D]

theorem SqAnTower.round_finite (T : SqAnTower) (W₀ Z : ℝ)
    (hcurve : SqRdCurve.{0,0} p.Λ p.u p.a) (hF : 4 ≤ T.F)
    (he : ∀ d N : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → (T.t:ℝ) ≤ C'*d*Real.log T.t →
      (N:ℝ) ≤ W₀*(T.t:ℝ)^2 → SqPrEnvelope T.t C d N)
    (hevent : ∀ d N : ℕ, SqPrEnvelope T.t C d N → (T.t:ℝ) ≤ C'*d*Real.log T.t →
      SqRdEventAt p M C loss Z T.t d N)
    (hsmall : ∀ d N : ℕ, SqPrEnvelope T.t C d N → 3/(d:ℝ)+7/(T.t:ℝ) ≤ γ)
    (hQ : SqAnIntegerLevels T.Q T.R T.V (SqRdStepCost p.α T.t))
    (hheight : ∀ j : ℕ, j < T.J → (T.endLevel j:ℝ)+T.V ≤ Z*(T.t:ℝ)^(1/10:ℝ)) :
    T.RoundBound p M C C' loss γ W₀ := by
  intro d N hd hd' hN W A _ _ _ _ ha hw j hj
  have he' := he d N hd hd' hN
  have hh := hevent d N he' hd'
  have hz := hheight j hj
  have hy := hh.power hz hQ hF
  have hq := Fintype.card_fin (SqTgQ p.α T.t)
  have hn : Nonempty (Fin (SqTgQ p.α T.t)) := by
    have hh' : (1:ℝ) ≤ SqTgQ p.α T.t := hh.test.calibration.sized.q1
    exact ⟨⟨0,by exact_mod_cast hh'⟩⟩
  refine T.round_transfer hj (le_trans ?_ (hsmall d N he'))
  have hv := SqRdEventAt.every_probability.{0,0,0,0,0} hh hcurve ha hq hw hy
    (w:=T.index j) (fun i => (SqAnTower.index_valid hj i).le) (SqAnTower.end_le hj) hz
  exact SqAnRound_instance hv

theorem SqAnTower.round_probability (h : SqRdRegime p M C C')
    (hcurve : SqRdCurve.{0,0} p.Λ p.u p.a) (hc : 0 < C')
    (hl : 0 < loss) (hu : loss ≤ 1/4) (hγ : 0 < γ) (W₀ : ℝ) (J : ℕ) (hF : 4 ≤ F) :
    ∀ᶠ t : ℕ in atTop, (SqAnTower.actual p.α t J F).RoundBound p M C C' loss γ W₀ := by
  filter_upwards [h.events hl hu (4*J),SqRd_envelope hc C W₀,SqRd_failure_small hγ C,
    SqRdLadder.power h.fixed.exponentUpper F,
    sqMJumpEventually h.fixed.exponent (by linarith [h.fixed.exponentUpper])
      (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (1:ℕ)] with t hr he hf hp hs ht
  let T := SqAnTower.actual p.α t J F
  have hQ : SqRdLadder p.α t T.V T.Q := SqAnTower.plan_ladder hs le_rfl J T.K F
  exact T.round_finite W₀ (4*J) hcurve hF he hr hf (hp _ _ hQ)
    (fun _ hj => SqAnTower.actual_height p.α ht F hj)

omit [Fintype W] [Nonempty A] in
theorem SqAnTower.round_list (T : SqAnTower) (hj : j < T.J)
    {x : W → T.Sample A q B j} (h : T.Round p M loss d N hj x)
    {π : Type} (R : π → A → ℤ) {m : ℕ} (hm : 0 < m) (ρ : A → ℤ)
    (hr : SqTwKills (Matrix.of R) m ρ)
    (hrob : SqAnRobust R (SqTgErase (SqTgQ p.α T.t) d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (SqTgQ p.α T.t:ℝ)^(1/12:ℝ))
    (I : Finset W) (hI : p.β*T.t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*T.t) :
    SqRdList p (SqRdAt p M T.t d N) T.t (T.endLevel j) T.V loss
      (fun k => T.shuffle hj A q B (x k)) R (T.phase m ρ) I := by
  obtain ⟨b,hb⟩ := T.phase_relations hm ρ R hr
  exact h R b _ hb (T.phase_bound hm ρ) hrob hlen I hI hI'
    (fun k _ => T.index_lt j (x k).2)

end
