import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part020

section
open Finset
open scoped BigOperators Classical

variable {X Y ι T Ω A : Type*} {n N k z : ℕ} {a B H τ p L C : ℝ}

theorem SqRd_prob_cover [Fintype Y] {R : X → X → Prop} (hc : SqAnCover N R)
    {P : Y → Prop} (Q : X → Y → Prop) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ g, P g → ∃ x, ∀ y, R x y → Q y g)
    (hq : ∀ y, SqPrProb (Q y) ≤ r) : SqPrProb P ≤ N*r := by
  obtain ⟨f,hf⟩ := hc
  by_cases hx : Nonempty X
  · have hh (i : Fin N) : ∃ y : X, ∀ x, f x = i → f x = f y := by
      by_cases he : ∃ x, f x = i
      · obtain ⟨y,hy⟩ := he
        exact ⟨y, fun x heq => heq.trans hy.symm⟩
      · exact ⟨Classical.choice hx, fun x heq => (he ⟨x,heq⟩).elim⟩
    choose y hy using hh
    rw [← Fintype.card_fin N]
    refine SqPrProb_univ (fun i => Q (y i)) ?_ (fun _ => hq _)
    intro g hg
    obtain ⟨x,hx⟩ := h g hg
    exact ⟨f x,hx _ (hf _ _ (hy _ x rfl))⟩
  · rw [SqPrProb_empty (fun g hg => hx ⟨(h g hg).choose⟩)]
    positivity

theorem SqRd_regular_on {S : Finset ι} {v : ι → ℝ} :
    SqRdRegular τ (fun w : ↥S => v w) ↔ SqRdMeets S τ v := by
  unfold SqRdRegular SqRdMiss SqRdMeets
  rw [← attach_eq_univ,filter_attach (fun i => τ ≤ ‖SqAnMod (v i)‖) S,
    card_map,card_attach,Fintype.card_coe]

variable [Fintype A] [Fintype T]

noncomputable def SqRdRows (i : ι → T → A) (c : ι → T → ℝ) (S : Finset ι) :
    (A → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
  SqRdWord (fun w : ↥S => i w) (fun w : ↥S => c w)

def SqRdUniform (i : ι → T → A) (c : ι → T → ℝ) (n : ℕ)
    (H τ : ℝ) (z : ℕ) (B : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset ι, n ≤ S.card → SqRdBlocked (SqRdRows i c S) H τ z B k

def SqRdFeasible (A : Type*) [Fintype A] (k z : ℕ) (H B : ℝ) :=
  {v : Fin k → A → ℝ // (∀ j, SqPrSq (v j) ≤ H) ∧ SqRdFar z B k v}

theorem SqRd_feasible_net (A : Type*) [Fintype A] (k z : ℕ) (B : ℝ)
    (hH : 0 ≤ H) (hp : 0 < p) (hL : 0 < L) :
    SqAnCover (SqRdNetCost (Fintype.card A) H p L ^ k)
      (fun x y : SqRdFeasible A k z H B => ∀ j i, |x.val j i-y.val j i| ≤ p) := by
  have hc := SqAnCover_vector (r := fun j (x y : SqRdFeasible A k z H B) =>
    ∀ i, |x.val j i-y.val j i| ≤ p)
    (fun j => SqRd_net (fun x : SqRdFeasible A k z H B => x.val j) hH hp hL
      (fun x => x.prop.1 j))
  rwa [Fintype.card_fin] at hc

omit [Fintype A] in
theorem SqRd_move_word {c : Ω → ℝ} (hc : ∀ v, |c v| ≤ 1) (g : T → A × Ω)
    {x y : A → ℝ} (hxy : ∀ i, |x i-y i| ≤ p) :
    |SqPrWord c g y - SqPrWord c g x| ≤ Fintype.card T * p := by
  rw [abs_sub_comm]
  change |SqPrEval (fun j => (g j).1) (fun j => c (g j).2) x -
    SqPrEval (fun j => (g j).1) (fun j => c (g j).2) y| ≤ _
  rw [← SqPrEval_sub]
  exact SqPrEval_sup _ (fun j => hc _) hxy

variable [Fintype Ω] [Nonempty Ω] [Nonempty A] [DecidableEq T] [Fintype ι] [DecidableEq ι]

theorem SqRd_bad_list {c : Ω → ℝ} (hc : SqPrLaw c)
    (hH : 0 ≤ H) (ha : 0 < a) (hz : k*H ≤ z*a^2) (ha' : 8*(k*a) ≤ 1)
    (hB : 0 ≤ B) (hDB : 36 ≤ SqRdDecay (Fintype.card T) (Fintype.card A)*B)
    (hp : 0 < p) (hL : 0 < L) (hp' : Fintype.card T * p ≤ 1/100-τ)
    (S : Finset ι) :
    SqPrProb (fun g : ι → T → A × Ω => ¬ SqRdBlocked
        (SqRdRows (SqPrLetters g) (SqPrCoeffs c g) S) H τ z B k) ≤
      (SqRdNetCost (Fintype.card A) H p L:ℝ)^k * Real.exp (-(k * (S.card:ℝ))/4) := by
  rw [← Nat.cast_pow]
  let Q (v : SqRdFeasible A k z H B) (g : ι → T → A × Ω) :=
    ∀ j, SqRdMeets S (1/100) (fun w => SqPrWord c (g w) (v.val j))
  refine SqRd_prob_cover (SqRd_feasible_net A k z B hH hp hL) Q (Real.exp_pos _).le ?_
    (fun v => SqRd_small_ball hc v.prop.1 v.prop.2 ha hz ha' hB hDB S)
  intro g hg
  unfold SqRdBlocked SqRdObstruction at hg
  push Not at hg
  obtain ⟨v,hv,hf⟩ := hg
  refine ⟨⟨v,fun j => (hv j).1,hf.1⟩,fun y hy j => ?_⟩
  have hme : SqRdMeets S τ (fun w => SqPrWord c (g w) (v j)) :=
    SqRd_regular_on.mp (hv j).2
  exact hme.move (fun w _ => (SqRd_move_word hc.1 (g w) (hy j)).trans hp')

theorem SqRd_uniform_probability {c : Ω → ℝ} (hc : SqPrLaw c)
    (hH : 0 ≤ H) (ha : 0 < a) (hz : k*H ≤ z*a^2) (ha' : 8*(k*a) ≤ 1)
    (hB : 0 ≤ B) (hDB : 36 ≤ SqRdDecay (Fintype.card T) (Fintype.card A)*B)
    (hp : 0 < p) (hL : 0 < L) (hp' : Fintype.card T * p ≤ 1/100-τ)
    (hcost : (SqRdNetCost (Fintype.card A) H p L:ℝ) ≤ Real.exp (n/16))
    (hN : (Fintype.card ι : ℝ) ≤ Real.exp (k/8)) :
    SqPrProb (fun g : ι → T → A × Ω =>
      ¬ SqRdUniform (SqPrLetters g) (SqPrCoeffs c g) n H τ z B k) ≤
      (Fintype.card ι+(1:ℝ)) * Real.exp (-(k*(n:ℝ))/16) := by
  let P (S : Finset ι) (g : ι → T → A × Ω) :=
    ¬ SqRdBlocked (SqRdRows (SqPrLetters g) (SqPrCoeffs c g) S) H τ z B k
  let Q (l : ℕ) (g : ι → T → A × Ω) := ∃ S ∈ (univ : Finset ι).powersetCard l, P S g
  have hbad (g : ι → T → A × Ω) (hg : ¬ SqRdUniform (SqPrLetters g) (SqPrCoeffs c g) n H τ z B k) :
      ∃ l ∈ Icc n (Fintype.card ι), Q l g := by
    unfold SqRdUniform at hg
    push Not at hg
    obtain ⟨S,hS,hb⟩ := hg
    exact ⟨S.card,mem_Icc.mpr ⟨hS,card_le_univ _⟩,S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hb⟩
  have hq (l : ℕ) (hl : l ∈ Icc n (Fintype.card ι)) :
      SqPrProb (Q l) ≤ Real.exp (-(k * (n:ℝ))/16) := by
    have hu : ∀ S ∈ (univ : Finset ι).powersetCard l, SqPrProb (P S) ≤
        Real.exp (k*((n:ℝ)/16)) * Real.exp (-(k*(l:ℝ))/4) := by
      intro S hS
      apply (SqRd_bad_list hc hH ha hz ha' hB hDB hp hL hp' S).trans
      rw [(mem_powersetCard.mp hS).2,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcost k) (Real.exp_pos _).le
    apply (SqPrProb_union_le _ P (fun _ h => h) hu).trans
    rw [card_powersetCard, card_univ]
    have hn' : ((Fintype.card ι).choose l : ℝ) ≤ Real.exp (l*((k:ℝ)/8)) := by
      rw [Real.exp_nat_mul]
      refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
    refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_Icc.mp hl).1 : (n:ℝ) ≤ l) (Nat.cast_nonneg (α := ℝ) k)]
  refine (SqPrProb_union_le _ Q hbad hq).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Nat.card_Icc]
  exact_mod_cast Nat.sub_le (Fintype.card ι + 1) n

end



section
open Finset
open scoped Classical

variable {ι A T π : Type*} [Fintype A]
  {V₀ : Submodule ℝ (ι → ℝ)} {R : π → A → ℤ} {n : π → ℤ} {Q N : ℕ}
  {w : ι → A → ℤ} {z : ι → ℤ} {r b : A → ℝ}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {B L u G γ δ ε C : ℝ}

def SqRdScaled (w : ι → A → ℤ) (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ℝ) : Prop :=
  ∀ x i, W (B • x) i = SqAnDot (w i) x

noncomputable def SqRdMain (R : π → A → ℤ) : Submodule ℝ (A → ℝ) :=
  LinearMap.ker (SqCvEval R)

theorem SqRd_dot (w : ι → A → ℤ) (x : A → ℝ) (i : ι) :
    SqCvEval w x i = SqAnDot (w i) x := (SqAnDot_apply _ _).symm

theorem SqRdMain.mem {v : A → ℝ} :
    v ∈ SqRdMain R ↔ ∀ j, SqAnDot (R j) v = 0 := by
  rw [SqRdMain,LinearMap.mem_ker,funext_iff]
  simp only [SqRd_dot,Pi.zero_apply]

theorem SqRdScaled.word [Fintype T] {B₀ : ℕ} (hB : 0 < B₀)
    (g : ι → T → SqMdDraw A B₀) :
    SqRdScaled (fun i => SqAnWord (g i))
      (SqRdWord (SqPrLetters g) (SqPrCoeffs SqPrDifference g)) B₀ := by
  intro x i
  have hb : (B₀:ℝ) ≠ 0 := by positivity
  rw [SqRdWord_apply, SqAnWord_eval]
  unfold SqPrEval SqMdEval
  refine sum_congr rfl fun j _ => ?_
  simp only [SqPrCoeffs,SqPrDifference,SqPrUniform,SqPrLetters,Pi.smul_apply,smul_eq_mul,
    SqMdEps,zsmul_eq_mul,Int.cast_sub,Int.cast_natCast]
  field_simp

theorem SqRdBase.phase (h : SqRdBase V₀ w R ((Q:ℝ) • r) z)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) {v : ι → ℝ} (hv : v ∈ V₀) :
    ∃ a : SqAnPhase A, SqAnGenuine R n Q a ∧ ∀ i, SqAnMod (v i) = SqAnValue (w i) (z i) a := by
  obtain ⟨x,l,t,hx,rfl⟩ := (h.2 _).mp hv
  refine ⟨(SqAnMod ∘ x,SqAnMod l,SqAnMod t),fun j => ?_,fun i => ?_⟩
  · have hh := congrFun hx j
    rw [SqRd_dot,SqAnDot_sub,SqAnDot_scale,SqAnDot_scale,hr,Pi.zero_apply,sub_eq_zero] at hh
    change SqAnDot (R j) (SqAnMod ∘ x) = n j • (Q • SqAnMod l)
    rw [← SqAnDot_mod,hh,show l*((Q:ℝ)*n j) = (n j:ℝ)*(Q*l) by ring,
      SqAnMod_zsmul,SqAnMod_nsmul]
  · simp only [SqRdRaw,SqRd_dot,map_add,SqAnDot_mod,SqAnMod_zsmul,SqAnValue]

theorem SqRdBase.scalar (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (Q : ℕ) :
    ∀ p, SqAnMod (SqCvEval R ((Q:ℝ) • r) p) = 0 := by
  intro p
  rw [SqRd_dot,SqAnDot_scale,hr]
  exact SqAnMod_zero.mpr ⟨Q*n p,by push_cast; rfl⟩

theorem SqRdBase.mem (h : SqRdBase V₀ w R b z) {x : A → ℝ}
    (hx : ∀ j, SqAnDot (R j) x = 0) (l t : ℝ) :
    (fun i => SqAnDot (w i) x + (((z i):ℝ)+SqAnDot (w i) b)*l + t) ∈ V₀ := by
  apply (h.2 _).mpr
  refine ⟨x+l • b,l,t,?_,funext (fun i => ?_)⟩
  · rw [add_sub_cancel_right]
    exact (SqRdMain.mem (R := R)).mpr hx
  · rw [SqRdRaw,SqRd_dot,SqAnDot_add,SqAnDot_scale]
    ring

theorem SqRdBase.short (h : SqRdBase V₀ w R b z) (hw : SqRdScaled w W B) (hB : 0 ≤ B)
    (hs : ∀ i, |(z i:ℝ)+SqAnDot (w i) b| * γ + δ ≤ ε)
    {a : SqAnPhase A} {y : ι → ℝ}
    (ha : SqAnShortLift R b u G γ δ a)
    (hy : ∀ i, SqAnMod (y i) = SqAnValue (w i) (z i) a) :
    SqRdLift V₀ (SqRdMain R) W (B^2 * G) (B*u) ε y := by
  obtain ⟨x,l,t,hx,hsup,he,hl,ht⟩ := ha
  let e (i : ι) := ((z i:ℝ)+SqAnDot (w i) b)*l + t
  refine ⟨B • x,e,(SqRdMain R).smul_mem _ (SqRdMain.mem.mpr hx.1),
    ?_,fun j => ?_,fun i => ?_,?_,fun i => ?_⟩
  · rw [SqRdSq_smul]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hsup j) hB
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _)) ht).trans (hs i)
  · convert h.mem hx.1 l t using 1
    funext i
    rw [Pi.add_apply,hw]
    unfold e
    ring
  · rw [hy,hw,← SqAnLift_word hx]
    unfold e
    rw [add_assoc]

variable [Fintype ι]

theorem SqRd_angular (h : SqRdBase V₀ w R ((Q:ℝ) • r) z)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hw : SqRdScaled w W B) (hB : 0 ≤ B)
    (hs : ∀ i, |(z i:ℝ)+SqAnDot (w i) ((Q:ℝ) • r)| * γ + δ ≤ ε)
    (ha : SqAnAngular R n Q r w z univ L u G γ δ N) :
    SqRdAngular V₀ (SqRdMain R) W L (B^2*G) (B*u) ε N := by
  let X := {v : ι → ℝ // v ∈ V₀ ∧ SqRdLevel v ≤ L}
  choose a hg he using fun x : X => h.phase hr x.prop.1
  have hl (x : X) : SqAnLevel w z univ (a x) ≤ L := by
    refine le_trans (le_of_eq ?_) x.prop.2
    exact sum_congr rfl (fun i _ => by rw [he])
  refine SqAnCover_mono (SqAnAngular_use ha hg hl) le_rfl ?_
  intro x y heq
  exact h.short hw hB hs heq (fun i => by
    rw [Pi.sub_apply,map_sub,he,he,SqAnValue_sub])

theorem SqRd_flat (hw : SqRdScaled w W B) (hB : 0 < B) (hc : 0 ≤ C)
    (h : SqAnFlat w univ u G (1/200) C)
    {M H P : ℝ} (hM : M ≤ B*u) (hH : H ≤ B^2*G) (hp : C * (H/B^2) ≤ P) :
    SqRdFlat W M H P := by
  intro v hv he
  let x := B⁻¹ • v
  have hbx : B • x = v := smul_inv_smul₀ hB.ne' _
  have hx (a : A) : |x a| ≤ u := by
    have hh := (hv a).trans hM
    rw [← hbx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hB] at hh
    exact le_of_mul_le_mul_left hh hB
  have hh : SqPrSq x ≤ H/B^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm,← SqRdSq_smul,hbx]
    exact he
  have hg := hh.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  apply le_trans _ ((h x hx hg).trans ((mul_le_mul_of_nonneg_left hh hc).trans hp))
  have hi (i : ι) : SqAnInd (1/40 ≤ |W v i|) ≤ SqAnInd (1/200 ≤ |SqAnDot (w i) x|) := by
    rw [← hbx,hw]
    exact SqAnInd_mono (by intro h'; linarith)
  have heq : ((SqPrSpikes univ (W v) (1/40)).card : ℝ) =
      ∑ i, SqAnInd (1/40 ≤ |W v i|) := by
    simp [SqPrSpikes,SqAnInd]
  exact heq.trans_le (sum_le_sum (fun i _ => hi i))

omit [Fintype ι] in
theorem SqRd_recover {Z z : ℕ} (h : SqAnRobust R Z C) (hC : 0 ≤ C)
    (hz : z ≤ Z) {v : A → ℝ} (hv : v ∈ SqRdMain R) (ho : SqRdOff z L v) :
    SqPrSq v ≤ C*L := by
  obtain ⟨s,hs,hh⟩ := ho
  have he := SqAnRobust_real h v (SqRdMain.mem.mp hv) s (hs.trans hz)
  have hc : ∑ j ∈ sᶜ, (v j)^2 = SqPrSq (SqRdDrop s v) := by
    rw [SqPrSq, ← sum_add_sum_compl s (fun j => (SqRdDrop s v j)^2)]
    have hh' : ∑ j ∈ s, (SqRdDrop s v j)^2 = 0 :=
      sum_eq_zero fun j hj => by simp [SqRdDrop_apply,hj]
    rw [hh',zero_add]
    exact sum_congr rfl fun j hj => by simp [SqRdDrop_apply,mem_compl.mp hj]
  rw [hc] at he
  exact he.trans (mul_le_mul_of_nonneg_left hh hC)

end




section
open Finset

structure SqRdSpikeBudget (p : SqRdPlan) (Λ u : ℝ) (m d q : ℕ)
    (Z : ℕ) (D δ C h k I y F : ℝ) : Prop where
  low : 0 ≤ p.low
  norm : 0 ≤ p.norm
  sup : 0 ≤ p.sup
  diameter : 0 ≤ p.diameter
  slope : 0 ≤ p.slope
  omitBound : 2*p.omitCount ≤ Z
  recovery : 0 ≤ D
  strong : 0 ≤ C
  bound : δ + 2*(2*p.error) ≤ 1/2
  cut : δ + 2*(2*p.error) ≤ 2*u/Λ
  error : m * (Λ*(2*(2*p.error))^2) ≤ p.low
  tail : Λ*(C*q*(D*p.diameter)) ≤ 1
  hits : h ≤ y
  yNonneg : 0 ≤ y
  kNonneg : 0 ≤ k
  incidence : 0 ≤ I
  ratio : k*q*((2*p.omitCount:ℕ):ℝ) ≤ y*d
  absorb : y*(2*p.sup) ≤ 1/80
  flatNonneg : 0 ≤ F
  flat : F*p.diameter ≤ p.slope/2
  exception : (80*I)^2 * (((2*p.omitCount:ℕ):ℝ) * (4*p.norm)) ≤
    (p.slope/2)^2*p.threshold

variable {ι T A π : Type*} [Fintype ι] [Fintype T] [Fintype A]
  {i : ι → T → A} {c : ι → T → ℝ} {w : ι → A → ℤ} {R : π → A → ℤ}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {p : SqRdPlan}
  {Λ u D δ C h k I y F E B G : ℝ} {Z : ℕ}

def SqRdCross (p : SqRdPlan) (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (Λ D : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ p.threshold → ∀ v, SqPrSq v ≤ D * (p.diameter*E) →
    (∀ j, |v j| ≤ 2*p.sup) → Λ * SqPrSq (W v) ≤ 19*E →
      ((SqPrSpikes univ (W v) (1/20)).card : ℝ) ≤ p.slope*E

def SqRdFlatLinear (p : SqRdPlan) (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (F : ℝ) : Prop :=
  ∀ r, r ≤ p.cap → SqRdFlat W (2*p.sup) r (F*r)

omit [Fintype T] in
theorem SqRdFlatLinear.of_angle (hw : SqRdScaled w W B) (hB : 0 < B) (hc : 0 ≤ C)
    (ha : SqAnFlat w univ u G (1/200) C)
    (hM : 2*p.sup ≤ B*u) (hH : p.cap ≤ B^2*G) :
    SqRdFlatLinear p W (C/B^2) := by
  intro r hr
  apply SqRd_flat hw hB hc ha hM (hr.trans hH)
  exact le_of_eq (by ring)

omit [Fintype ι] [Fintype A] [Fintype T] in
theorem SqRdSpikeBudget.price {m d q : ℕ}
    (b : SqRdSpikeBudget p Λ u m d q Z D δ C h k I y F) (hE : 0 ≤ E)
    (ht : p.threshold ≤ E) :
    F*(p.diameter*E) +
      80*I*Real.sqrt (((2*p.omitCount:ℕ):ℝ) * (4*(p.norm*E))) ≤ p.slope*E := by
  have hn := b.norm
  have hs := b.slope
  have hh : 80*I*Real.sqrt (((2*p.omitCount:ℕ):ℝ) * (4*(p.norm*E))) ≤ p.slope/2*E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow (p.slope/2)]
    have hc := b.exception.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hc hE]
  linarith only [hh,mul_le_mul_of_nonneg_right b.flat hE]

theorem SqRd_spikes (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (b : SqRdSpikeBudget p Λ u (Fintype.card ι) (Fintype.card A) (Fintype.card T)
      Z D δ C h k I y F)
    (hc : ∀ a j, |c a j| ≤ 1)
    (hr : SqAnRobust R Z D)
    (hs : SqPrStrong i c (2*p.sup) (D*(p.diameter*p.threshold)) δ C)
    (hi : SqPrInc i h k I)
    (hp : SqRdCross p (SqRdWord i c) Λ D)
    (hf : SqRdFlatLinear p (SqRdWord i c) F) :
    SqRdSpikes p (SqRdMain R) (SqRdWord i c) Λ u := by
  intro E hE _
  have he := b.low.trans_lt hE
  rcases le_or_gt E p.threshold with ht|ht
  · refine SqRd_spike_small (B := D*(p.diameter*E)) hΛ hu b.strong b.bound b.cut
      (b.error.trans hE.le) ?_ ?_ ?_ (hp E he ht)
    · intro v hv ho
      exact (SqRd_recover hr b.recovery b.omitBound hv ho).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) b.recovery)
    · intro v hv he'
      exact hs v hv (he'.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht b.diameter) b.recovery))
    · linarith only [mul_le_mul_of_nonneg_right b.tail he.le]
  · have hs : 0 ≤ 2*p.sup := mul_nonneg (by norm_num) b.sup
    refine SqRd_spike_large hi hc b.hits b.yNonneg b.kNonneg b.incidence hs b.ratio b.absorb ?_
      (b.price he.le ht.le)
    intro v hv hr'
    exact (hf (min (p.diameter*E) p.cap) (min_le_right _ _) v hv hr').trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) b.flatNonneg)

end




section
open Finset
open scoped Classical

variable {ι T A π : Type*} [Fintype A] [Fintype T]
  {i : ι → T → A} {c : ι → T → ℝ} {w : ι → A → ℤ} {R : π → A → ℤ}
  {n : π → ℤ} {Q N : ℕ} {r : A → ℝ} {z : ι → ℤ}
  {S : Finset ι} {u G E γ δ C h k B L : ℝ} {p : SqRdPlan}

omit [Fintype T] in
theorem SqRd_level_subtype (w : ι → A → ℤ) (z : ι → ℤ) (S : Finset ι) (a : SqAnPhase A) :
    SqAnLevel (fun j : ↥S => w j) (fun j : ↥S => z j) univ a = SqAnLevel w z S a := by
  unfold SqAnLevel
  rw [← attach_eq_univ]
  exact sum_attach S (fun j => ‖SqAnValue (w j) (z j) a‖^2)

omit [Fintype T] in
theorem SqRd_angular_subtype (ha : SqAnAngular R n Q r w z S E u G γ δ N) :
    SqAnAngular R n Q r (fun j : ↥S => w j) (fun j : ↥S => z j) univ E u G γ δ N := by
  let X := SqAnLow R n Q (fun j : ↥S => w j) (fun j : ↥S => z j) univ E
  let a := fun x : X => x.val
  exact SqAnAngular_use (a := a) ha (fun x => x.prop.1)
    (fun x => (SqRd_level_subtype w z S x.val).symm.trans_le x.prop.2)

omit [Fintype T] in
theorem SqRd_flat_subtype (ha : SqAnFlat w S u G δ C) :
    SqAnFlat (fun j : ↥S => w j) univ u G δ C := by
  intro x hx hh
  rw [← attach_eq_univ]
  exact (sum_attach S (fun j => SqAnInd (δ ≤ |SqAnDot (w j) x|))).trans_le (ha x hx hh)

theorem SqRd_inc_subtype (S : Finset ι) (hi : SqPrInc i h k C) :
    SqPrInc (fun j : ↥S => i j) h k C := by
  intro I U
  have hh := hi I (U.map (Function.Embedding.subtype (· ∈ S)))
  simp only [card_map,sum_map,Function.Embedding.subtype_apply] at hh
  exact hh

theorem SqRd_strong_subtype (S : Finset ι) (hs : SqPrStrong i c u G δ C) :
    SqPrStrong (fun j : ↥S => i j) (fun j : ↥S => c j) u G δ C := by
  intro x hx hh U hu
  let f := Function.Embedding.subtype (· ∈ S)
  have he : ∀ j ∈ U.map f, δ ≤ |SqPrEval (i j) (c j) x| := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    exact hu _ ha
  have ht := hs x hx hh _ he
  rw [sum_map] at ht
  exact ht

omit [Fintype T] in
theorem SqRd_spikes_subtype (S : Finset ι) (f : ι → ℝ) (δ : ℝ) :
    (SqPrSpikes univ (fun j : ↥S => f j) δ).card = (SqPrSpikes S f δ).card := by
  unfold SqPrSpikes
  rw [← attach_eq_univ,filter_attach (fun j => δ ≤ |f j|) S,card_map,card_attach]

variable [Fintype ι] {V₀ : Submodule ℝ (ι → ℝ)} {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)}

omit [Fintype T] in
theorem SqRdAngular.mono {M M' H H' : ℝ} {K : Submodule ℝ (A → ℝ)}
    (ha : SqRdAngular V₀ K W L H M δ N) (hm : M ≤ M') (hh : H ≤ H') :
    SqRdAngular V₀ K W L H' M' δ N := by
  refine SqAnCover_mono ha le_rfl ?_
  rintro a b ⟨v,e,hv,h1,h2,h3,h4,h5⟩
  exact ⟨v,e,hv,h1.trans hh,fun j => (h2 j).trans hm,h3,h4,h5⟩


def SqRdRawAngles (p : SqRdPlan) (R : π → A → ℤ) (n : π → ℤ) (Q : ℕ) (r : A → ℝ)
    (w : ι → A → ℤ) (z : ι → ℤ) (B : ℝ) : Prop :=
  ∀ E, p.low < E → E < p.high → ∃ (N : ℕ) (u G γ δ : ℝ), (N:ℝ) ≤ Real.exp (E/2) ∧
    B*u ≤ p.sup ∧ B^2*G ≤ p.norm*E ∧
    (∀ i, |(z i:ℝ)+SqAnDot (w i) ((Q:ℝ) • r)| * γ + δ ≤ p.error) ∧
    SqAnAngular R n Q r w z univ (27*E) u G γ δ N

omit [Fintype T] in
theorem SqRd_angles (h : SqRdBase V₀ w R ((Q:ℝ) • r) z)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hw : SqRdScaled w W B) (hB : 0 ≤ B)
    (ha : SqRdRawAngles p R n Q r w z B) :
    SqRdAngles p V₀ (SqRdMain R) W := by
  intro E hl hh
  obtain ⟨N,u,G,γ,δ,hn,hu,hg,hs,hc⟩ := ha E hl hh
  exact ⟨N,hn,(SqRd_angular h hr hw hB hs hc).mono hu hg⟩

end




section
open Finset

structure SqRdPrice where
  width : ℝ
  scalar : ℝ
  step : ℝ
  grid : ℕ
  scalarStep : ℝ
  scalarGrid : ℕ
  jumpLog : ℝ
  tagLog : ℝ
  gridLog : ℝ
  scalarLog : ℝ

structure SqRdPriced (p : SqRdPlan) (b : SqRdPrice) (m d q r Q a : ℕ) : Prop where
  jump : q*(2*p.sup)+2*(2*p.error)+1 ≤ p.jump
  jumpLog : ((m * (2*p.jump+1)+1 : ℕ) : ℝ) ≤ Real.exp b.jumpLog
  low : (1+b.jumpLog)*p.slope ≤ (a:ℝ)/2
  middle : 51+p.rate+b.jumpLog*p.slope ≤ (a:ℝ)/2
  step : 0 < b.step
  grid : 1 < b.grid*b.step
  scalarStep : 0 < b.scalarStep
  scalarGrid : 1 < b.scalarGrid*b.scalarStep
  relations : b.width*(b.step+b.scalarStep*Q) ≤ 1/2
  words : b.width*b.step ≤ 1/10
  scalars : b.scalar*b.scalarStep ≤ 1/10
  tagLog : (p.tagGrid:ℝ) ≤ Real.exp b.tagLog
  gridLog : (b.grid:ℝ) ≤ Real.exp b.gridLog
  scalarLog : (b.scalarGrid:ℝ)*22 ≤ Real.exp b.scalarLog
  high : r*b.tagLog+d*b.gridLog+b.scalarLog+m ≤ (a:ℝ)*p.high/2

variable {ι T A π σ : Type*} [Fintype A]
  {V₀ V : Submodule ℝ (ι → ℝ)} {R : π → A → ℤ} {Q a : ℕ}
  {w : ι → A → ℤ} {z : ι → ℤ} {r : A → ℝ}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {p : SqRdPlan} {b : SqRdPrice} {Λ u δ L H : ℝ}

theorem SqRd_length {w : ι → A → ℤ}
    (hw : ∀ i, SqAnLength (w i) ≤ L) (hd : 0 ≤ δ) (h : L*δ ≤ H) :
    SqRdMeshBound (SqCvEval w) δ H := by
  apply SqRdMeshBound.of_eval
  intro i
  have he := (mul_le_mul_of_nonneg_right (hw i) hd).trans h
  simpa only [SqAnLength,Int.norm_eq_abs] using he

omit [Fintype A] in
theorem SqRd_scaled_bound (h : ∀ j, |r j| ≤ 1) (Q : ℕ) :
    ∀ j, |((Q:ℝ) • r) j| ≤ Q := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h j)

variable [Fintype ι] [Fintype σ]

def SqRdCapacity (p : SqRdPlan) (b : SqRdPrice) (m d r : ℕ) :=
  p.tagGrid^r * ((b.grid^d * (b.scalarGrid*11)) * 2^m)

theorem SqRd_priced_counts {q : ℕ} (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (h : SqRdValid p Λ u (Fintype.card ι) (Fintype.card A) (Fintype.card σ))
    (hb : SqRdPriced p b (Fintype.card ι) (Fintype.card A) q (Fintype.card σ) Q a)
    (hv : SqRdBase V₀ w R ((Q:ℝ) • r) z) (hs : SqRdShear V₀ V D)
    (hd : SqRdMeshBound D p.tagStep p.error) (hr : ∀ j, |r j| ≤ 1)
    (hR : ∀ j, SqAnLength (R j) ≤ b.width)
    (hw : ∀ i, SqAnLength (w i) ≤ b.width) (hz : ∀ i, |(z i:ℝ)| ≤ b.scalar)
    (hl : SqRdLow V Λ u p.low p.slope p.jump)
    (hm : SqRdMiddle V Λ u p.low p.high p.slope p.rate p.jump) :
    SqRdGlobal V (SqRdCapacity p b (Fintype.card ι) (Fintype.card A) (Fintype.card σ)) ∧
      SqRdCounts V Λ u a := by
  have hd' : SqRdMeshBound D p.tagStep (1/10) :=
    fun y hy i => (hd y hy i).trans (by linarith only [h.small])
  have he := hb.step
  have hf := hb.scalarStep
  have ht := SqRd_global hv hs (SqRd_scaled_bound hr Q) hb.step hb.scalarStep
    h.tagStep hb.grid hb.scalarGrid h.tagGrid (SqRd_length hR (by positivity) hb.relations)
    (SqRd_length hw he.le hb.words) (fun i =>
      (mul_le_mul_of_nonneg_right (hz i) hf.le).trans hb.scalars) hd'
  exact ⟨ht,SqRd_counts hΛ hu h.slope h.low hb.jumpLog hb.low hb.middle
    (SqRd_global_price hb.tagLog hb.gridLog hb.scalarLog hb.high) hl hm ht⟩

theorem SqRd_priced_test {q : ℕ} (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (h : SqRdValid p Λ u (Fintype.card ι) (Fintype.card A) (Fintype.card σ))
    (hb : SqRdPriced p b (Fintype.card ι) (Fintype.card A) q (Fintype.card σ) Q a)
    (hv : SqRdBase V₀ w R ((Q:ℝ) • r) z) (hs : SqRdShear V₀ V D)
    (hd : SqRdMeshBound D p.tagStep p.error) (hr : ∀ j, |r j| ≤ 1)
    (hR : ∀ j, SqAnLength (R j) ≤ b.width)
    (hw : ∀ i, SqAnLength (w i) ≤ b.width) (hz : ∀ i, |(z i:ℝ)| ≤ b.scalar)
    (hl : SqRdLow V Λ u p.low p.slope p.jump)
    (hm : SqRdMiddle V Λ u p.low p.high p.slope p.rate p.jump) :
    ∃ S E, SqCvTest V Λ u a S E := by
  obtain ⟨hg,hc⟩ := SqRd_priced_counts hΛ hu h hb hv hs hd hr hR hw hz hl hm
  exact SqRd_test hg hc

end




section
open Finset

variable {ι A π Γ E : Type*} [AddCommGroup Γ] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : π → A → ℤ} {n : π → ℤ} {Q N : ℕ} {r : A → ℝ}
  {v : A → Γ} {e g : Γ} {w : ι → A → ℤ} {z : ι → ℤ}
  {U : E →ₗ[ℝ] (Γ →+ ℝ)} {σ L : ℝ} {S : Finset ι}

omit [Fintype A] in
theorem SqRd_full_tags {u : ι → Γ}
    (h : SqCvFull (fun i : ↥S => u i) U) (t : Fin N → ι → ℤ) (a : Fin N → E) :
    SqCvFull (fun i : ↥S => SqTgRows u t i) (SqTgAdj U a) := by
  intro f
  let f₀ : Γ →+ ℝ := f.comp (AddMonoidHom.inl Γ (Fin N → ℤ))
  obtain ⟨x,hx⟩ := h f₀
  let b := fun j : Fin N => f (SqTgUnit Γ j)
  refine ⟨SqTgPair (x + ∑ j, b j • a j) b,fun i => ?_⟩
  rw [SqTgShear]
  change f ((u i, fun j => t j i) : SqTgGroup Γ N) = U x (u i) + ∑ j, b j * (t j i:ℝ)
  rw [← hx i]
  have he : ((u i, fun j => t j i) : SqTgGroup Γ N) =
      (u i,0) + ∑ j, t j i • SqTgUnit Γ j := by
    rw [SqTgUnit_sum (fun j => t j i)]
    simp
  rw [he,map_add,map_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm]

theorem SqRd_real_read (h : SqAnRelations R n Q v e)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (f : Γ →+ ℝ) :
    ∀ j, SqAnDot (R j) (f ∘ v - f e • ((Q:ℝ) • r)) = 0 := by
  intro j
  have he : SqAnDot (R j) (f ∘ v) = (n j:ℝ)*(Q*f e) := by
    have hh := congrArg f (h j)
    simpa only [SqAnDot,map_sum,map_zsmul,map_nsmul,zsmul_eq_mul,nsmul_eq_mul,
      Function.comp_apply] using hh
  rw [SqAnDot_sub,SqAnDot_scale,SqAnDot_scale,hr,he]
  ring

theorem SqRd_real_value (f : Γ →+ ℝ) (v : A → Γ) (e g : Γ)
    (w : A → ℤ) (z : ℤ) (b : A → ℝ) :
    f (SqAnForm v e g w z 1) = SqAnEval b (f ∘ v - f e • b) (f e) (f g) w z 1 := by
  have he : f (SqAnDot w v) = SqAnDot w (f ∘ v) := by
    simp only [SqAnDot,map_sum,map_zsmul,Function.comp_apply]
  rw [SqAnForm,map_add,map_add,he,map_zsmul,map_zsmul,SqAnEval,
    SqAnDot_sub,SqAnDot_scale,zsmul_eq_mul,one_smul,Int.cast_one]
  ring

theorem SqRd_full (h : SqAnRelations R n Q v e)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ))
    (hd : SqAnDual R ((Q:ℝ) • r) v e g U σ L)
    (w : ι → A → ℤ) (z : ι → ℤ) (S : Finset ι) :
    SqCvFull (fun i : ↥S => SqAnRows v e g w z i) U := by
  intro f
  obtain ⟨x,_,hx⟩ := hd _ (f e) (f g) (SqRd_real_read h hr f)
  exact ⟨x,fun i => (SqRd_real_value f v e g (w i) (z i) ((Q:ℝ) • r)).trans
    (hx (w i) (z i) 1).symm⟩

theorem SqRdBase.of_dual (h : SqAnRelations R n Q v e)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ))
    (hd : SqAnDual R ((Q:ℝ) • r) v e g U σ L)
    (w : ι → A → ℤ) (z : ι → ℤ) (S : Finset ι) :
    SqRdBase (SqTgSpace U (SqAnRows v e g w z) S)
      (fun i : ↥S => w i) R ((Q:ℝ) • r) (fun i : ↥S => z i) := by
  apply SqRdBase.mk (SqRdBase.scalar hr Q)
  intro y
  rw [SqTgSpace_iff]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨U x ∘ v - U x e • ((Q:ℝ) • r), U x e, U x g,
      SqRdMain.mem.mpr (SqRd_real_read h hr (U x)),fun i => ?_⟩
    rw [hx,SqAnRows,SqRd_real_value _ _ _ _ _ _ ((Q:ℝ) • r),SqAnEval,
      Int.cast_one,one_mul,SqRd_dot,SqRd_dot]
  · rintro ⟨x,l,t,hx,he⟩
    obtain ⟨p,_,hp⟩ := hd x l t (SqRdMain.mem.mp hx)
    refine ⟨p,fun i => ?_⟩
    rw [he,SqRd_dot,SqRd_dot,SqAnRows,hp,SqAnEval,Int.cast_one,one_mul]

omit [Fintype A] in
theorem SqRd_group_test {u : ι → Γ} {Λ ε : ℝ} {a : ℕ}
    (hf : SqCvFull (fun i : ↥S => u i) U)
    (ht : ∃ T H, SqCvTest (SqTgSpace U u S) Λ ε a T H) :
    ∃ T H, SqCvTest (SqCvGroupSpace (fun i : ↥S => u i)) Λ ε a T H := by
  rwa [← hf.space (V := SqTgSpace U u S) (fun _ => SqTgSpace_iff)]

end




section
open Finset

structure SqRdData where
  omitBound : ℕ
  recovery : ℝ
  cut : ℝ
  strong : ℝ
  hits : ℝ
  ratio : ℝ
  incidence : ℝ
  y : ℝ
  flat : ℝ
  flatSup : ℝ
  flatCap : ℝ

structure SqRdReady (p : SqRdPlan) (b : SqRdPrice) (c : SqRdData) (Λ u : ℝ)
    (m d q r Q B a : ℕ) : Prop where
  gain : 0 < Λ
  cut : 0 < u
  scale : 0 < B
  valid : SqRdValid p Λ u m d r
  price : SqRdPriced p b m d q r Q a
  spike : SqRdSpikeBudget p Λ u m d q c.omitBound c.recovery c.cut c.strong c.hits
    c.ratio c.incidence c.y (c.flat/(B:ℝ)^2)
  width : q*(B:ℝ) ≤ b.width
  flat : 0 ≤ c.flat
  flatSup : 2*p.sup ≤ B*c.flatSup
  flatCap : p.cap ≤ (B:ℝ)^2*c.flatCap
  jump : 20*p.low ≤ (p.jump:ℝ)^2

variable {ι T A π σ : Type*} [Fintype A] [Fintype T]
  {V₀ V : Submodule ℝ (ι → ℝ)} {R : π → A → ℤ} {Q B a : ℕ}
  {n : π → ℤ} {z : ι → ℤ} {r : A → ℝ} {x : ι → T → SqMdDraw A B}
  {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {p : SqRdPlan} {b : SqRdPrice} {c : SqRdData} {Λ u : ℝ}

noncomputable abbrev SqRdEval (x : ι → T → SqMdDraw A B) :=
  SqRdWord (SqPrLetters x) (SqPrCoeffs SqPrDifference x)

noncomputable abbrev SqRdWords (x : ι → T → SqMdDraw A B) := fun j => SqAnWord (x j)

variable [Fintype ι]

structure SqRdInputs (p : SqRdPlan) (b : SqRdPrice) (c : SqRdData) (Λ : ℝ)
    (R : π → A → ℤ) (n : π → ℤ) (Q : ℕ) (r : A → ℝ)
    (x : ι → T → SqMdDraw A B) (z : ι → ℤ) : Prop where
  phase : ∀ j, SqAnDot (R j) r = (n j : ℝ)
  bounded : ∀ j, |r j| ≤ 1
  width : ∀ j, SqAnLength (R j) ≤ b.width
  scalar : ∀ i, |(z i:ℝ)| ≤ b.scalar
  robust : SqAnRobust R c.omitBound c.recovery
  strong : SqPrStrong (SqPrLetters x) (SqPrCoeffs SqPrDifference x) (2*p.sup)
    (c.recovery*(p.diameter*p.threshold)) c.cut c.strong
  incidence : SqPrInc (SqPrLetters x) c.hits c.ratio c.incidence
  flat : SqAnFlat (SqRdWords x) univ c.flatSup c.flatCap (1/200) c.flat
  blocked : SqRdBlocked (SqRdEval x) p.ball (1/200) p.omitCount p.separation p.length
  cross : SqRdCross p (SqRdEval x) Λ c.recovery
  angle : SqRdRawAngles p R n Q r (SqRdWords x) z B

variable [Nonempty A] [Fintype σ]

theorem SqRd_cell_counts (h : SqRdReady p b c Λ u (Fintype.card ι) (Fintype.card A)
      (Fintype.card T) (Fintype.card σ) Q B a)
    (hi : SqRdInputs p b c Λ R n Q r x z)
    (hv : SqRdBase V₀ (SqRdWords x) R ((Q:ℝ) • r) z) (hs : SqRdShear V₀ V D)
    (hd : SqRdMeshBound D p.tagStep p.error) (hl : SqRdLow V Λ u p.low p.slope p.jump) :
    SqRdGlobal V (SqRdCapacity p b (Fintype.card ι) (Fintype.card A) (Fintype.card σ)) ∧
      SqRdCounts V Λ u a := by
  have hw := SqRdScaled.word h.scale x
  have hb : 0 < (B:ℝ) := Nat.cast_pos.mpr h.scale
  have hc : ∀ i j, |SqPrCoeffs SqPrDifference x i j| ≤ 1 :=
    fun _ _ => SqPrDifference_bound _
  have hf := SqRdFlatLinear.of_angle hw hb h.flat hi.flat h.flatSup h.flatCap
  have ht := SqRd_spikes h.gain h.cut.le h.spike hc hi.robust hi.strong hi.incidence hi.cross hf
  have ha := SqRd_angles hv hi.phase hw hb.le hi.angle
  have hm := SqRd_middle h.gain h.cut.le h.valid hs hd
    (SqRdHeight.word (SqPrLetters x) hc h.price.jump) ha hi.blocked ht
  exact SqRd_priced_counts h.gain h.cut.le h.valid h.price hv hs hd hi.bounded hi.width
    (fun j => (SqAnWord_length (x j)).trans h.width) hi.scalar hl hm

theorem SqRd_cell_test (h : SqRdReady p b c Λ u (Fintype.card ι) (Fintype.card A)
      (Fintype.card T) (Fintype.card σ) Q B a)
    (hi : SqRdInputs p b c Λ R n Q r x z)
    (hv : SqRdBase V₀ (SqRdWords x) R ((Q:ℝ) • r) z) (hs : SqRdShear V₀ V D)
    (hd : SqRdMeshBound D p.tagStep p.error) (hl : SqRdLow V Λ u p.low p.slope p.jump) :
    ∃ S E, SqCvTest V Λ u a S E := by
  obtain ⟨hg,hc⟩ := SqRd_cell_counts h hi hv hs hd hl
  exact SqRd_test hg hc

omit [Fintype σ] [Nonempty A] in
theorem SqRdInputs.restrict {S : Finset ι} {m : ℕ}
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ j, |r j| ≤ 1)
    (hw : ∀ j, SqAnLength (R j) ≤ b.width) (hz : ∀ i ∈ S, |(z i:ℝ)| ≤ b.scalar)
    (hd : SqAnRobust R c.omitBound c.recovery)
    (hs : SqPrStrong (SqPrLetters x) (SqPrCoeffs SqPrDifference x) (2*p.sup)
      (c.recovery*(p.diameter*p.threshold)) c.cut c.strong)
    (hi : SqPrInc (SqPrLetters x) c.hits c.ratio c.incidence)
    (hf : SqAnFlat (SqRdWords x) univ c.flatSup c.flatCap (1/200) c.flat)
    (hu : SqRdUniform (SqPrLetters x) (SqPrCoeffs SqPrDifference x)
      m p.ball (1/200) p.omitCount p.separation p.length) (hm : m ≤ S.card)
    (hc : SqRdCross p (SqRdEval (fun i : ↥S => x i)) Λ c.recovery)
    (ha : ∀ E, p.low < E → E < p.high → ∃ (N : ℕ) (u G γ δ : ℝ),
      (N:ℝ) ≤ Real.exp (E/2) ∧ B*u ≤ p.sup ∧ (B:ℝ)^2*G ≤ p.norm*E ∧
      (∀ i ∈ S, |(z i:ℝ)+SqAnDot (SqRdWords x i) ((Q:ℝ) • r)| * γ + δ ≤ p.error) ∧
      SqAnAngular R n Q r (SqRdWords x) z S (27*E) u G γ δ N) :
    SqRdInputs p b c Λ R n Q r (fun i : ↥S => x i) (fun i : ↥S => z i) := by
  have hs' := SqRd_strong_subtype S hs
  have hi' := SqRd_inc_subtype S hi
  have hf' := SqRd_flat_subtype (SqAnFlat_sub hf (subset_univ S))
  have hu' := hu S hm
  refine ⟨hr,hb,hw,fun i => hz i i.prop,hd,hs',hi',hf',hu',hc,?_⟩
  intro E hl he
  obtain ⟨N,u,G,γ,δ,hn,hu',hg,hs',hh⟩ := ha E hl he
  have h' := SqRd_angular_subtype hh
  exact ⟨N,u,G,γ,δ,hn,hu',hg,fun i => hs' i i.prop,h'⟩

end




section
open Finset
open scoped Classical

variable {ι T A Z : Type*} [Fintype A] [Fintype T] [Fintype Z]
  {i : ι → T → A} {c : ι → T → ℝ} {S : Finset ι} {O : ι → Z → ℝ}
  {p : SqRdPlan} {D Λ s M u ρ₀ δ m C l U H C' : ℝ}

structure SqRdCrossBudget (p : SqRdPlan) (d : ℕ) (D Λ s M u ρ₀ δ m C l : ℝ) : Prop where
  gain : 0 < Λ
  scale : 0 < l
  mass : 19 ≤ Λ*m*l
  cap : l*p.threshold ≤ ρ₀^2
  rho : 0 ≤ ρ₀
  norm : D*p.diameter ≤ s^2*l*M
  sup : 2*p.sup ≤ u
  cut : 3*δ ≤ 1/20
  price : C*d*l ≤ p.slope

omit [Fintype A] [Fintype T] [Fintype Z] in
theorem SqRd_subtype_norm (S : Finset ι) (f : ι → ℝ) :
    SqPrSq (fun j : ↥S => f j) = ∑ j ∈ S, (f j)^2 := by
  rw [← sum_attach S]
  rfl

theorem SqRd_cross_of_prune
    (h : SqRdCrossBudget p (Fintype.card A) D Λ s M u ρ₀ δ m C l)
    (hp : SqPrCross i c O s M u ρ₀ δ m C S) :
    SqRdCross p (SqRdRows i c S) Λ D := by
  intro E he ht v hv hsup hE
  let ρ := Real.sqrt (l*E)
  have he' := h.scale
  have hh : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ : ρ^2 = l*E := Real.sq_sqrt (by positivity)
  have hr : ρ ≤ ρ₀ := le_of_sq_le_sq
    (hρ.trans_le ((mul_le_mul_of_nonneg_left ht he'.le).trans h.cap)) h.rho
  have hv' : SqPrSq v ≤ (s*ρ)^2*M := by
    rw [mul_pow,hρ]
    linarith only [hv,mul_le_mul_of_nonneg_right h.norm he.le]
  let f (j : ι) := SqPrEval (i j) (c j) v
  have heq : SqRdRows i c S v = (fun j : ↥S => f j) := rfl
  rw [heq,SqRd_subtype_norm S f] at hE
  have he'' : (∑ j ∈ S, (SqPrEval (i j) (c j) v + SqPrOffset O 0 j)^2) ≤ m*ρ^2 := by
    simp only [SqPrOffset,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,hρ]
    apply le_of_mul_le_mul_left _ h.gain
    unfold f at hE
    linarith only [hE,mul_le_mul_of_nonneg_right h.mass he.le]
  have hc := hp v 0 ρ hh hr hv' (fun j => (hsup j).trans h.sup) he''
  rw [heq,SqRd_spikes_subtype S f]
  have hs : SqPrSpikes S f (1/20) ⊆ SqPrSpikes S f (3*δ) :=
    fun _ hj => SqPrSpikes_mem.mpr ⟨(SqPrSpikes_mem.mp hj).1,
      h.cut.trans (SqPrSpikes_mem.mp hj).2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans (hc.trans ?_)
  rw [hρ]
  linarith only [mul_le_mul_of_nonneg_right h.price he.le]

omit [Fintype Z] in
theorem SqRd_strong_mono (h : SqPrStrong i c U H δ C)
    (hu : u ≤ U) (hh : M ≤ H) (hd : δ ≤ D) (hc : C ≤ C') :
    SqPrStrong i c u M D C' := by
  intro v hv he S hs
  exact (h v (fun j => (hv j).trans hu) (he.trans hh) S
    (fun j hj => hd.trans (hs j hj))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (SqPrSq_nonneg _))

end




section
open Finset
open scoped Classical

variable {ι J T A : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J]
  [Fintype T] [DecidableEq T] [Fintype A] [Nonempty A] {B n d q : ℕ} {p : SqRdPlan}

omit [Fintype T] [DecidableEq T] [Nonempty A] in
theorem SqRd_prob_product (J : Type*) [Fintype J] [Nonempty J] (P : (ι → A) → Prop) :
    SqAnProb (fun x : ι → A × J => P (fun i => (x i).1)) = SqPrProb P := by
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => J)
  let f := fun y : (ι → A) × (ι → J) => SqAnInd (P y.1)
  have he := Fintype.expect_equiv e (fun x => SqAnInd (P (fun i => (x i).1))) f (fun _ => rfl)
  unfold SqAnProb
  rw [he,SqPrExpect_pair]
  unfold SqPrProb
  refine expect_congr rfl ?_
  intro y _
  exact Fintype.expect_const (ι := ι → J) (SqAnInd (P y))

structure SqRdSampled (p : SqRdPlan) (N n d q B : ℕ) : Prop where
  range : 2 ≤ B
  count : 0 < d
  draws : 0 < q
  radius : 0 ≤ p.ball
  omitBound : 64*(p.length:ℝ)*(p.length+1:ℝ)^2*p.ball ≤ p.omitCount
  separation : 1000*(d:ℝ)/q ≤ p.separation
  net : 40000*p.ball+d*Real.log (2*(1+(q:ℝ)^2)) ≤ (n:ℝ)/16
  lists : (N:ℝ) ≤ Real.exp (p.length/8)

omit [Fintype ι] [Fintype T] [Fintype A] [DecidableEq ι] [DecidableEq T]
    [Nonempty A] [Fintype J] [Nonempty J] in
theorem SqRd_sample_cost {H : ℝ} (hq : 0 < q)
    (h : 40000*H+d*Real.log (2*(1+(q:ℝ)^2)) ≤ (n:ℝ)/16) :
    (SqRdNetCost d H (1/(200*q)) ((q:ℝ)^2):ℝ) ≤ Real.exp (n/16) := by
  have hh : 0 < (q:ℝ) := by positivity
  apply (SqRd_net_cost (by positivity : 0 < (q:ℝ)^2)).trans
  refine le_trans ?_ (Real.exp_le_exp.mpr h)
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have he : H/(1/(200*(q:ℝ)))^2/(q:ℝ)^2 = 40000*H := by field_simp; ring
  exact le_of_eq (by rw [he])

omit [Fintype ι] [Fintype T] [Fintype A] [DecidableEq ι] [DecidableEq T]
    [Nonempty A] [Fintype J] [Nonempty J] in
theorem SqRd_sample_separation {H : ℝ} (hd : 0 < d) (hq : 0 < q)
    (h : 1000*(d:ℝ)/q ≤ H) : 36 ≤ SqRdDecay q d * H := by
  have hp : 0 ≤ SqRdDecay q d := by unfold SqRdDecay; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hp)
  unfold SqRdDecay
  have he : (q:ℝ)*(2*Real.pi)^2/(64*d)*(1000*d/q) = 1000*(2*Real.pi)^2/64 := by
    field_simp
  rw [he]
  nlinarith [Real.pi_gt_three]

def SqRdSample (p : SqRdPlan) (n : ℕ) (g : ι → T → SqMdDraw A B) : Prop :=
  SqRdUniform (SqPrLetters g) (SqPrCoeffs SqPrDifference g) n p.ball (1/200)
    p.omitCount p.separation p.length

omit [Fintype J] [Nonempty J] in
theorem SqRd_sample_probability
    (h : SqRdSampled p (Fintype.card ι) n (Fintype.card A) (Fintype.card T) B) :
    SqPrProb (fun g : ι → T → SqMdDraw A B => ¬ SqRdSample p n g) ≤
      (Fintype.card ι+(1:ℝ)) * Real.exp (-(p.length*(n:ℝ))/16) := by
  have hB := h.range
  have hq := h.draws
  let _ : NeZero B := ⟨by omega⟩
  let a := 1/(8*((p.length:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have h₁ : (p.length:ℝ)*p.ball ≤ p.omitCount*a^2 := by
    unfold a
    field_simp
    linarith only [h.omitBound]
  have h₂ : 8*(p.length*a) ≤ 1 := by
    unfold a
    field_simp
    linarith
  have hh : 0 ≤ p.separation := le_trans (by positivity) h.separation
  have h₃ : (Fintype.card T:ℝ)*(1/(200*Fintype.card T)) ≤ 1/100-1/200 := by
    field_simp
    norm_num
  exact SqRd_uniform_probability (SqPr_smooth_law hB) h.radius ha h₁ h₂ hh
    (SqRd_sample_separation h.count hq h.separation) (by positivity) (by positivity)
    h₃ (SqRd_sample_cost hq h.net) h.lists

theorem SqRd_population_probability (J : Type*) [Fintype J] [Nonempty J]
    (h : SqRdSampled p (Fintype.card ι) n (Fintype.card A) (Fintype.card T) B) :
    SqAnProb (fun g : ι → SqAnPop A T J B => ¬ SqRdSample p n (fun i => (g i).1)) ≤
      (Fintype.card ι+(1:ℝ)) * Real.exp (-(p.length*(n:ℝ))/16) := by
  rw [SqRd_prob_product J (fun g : ι → T → SqMdDraw A B => ¬ SqRdSample p n g)]
  exact SqRd_sample_probability h

end




section

noncomputable def SqRdLength (t : ℕ) : ℕ := ⌈24 * Real.log (t:ℝ)⌉₊

noncomputable def SqRdRoot (q : ℕ) : ℝ := (q:ℝ)^(1/600:ℝ)


noncomputable def SqRdK : ℝ := 64*1000*128000000



noncomputable def SqRdSchedule (t m d q : ℕ) (X Λ ε A G : ℝ) : SqRdPlan where
  low := (Real.log t)^10
  high := ε*m
  slope := A*d/(Λ*m)
  rate := 1 + 4*SqRdK*G*d*Real.log t/(Λ*m)
  jump := t^2
  window := Λ*m/128000000
  norm := (Real.log t)^3 * (d/(q:ℝ)) / (Λ*m/128000000)
  sup := 1/(2*X^120)
  error := 1/(t:ℝ)^150
  diameter := SqRdK*(d/(q:ℝ))/(Λ*m)
  cap := (d/(q:ℝ))/(G*Real.log t)
  threshold := Λ*m/(40*X^900)
  length := SqRdLength t
  omitCount := ⌊(d:ℝ)/X^588⌋₊
  ball := (Real.log t)^3 * (d/(q:ℝ))
  separation := 1000*(d/(q:ℝ))
  factor := t
  coeff := (t:ℝ)^(SqRdLength t+1)
  step := 1/(t:ℝ)^10
  grid := t^(SqRdLength t+12)
  tagStep := 1/(t:ℝ)^220
  tagGrid := t^220

noncomputable def SqRdCosts (t q : ℕ) (Y : ℝ) : SqRdPrice where
  width := (q:ℝ)^2
  scalar := 2*Y
  step := 1/(10*(q:ℝ)^2)
  grid := q^3
  scalarStep := 1/(20*Y)
  scalarGrid := ⌈40*Y⌉₊
  jumpLog := 6*Real.log t
  tagLog := 220*Real.log t
  gridLog := 3*Real.log q
  scalarLog := Real.log (1000*Y)

noncomputable def SqRdTests (t d q B : ℕ) (X D δ I F G : ℝ) : SqRdData where
  omitBound := ⌊(d:ℝ)/X^150⌋₊
  recovery := D
  cut := δ
  strong := 1024
  hits := X^60
  ratio := X^60
  incidence := I
  y := X^100
  flat := F*q*(B:ℝ)^2
  flatSup := 1/(B*X^100)
  flatCap := (d/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2


structure SqRdSize (t m d q r : ℕ) (X : ℝ) : Prop where
  large : 100 ≤ (t:ℝ)
  log : 10 ≤ Real.log t
  polylog : 1000000*(Real.log t)^10 ≤ t
  mass : 0 < m
  upper : m ≤ t^2
  letters : q ≤ d
  draws : 0 < q
  drawsUpper : q ≤ t
  root : X^600 = (q:ℝ)
  growth : 1000000000*(Real.log t)^6 ≤ X
  tags : (r:ℝ) ≤ Real.log t



structure SqRdLimits (t m d q r Q B a : ℕ) (X Y Λ u ε A G F D δ I : ℝ) : Prop where
  size : SqRdSize t m d q r X
  gain : 1 ≤ Λ
  gainUpper : Λ ≤ t
  cut : 0 < u
  high : 0 < ε
  highBound : ε ≤ Λ/128000000
  curvature : Λ^2*ε ≤ 160000*u^2*(Λ/128000000)
  flat : 1 ≤ F
  cost : 1 ≤ G
  costUpper : G ≤ t
  slope : 1 ≤ A
  flatSlope : 2*SqRdK*F ≤ A
  meshSlope : 4*SqRdK*G ≤ A
  amp : 208 ≤ (a:ℝ)
  ampHigh : 8 ≤ a*ε
  rate : 56*A*d*Real.log t ≤ a*(Λ*m)
  range : 2 ≤ B
  rangeUpper : B ≤ q
  scalar : 1 ≤ Y
  scalarRatio : (q:ℝ)^2*Q ≤ Y
  scalarLog : Real.log (1000*Y) ≤ m
  tagLog : 220*(r:ℝ)*Real.log t ≤ m
  gridLog : 3*(d:ℝ)*Real.log q ≤ m
  recovery : 0 ≤ D
  tail : 1024*SqRdK*D*d ≤ m
  threshold : 0 < δ
  small : δ ≤ 1/4
  smallCut : δ ≤ u/Λ
  error : 4*(1/(t:ℝ)^150) ≤ δ
  incidence : 0 ≤ I
  exception : (80*I)^2 * (8*128000000*160) * (Real.log t)^3 ≤ X^288

variable {t m d q r : ℕ} {X : ℝ}

theorem SqRdK_value : SqRdK = 8192000000000 := by norm_num [SqRdK]
theorem SqRdK_pos : 0 < SqRdK := by rw [SqRdK_value]; norm_num

theorem SqRdRoot_pow (q : ℕ) : SqRdRoot q ^ 600 = q := by
  rw [SqRdRoot,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem SqRdSize.time (h : SqRdSize t m d q r X) : 0 < (t:ℝ) := by linarith [h.large]

theorem SqRdSize.one (h : SqRdSize t m d q r X) : 1 ≤ (t:ℝ) := by linarith [h.large]

theorem SqRdSize.logOne (h : SqRdSize t m d q r X) : 1 ≤ Real.log t := by linarith [h.log]

theorem SqRdSize.main (h : SqRdSize t m d q r X) : 0 < (d:ℝ) :=
  Nat.cast_pos.mpr (h.draws.trans_le h.letters)

theorem SqRdSize.rootLarge (h : SqRdSize t m d q r X) : 100 ≤ X := by
  linarith only [h.growth,one_le_pow₀ (n := 6) h.logOne]

theorem SqRdSize.rootOne (h : SqRdSize t m d q r X) : 1 ≤ X := by
  linarith [h.rootLarge]

theorem SqRdSize.qLarge (h : SqRdSize t m d q r X) : 100 ≤ (q:ℝ) := by
  refine h.rootLarge.trans ?_
  rw [← h.root]
  simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 600)

theorem SqRdSize.length (h : SqRdSize t m d q r X) :
    24*Real.log t ≤ (SqRdLength t:ℝ) ∧ (SqRdLength t:ℝ) ≤ 25*Real.log t := by
  unfold SqRdLength
  have hh : 0 ≤ Real.log t := zero_le_one.trans h.logOne
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 24*Real.log t)
  exact ⟨Nat.le_ceil _,by linarith [h.log]⟩

end




section

variable {t m d q r k : ℕ} {X s G l : ℝ}

theorem SqRdSize.log_power (h : SqRdSize t m d q r X) {n : ℕ} (hn : n ≤ 10) :
    (Real.log t)^n ≤ (t:ℝ) := by
  apply le_trans (pow_le_pow_right₀ h.logOne hn)
  linarith only [h.polylog,h.large]

theorem SqRdSize.factor (h : SqRdSize t m d q r X) (hs : 0 ≤ s) :
    2*(1000*s+(Real.log t)^3*s) ≤ (t:ℝ)*(1000*s) := by
  have hh : 2*(1000+(Real.log t)^3) ≤ (t:ℝ)*1000 := by
    linarith only [h.log_power (by decide : 3 ≤ 10),h.large]
  linarith only [mul_le_mul_of_nonneg_right hh hs]

theorem SqRd_coeff_bound (ht : 1 ≤ (t:ℝ)) (hs : 0 ≤ s)
    (h : 2*(s+l) ≤ (t:ℝ)*s) (k : ℕ) :
    (t:ℝ)^k*(2*(l+s)) ≤ ((t:ℝ)^(k+1))^2*s := by
  rw [add_comm l s]
  calc
    _ ≤ (t:ℝ)^k*(t*s) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (t:ℝ)^(k+1)*s := by rw [pow_succ,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa using pow_le_pow_right₀ (one_le_pow₀ (n := k+1) ht) (by decide : 1 ≤ 2)) hs

theorem SqRd_grid_bound (ht : 100 ≤ (t:ℝ)) (k : ℕ) :
    2*(t:ℝ)^(k+1) < ((t^(k+12):ℕ):ℝ)*(1/(t:ℝ)^10) := by
  have ht' : 0 < (t:ℝ) := by linarith
  rw [Nat.cast_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  have he : (t:ℝ)^(k+12) = t*((t:ℝ)^(k+1)*(t:ℝ)^10) := by ring
  rw [he,mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem SqRdSize.approx (h : SqRdSize t m d q r X)
    (hs : 0 < s) (hg : 1 ≤ G) (hg' : G ≤ t) :
    (SqRdLength t:ℝ)^2 * ((1/(t:ℝ)^10)^2 * ((Real.log t)^3*s)) ≤
      s/(G*Real.log t)/4 := by
  have ht := h.time
  have hl := h.logOne
  have h₁ : 0 < Real.log t := by linarith
  have h₂ : 0 < G := by linarith
  have he : 4*(SqRdLength t:ℝ)^2 * G * (Real.log t)^4 ≤ (t:ℝ)^20 := by
    have hu : Real.log t ≤ t := by simpa using h.log_power (by decide : 1 ≤ 10)
    have hk : (SqRdLength t:ℝ) ≤ 25*t := h.length.2.trans (by gcongr)
    calc
      _ ≤ 4*((25:ℝ)*t)^2 * t * (t:ℝ)^4 := by gcongr
      _ = 2500 * (t:ℝ)^7 := by ring
      _ ≤ (t:ℝ)^13 * (t:ℝ)^7 := by
        have hsq : 2500 ≤ (t:ℝ)^2 := by nlinarith [h.large]
        exact mul_le_mul_of_nonneg_right
          (hsq.trans (pow_le_pow_right₀ h.one (by decide))) (by positivity)
      _ = _ := by ring
  field_simp
  linarith only [he]

theorem SqRd_log_budget (hl : 10 ≤ l) (hr' : s ≤ l)
    (hk : 0 ≤ G) (hk' : G ≤ 25*l) :
    (220*s+(G+12)*G)*l ≤ l^10/2 := by
  have hl₀ : 0 ≤ l := by linarith
  have hu : G+12 ≤ 37*l := by linarith
  have ht : 220*s ≤ 220*l^2 := by nlinarith
  calc
    _ ≤ (220*l^2+37*l*(25*l))*l := by gcongr
    _ = 1145*l^3 := by ring
    _ ≤ (l^7/2)*l^3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hl 7
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem SqRdSize.cost (h : SqRdSize t m d q r X) :
    ((((t^220)^r * (t^(SqRdLength t+12))^SqRdLength t):ℕ):ℝ) ≤
      Real.exp ((Real.log t)^10/2) := by
  have ht := h.time
  rw [← pow_mul,← pow_mul,← pow_add,Nat.cast_pow,
    ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
  push_cast
  exact SqRd_log_budget h.log h.tags (Nat.cast_nonneg _) h.length.2

end




section
variable {t m d q r : ℕ} {X Λ D : ℝ}

theorem SqRdSize.tiny (h : SqRdSize t m d q r X) :
    1/(t:ℝ)^150 ≤ 1/(t:ℝ)^3 :=
  one_div_le_one_div_of_le (by have := h.time; positivity)
    (pow_le_pow_right₀ h.one (by decide))

theorem SqRdSize.small (h : SqRdSize t m d q r X) :
    2*(2*(1/(t:ℝ)^150)) ≤ 1/20 := by
  have ht := h.time
  have hh : 80 ≤ (t:ℝ)^3 := by
    refine le_trans (b := (t:ℝ)^1) (by rw [pow_one]; linarith [h.large]) ?_
    exact pow_le_pow_right₀ h.one (by decide)
  have he : 1/(t:ℝ)^3 ≤ 1/80 := one_div_le_one_div_of_le (by norm_num) hh
  linarith only [h.tiny,he]

theorem SqRdSize.error (h : SqRdSize t m d q r X) (hΛ : 1 ≤ Λ) (hu : Λ ≤ t) :
    (m:ℝ)*(Λ*(2*(2*(1/(t:ℝ)^150)))^2) ≤ (Real.log t)^10 := by
  have ht := h.time
  have hm : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast h.upper
  have hv : 0 ≤ Λ := zero_le_one.trans hΛ
  have hb := h.tiny
  refine le_trans ?_ (one_le_pow₀ h.logOne)
  calc
    _ ≤ (t:ℝ)^2*(t*(2*(2*(1/(t:ℝ)^3)))^2) := by gcongr
    _ = 16/(t:ℝ)^3 := by field_simp; ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hp := pow_le_pow_right₀ h.one (by decide : 1 ≤ 3)
      rw [pow_one] at hp
      linarith only [h.large,hp]

theorem SqRdSize.error_sq (h : SqRdSize t m d q r X) (hΛ : 1 ≤ Λ) (hu : Λ ≤ t) :
    640000*(1/(t:ℝ)^150)^2*(Λ*m/128000000) ≤ (Real.log t)^10 ∧
      (m:ℝ)*(1/(t:ℝ)^150)^2 ≤ (Real.log t)^10 := by
  have hl := h.error hΛ hu
  have he : 0 ≤ (m:ℝ)*(1/(t:ℝ)^150)^2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hΛ he
  constructor <;> linarith only [hl,he,hm]

theorem SqRdSize.jump (h : SqRdSize t m d q r X) :
    20*(Real.log t)^10 ≤ (((t^2):ℕ):ℝ)^2 := by
  rw [Nat.cast_pow,← pow_mul]
  have hh := pow_le_pow_right₀ h.one (by decide : 1 ≤ 2*2)
  rw [pow_one] at hh
  linarith only [h.polylog,h.large,hh]

set_option maxRecDepth 16384 in
theorem SqRdSize.height (h : SqRdSize t m d q r X) :
    q*(2*(1/(2*X^120)))+2*(2*(1/(t:ℝ)^150))+1 ≤ ((t^2:ℕ):ℝ) := by
  have hx := one_le_pow₀ (n := 120) h.rootOne
  have hm : 2*(1/(2*X^120)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by linarith)]
    linarith
  have hq : (q:ℝ) ≤ (t:ℝ) := by exact_mod_cast h.drawsUpper
  rw [Nat.cast_pow]
  nlinarith only [h.large,hq,h.small,
    mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q) hm]

theorem SqRdSize.tag (h : SqRdSize t m d q r X) (hd : D ≤ t) :
    (r:ℝ)*Real.sqrt D*(1/(t:ℝ)^220) ≤ 1/(t:ℝ)^150 := by
  have ht := h.time
  have hr : (r:ℝ) ≤ (t:ℝ) := h.tags.trans (by simpa using h.log_power (by decide : 1 ≤ 10))
  have hs : Real.sqrt D ≤ (t:ℝ) := Real.sqrt_le_iff.mpr ⟨ht.le,hd.trans (by
    simpa using pow_le_pow_right₀ h.one (by decide : 1 ≤ 2))⟩
  calc
    _ ≤ (t:ℝ)*t*(1/(t:ℝ)^220) := by gcongr
    _ = 1/(t:ℝ)^218 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h.one (by decide))

end



section
variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

theorem SqRdLimits.valid (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    SqRdValid (SqRdSchedule t m d q X Λ ε A G) Λ u m d r := by
  have ht := h.size.time
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hd := h.size.main
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hΛ := zero_lt_one.trans_le h.gain
  have hG := zero_lt_one.trans_le h.cost
  have hA := zero_lt_one.trans_le h.slope
  have hl := zero_lt_one.trans_le h.size.logOne
  have hk := SqRdK_pos
  have he := h.size.error_sq h.gain h.gainUpper
  refine ⟨one_le_pow₀ h.size.logOne,?_,?_,?_,?_,he.1,he.2,h.size.small,?_,?_,?_,?_,?_,?_,?_,?_,
    h.size.one,h.size.factor (by positivity : 0 ≤ (d/(q:ℝ))),?_,?_,?_,SqRd_grid_bound h.size.large _,
    h.size.approx (by positivity : 0 < (d/(q:ℝ))) h.cost h.costUpper,?_,?_,h.size.cost,?_⟩
    <;> dsimp only [SqRdSchedule]
  · linarith only [mul_le_mul_of_nonneg_right h.highBound hm.le]
  · positivity
  · linarith only
  · linarith only [mul_le_mul_of_nonneg_right h.curvature hm.le]
  · positivity
  · exact le_of_eq (div_mul_cancel₀ _ (by positivity))
  · positivity
  · positivity
  · positivity
  · rw [SqRdK_value]
    exact le_of_eq (by field_simp; ring)
  · positivity
  · have hh : 1 ≤ G*Real.log t := one_le_mul_of_one_le_of_one_le h.cost h.size.logOne
    refine (div_le_self (by positivity) hh).trans ?_
    linarith only [show 0 ≤ d/(q:ℝ) by positivity]
  · positivity
  · exact SqRd_coeff_bound h.size.one (by positivity)
      (h.size.factor (by positivity : 0 ≤ (d/(q:ℝ)))) _
  · positivity
  · positivity
  · rw [Nat.cast_pow,← mul_div_assoc,mul_one,div_self (by positivity)]
  · exact le_of_eq (by field_simp)

end



section
variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

theorem SqRdSize.root_pow (h : SqRdSize t m d q r X) {n : ℕ} (hn : 1 ≤ n) : 100 ≤ X^n := by
  exact h.rootLarge.trans (by simpa using pow_le_pow_right₀ h.rootOne hn)

theorem SqRdSize.omit (h : SqRdSize t m d q r X) :
    2*⌊(d:ℝ)/X^588⌋₊ ≤ ⌊(d:ℝ)/X^150⌋₊ := by
  have hx := zero_lt_one.trans_le h.rootOne
  apply Nat.le_floor
  push_cast
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have he : 2*(d/X^588) = (2/X^438)*((d:ℝ)/X^150) := by field_simp
  rw [he]
  exact mul_le_of_le_one_left (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [h.root_pow (by decide : 1 ≤ 438)]))

theorem SqRdSize.ratio (h : SqRdSize t m d q r X) :
    X^60*q*((2*⌊(d:ℝ)/X^588⌋₊:ℕ):ℝ) ≤ X^100*d := by
  have hx := zero_lt_one.trans_le h.rootOne
  rw [← h.root]
  push_cast
  have hh := Nat.floor_le (by positivity : 0 ≤ (d:ℝ)/X^588)
  calc
    _ ≤ X^60*X^600*(2*((d:ℝ)/X^588)) := by gcongr
    _ = (2/X^28)*(X^100*d) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [h.root_pow (by decide : 1 ≤ 28)]))

theorem SqRdSize.absorb (h : SqRdSize t m d q r X) :
    X^100*(2*(1/(2*X^120))) ≤ 1/80 := by
  have hx := zero_lt_one.trans_le h.rootOne
  rw [show X^100*(2*(1/(2*X^120))) = 1/X^20 by field_simp]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.root_pow (by decide : 1 ≤ 20)])

theorem SqRdLimits.exception_price (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    (80*I)^2 * (((2*⌊(d:ℝ)/X^588⌋₊:ℕ):ℝ) *
      (4*((Real.log t)^3 * (d/(q:ℝ)) / (Λ*m/128000000)))) ≤
      (A*d/(Λ*m)/2)^2*(Λ*m/(40*X^900)) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hΛ := zero_lt_one.trans_le h.gain
  have hl := zero_lt_one.trans_le h.size.logOne
  have hh := Nat.floor_le (by positivity : 0 ≤ (d:ℝ)/X^588)
  have he := h.exception
  let V := (d:ℝ)^2/(160*(Λ*m)*X^900)
  have hv : 0 ≤ V := by unfold V; positivity
  have h₁ : (80*I)^2*(8*128000000*160)*(Real.log t)^3 / X^288 ≤ 1 :=
    (div_le_one (by positivity)).mpr he
  have he0 : 0 ≤ 4*((Real.log t)^3 * (d/(q:ℝ)) / (Λ*m/128000000)) := by positivity
  rw [← h.size.root] at he0 ⊢
  push_cast
  calc
    _ ≤ (80*I)^2 * ((2*((d:ℝ)/X^588)) *
        (4*((Real.log t)^3 * (d/X^600) / (Λ*m/128000000)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) he0) (sq_nonneg _)
    _ = ((80*I)^2*(8*128000000*160)*(Real.log t)^3 / X^288)*V := by
      unfold V
      field_simp
      ring
    _ ≤ A^2*V := mul_le_mul_of_nonneg_right (h₁.trans (one_le_pow₀ h.slope)) hv
    _ = _ := by unfold V; field_simp; ring

end




section
variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

theorem SqRd_exp_pow {t : ℕ} (ht : 0 < (t:ℝ)) (n : ℕ) :
    Real.exp (n*Real.log t) = ((t^n:ℕ):ℝ) := by
  rw [Real.exp_nat_mul,Real.exp_log ht,Nat.cast_pow]

theorem SqRdSize.jump_price (h : SqRdSize t m d q r X) :
    ((m*(2*t^2+1)+1:ℕ):ℝ) ≤ Real.exp (6*Real.log t) := by
  have he := SqRd_exp_pow h.time 6
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at he
  rw [he]
  push_cast
  have hm : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast h.upper
  have hs : 1 ≤ (t:ℝ)^2 := one_le_pow₀ h.one
  have ht : 4 ≤ (t:ℝ)^2 := by nlinarith [h.large]
  calc
    _ ≤ (t:ℝ)^2 * (2*(t:ℝ)^2+1)+1 := by gcongr
    _ ≤ 4*((t:ℝ)^2)^2 := by nlinarith
    _ ≤ (t:ℝ)^2*((t:ℝ)^2)^2 := by gcongr
    _ = _ := by ring

theorem SqRdLimits.rates (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    (1+6*Real.log t)*(A*d/(Λ*m)) ≤ (a:ℝ)/2 ∧
    51+(1+4*SqRdK*G*d*Real.log t/(Λ*m)) + 6*Real.log t * (A*d/(Λ*m)) ≤ (a:ℝ)/2 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hΛ := zero_lt_one.trans_le h.gain
  have ha := zero_lt_one.trans_le h.slope
  have hl := zero_lt_one.trans_le h.size.logOne
  have hh : (1+6*Real.log t)*(A*d/(Λ*m)) ≤ (a:ℝ)/8 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h.rate,mul_le_mul_of_nonneg_right h.size.logOne
      (by positivity : 0 ≤ A*d)]
  have hw : 4*SqRdK*G*d*Real.log t/(Λ*m) ≤ (a:ℝ)/8 := by
    rw [div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right h.meshSlope (by positivity : 0 ≤ (d:ℝ)*Real.log t)
    linarith only [h.rate,he,show 0 ≤ A*d*Real.log t by positivity]
  constructor <;> linarith only [hh,hw,h.amp,show 0 ≤ A*d/(Λ*m) by positivity]

theorem SqRdSize.grid (h : SqRdSize t m d q r X) :
    1 < ((q^3:ℕ):ℝ)*(1/(10*(q:ℝ)^2)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.draws
  rw [Nat.cast_pow,← mul_div_assoc,mul_one,one_lt_div (by positivity),pow_succ]
  have h10 : 10 < (q:ℝ) := lt_of_lt_of_le (by norm_num : (10:ℝ) < 100) h.qLarge
  exact (mul_lt_mul_of_pos_right h10 (pow_pos hq 2)).trans_eq (mul_comm _ _)

theorem SqRdLimits.relations (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    (q:ℝ)^2*(1/(10*(q:ℝ)^2)+(1/(20*Y))*Q) ≤ 1/2 := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hY := zero_lt_one.trans_le h.scalar
  have he : (q:ℝ)^2*(1/(10*(q:ℝ)^2)+(1/(20*Y))*Q) =
      1/10+(q:ℝ)^2*Q/(20*Y) := by field_simp
  rw [he]
  have hr : (q:ℝ)^2*Q/(20*Y) ≤ 1/20 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [h.scalarRatio])
  linarith

theorem SqRdLimits.high_price (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    r*(220*Real.log t)+d*(3*Real.log q)+Real.log (1000*Y)+m ≤ (a:ℝ)*(ε*m)/2 := by
  linarith only [h.scalarLog,h.tagLog,h.gridLog,
    mul_le_mul_of_nonneg_right h.ampHigh (Nat.cast_nonneg (α := ℝ) m)]

theorem SqRdLimits.priced (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    SqRdPriced (SqRdSchedule t m d q X Λ ε A G) (SqRdCosts t q Y) m d q r Q a := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hY := zero_lt_one.trans_le h.scalar
  refine ⟨h.size.height,h.size.jump_price,h.rates.1,h.rates.2,?_,h.size.grid,?_,?_,
    h.relations,?_,?_,?_,?_,?_,h.high_price⟩ <;> dsimp only [SqRdCosts,SqRdSchedule]
  · positivity
  · positivity
  · rw [← mul_div_assoc,mul_one,one_lt_div (by positivity)]
    linarith only [Nat.le_ceil (40*Y),hY]
  · exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp; norm_num)
  · simpa only [Nat.cast_ofNat] using (SqRd_exp_pow h.size.time 220).symm.le
  · simpa only [Nat.cast_ofNat] using (SqRd_exp_pow hq 3).symm.le
  · rw [Real.exp_log (by positivity)]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 40*Y),h.scalar]

end



section
variable {t m d q r B N n : ℕ} {X Λ ε A G : ℝ}

theorem SqRdSize.draw_log (h : SqRdSize t m d q r X) : 1 ≤ Real.log q := by
  rw [← Real.exp_le_exp,Real.exp_log (by linarith [h.qLarge])]
  linarith only [h.qLarge,Real.exp_one_lt_d9]

theorem SqRdSize.omit_cost (h : SqRdSize t m d q r X) :
    64*(SqRdLength t:ℝ)*(SqRdLength t+1:ℝ)^2*((Real.log t)^3 * (d/(q:ℝ))) ≤
      (⌊(d:ℝ)/X^588⌋₊:ℝ) := by
  have hx := zero_lt_one.trans_le h.rootOne
  have hl := zero_lt_one.trans_le h.logOne
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.draws
  have hs : 1 ≤ d/(q:ℝ) := (one_le_div hq).mpr (Nat.cast_le.mpr h.letters)
  have hc : 64*(SqRdLength t:ℝ)*(SqRdLength t+1:ℝ)^2*(Real.log t)^3+1 ≤ X^12 := by
    have hu := h.length.2
    have hv : (SqRdLength t:ℝ)+1 ≤ 26*Real.log t := by linarith [h.log]
    calc
      _ ≤ 64*(25*Real.log t)*(26*Real.log t)^2*(Real.log t)^3+1 := by gcongr
      _ ≤ X := by linarith only [h.growth,one_le_pow₀ (n := 6) h.logOne]
      _ ≤ _ := by simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 12)
  have he : X^12*(d/(q:ℝ)) = d/X^588 := by rw [← h.root]; field_simp
  have hh := (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hs)).trans_eq he
  linarith only [hh,hs,Nat.lt_floor_add_one (d/X^588)]

theorem SqRdSize.net_cost (h : SqRdSize t m d q r X)
    (hn : 64*(d:ℝ)*Real.log q ≤ n) :
    40000*((Real.log t)^3*(d/(q:ℝ))) + d*Real.log (2*(1+(q:ℝ)^2)) ≤ (n:ℝ)/16 := by
  have ht := h.logOne
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.draws
  have hxq : X ≤ (q:ℝ) := by
    rw [← h.root]
    simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 600)
  have hs : 40000*(Real.log t)^3 ≤ (q:ℝ) := by
    linarith only [h.growth,hxq,pow_le_pow_right₀ ht (by decide : 3 ≤ 6),
      one_le_pow₀ (n := 3) ht]
  have hb : 40000*((Real.log t)^3*(d/(q:ℝ))) ≤ d := by
    have hh := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ d/(q:ℝ))
    rw [mul_div_cancel₀ _ hq.ne'] at hh
    rwa [← mul_assoc]
  have hh : Real.log (2*(1+(q:ℝ)^2)) ≤ 3*Real.log q := by
    have hu : 2*(1+(q:ℝ)^2) ≤ (q:ℝ)^3 := by
      have hh := mul_le_mul_of_nonneg_right h.qLarge (sq_nonneg (q:ℝ))
      nlinarith only [hh,h.qLarge]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hu
  linarith only [hn,hb,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left h.draw_log (Nat.cast_nonneg (α := ℝ) d)]

theorem SqRdSize.sampled (h : SqRdSize t m d q r X)
    (hn : 64*(d:ℝ)*Real.log q ≤ n) (hN : N ≤ t^3) (hB : 2 ≤ B) :
    SqRdSampled (SqRdSchedule t m d q X Λ ε A G) N n d q B := by
  have hl := zero_lt_one.trans_le h.logOne
  refine ⟨hB,h.draws.trans_le h.letters,h.draws,?_,h.omit_cost,?_,h.net_cost hn,?_⟩
    <;> dsimp only [SqRdSchedule]
  · positivity
  · rw [mul_div_assoc]
  · apply (Nat.cast_le.mpr hN).trans
    rw [← SqRd_exp_pow h.time,Real.exp_le_exp]
    norm_num
    linarith only [h.length.1]

theorem SqRdSize.failure (h : SqRdSize t m d q r X) (hN : N ≤ t^3) (hn : 4 ≤ n) :
    (N+(1:ℝ))*Real.exp (-(SqRdLength t * (n:ℝ))/16) ≤ 1/(t:ℝ) := by
  have ht := h.time
  have hl := h.logOne
  have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (N:ℝ)+1 ≤ (t:ℝ)^4 := by
    have he : (N:ℝ) ≤ (t:ℝ)^3 := by exact_mod_cast hN
    linarith only [he,mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ (t:ℝ)^3),
      one_le_pow₀ (n := 3) h.one]
  have he : (t:ℝ)^4 = Real.exp (4*Real.log t) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (SqRd_exp_pow h.time 4).symm
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  have hi : (t:ℝ)⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg,Real.exp_log ht]
  rw [he,← Real.exp_add,one_div,hi,Real.exp_le_exp]
  linarith only [h.length.1,hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (SqRdLength t))]

end




section
open Finset

noncomputable def SqRdFlatLength (t : ℕ) : ℕ := ⌈4*Real.log (t:ℝ)⌉₊

noncomputable def SqRdFlatK : ℝ := SqAnFlatConstant (1/200)

theorem SqRdFlatK_pos : 0 < SqRdFlatK := SqAnFlatConstant_pos (by norm_num)

variable {t m d q r B N h : ℕ} {X G F : ℝ}

theorem SqRdSize.flat_length (h : SqRdSize t m d q r X) :
    4*Real.log t ≤ (SqRdFlatLength t:ℝ) ∧ (SqRdFlatLength t:ℝ) ≤ 5*Real.log t := by
  have hl := zero_lt_one.trans_le h.logOne
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*Real.log t)
  exact ⟨Nat.le_ceil _,by unfold SqRdFlatLength; linarith [h.log]⟩

theorem SqRdSize.flat_length_pos (h : SqRdSize t m d q r X) : 1 ≤ SqRdFlatLength t := by
  have hh : (1:ℝ) ≤ SqRdFlatLength t := by linarith only [h.log,h.flat_length.1]
  exact_mod_cast hh

theorem SqRdSize.flat_draws (h : SqRdSize t m d q r X) :
    2*(SqRdFlatLength t:ℝ)^4 ≤ q := by
  have hxq : X ≤ (q:ℝ) := by
    rw [← h.root]
    simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 600)
  have hl := zero_lt_one.trans_le h.logOne
  calc
    _ ≤ 2*(5*Real.log t)^4 := by have := h.flat_length.2; gcongr
    _ ≤ _ := by linarith only [h.growth,hxq,
        pow_le_pow_right₀ h.logOne (by decide : 4 ≤ 6),one_le_pow₀ (n := 4) h.logOne]

theorem SqRdSize.flat_letters (h : SqRdSize t m d q r X) :
    2*(SqRdFlatLength t:ℝ) ≤ d := by
  have he : 1 ≤ (SqRdFlatLength t:ℝ) := by exact_mod_cast h.flat_length_pos
  have hh := pow_le_pow_right₀ he (by decide : 1 ≤ 4)
  rw [pow_one] at hh
  linarith only [hh,h.flat_draws,Nat.cast_le (α := ℝ) |>.mpr h.letters]

theorem SqRdSize.flat_count (h : SqRdSize t m d q r X) (hN : N ≤ t^3) :
    (N:ℝ) ≤ Real.exp (SqRdFlatLength t) := by
  apply (Nat.cast_le.mpr hN).trans
  rw [← SqRd_exp_pow h.time,Real.exp_le_exp]
  norm_num
  linarith only [h.flat_length.1,h.log]

theorem SqRdSize.flat_sup (h : SqRdSize t m d q r X) (hb : 0 < B) :
    SqRdFlatLength t * ((B:ℝ)*(1/(B*X^100))) ≤ 1/200/2 := by
  have hx := zero_lt_one.trans_le h.rootOne
  have hh : X ≤ X^100 := by simpa using pow_le_pow_right₀ h.rootOne (by decide : 1 ≤ 100)
  rw [show (B:ℝ)*(1/(B*X^100)) = 1/X^100 by field_simp,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  have he := pow_le_pow_right₀ h.logOne (by decide : 1 ≤ 6)
  rw [pow_one] at he
  linarith only [h.flat_length.2,h.growth,he,hh,h.log]

theorem SqRd_div_half (hh : 1 ≤ h) (hd : 2*(h:ℝ) ≤ d) :
    (d:ℝ) / (2*h) < ((d/h:ℕ):ℝ) := by
  have ht : (d:ℝ) < h * (((d/h:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ d hh
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hd,ht]

theorem SqRdSize.flat_cap (h : SqRdSize t m d q r X) (hb : 0 < B)
    (hg : 10*SqRdFlatK ≤ G) :
    SqRdFlatK*q*((B:ℝ)^2*((d/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2)) <
      ((d/SqRdFlatLength t:ℕ):ℝ) := by
  have hk := SqRdFlatK_pos
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.draws
  have hG : 0 < G := by linarith
  have hl := zero_lt_one.trans_le h.logOne
  have hh := h.flat_length_pos
  refine lt_of_le_of_lt ?_ (SqRd_div_half hh h.flat_letters)
  have he : 2*SqRdFlatK*SqRdFlatLength t ≤ G*Real.log t := by
    linarith only [mul_le_mul_of_nonneg_left h.flat_length.2 hk.le,
      mul_le_mul_of_nonneg_right hg hl.le]
  calc
    _ = (2*SqRdFlatK*SqRdFlatLength t/(G*Real.log t)) * (d/(2*(SqRdFlatLength t:ℝ))) :=
      by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr he)

variable {ι T A : Type*} [Fintype ι] [Fintype T] [Fintype A] {g : ι → T → SqMdDraw A B}

theorem SqRd_flat_of_all (h : SqRdSize t m (Fintype.card A) (Fintype.card T) r X)
    (hb : 0 < B) (hf : 2*SqRdFlatK ≤ F) (hg : 10*SqRdFlatK ≤ G)
    (ha : SqAnFlatAll (SqRdFlatLength t) g) :
    SqAnFlat (SqRdWords g) univ (1/(B*X^100))
      ((Fintype.card A/(Fintype.card T:ℝ))/(G*Real.log t)/(B:ℝ)^2)
      (1/200) (F*Fintype.card T*(B:ℝ)^2) := by
  have hh := ha univ _ _ (1/200) (by positivity : 0 ≤ 1/(B*X^100))
    (h.flat_sup hb) (by norm_num) (h.flat_cap hb hg)
  refine SqAnFlat_mono hh le_rfl le_rfl le_rfl ?_
  unfold SqAnFlatRawCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
    (sq_nonneg _)

end



section
variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I : ℝ}

theorem SqRdLimits.tail_price (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    Λ * (1024*q*(D*(SqRdK*(d/(q:ℝ))/(Λ*m)))) ≤ 1 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hΛ := zero_lt_one.trans_le h.gain
  calc
    _ = 1024*SqRdK*D*d/m := by field_simp
    _ ≤ 1 := (div_le_one hm).mpr h.tail

theorem SqRdLimits.flat_price (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    F*q*(B:ℝ)^2/(B:ℝ)^2 * (SqRdK*(d/(q:ℝ))/(Λ*m)) ≤ A*d/(Λ*m)/2 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hb : 0 < B := by have := h.range; omega
  have hΛ := zero_lt_one.trans_le h.gain
  calc
    _ = (2*SqRdK*F)*d/(Λ*m)/2 := by field_simp
    _ ≤ _ := by have := h.flatSlope; gcongr

theorem SqRdLimits.spike (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    SqRdSpikeBudget (SqRdSchedule t m d q X Λ ε A G) Λ u m d q ⌊(d:ℝ)/X^150⌋₊
      D δ 1024 (X^60) (X^60) I (X^100) (F*q*(B:ℝ)^2/(B:ℝ)^2) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hΛ := zero_lt_one.trans_le h.gain
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hl := zero_lt_one.trans_le h.size.logOne
  have hh := zero_lt_one.trans_le h.flat
  have hk := SqRdK_pos
  have hA := zero_lt_one.trans_le h.slope
  refine ⟨?_,?_,?_,?_,?_,h.size.omit,h.recovery,by norm_num,?_,?_,
    h.size.error h.gain h.gainUpper,h.tail_price,pow_le_pow_right₀ h.size.rootOne (by decide),
    by positivity,by positivity,h.incidence,h.size.ratio,h.size.absorb,by positivity,h.flat_price,
    h.exception_price⟩ <;> dsimp only [SqRdSchedule]
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · linarith only [h.small,h.error]
  · rw [mul_div_assoc]
    linarith only [h.smallCut,h.error]

theorem SqRdLimits.ready (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I) :
    SqRdReady (SqRdSchedule t m d q X Λ ε A G) (SqRdCosts t q Y) (SqRdTests t d q B X D δ I F G)
      Λ u m d q r Q B a := by
  have hb : 0 < B := by have := h.range; omega
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hf := zero_lt_one.trans_le h.flat
  refine ⟨zero_lt_one.trans_le h.gain,h.cut,hb,h.valid,h.priced,h.spike,?_,?_,?_,?_,h.size.jump⟩
    <;> dsimp only [SqRdSchedule,SqRdCosts,SqRdTests]
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.rangeUpper) (Nat.cast_nonneg _)
  · positivity
  · rw [show 2*(1/(2*X^120)) = 1/X^120 by field_simp,
      show (B:ℝ)*(1/(B*X^100)) = 1/X^100 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.size.rootOne (by decide))
  · exact le_of_eq (mul_div_cancel₀ _ (by positivity)).symm

end




section
variable {t m d q r Q B a : ℕ} {X Y Λ u ε A G F D δ I s M μ C : ℝ}

theorem SqRdLimits.cross (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I)
    (hs : q*s^2 = (d:ℝ)) (hM : D*SqRdK ≤ 40*M)
    (hm : (m:ℝ) ≤ 2*μ) (hC : 40*C ≤ A) :
    SqRdCrossBudget (SqRdSchedule t m d q X Λ ε A G) d D Λ
      s M (1/X^120) (1/X^450) (1/60) μ C (40/(Λ*m)) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.size.draws
  have hΛ := zero_lt_one.trans_le h.gain
  have hx := zero_lt_one.trans_le h.size.rootOne
  refine ⟨hΛ,by positivity,?_,?_,by positivity,?_,?_,by norm_num,?_⟩
  all_goals try dsimp only [SqRdSchedule]
  · rw [show Λ*μ*(40/(Λ*m)) = 40*μ/m by field_simp,le_div_iff₀ hm']
    linarith
  · exact le_of_eq (by field_simp)
  · rw [show d/(q:ℝ) = s^2 by rw [← hs,mul_div_cancel_left₀ _ hq.ne']]
    calc
      _ = (D*SqRdK) * (s^2/(Λ*m)) := by ring
      _ ≤ 40*M * (s^2/(Λ*m)) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = _ := by ring
  · exact le_of_eq (by field_simp)
  · calc
      _ = (40*C) * d / (Λ*m) := by ring
      _ ≤ _ := by gcongr

theorem SqRdLimits.strong_cap (h : SqRdLimits t m d q r Q B a X Y Λ u ε A G F D δ I)
    (hs : D*SqRdK ≤ X) :
    D * ((SqRdSchedule t m d q X Λ ε A G).diameter *
      (SqRdSchedule t m d q X Λ ε A G).threshold) ≤ (d/(q:ℝ))/X^840 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.size.mass
  have hΛ := zero_lt_one.trans_le h.gain
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hh : D*SqRdK ≤ 40*X^60 := by
    have := pow_le_pow_right₀ h.size.rootOne (by decide : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  dsimp only [SqRdSchedule]
  calc
    _ = D*SqRdK/(40*X^60) * ((d/(q:ℝ))/X^840) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hh)

theorem SqRdSize.sup (h : SqRdSize t m d q r X) :
    2*(SqRdSchedule t m d q X Λ ε A G).sup ≤ 1/X^100 := by
  have hx := zero_lt_one.trans_le h.rootOne
  dsimp only [SqRdSchedule]
  rw [show 2*(1/(2*X^120)) = 1/X^120 by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.rootOne (by decide))

end





section
open Finset
open scoped Classical

section

variable {W A D : Type*} {p : SqPrPlan} {d q a l : ℕ}

lemma SqPr_scale_sum (h : SqPrValid p d q a) (hl : l ≤ p.N) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : ρ ≤ p.ρ) {b : Fin l → ℝ} (hb : ∀ j, b j ^ 2 ≤ p.P*p.R)
    (x : Fin l → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ j, |p.scale * x j| ≤ δ) :
    |p.s * ρ * (∑ j, b j * x j)| ≤ δ := by
  have hs := h.s0
  have hp := h.rho0
  have hF := h.coeff0
  have hN := h.N0
  have hh (j : Fin l) : |(p.N:ℝ) * (p.s * ρ * (b j * x j))| ≤ δ := by
    refine le_trans ?_ (hx j)
    have hbj : |b j| ≤ p.F := by
      exact (sq_le_sq.mp ((hb j).trans h.coeff)).trans (abs_of_nonneg hF).le
    rw [abs_mul, abs_mul, abs_mul (b j), abs_of_pos hN, abs_of_pos (mul_pos hs hρ), abs_mul,
      abs_of_nonneg (show 0 ≤ p.scale by unfold SqPrPlan.scale; positivity)]
    calc
      _ ≤ p.N * (p.s * p.ρ * (p.F * |x j|)) := by gcongr
      _ = _ := by unfold SqPrPlan.scale; ring
  apply le_of_mul_le_mul_left _ hN
  rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN,mul_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((SqPr_upper (T := univ) fun j _ => hh j).trans
    (by rw [card_univ,Fintype.card_fin]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hδ))

variable [Fintype A]

noncomputable def SqPrDirScaled (p : SqPrPlan) (G : Finset A) (u : A → ℝ) : A → ℝ :=
  fun x => p.scale * SqPrMask G u x

omit [Fintype A] in
lemma SqPrDirScaled_sup (h : SqPrValid p d q a) (G : Finset A) {u : A → ℝ}
    (hu : ∀ x, (u x)^2 ≤ p.R * p.B) (x : A) :
    |SqPrDirScaled p G u x| ≤ p.u := by
  have he : SqPrMask G u x ^ 2 ≤ p.R * p.B :=
    (sq_le_sq.mpr (SqPrMask_le _ _ _)).trans (hu _)
  have hc : SqPrDirScaled p G u x ^ 2 ≤ p.u^2 := by
    rw [SqPrDirScaled,mul_pow]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans h.dir_sup
  exact (sq_le_sq.mp hc).trans (abs_of_nonneg h.sup0).le

lemma SqPrDirScaled_sq (p : SqPrPlan) (G : Finset A) {u : A → ℝ}
    (hu : SqPrSq u ≤ p.R * p.M) :
    SqPrSq (SqPrDirScaled p G u) ≤ p.scale^2 * (p.R*p.M) := by
  unfold SqPrDirScaled
  rw [SqPrSq_scale,SqPrMask_sq]
  exact mul_le_mul_of_nonneg_left ((SqPrSubSq_le _ _).trans hu) (sq_nonneg _)

noncomputable def SqPrProj (G : Finset A) (u : Fin l → A → ℝ) (b : Fin l → ℝ)
    (τ : ℝ) : A → ℝ := fun x => τ * ∑ j, b j * SqPrMask G (u j) x

omit [Fintype A] in
lemma SqPrProj_sup (h : SqPrValid p d q a) (hl : l ≤ p.N) (G : Finset A)
    {u : Fin l → A → ℝ} (hu : ∀ j x, (u j x)^2 ≤ p.R * p.B) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : ρ ≤ p.ρ) {b : Fin l → ℝ} (hb : ∀ j, b j ^ 2 ≤ p.P*p.R)
    (x : A) : |SqPrProj G u b (p.s*ρ) x| ≤ p.u :=
  SqPr_scale_sum h hl hρ hr hb _ h.sup0 (fun j => SqPrDirScaled_sup h G (hu j) x)

variable [Fintype D]

omit [Fintype A] in
lemma SqPrProj_word (h : SqPrValid p d q a) (hl : l ≤ p.N) (G : Finset A)
    (u : Fin l → A → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ p.ρ)
    {b : Fin l → ℝ} (hb : ∀ j, b j ^ 2 ≤ p.P*p.R)
    (i : D → A) (c : D → ℝ)
    (hw : ∀ j, |SqPrEval i c (SqPrDirScaled p G (u j))| ≤ p.δ) :
    |SqPrEval i c (SqPrProj G u b (p.s*ρ))| ≤ p.δ := by
  unfold SqPrProj
  rw [SqPrEval_scale,SqPrEval_sum i c univ (fun j x => b j * SqPrMask G (u j) x)]
  simp_rw [SqPrEval_scale]
  apply SqPr_scale_sum h hl hρ hr hb _ h.delta.le
  intro j
  rw [← SqPrEval_scale]
  exact hw j

variable {i : W → D → A} {c : W → D → ℝ}

theorem SqPr_direction_set (h : SqPrValid p (Fintype.card A) (Fintype.card D) a)
    (hS : SqPrStrong i c p.U p.E p.δ 1024) (T : Finset W)
    (G : Finset A) {u : Fin l → A → ℝ} (hl : l ≤ p.N)
    (hu : ∀ j, SqPrSq (u j) ≤ p.R * p.M) (hu' : ∀ j x, (u j x)^2 ≤ p.R * p.B) :
    ∃ E : Finset W, (E.card:ℝ) ≤
      p.N * (1024 * Fintype.card D * (p.scale^2 * (p.R*p.M)) / p.δ^2) ∧
      ∀ w ∈ T, w ∉ E → ∀ j, |SqPrEval (i w) (c w) (SqPrDirScaled p G (u j))| ≤ p.δ := by
  let F (j : Fin l) := SqPrSpikes T (fun w => SqPrEval (i w) (c w)
    (SqPrDirScaled p G (u j))) p.δ
  refine ⟨univ.biUnion F,?_,?_⟩
  · have hb (j : Fin l) : ((F j).card:ℝ) ≤
        1024 * Fintype.card D * (p.scale^2 * (p.R*p.M)) / p.δ^2 := by
      have hx := SqPrDirScaled_sq p G (hu j)
      have hd : p.u ≤ p.U := by linarith [h.sup0,h.sup]
      refine (SqPrStrong_count hS h.delta
        (fun x => (SqPrDirScaled_sup h G (hu' j) x).trans hd) (hx.trans h.dir_sq)
        (F j) (fun _ hw => (SqPrSpikes_mem.mp hw).2)).trans ?_
      gcongr
    have hc : ((univ.biUnion F).card:ℝ) ≤ ∑ j, ((F j).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := univ) (t := F))
    refine hc.trans ((SqPr_upper (T := univ) fun j _ => hb j).trans ?_)
    rw [card_univ,Fintype.card_fin]
    have := h.M0
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
  · intro w hw he j
    exact le_of_not_ge (fun hh => he (mem_biUnion.mpr
      ⟨j,mem_univ _,SqPrSpikes_mem.mpr ⟨hw,hh⟩⟩))

end
end




section
open Finset
open scoped Classical

section

variable {W A D : Type*} [Fintype A] [Fintype D]
  {p : SqPrPlan} {a l : ℕ} {i : W → D → A} {c : W → D → ℝ}

theorem SqPr_letter_set (h : SqPrValid p (Fintype.card A) (Fintype.card D) a)
    (hi : SqPrInc i p.h p.k 64) (hc : ∀ w j, |c w j| ≤ 1) (T : Finset W)
    (G : Finset A) (hG : ((univ \ G).card:ℝ) * p.η * p.B ≤ p.M) :
    ∃ E : Finset W, (E.card:ℝ) ≤ 64 * p.z / p.y ∧
      ∀ w ∈ T, w ∉ E → ∀ x : A → ℝ, (∀ a, |x a| ≤ p.u) →
      |SqPrEval (i w) (c w) (SqPrMask (univ \ G) x)| ≤ p.δ := by
  let Z := univ \ G
  let E := T.filter fun w => p.y ≤ (SqPrHits (i w) Z:ℝ)
  have hz : (Z.card:ℝ) ≤ p.z := le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (hG.trans h.omitted) h.B0) h.eta0
  have hd : p.k * Fintype.card D * Z.card ≤ p.y * Fintype.card A :=
    (mul_le_mul_of_nonneg_left hz (mul_nonneg h.k0 (Nat.cast_nonneg _))).trans h.density
  have he (w : W) (hw : w ∈ E) : p.y ≤ (SqPrHits (i w) Z:ℝ) := (mem_filter.mp hw).2
  refine ⟨E,(le_div_iff₀ h.hit0).mpr ?_,?_⟩
  · exact (SqPr_lower he).trans ((SqPrInc_apply hi Z h.hit hd E he).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num)))
  · intro w hw hn x hx
    have hu : (SqPrHits (i w) Z:ℝ) ≤ p.y :=
      le_of_not_ge fun h' => hn (mem_filter.mpr ⟨hw,h'⟩)
    exact (SqPrEval_hits (i w) (hc w) Z (x := x) (fun d _ => hx d)).trans
      ((mul_le_mul_of_nonneg_right hu h.sup0).trans h.spike)

noncomputable def SqPrResidual (G : Finset A) (v : A → ℝ) (u : Fin l → A → ℝ)
    (b : Fin l → ℝ) (τ : ℝ) : A → ℝ :=
  fun x => τ * SqPrMask G (fun y => v y - SqPrLinear u b y) x

lemma SqPrResidual_split (G : Finset A) (v : A → ℝ) (u : Fin l → A → ℝ)
    (b : Fin l → ℝ) (τ : ℝ) (x : A) :
    τ * v x = SqPrMask (univ \ G) (fun y => τ * v y) x +
      (SqPrProj G u b τ x + SqPrResidual G v u b τ x) := by
  by_cases hx : x ∈ G
  · simp only [SqPrResidual,SqPrMask,SqPrProj,SqPrLinear,mem_sdiff,mem_univ,hx,
      not_true_eq_false,true_and,ite_false,ite_true]
    ring
  · simp [SqPrResidual,SqPrProj,SqPrMask,hx]

omit [Fintype A] in
lemma SqPrResidual_sup {G : Finset A} {v : A → ℝ} {u : Fin l → A → ℝ}
    {b : Fin l → ℝ} {τ M : ℝ} (hv : ∀ x, |τ * v x| ≤ M)
    (hp : ∀ x, |SqPrProj G u b τ x| ≤ M) (x : A) :
    |SqPrResidual G v u b τ x| ≤ 2*M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv x)
  by_cases hx : x ∈ G
  · have he : SqPrResidual G v u b τ x = τ * v x - SqPrProj G u b τ x := by
      simp only [SqPrResidual,SqPrMask,SqPrProj,SqPrLinear,ite_eq_left hx,mul_sub]
    rw [he,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hv x) (hp x))
  · simp [SqPrResidual,SqPrMask,hx,hM]

lemma SqPrResidual_sq (G : Finset A) (v : A → ℝ) (u : Fin l → A → ℝ)
    (b : Fin l → ℝ) (τ : ℝ) :
    SqPrSq (SqPrResidual G v u b τ) = τ^2 * SqPrError G v u b := by
  unfold SqPrResidual SqPrError
  rw [SqPrSq_scale,SqPrMask_sq]

lemma SqPrResidual_spike (G : Finset A) (v : A → ℝ) (u : Fin l → A → ℝ)
    (b : Fin l → ℝ) (τ δ : ℝ) (i : D → A) (c : D → ℝ)
    (hv : 3*δ ≤ |SqPrEval i c (fun x => τ * v x)|)
    (hz : |SqPrEval i c (SqPrMask (univ \ G) (fun x => τ * v x))| ≤ δ)
    (hp : |SqPrEval i c (SqPrProj G u b τ)| ≤ δ) :
    δ ≤ |SqPrEval i c (SqPrResidual G v u b τ)| := by
  have he : (fun x => τ * v x) = fun x =>
      SqPrMask (univ \ G) (fun y => τ * v y) x +
        (SqPrProj G u b τ x + SqPrResidual G v u b τ x) :=
    funext (SqPrResidual_split _ _ _ _ _)
  rw [he,SqPrEval_add,SqPrEval_add] at hv
  have hu := hv.trans ((abs_add_le _ _).trans (add_le_add hz
    ((abs_add_le _ _).trans (add_le_add hp le_rfl))))
  linarith

lemma SqPr_count_scaled (h : SqPrValid p (Fintype.card A) (Fintype.card D) a)
    (hS : SqPrStrong i c p.U p.E p.δ 1024) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ p.ρ)
    {x : A → ℝ} (hu : ∀ z, |x z| ≤ p.U) (hx : SqPrSq x ≤ (p.s*ρ)^2 * p.err)
    (S : Finset W) (hs : ∀ w ∈ S, p.δ ≤ |SqPrEval (i w) (c w) x|) :
    (S.card:ℝ) ≤ p.cross * Fintype.card A * ρ^2 / 2 := by
  have hp := h.err0
  have hs' := h.s0
  have hu' : SqPrSq x ≤ p.E :=
    hx.trans (le_trans (by gcongr) h.err_sq)
  refine (SqPrStrong_count hS h.delta hu hu' S hs).trans ?_
  calc
    _ ≤ 1024*Fintype.card D*((p.s*ρ)^2*p.err)/p.δ^2 := by gcongr
    _ = _ := by
      rw [SqPrPlan.cross,← h.normal]
      ring

end
end





section
open Finset
open scoped Classical

section

variable {W A D Z J : Type*} [Fintype W] [DecidableEq W] [Fintype A] [Fintype D]
  [Fintype Z] {i : W → D → A} {c : W → D → ℝ} {p : SqPrPlan} {O : W → Z → ℝ}

structure SqPrTest (A Z : Type*) where
  v : A → ℝ
  b : Z → ℝ
  ρ : ℝ

noncomputable def SqPrRaw (p : SqPrPlan) (x : SqPrTest A Z) : A → ℝ :=
  fun a => p.s * x.ρ * x.v a

def SqPrAdmissible (p : SqPrPlan) (i : W → D → A) (c : W → D → ℝ)
    (O : W → Z → ℝ) (m : ℝ) (T : Finset W) (x : SqPrTest A Z) : Prop :=
  0 < x.ρ ∧ x.ρ ≤ p.ρ ∧ SqPrSq x.v ≤ p.M ∧ (∀ a, |SqPrRaw p x a| ≤ p.u) ∧
  SqPrSubSq T (SqPrTestEval i c p.s O x.v x.b) ≤ m

noncomputable def SqPrEvents (p : SqPrPlan) (i : W → D → A) (c : W → D → ℝ)
    (x : SqPrTest A Z) : Finset W :=
  SqPrSpikes univ (fun w => SqPrEval (i w) (c w) (SqPrRaw p x)) (3*p.δ)

noncomputable def SqPrCost (p : SqPrPlan) (x : SqPrTest A Z) : ℝ :=
  p.cross * Fintype.card A * x.ρ^2 / 2

omit [Fintype W] [DecidableEq W] in
lemma SqPrAdmissible_mono {m : ℝ} {T S : Finset W} (h : S ⊆ T)
    {x : SqPrTest A Z} (hx : SqPrAdmissible p i c O m T x) :
    SqPrAdmissible p i c O m S x :=
  ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,(sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => sq_nonneg _)).trans hx.2.2.2.2⟩

omit [DecidableEq W] in
lemma SqPrEvents_size (h : SqPrValid p (Fintype.card A) (Fintype.card D) (Fintype.card Z))
    (hS : SqPrStrong i c p.U p.E p.δ 1024) {m : ℝ} {T : Finset W}
    {x : SqPrTest A Z} (hx : SqPrAdmissible p i c O m T x) :
    ((SqPrEvents p i c x).card:ℝ) ≤ p.step (Fintype.card D) := by
  obtain ⟨hρ,hr,hv,hu,_⟩ := hx
  have hs := h.s0
  have hm := h.M0
  have := SqPrSq_nonneg x.v
  have hsq : SqPrSq (SqPrRaw p x) ≤ (p.s*p.ρ)^2 * p.M := by
    unfold SqPrRaw
    rw [SqPrSq_scale]
    gcongr
  refine (SqPrStrong_count hS h.delta
    (fun a => (hu a).trans (show p.u ≤ p.U by linarith [h.sup,h.sup0]))
    (hsq.trans h.orig_sq) (SqPrEvents p i c x) ?_).trans ?_
  · intro w hw
    exact le_trans (by linarith [h.delta] : p.δ ≤ 3*p.δ) (SqPrSpikes_mem.mp hw).2
  · unfold SqPrPlan.step
    gcongr

theorem SqPr_localized_spikes {d : ℕ}
    (h : SqPrValid p (Fintype.card A) (Fintype.card D) d)
    (hr : SqPrReady p i c) (x : J → SqPrTest A Z)
    {m : ℝ} {T : Finset W} (hx : ∀ j, SqPrAdmissible p i c O m T (x j))
    (hL : SqPrLocalized (fun j => (x j).v) p.M p.B p.η p.P p.err p.R p.N) :
    ∃ E : Finset W, (E.card:ℝ) ≤ p.loss (Fintype.card D) ∧
      ∀ j, ((SqPrEvents p i c (x j) \ E).card:ℝ) ≤ SqPrCost p (x j) := by
  obtain ⟨G,l,u,b,hG,hl,hu,hu',hb,he⟩ := hL
  obtain ⟨hc,hi,hS,_⟩ := hr
  obtain ⟨E₁,h1,hE1⟩ := SqPr_letter_set h hi hc univ G hG
  obtain ⟨E₂,h2,hE2⟩ := SqPr_direction_set h hS univ G hl hu hu'
  refine ⟨E₁ ∪ E₂,?_,?_⟩
  · have hh : ((E₁ ∪ E₂).card:ℝ) ≤ E₁.card + (E₂.card:ℝ) := by
      exact_mod_cast card_union_le E₁ E₂
    exact hh.trans (add_le_add h1 h2)
  intro j
  obtain ⟨hρ,hr',_,hv,_⟩ := hx j
  let y := SqPrResidual G (x j).v u (b j) (p.s*(x j).ρ)
  have hy : ∀ a, |y a| ≤ p.U := fun a =>
    (SqPrResidual_sup (G := G) (u := u) (b := b j) (τ := p.s*(x j).ρ)
      (v := (x j).v) hv (SqPrProj_sup h hl G hu' hρ hr' (hb j)) a).trans h.sup
  have hsq : SqPrSq y ≤ (p.s*(x j).ρ)^2 * p.err := by
    unfold y
    rw [SqPrResidual_sq]
    exact mul_le_mul_of_nonneg_left (he j) (sq_nonneg _)
  apply SqPr_count_scaled h hS hρ hr' hy hsq
  intro w hw
  obtain ⟨hw',hn⟩ := mem_sdiff.mp hw
  obtain ⟨hn1,hn2⟩ := not_or.mp (mt mem_union.mpr hn)
  exact SqPrResidual_spike G _ _ _ _ _ _ _ (SqPrSpikes_mem.mp hw').2
    (hE1 w (mem_univ _) hn1 _ hv)
    (SqPrProj_word h hl G u hρ hr' (hb j) _ _ (hE2 w (mem_univ _) hn2))

theorem SqPr_common_finite [Fintype J] [Nonempty J] [DecidableEq J]
    (h : SqPrValid p (Fintype.card A) (Fintype.card D) (Fintype.card Z))
    (hr : SqPrReady p i c) {T : Finset W} (hne : T.Nonempty)
    (hn : p.n ≤ T.card) {m : ℝ} (hm : m ≤ 2*T.card) (x : J → SqPrTest A Z)
    (hx : ∀ j, SqPrAdmissible p i c O m T (x j)) :
    ∃ E : Finset W, (E.card:ℝ) ≤ p.loss (Fintype.card D) ∧
      ∀ j, ((SqPrEvents p i c (x j) \ E).card:ℝ) ≤ SqPrCost p (x j) := by
  apply SqPr_localized_spikes h hr x hx
  exact SqPr_localize h.sign hr.2.2.2 hne hn h.cap (fun j => (hx j).2.2.1)
    (O := O) (a := fun j => (x j).b) (fun j => (hx j).2.2.2.2.trans hm)
    h.rank0 h.rank h.M0 h.B0.le h.eta h.dirs



theorem SqPr_common (h : SqPrValid p (Fintype.card A) (Fintype.card D) (Fintype.card Z))
    (hr : SqPrReady p i c) {T : Finset W} (hne : T.Nonempty)
    (hn : p.n ≤ T.card) {m : ℝ} (hm : m ≤ 2*T.card) (O : W → Z → ℝ) :
    ∃ E : Finset W, (E.card:ℝ) ≤ p.loss (Fintype.card D) ∧
      ∀ x : SqPrTest A Z, SqPrAdmissible p i c O m T x →
        ((SqPrEvents p i c x \ E).card:ℝ) ≤ SqPrCost p x := by
  by_contra! hbad
  let I := {E : Finset W // (E.card:ℝ) ≤ p.loss (Fintype.card D)}
  have : Nonempty I := ⟨⟨∅,by simpa using h.loss0⟩⟩
  have hx (E : I) := hbad E.val E.property
  choose x h1 h2 using hx
  obtain ⟨E,hE,hx'⟩ := SqPr_common_finite h hr hne hn hm x h1
  exact (h2 ⟨E,hE⟩).not_ge (hx' ⟨E,hE⟩)

end
end
