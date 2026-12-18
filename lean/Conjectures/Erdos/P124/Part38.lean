import Conjectures.Erdos.P124.Part37
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFPick
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable (s : epfStory Ω B a K n m r v F D C δ)
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

lemma epfStory.pick
    (hv : a ≤ v 0) (hv' : Monotone v)
    (he : ∀ j ≤ n, s.p.Ref (s.label j) (E j))
    (hcat : ∀ j ≤ n, ∀ ω, 0 < s.p.w ω →
      epfCatalog hm B p τ α h c (epfBegin a v j) (v j) (s.table j ω) (E j ω)) :
    Nonempty (epfDossier s p τ α h c hm E) := by
  have hh (j : ℕ) (y : epfTicket) :
      ∃ (I : Finset ℕ) (R : ℕ → ℝ → Prop),
      ∀ ω, j ≤ n → 0 < s.p.w ω → s.label j ω = y →
        (I.card:ℝ) ≤ Real.exp (E j ω) ∧ (∃ i ∈ I, R i (s.theta ω)) ∧
        ∀ i ∈ I, ∃ W : Finset ℕ, epfClosed hm B p τ α h W c (R i)
          (s.path j ω) (epfBegin a v j) (v j) (v j) (E j ω) := by
    by_cases hw : ∃ ω, j ≤ n ∧ 0 < s.p.w ω ∧ s.label j ω = y
    · obtain ⟨x,hj,hx,rfl⟩ := hw
      obtain ⟨I,R,hI,hR,hW⟩ := hcat j hj x hx
      refine ⟨I,R,fun ω _ hw hy => ?_⟩
      rw [he j hj _ _ hw hx hy]
      refine ⟨hI,hR _ (by rw [← s.table_ref _ _ _ hw hx hy];exact s.route hv hv' j ω hj hw),?_⟩
      intro i hi
      obtain ⟨W,hW'⟩ := hW i hi
      exact ⟨W,hW'.mono (fun _ h => h) (fun t ht => by
        rw [← s.table_ref _ _ _ hw hx hy]
        exact s.path_route hv hv' j ω ht) le_rfl⟩
    · exact ⟨∅,fun _ _ => False,fun ω hj h' hy => (hw ⟨ω,hj,h',hy⟩).elim⟩
  choose I R hh using hh
  have hc (j) (ω) : ∃ i : ℕ, j ≤ n → 0 < s.p.w ω →
      i ∈ I j (s.label j ω) ∧ R j (s.label j ω) i (s.theta ω) := by
    by_cases hw : j ≤ n ∧ 0 < s.p.w ω
    · obtain ⟨i,hi⟩ := (hh j _ ω hw.1 hw.2 rfl).2.1
      exact ⟨i,fun _ _ => hi⟩
    · exact ⟨0,fun h h' => (hw ⟨h,h'⟩).elim⟩
  choose code hc using hc
  have hd (j) (ω) : ∃ H J K : ℝ, j ≤ n → 0 < s.p.w ω →
      (∃ W : Finset ℕ, epfJointPatch hm B p W c
        (s.restricted (epJoint (s.label j) (code j)) ω)
        (s.path j ω) (epfBegin a v j) (v j) (v j) H J K) ∧
      epfFit B p τ α h (fun x => x=s.theta ω) (epfBegin a v j) (v j) H J K (E j ω) := by
    by_cases hw : j ≤ n ∧ 0 < s.p.w ω
    · obtain ⟨W,H,J,K,hp,hf⟩ := (hh j _ ω hw.1 hw.2 rfl).2.2 _ (hc j ω hw.1 hw.2).1
      refine ⟨H,J,K,fun _ _ => ⟨⟨W,hp.mono ?_ (fun _ h => h) le_rfl le_rfl le_rfl⟩,
        hf.mono (fun _ h => by rw [h];exact (hc j ω hw.1 hw.2).2) le_rfl⟩⟩
      intro t ht
      obtain ⟨x,hx,he,rfl⟩ := ht
      rw [epJoint_apply,epJoint_apply,Prod.mk.injEq] at he
      rw [← he.1,← he.2]
      exact (hc j x hw.1 hx).2
    · exact ⟨0,0,0,fun h h' => (hw ⟨h,h'⟩).elim⟩
  choose H J K hd using hd
  refine ⟨⟨code,H,J,K,?_,fun j hj ω hw => (hd j ω hj hw).1,
    fun j hj ω hw => (hd j ω hj hw).2⟩⟩
  intro j hj ω hw
  exact ⟨_,(hh j _ ω hj hw rfl).1,fun x hx he => by rw [← he];exact (hc j x hj hx).1⟩

end EPFPick

section EPFBook
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

variable (q : epfDossier s p τ α h c hm E)

noncomputable def epfDossier.info (j : ℕ) := epJoint (s.label j) (q.code j)

noncomputable def epfDossier.M (j : ℕ) (ω : Ω) (i : ℕ) :=
  if i ≤ j then some (q.info i ω) else none

lemma epfDossier.info_ref (j : ℕ) (hj : i ≤ j) : s.p.Ref (q.M j) (q.info i) := by
  intro x y _ _ h
  simpa only [epfDossier.M,if_pos hj,Option.some.injEq] using congrFun h i

lemma epfDossier.M_ref (j : ℕ) {X : Ω → β}
    (h : ∀ i ≤ j, s.p.Ref X (q.info i)) : s.p.Ref X (q.M j) := by
  intro x y hx hy he
  funext i
  by_cases hi : i ≤ j
  · rw [epfDossier.M,epfDossier.M,if_pos hi,if_pos hi,h i hi x y hx hy he]
  · rw [epfDossier.M,epfDossier.M,if_neg hi,if_neg hi]

lemma epfDossier.step (j : ℕ) : s.p.Ref (q.M (j+1)) (q.M j) :=
  q.M_ref j fun i hi => q.info_ref _ (hi.trans (Nat.le_succ j))

lemma epfDossier.exposed (j : ℕ) : s.metadata (q.M j) j :=
  fun i hi => (q.info_ref j hi).trans (s.p.ref_fst _ _)

lemma epfDossier.HM (j : ℕ) :
    s.p.H (q.M j) ≤ epfAcc (fun i => s.p.H (q.info i)) j := by
  induction j with
  | zero =>
    rw [epf_acc_zero]
    exact s.p.H_le_of_ref (q.M_ref _ fun i hi => by
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact s.p.ref_refl _)
  | succ j ih =>
    rw [epf_acc_succ]
    have h : s.p.Ref (epJoint (q.M j) (q.info (j+1))) (q.M (j+1)) := by
      apply q.M_ref
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact (s.p.ref_fst _ _).trans (q.info_ref _ (by omega))
      · exact s.p.ref_snd _ _
    exact (s.p.H_le_of_ref h).trans ((s.p.H_subadd _ _).trans (add_le_add_left ih _))

lemma epLaw.epf_Hc_card {Y : Type} (p : epLaw Ω) (X : Ω → Y) (Z : Ω → β)
    (F : Ω → ℝ)
    (h : ∀ ω, 0 < p.w ω → ∃ I : Finset Y, (I.card:ℝ) ≤ Real.exp (F ω) ∧
      ∀ x, 0 < p.w x → Z x = Z ω → X x ∈ I) :
    p.Hc X Z ≤ p.E F := by
  rw [← p.given_avg_H]
  apply p.E_mono
  intro ω hω
  obtain ⟨I,hI,hi⟩ := h _ hω
  have he := p.mem_vals_of_pos Z hω
  have hs : (p.given Z (Z ω)).vals X ⊆ I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (p.given Z (Z ω)).mem_vals.mp hy
    obtain ⟨hz,hx'⟩ := (epLaw.given_pos he x).mp hx
    exact hi x hx' hz
  have hh := (p.given Z (Z ω)).H_le_card X (Real.exp_pos (F ω))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hI)
  simpa only [epLaw.given_mass he,one_mul,Real.log_exp] using hh

lemma epfDossier.info_H (hj : j ≤ n) (hd : 0 < δ) :
    s.p.H (q.info j) ≤ Real.log (1/(1-Real.exp (-δ))) + 5*δ*s.spend j + s.p.E (E j) := by
  rw [epfDossier.info,epLaw.H_chain]
  have hh := s.entropy hj hd
  rw [epLaw.mul_E] at hh
  exact add_le_add hh (s.p.epf_Hc_card _ _ _ (q.size _ hj))

end EPFBook

section EPFNews
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

variable (q : epfDossier s p τ α h c hm E)

lemma epf_initial_cell {X : ℝ → Prop} (ha : ∀ x, X x → |x| * 2^a ≤ 1) :
    epfTally epfCell X a 3 := by
  refine ⟨Icc (-1:ℤ) 1,?_,?_⟩
  · have hh : (Icc (-1:ℤ) 1).card = 3 := by decide
    rw [hh]
    have := Real.add_one_le_exp (3:ℝ)
    push_cast
    linarith
  · intro x hx
    have hh := ha x hx
    rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^a),← abs_mul,abs_le] at hh
    exact mem_Icc.mpr ⟨by exact_mod_cast (show (-1:ℝ) ≤ epfCell a x by
      linarith [(epf_cell_mem a x).2]),Int.ceil_le.mpr (by norm_cast;simpa using hh.2)⟩

lemma epfStory.news_succ {Y : Type} (s : epfStory Ω B a K n m r v F D C δ)
    (M : ℕ → Ω → Y) (j : ℕ) :
    s.news M (j+1) ≤ s.p.Hc (s.loc (j+1)) (epJoint (M (j+1)) (s.loc j)) := by
  have hh := s.p.Hc_le_of_ref (X:=epJoint (s.loc j) (s.loc (j+1))) (Y:=s.loc (j+1))
    (Z:=M (j+1)) ((s.p.ref_snd _ _).trans (s.p.ref_snd _ _))
  rw [epLaw.Hc_chain] at hh
  rw [epfStory.news]
  linarith

lemma epfDossier.news_zero (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1) :
    s.news q.M 0 ≤ s.p.E (q.height 0) + 3 := by
  have hh : s.news q.M 0 ≤ s.p.E (fun ω => 3 + q.height 0 ω) := by
    rw [epfStory.news]
    apply s.p.epf_Hc_card
    intro ω hω
    obtain ⟨W,hq⟩ := q.patch 0 (Nat.zero_le _) ω hω
    have ht : epfTally epfCell (s.restricted (q.info 0) ω) a 3 := by
      apply epf_initial_cell
      intro x hx
      obtain ⟨y,hy,_,rfl⟩ := hx
      exact ha y hy
    obtain ⟨I,hI,hi⟩ := ht.step hq.1
    exact ⟨I,hI,fun x hx he => hi _ ⟨x,hx,q.info_ref _ le_rfl _ _ hx hω he,rfl⟩⟩
  rw [epLaw.E_add,epLaw.E_const,s.mass,one_mul,add_comm] at hh
  exact hh

lemma epfDossier.news_bound (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1)
    (hj : j ≤ n) : s.news q.M j ≤ s.p.E (q.height j) + 3 := by
  cases j with
  | zero => exact q.news_zero ha
  | succ j =>
    refine (s.news_succ q.M j).trans (le_trans ?_ (le_add_of_nonneg_right (by norm_num)))
    apply s.p.epf_Hc_card
    intro ω hω
    obtain ⟨W,hq⟩ := q.patch (j+1) hj ω hω
    obtain ⟨I,hI,hi⟩ := hq.1 (s.loc j ω)
    refine ⟨I,hI,fun x hx he => ?_⟩
    rw [epJoint_apply,epJoint_apply,Prod.mk.injEq] at he
    exact hi _ ⟨x,hx,q.info_ref _ le_rfl _ _ hx hω he.1,rfl⟩ he.2

end EPFNews

section EPFHigh
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

variable (q : epfDossier s p τ α h c hm E)

noncomputable def epfDossier.toll (j : ℕ) (ω : Ω) :=
  epfTagCost c + epfAcc (fun i => q.scalar i ω) j

noncomputable def epfDossier.cost (j : ℕ) (ω : Ω) :=
  q.toll j ω + q.peak (j+1) ω

lemma epfDossier.restrict (hi : i ≤ j) {x : ℝ} (hx : s.restricted (q.M j) ω x) :
    s.restricted (q.info i) ω x := by
  obtain ⟨y,hy,he,rfl⟩ := hx
  have he' : q.info i y = q.info i ω := by
    simpa only [epfDossier.M,if_pos hi,Option.some.injEq] using congrFun he i
  exact ⟨y,hy,he',rfl⟩

lemma epfDossier.tally (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1)
    (hj : j ≤ n) (hw : 0 < s.p.w ω) (hi : i ≤ j) :
    epfTally (epfSTag c) (epfAll (s.restricted (q.M j) ω)) (v i) (q.toll i ω) := by
  induction i with
  | zero =>
    obtain ⟨W,hq⟩ := q.patch 0 (Nat.zero_le _) ω hw
    have ht : epfTally (epfSTag c) (epfAll (s.restricted (q.M j) ω)) a (epfTagCost c) := by
      apply epf_tag_start
      intro x hx
      obtain ⟨y,hy,_,rfl⟩ := hx
      exact ha y hy
    rw [epfDossier.toll,epf_acc_zero]
    exact ht.step (hq.2.1.mono (fun _ h i => q.restrict hi (h i)) le_rfl)
  | succ i ih =>
    obtain ⟨W,hq⟩ := q.patch _ (hi.trans hj) ω hw
    rw [epfDossier.toll,epf_acc_succ,← add_assoc]
    exact (ih (by omega)).step (hq.2.1.mono (fun _ h i => q.restrict hi (h i)) le_rfl)

lemma epfDossier.high (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1)
    (hj : j < n) (hw : 0 < s.p.w ω) :
    epfPhysical hm B p (v j) (v (j+1)) (s.restricted (q.M (j+1)) ω) (s.path (j+1) ω)
      (q.cost j ω - 180*((v (j+1)-v j:ℕ):ℝ)*Real.log 2) := by
  obtain ⟨W,hq⟩ := q.patch (j+1) hj ω hw
  have ht := q.tally ha (j:=j+1) hj hw (Nat.le_succ j)
  rw [mul_assoc,epfDossier.cost]
  exact (hq.mono (fun _ h => q.restrict le_rfl h) (fun _ h => h)
    le_rfl le_rfl le_rfl).finish ht

lemma epfDossier.expected (j : ℕ) :
    s.p.E (q.cost j) =
      s.p.E (q.peak (j+1)) + epfTagCost c + epfAcc (fun i => s.p.E (q.scalar i)) j := by
  unfold epfDossier.cost epfDossier.toll epfAcc
  rw [epLaw.E_add,epLaw.E_add,s.p.E_sum _ q.scalar,epLaw.E_const,s.mass]
  ring

end EPFHigh

section EPFLedgerMake
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

variable (q : epfDossier s p τ α h c hm E)

noncomputable def epfTagFee (c : epfR → ℕ) (δ : ℝ) :=
  1000 + |epfTagCost c| + |Real.log (1/(1-Real.exp (-δ)))|

noncomputable def epfLedgerError (p : epLaw Ω) (E : ℕ → Ω → ℝ)
    (c : epfR → ℕ) (δ : ℝ) (i : ℕ) :=
  p.E (E i) + epfTagFee c δ

lemma epfDossier.raw (hj : j ≤ n) :
    0 ≤ s.p.E (q.scalar j) ∧ 0 ≤ s.p.E (E j) ∧
    2*h*s.fuel p τ j ≤
      144*s.fuel p τ j - 132*s.p.E (q.height j) - s.p.E (q.scalar j) + s.p.E (E j) ∧
    s.p.E (q.peak j) + (132*α-12)*s.p.E (q.height j) + α*s.p.E (q.scalar j) ≤
      (144*α-2*h)*s.fuel p τ j + s.p.E (E j) := by
  let X (ω) := epfPrice B p τ (epfBegin a v j) (v j) (s.theta ω)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← s.p.E_zero]
    exact s.p.E_mono fun x hx => (q.fit _ hj x hx).2.1
  · rw [← s.p.E_zero]
    exact s.p.E_mono fun x hx => (q.fit _ hj x hx).2.2.1
  · have hh : s.p.E (fun ω => 2*h*X ω) ≤
        s.p.E (fun ω => 144*X ω - 132*q.height j ω - q.scalar j ω + E j ω) :=
      s.p.E_mono fun x hx => ((q.fit _ hj x hx).2.2.2 _ rfl).1
    simp only [epLaw.E_add,epLaw.E_sub,epLaw.mul_E] at hh
    exact hh
  · have hh : s.p.E (fun ω => q.peak j ω + (132*α-12)*q.height j ω + α*q.scalar j ω) ≤
        s.p.E (fun ω => (144*α-2*h)*X ω + E j ω) :=
      s.p.E_mono fun x hx => ((q.fit _ hj x hx).2.2.2 _ rfl).2
    simp only [epLaw.E_add,epLaw.mul_E] at hh
    exact hh

lemma epfDossier.combined
    (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1) (hα : 3/2 ≤ α) (hα' : α ≤ 2)
    (hj : j ≤ n) :
    2*h*s.fuel p τ j ≤
      144*s.fuel p τ j - 132*s.news q.M j - s.p.E (q.scalar j) + epfLedgerError s.p E c δ j ∧
    s.p.E (q.peak j) + epfTagCost c + (132*α-12)*s.news q.M j + α*s.p.E (q.scalar j) ≤
      (144*α-2*h)*s.fuel p τ j + epfLedgerError s.p E c δ j := by
  obtain ⟨_,_,h₁,h₂⟩ := q.raw hj
  have he := q.news_bound ha hj
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ 132*α-12 by linarith)
  unfold epfLedgerError epfTagFee
  constructor <;> linarith only [h₁,h₂,he,h₃,hα',abs_nonneg (epfTagCost c),
    le_abs_self (epfTagCost c),abs_nonneg (Real.log (1/(1-Real.exp (-δ))))]

lemma epfDossier.total (hd : 0 < δ) (hj : j ≤ n) :
    s.p.H (q.M j) ≤ epfAcc (epfLedgerError s.p E c δ) j + 5*δ*epfAcc s.spend j := by
  refine (q.HM j).trans ?_
  unfold epfAcc epfLedgerError epfTagFee
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have he := q.info_H (j:=i) (by have := mem_range.mp hi;omega) hd
  linarith only [he,abs_nonneg (epfTagCost c),le_abs_self (Real.log (1/(1-Real.exp (-δ))))]

end EPFLedgerMake

section EPFLedgerResult
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

variable (q : epfDossier s p τ α h c hm E)

include q in
lemma epfDossier.ledger
    (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1) (hα : 3/2 ≤ α) (hα' : α ≤ 2)
    (hd : 0 < δ)
    (hcost : epfDisc R n (epfLedgerError s.p E c δ) ≤ δ * epfDisc R n s.spend) :
    Nonempty (epfLedger s p τ α h R hm) := by
  refine ⟨{
    tag := ℕ → Option (epfTicket × ℕ)
    M := q.M
    η := epfLedgerError s.p E c δ
    lam := fun j => s.p.E (q.scalar j)
    cap := fun j => s.p.E (q.peak j) + epfTagCost c
    e := q.cost
    step := fun j _ => q.step j
    exposed := fun j _ => q.exposed j
    nn := ?_
    pos := fun j hj => (q.raw hj).1
    error := hcost
    size := fun j hj => q.total hd hj
    incoming := fun j hj => (q.combined ha hα hα' hj).1
    outgoing := fun j hj => (q.combined ha hα hα' hj).2
    cost := fun j _ => (q.expected j).le
    high := fun j hj ω hw => q.high ha hj hw
  }⟩
  intro j hj
  exact add_nonneg (q.raw hj).2.1 (by unfold epfTagFee;positivity)

lemma epfStory.ledger_of_catalog
    (s : epfStory Ω B a K n m r v F D C δ)
    (ha : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1) (hα : 3/2 ≤ α) (hα' : α ≤ 2)
    (hd : 0 < δ) (hv : a ≤ v 0) (hv' : Monotone v)
    (e : ℕ → Finset ℕ → ℝ)
    (hcat : ∀ j ≤ n, ∀ ω, 0 < s.p.w ω →
      epfCatalog hm B p τ α h c (epfBegin a v j) (v j) (s.table j ω) (e j (s.table j ω)))
    (hcost : epfDisc R n (epfLedgerError s.p (fun j ω => e j (s.table j ω)) c δ) ≤
      δ * epfDisc R n s.spend) :
    Nonempty (epfLedger s p τ α h R hm) := by
  obtain ⟨q⟩ := s.pick (E:=fun j ω => e j (s.table j ω)) hv hv'
    (fun j _ x y hx hy he => congrArg (e j) (s.table_ref j x y hx hy he)) hcat
  exact q.ledger ha hα hα' hd hcost

end EPFLedgerResult
section EPFPrimal
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

def epfRadLen (b u v : ℕ) := epfQIdx b v - epfQIdx b u

abbrev epfBaseWord (B : Finset ℕ) (u v : ℕ) :=
  ∀ b : B, Fin (epfRadLen b u v) → Fin b.val

noncomputable def epfSingleLaw (hb : epfModel B p) (b : B) : epLaw (Fin b.val) :=
  ⟨fun i => p b i,fun i => hb.nonneg _ b.2 i⟩

noncomputable def epfBaseLaw (hb : epfModel B p) (u v : ℕ) : epLaw (epfBaseWord B u v) :=
  epLaw.tuple fun b : B => epLaw.tuple fun _ : Fin (epfRadLen b u v) => epfSingleLaw hb b

def epfEmbedBase (L : ℕ) [NeZero L] {B : Finset ℕ} {u v : ℕ}
    (x : epfBaseWord B u v) : epfDeck B L :=
  fun b => ↑(epfQ b u * epNatRay b (x b))

noncomputable def epfCastLaw (hb : epfModel B p) (u v L : ℕ) [NeZero L] :
    epLaw (epfDeck B L) :=
  (epfBaseLaw hb u v).push (epfEmbedBase L)

lemma epf_single_mass (hb : epfModel B p) (b : B) : (epfSingleLaw hb b).mass = 1 := by
  change (∑ i : Fin b.val, p b i) = 1
  rw [Fin.sum_univ_eq_sum_range]
  exact hb.mass _ b.2

lemma epf_base_mass (hb : epfModel B p) (u v : ℕ) : (epfBaseLaw hb u v).mass = 1 := by
  simp only [epfBaseLaw,epLaw.tuple_mass,epf_single_mass,prod_const_one]

lemma epf_cast_mass (hb : epfModel B p) (u v L : ℕ) [NeZero L] :
    (epfCastLaw hb u v L).mass = 1 := by
  rw [epfCastLaw,epLaw.push_mass,epf_base_mass]

lemma epf_base_weight (hb : epfModel B p) (x : epfBaseWord B u v) :
    (epfBaseLaw hb u v).w x = ∏ b : B, ∏ i, p b (x b i) := rfl

lemma epf_places_rows_prod {α : Type*} [CommMonoid α] (hb : epfModel B p)
    (u v : ℕ) (f : ℕ × ℕ → α) :
    ∏ t ∈ epfPlaces B u v, f t =
      ∏ b : B, ∏ i : Fin (epfRadLen b u v), f (b,epfQIdx b u+i.val) := by
  rw [← prod_fiberwise_of_maps_to (g:=Prod.fst) (t:=B)
    (fun t ht => epf_place_radix (t:=t) ht) f]
  let g (b : ℕ) := ∏ i ∈ range (epfQIdx b v-epfQIdx b u), f (b,epfQIdx b u+i)
  refine Eq.trans (b:=∏ b ∈ B, g b) ?_ ?_
  · apply prod_congr rfl
    intro b h
    rw [epf_place_filter hb h,prod_image (by exact fun _ _ _ _ he => congrArg Prod.snd he),
      prod_Ico_eq_prod_range]
  · rw [← prod_attach,attach_eq_univ]
    exact prod_congr rfl fun b _ => (Fin.prod_univ_eq_prod_range
      (fun i => f (b,epfQIdx b u+i)) _).symm

lemma epf_embed_mesh (x : epfBaseWord B u v) : epfMesh B u (epfEmbedBase L x) := by
  intro b
  rw [epfEmbedBase,Nat.cast_mul]
  exact dvd_mul_right _ _

lemma epf_embed_len (hb : epfModel B p) (hu : u ≤ v) (x : epfBaseWord B u v) (b : B) :
    epfLen (epfEmbedBase L x b) ≤ b.val * (2:ℝ)^v := by
  have he := Nat.mul_le_mul_left (epfQ b u) (epNatRay_lt
    (zero_lt_two.trans_le (hb.radix _ b.2)) (x b)).le
  have hh := epfQ_lt (hb.radix _ b.2) v
  rw [epfQ_ratio b hu] at hh
  exact (epf_len_cast _).trans (by exact_mod_cast he.trans hh.le)

end EPFPrimal

section EPFPrimalWave
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

lemma epf_embed_wave (hm : 2^m ∣ L) (x : epfBaseWord B u v) (t : epfG m) :
    stdAddChar (epfTotal hm (epfEmbedBase L x)*t) =
      ∏ b : B, ∏ i : Fin (epfRadLen b u v),
        stdAddChar ((↑((x b i).val * b.val^(epfQIdx b u+i.val)):epfG m)*t) := by
  rw [epfTotal,sum_mul,epf_char_sum]
  apply prod_congr rfl
  intro b _
  rw [epfEmbedBase,map_natCast]
  simp only [epNatRay,mul_sum,Nat.cast_sum,sum_mul,epf_char_sum]
  apply prod_congr rfl
  intro i _
  rw [epfQ,pow_add,mul_comm (x b i).val,mul_assoc]

lemma epf_cast_wave (hm : 2^m ∣ L) (hb : epfModel B p) (u v : ℕ) (t : epfG m) :
    (epfCastLaw hb u v L).ce (fun x => stdAddChar (epfTotal hm x*t)) =
      epfPoly B p u v t := by
  let F (b : B) (i : Fin (epfRadLen b u v)) (x : Fin b.val) :=
    stdAddChar ((↑(x.val * b.val^(epfQIdx b u+i.val)):epfG m)*t)
  rw [epfCastLaw,epLaw.push_ce,epfPoly,epf_places_rows_prod hb]
  simp only [epf_embed_wave]
  rw [epfBaseLaw,epLaw.tuple_ce _ (fun (b : B) (x : Fin (epfRadLen b u v) → Fin b.val) => ∏ i : Fin (epfRadLen b u v), F b i (x i))]
  apply prod_congr rfl
  intro b _
  rw [epLaw.tuple_ce _ (F b)]
  rfl

noncomputable def epfBaseFactor (B : Finset ℕ) := (∏ b : B, (1+(b.val:ℝ)))^6

lemma epf_base_factor_pos (B : Finset ℕ) : 0 < epfBaseFactor B :=
  pow_pos (prod_pos fun _ _ => by positivity) _

noncomputable def epfPrimal (hb : epfModel B p) (u v L : ℕ) [NeZero L] :
    epfSigned (epfDeck B L) :=
  ⟨fun x => (epfCastLaw hb u v L).w x,
   (epfCastLaw hb u v L).scale (epfBaseFactor B) (epf_base_factor_pos B).le⟩

lemma epf_primal_dom (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N) :
    epfLiftDom (epfPrimal hb u v L) 6 (2^N) := by
  intro x
  let Q := epfCastLaw hb u v L
  change ‖(Q.w x:ℂ)‖ * epfVecWt (2^N) x^6 ≤ epfBaseFactor B * Q.w x
  rw [Complex.norm_real,Real.norm_of_nonneg (Q.nn _),mul_comm]
  rcases (Q.nn x).eq_or_lt with hz|hh
  · rw [← hz,mul_zero,mul_zero]
  · obtain ⟨y,_,rfl⟩ := (epLaw.push_pos _ _ x).mp hh
    apply mul_le_mul_of_nonneg_right _ hh.le
    apply pow_le_pow_left₀ (epf_vecwt_pos (by positivity) _).le
    apply prod_le_prod₀ (fun _ _ => (epf_wt_pos (by positivity) _).le)
    intro b _
    have hl := (epf_embed_len (L:=L) hb hu y b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hv) (Nat.cast_nonneg _))
    exact (epf_wt_bound (by positivity) hl).trans_eq (by field_simp)

lemma epf_primal_channel (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N) :
    epfChannel hm B p P u v N (epfPrimal hb u v L) := by
  refine ⟨epf_primal_dom hb hu hv,?_,fun t _ => epf_cast_wave hm hb u v t⟩
  intro x hx
  have hh : 0 < (epfCastLaw hb u v L).w x :=
    lt_of_le_of_ne ((epfCastLaw hb u v L).nn _) (fun he =>
      hx (by change ((epfCastLaw hb u v L).w x:ℂ) = 0;rw [← he,Complex.ofReal_zero]))
  obtain ⟨y,_,rfl⟩ := (epLaw.push_pos _ _ x).mp hh
  exact epf_embed_mesh y

lemma epf_primal_mass (hb : epfModel B p) :
    (epfPrimal hb u v L).p.mass = epfBaseFactor B := by
  simp only [epfPrimal,epLaw.mass_scale,epf_cast_mass,mul_one]

end EPFPrimalWave
section EPDPatchAPI
open Finset
open scoped Classical

noncomputable def epdMargin : ℝ := 0.00000001

def epdHashAt (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) (c : epfR → ℕ) (δ C : ℝ) : Prop :=
  ∀ u v : ℕ, u ≤ v → ∀ S : Finset (Fin 12 → ℝ),
    epfSpan u (S.image (epgScalar c)) →
    Set.InjOn (fun x => (epgTemplate B u v x,⌊(2:ℝ)^v*epgScalar c x⌋)) ↑S →
    ∑ x ∈ S, Real.exp (-(∑ j, ∑ b ∈ B, epgPower b * epgCost p τ u v b (x j))) ≤
      Real.exp (C + δ * epgWidth u v)

def epdPatches (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ) (c : epfR → ℕ)
    (ε : ℝ) : Prop :=
  ∃ U : ℕ, 1 ≤ U ∧ ∀ {m L u v N : ℕ} [NeZero L] (hm : 2^m ∣ L),
    U*2^N ≤ 2^m → (∀ b : B, epfQ b N ∣ L) → u ≤ v → v ≤ N →
    ∀ W : Finset ℕ, Ico u v ⊆ W →
    ∃ (I : Finset ℕ) (X : ℕ → ℝ → Prop),
      (I.card:ℝ) ≤ Real.exp ((U:ℝ) + ε * epgWidth u v) ∧
      (∀ x, ∃ j∈I, X j x) ∧
      ∀ j∈I, epfClosed hm B p τ (epfAlpha d) epdMargin W c (X j) (fun _ => True) u v N
        ((U:ℝ) + ε * epgWidth u v)

def epdRule (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (c : epfR → ℕ), (∀ j, 0 < c j) → ∀ C : ℝ, 1 ≤ C →
      epdHashAt B p τ c δ C → epdPatches B p d τ c ε

end EPDPatchAPI
section EPDPatchCore
open Finset
open scoped Classical

def epdN {B : Finset ℕ} (u v : ℕ) (b : B) := epfQIdx b v - epfQIdx b u

abbrev epdWord (B : Finset ℕ) (u v : ℕ) := epBWord B (epdN u v)

noncomputable def epdDeck {B : Finset ℕ} {u v : ℕ} {L : ℕ} [NeZero L]
    (x : epdWord B u v) : epfDeck B L :=
  fun b => ↑(epfQ b u * epNatRay b.val (x b))

def epdChannel (B : Finset ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ {m L u v N : ℕ} [NeZero L] (hm : 2^m ∣ L), u ≤ v → v ≤ N →
  ∃ f : epfSigned (epfDeck B L), epfChannel hm B p (fun _ => True) u v N f ∧
    ∀ F : epfDeck B L → ℝ, f.p.E F =
      A * ∑ x : epdWord B u v, epBWeight p x * F (epdDeck x)

def epdFreq (t : ℕ) : Finset ℤ := Icc (-(2:ℤ)^t) (2^t)

def epdFejer : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ A : ℝ, 1 ≤ A ∧
  ∀ (t : ℕ) (z : ℝ), ∃ g : ℤ → ℂ, (∀ k ∈ epdFreq t, ‖g k‖ ≤ A / 2^t) ∧
    ∀ x : ℝ, ∃ y : ℝ, 0 ≤ y ∧
      (∑ k ∈ epdFreq t, g k * epfUnit (k*x)) = (y:ℂ) ∧
      ((∃ j : ℤ, |x-z-j| *2^t ≤ C) → 1 ≤ y)

end EPDPatchCore
section EPFDenseInput
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ}

lemma epf_dense_channel (hb : epfModel B p) : epdChannel B p := by
  refine ⟨epfBaseFactor B,?_,?_⟩
  · exact one_le_pow₀ (one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity)))
  intro m L u v N _ hm hu hv
  refine ⟨epfPrimal hb u v L,epf_primal_channel hb hu hv,fun F => ?_⟩
  rw [epfPrimal,epLaw.E_scale,epfCastLaw,epLaw.push_E]
  rfl

end EPFDenseInput

section EPFFejerTerm
open Finset
open scoped Classical ComplexConjugate

variable {N t i : ℕ} {x y z C : ℝ} {k : ℤ}

lemma epf_unit_negate (x : ℝ) : epfUnit (-x) = conj (epfUnit x) := by
  rw [epfUnit,epfUnit,← Complex.exp_conj]
  simp [mul_neg,map_ofNat]

lemma epf_unit_linear (x : ℝ) : ‖epfUnit x-1‖ ≤ 8*|x| := by
  rw [epfUnit,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*x/2=Real.pi*x by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |Real.sin (Real.pi*x)| ≤ |Real.pi*x| := Real.abs_sin_le_abs
  rw [abs_mul,abs_of_pos Real.pi_pos] at he
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]

noncomputable def epfDirichlet (N : ℕ) (x : ℝ) := ∑ i ∈ range N, epfUnit (i*x)

lemma epf_dirichlet_near (h : ∀ i < N, (i:ℝ)*|x| ≤ 1/16) :
    (N:ℝ)/2 ≤ ‖epfDirichlet N x‖ := by
  have hh : ‖epfDirichlet N x - (N:ℂ)‖ ≤ (N:ℝ)/2 := by
    have he : (∑ _ ∈ range N,(1:ℂ)) = N := by simp
    rw [epfDirichlet,← he,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ range N,(1:ℝ)/2) ?_ ?_)
    · apply sum_le_sum
      intro i hi
      refine (epf_unit_linear _).trans ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      linarith [h i (mem_range.mp hi)]
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by ring)
  have he := norm_sub_norm_le (N:ℂ) (epfDirichlet N x)
  rw [Complex.norm_natCast,norm_sub_rev] at he
  linarith

lemma epf_dirichlet_period (N : ℕ) (x : ℝ) (k : ℤ) :
    epfDirichlet N (x-k) = epfDirichlet N x := by
  apply sum_congr rfl
  intro i _
  rw [mul_sub]
  simpa only [Int.cast_mul,Int.cast_natCast] using epf_unit_mod (i*x) ((i:ℤ)*k)

def epfDiffTag (a : ℕ × ℕ) : ℤ := a.1 - (a.2:ℤ)
def epfDiffPairs (N : ℕ) (k : ℤ) := ((range N) ×ˢ (range N)).filter fun a => epfDiffTag a=k

lemma epf_diff_card (N : ℕ) (k : ℤ) : (epfDiffPairs N k).card ≤ N := by
  conv_rhs => rw [← card_range N]
  refine card_le_card_of_injOn Prod.fst (fun x hx =>
    (mem_product.mp (mem_filter.mp hx).1).1) ?_
  intro x hx y hy he
  have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  unfold epfDiffTag at hh
  exact Prod.ext he (by omega)

lemma epf_diff_freq (h : N ≤ 2^t) {a : ℕ × ℕ}
    (ha : a ∈ (range N) ×ˢ (range N)) : epfDiffTag a ∈ epdFreq t := by
  obtain ⟨hl,hr⟩ := mem_product.mp ha
  have he : (N:ℤ) ≤ 2^t := by exact_mod_cast h
  have he' : -(2:ℤ)^t = -((2:ℤ)^t) := rfl
  simp only [mem_range] at hl hr
  rw [epdFreq,mem_Icc,epfDiffTag]
  omega

end EPFFejerTerm

section EPFFejerSum
open Finset
open scoped Classical ComplexConjugate

variable {N t i : ℕ} {x y z C : ℝ} {k : ℤ}

lemma epf_dirichlet_sq (h : N ≤ 2^t) (x : ℝ) :
    (↑(‖epfDirichlet N x‖^2):ℂ) =
    ∑ k ∈ epdFreq t, ((epfDiffPairs N k).card:ℂ)*epfUnit (k*x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold epfDirichlet
  rw [map_sum,sum_mul]
  let F (a : ℕ × ℕ) := epfUnit (epfDiffTag a*x)
  have he : (∑ i ∈ range N, epfUnit (i*x) * ∑ j ∈ range N, conj (epfUnit (j*x))) =
      ∑ a ∈ (range N) ×ˢ (range N), F a := by
    rw [sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [F,epfDiffTag,Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast,add_mul,neg_mul,sub_mul,sub_eq_add_neg,
      epf_unit_add,epf_unit_negate]
  rw [he,← sum_fiberwise_of_maps_to (g:=epfDiffTag) (fun _ hh => epf_diff_freq h hh) F]
  apply sum_congr rfl
  intro k _
  refine Eq.trans (b:=∑ _ ∈ epfDiffPairs N k, epfUnit (k*x)) ?_ ?_
  · exact sum_congr rfl fun a ha => by unfold F;rw [(mem_filter.mp ha).2]
  · rw [sum_const,nsmul_eq_mul]

noncomputable def epfFejerWeight (N : ℕ) (z : ℝ) (k : ℤ) : ℂ :=
  (↑((4:ℝ)/N^2):ℂ) * (epfDiffPairs N k).card * epfUnit (-(k*z))

lemma epf_fejer_wave (h : N ≤ 2^t) (x z : ℝ) :
    (∑ k ∈ epdFreq t, epfFejerWeight N z k * epfUnit (k*x)) =
      (↑(4/(N:ℝ)^2*‖epfDirichlet N (x-z)‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,epf_dirichlet_sq h,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [epfFejerWeight,mul_sub,sub_eq_add_neg,epf_unit_add]
  ring

lemma epf_fejer_bound (h : 2^t ≤ (16*C)*N) (hn : 0 < N) (z : ℝ) (k : ℤ) :
    ‖epfFejerWeight N z k‖ ≤ 64*C/2^t := by
  rw [epfFejerWeight,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_natCast,epf_unit_abs,mul_one]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (epf_diff_card N k))
    (by positivity)).trans ?_
  field_simp
  nlinarith

lemma epf_fejer_low (hn : 0 < N) (h : ∀ i < N, (i:ℝ)*C ≤ 2^t/16)
    (hx : ∃ j : ℤ, |x-z-j| *2^t ≤ C) :
    1 ≤ 4/(N:ℝ)^2*‖epfDirichlet N (x-z)‖^2 := by
  obtain ⟨j,hj⟩ := hx
  have hh (i : ℕ) (hi : i < N) : (i:ℝ)*|x-z-j| ≤ 1/16 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^t by positivity)
    linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) i),h i hi]
  have he := epf_dirichlet_near hh
  rw [epf_dirichlet_period] at he
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) he 2]

end EPFFejerSum

section EPFFejerResult
open Finset
open scoped Classical ComplexConjugate

lemma epf_dense_fejer : epdFejer := by
  intro C hc
  have hc' : 0 < C := by linarith
  refine ⟨64*C,by linarith,?_⟩
  intro t z
  let P := (2:ℝ)^t/(16*C)
  let N := ⌊P⌋₊+1
  have hn : 0 < N := by unfold N;omega
  have hp : (0:ℝ) < P := by unfold P;positivity
  have hh : (2:ℝ)^t ≤ (16*C)*N := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (show P ≤ N by unfold N;push_cast;exact (Nat.lt_floor_add_one _).le)
  have he (i : ℕ) (hi : i < N) : (i:ℝ)*C ≤ 2^t/16 := by
    have hh' : (i:ℝ) ≤ P := (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le hp.le)
    have ht := (le_div_iff₀ (by positivity)).mp hh'
    linarith
  have hf : N ≤ 2^t := by
    exact Nat.succ_le_of_lt (by
      have hh' : (⌊P⌋₊:ℝ) < (2:ℝ)^t :=
        (Nat.floor_le hp.le).trans_lt ((div_lt_iff₀ (by positivity)).mpr
          (by nlinarith [show (0:ℝ) < 2^t by positivity]))
      exact_mod_cast hh')
  refine ⟨epfFejerWeight N z,fun k _ => epf_fejer_bound hh hn z k,fun x => ?_⟩
  exact ⟨_,by positivity,epf_fejer_wave hf x z,epf_fejer_low hn he⟩

end EPFFejerResult
section EPFMajorant
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

noncomputable def epfCoat (m d H : ℕ) : epLaw (epfG m) :=
  let j := epfBridgeJ m d H
  ⟨epfMajor (epfBridgeH j 3 H) j 0 (epfBridgeM j 3),
   epfMajor_nonneg (epfBridgeH j 3 H) j 0 (epfBridgeM j 3)⟩

noncomputable def epfGrain (H J : ℕ) := (1:ℝ)/2^(H-J)

lemma epf_grain_pos (H J : ℕ) : 0 < epfGrain H J := by unfold epfGrain;positivity
lemma epf_grain_le (H J : ℕ) : epfGrain H J ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

lemma epf_coat_cap (h : 2*H+8 ≤ d) (hd : d ≤ m) (J : ℕ) :
    (epfCoat m d H).mass ≤ Real.exp (epfGrain H J) := by
  have hj := epf_bridge_j_pos m d H
  have hw := epfMajor_mass (2^m) (epf_bridge_h_pos 3 H hj) hj
    (epf_bridge_fits (p:=3) h hd) 0
  have hh : 1/2^H ≤ epfGrain H J :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact hw.trans ((add_le_add_right ((epf_bridge_mass 3 H hj).trans hh) 1).trans
    (by linarith [Real.add_one_le_exp (epfGrain H J)]))

lemma epf_coat_silent (hx : (epfCoat m d H).fourier x ≠ 0) :
    epfLen x ≤ (2:ℝ)^(m-d+2*H+10) := by
  let j := epfBridgeJ m d H
  have hj : 0 < j := epf_bridge_j_pos _ _ _
  have hb : 2*(epfBridgeH j 3 H + 2*epfBridgeM j 3+1) ≤ 2^(m-d+2*H+10) := by
    refine (Nat.mul_le_mul_left 2 (epf_bridge_width 3 H hj)).trans ?_
    unfold j epfBridgeJ
    rw [← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hh
  exact hx (epfMajor_compact _ _ _ _ _ (by
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact lt_of_le_of_lt (by exact_mod_cast hb) hh))

noncomputable def epfSurface (m d H J : ℕ) (y : epfG m) : epfSigned (epfG m) :=
  ⟨fun z => epfCoeff (epfBridge m d H 3) z * stdAddChar (z*(-y)),
   (epfCoat m d H).scale ((1+epfGrain H J)^6)
     (pow_nonneg (add_nonneg zero_le_one (epf_grain_pos H J).le) _)⟩

lemma epf_surface_mass (h : 2*H+8 ≤ d) (hd : d ≤ m) (J : ℕ) (y : epfG m) :
    (epfSurface m d H J y).p.mass ≤ Real.exp (7*epfGrain H J) := by
  rw [epfSurface,epLaw.mass_scale]
  have he : 1+epfGrain H J ≤ Real.exp (epfGrain H J) := by
    linarith [Real.add_one_le_exp (epfGrain H J)]
  refine (mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (epf_grain_pos H J).le) he 6)
    (epf_coat_cap h hd J) (epLaw.mass_nn _) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

lemma epf_surface_bound (d H J : ℕ) (y : epfG m) :
    epfBound (epfSurface m d H J y) (fun x =>
      epfWt (epfGrain H J*((epfBridgeJ m d H:ℝ)/2^m)) x ^ 6) := by
  intro x
  let j := epfBridgeJ m d H
  let h := epfBridgeH j 3 H
  let m' := epfBridgeM j 3
  have he := epfMajor_weight (epf_grain_pos H J).le (epf_grain_le H J)
    (epf_bridge_j_pos m d H) h m' 0 3 x
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  simp only [epfSurface,epLaw.scale,norm_mul,epf_char_norm,mul_one]
  rw [mul_comm ((1+epfGrain H J)^6)]
  exact (mul_le_mul_of_nonneg_right (epfBump_coeff_major h j 3 m' x) (by positivity)).trans he

end EPFMajorant

section EPFSurface
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

lemma epf_surface_wave (m d H J : ℕ) (y t : epfG m) :
    (epfSurface m d H J y).val (fun x => stdAddChar (x*t)) =
      epfBridge m d H 3 (t-y) := by
  refine Eq.trans (b:=epfHat (epfCoeff (epfBridge m d H 3)) (t-y)) ?_
    (by rw [epf_hat_coeff])
  simp only [epfSigned.val,epfSurface,epfHat,mul_assoc,← map_add_eq_mul,← mul_add,
    sub_eq_add_neg,add_comm t]

lemma epLaw.epf_ce_scale {α : Type} [Fintype α] (p : epLaw α) (r : ℝ) (hr : 0 ≤ r)
    (F : α → ℂ) : (p.scale r hr).ce F = (r:ℂ)*p.ce F := by
  simp only [epLaw.ce,epLaw.scale,Complex.ofReal_mul,mul_sum,mul_assoc]

lemma epf_surface_silent
    (hx : (epfSurface m d H J y).p.ce (fun z => stdAddChar (z*x)) ≠ 0) :
    epfLen x ≤ (2:ℝ)^(m-d+2*H+10) := by
  simp only [epfSurface,epLaw.epf_ce_scale] at hx
  exact epf_coat_silent (d:=d) (H:=H) (mul_ne_zero_iff.mp hx).2

def epfRaise (L b u : ℕ) (x : epfG m) : ZMod L :=
  (x.valMinAbs:ZMod L) * epfQ b u

lemma epf_down_raise (hm : 2^m ∣ L) (b u : ℕ) (x : epfG m) :
    epfDown hm (epfRaise L b u x) = x*(epfQ b u:epfG m) := by
  rw [epfRaise,map_mul,map_intCast,map_natCast,ZMod.coe_valMinAbs]

lemma epf_raise_len (L : ℕ) [NeZero L] (b u : ℕ) (x : epfG m) :
    epfLen (epfRaise L b u x) ≤ epfQ b u * epfLen x := by
  rw [epfRaise,mul_comm (x.valMinAbs:ZMod L),epf_len_eq x]
  exact (epf_len_mul _ _).trans (mul_le_mul (epf_len_cast _) (epf_len_zcast _)
    (epf_len_nonneg _) (Nat.cast_nonneg _))

noncomputable def epfFiber (L m b u v H J : ℕ) [NeZero L] (y : epfG m) :
    epfSigned (ZMod L) :=
  (epfSurface m (v-u) H J y).push (epfRaise L b u)

lemma epf_fiber_wave (hm : 2^m ∣ L) (b u v H J : ℕ) (y t : epfG m) :
    (epfFiber L m b u v H J y).val (fun x => stdAddChar (epfDown hm x*t)) =
      epfBridge m (v-u) H 3 ((epfQ b u:epfG m)*t-y) := by
  rw [epfFiber,epfSigned.push_val]
  simp only [epf_down_raise,mul_assoc]
  exact epf_surface_wave _ _ _ _ _ _

lemma epf_fiber_silent
    (hx : (epfFiber L m b u v H J y).p.ce (fun z => stdAddChar (epfDown hm z*x)) ≠ 0) :
    epfLen ((epfQ b u:epfG m)*x) ≤ (2:ℝ)^(m-(v-u)+2*H+10) := by
  simp only [epfFiber,epfSigned.push,epLaw.push_ce,epf_down_raise,mul_assoc] at hx
  exact epf_surface_silent hx

lemma epf_fiber_mesh {z : ZMod L}
    (hx : (epfFiber L m b u v H J y).w z ≠ 0) :
    (epfQ b u:ZMod L) ∣ z := by
  obtain ⟨x,_,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  by_cases hh : epfRaise L b u x = z
  · rw [← hh]
    exact dvd_mul_left _ _
  · exact (he (if_neg hh)).elim

lemma epf_fiber_bound (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ v) (hv : v ≤ N)
    (hm : v ≤ m) (hh : J ≤ H) (y : epfG m) :
    epfBound (epfFiber L m b u v H J y) (fun x => epfWt (1/2^N) x^6) := by
  refine (epf_surface_bound (v-u) H J y).push _ _ (fun x => by positivity) ?_
  intro x _
  apply pow_le_pow_left₀ (epf_wt_pos (by positivity) _).le
  have he := epf_bridge_scale hb hb' hu hv hm hh
  refine (epf_wt_bound (by positivity) (epf_raise_len L b u x)).trans ?_
  unfold epfWt epfGrain
  rw [← mul_assoc,one_div,inv_mul_eq_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_right he (epf_len_nonneg _)) _

end EPFSurface

section EPFKernelPair
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

noncomputable def epfCoating (L m b u v H J : ℕ) [NeZero L] (y : epfG m) :
    epfSigned (ZMod L) :=
  if 2*H+8 ≤ v-u then epfFiber L m b u v H J y else epfNeutral _

lemma epf_coating_silent (hv : v ≤ m)
    (hx : (epfCoating L m b u v H J y).p.ce (fun z => stdAddChar (epfDown hm z*x)) ≠ 0) :
    epfLen ((epfQ b u:epfG m)*x) ≤ (2:ℝ)^(m-(v-u)+2*H+10) := by
  unfold epfCoating at hx
  split at hx
  · exact epf_fiber_silent hx
  · have hh := epf_len_half ((epfQ b u:epfG m)*x)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hh
    exact le_trans (b:=(2:ℝ)^m) (by linarith [epf_len_nonneg ((epfQ b u:epfG m)*x)])
      (pow_le_pow_right₀ one_le_two (by omega))

lemma epf_coating_mesh {z : ZMod L} (hz : (epfCoating L m b u v H J y).w z ≠ 0) :
    (epfQ b u:ZMod L) ∣ z := by
  unfold epfCoating at hz
  split at hz
  · exact epf_fiber_mesh hz
  · rw [epf_neutral_nz hz]
    exact dvd_zero _

lemma epf_coating_bound (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ v) (hv : v ≤ N)
    (hm : v ≤ m) (hh : J ≤ H) (y : epfG m) {d : ℕ} (hd : d ≤ 6) :
    epfBound (epfCoating L m b u v H J y) (fun x => epfWt (1/2^N) x^d) := by
  unfold epfCoating
  split
  · intro x
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (epf_wt_one (by positivity) x) hd) (norm_nonneg _)).trans
      (epf_fiber_bound hb hb' hu hv hm hh y x)
  · intro x
    by_cases hx : x = 0
    · subst x
      simp [epfNeutral,epfSigned.positive,epfPure,epf_wt_zero]
    · simp [epfNeutral,epfSigned.positive,epfPure,hx]

lemma epf_coating_mass (hv : v ≤ m) :
    (epfCoating L m b u v H J y).p.mass ≤ Real.exp (7*epfGrain H J) := by
  unfold epfCoating
  split
  next h =>
    simp only [epfFiber,epfSigned.push,epLaw.push_mass]
    exact epf_surface_mass h (by omega) J y
  next =>
    change (epfPure (0:ZMod L)).mass ≤ _
    rw [epfPure_mass]
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (epf_grain_pos H J).le)

lemma epf_coating_nonneg (hm : 2^m ∣ L) (hv : v ≤ m) (y t : epfG m) :
    ∃ r : ℝ, 0 ≤ r ∧
      (epfCoating L m b u v H J y).val (fun z => stdAddChar (epfDown hm z*t)) = r := by
  unfold epfCoating
  split
  next h =>
    obtain ⟨r,hr,_,he⟩ := epfBump_zero_one
      (epf_bridge_h_pos 3 H (epf_bridge_j_pos m (v-u) H))
      (epf_bridge_j_pos _ _ _) (epf_bridge_fits (p:=3) h (by omega)) (2*3)
      ((epfQ b u:epfG m)*t-y)
    exact ⟨r,hr,(epf_fiber_wave hm _ _ _ _ _ _ _).trans he⟩
  next =>
    exact ⟨1,zero_le_one,by simp [epf_neutral_val]⟩

lemma epf_coating_one (hm : 2^m ∣ L) (hv : v ≤ m)
    (hx : epfLen ((epfQ b u:epfG m)*t-y) ≤ epfBridgeJ m (v-u) H) :
    (epfCoating L m b u v H J y).val (fun z => stdAddChar (epfDown hm z*t)) = 1 := by
  unfold epfCoating
  split
  next h =>
    rw [epf_fiber_wave]
    exact epf_bridge_one h (by omega) hx
  next => simp [epf_neutral_val]

end EPFKernelPair

section EPFWeave
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b' : ι → ℕ}
    {f f' : epfSigned (epfVec ι L)} {z T : epfVec ι (2^m)}

noncomputable def epfWeave (L m u v H J : ℕ) [NeZero L] (b : ι → ℕ)
    (z : epfVec ι (2^m)) : epfSigned (epfVec ι L) :=
  epfSigned.tuple fun i => epfCoating L m (b i) u v H J (z i)

noncomputable def epfWire (hm : 2^m ∣ L) (x : epfVec ι L)
    (t : epfVec ι (2^m)) : ℂ :=
  ∏ i, stdAddChar (epfDown hm (x i)*t i)

noncomputable def epLaw.epfWireHat (hm : 2^m ∣ L)
    (p : epLaw (epfVec ι L)) (t : epfVec ι (2^m)) : ℂ :=
  p.ce (fun x => epfWire hm x t)

lemma epf_wire_mix (hm : 2^m ∣ L) (p q : epLaw (epfVec ι L))
    (t : epfVec ι (2^m)) :
    epLaw.epfWireHat hm (p.mix q) t = epLaw.epfWireHat hm p t * epLaw.epfWireHat hm q t := by
  simp only [epLaw.epfWireHat,epLaw.mix_ce,epfWire,Pi.add_apply,map_add,add_mul,
    map_add_eq_mul,prod_mul_distrib,epLaw.mul_ce,epLaw.ce_mul]

lemma epf_weave_bound (hb : ∀ i, 2 ≤ b' i ∧ b' i ≤ 2^J)
    (hu : u ≤ v) (hv : v ≤ N) (hm : v ≤ m) (hh : J ≤ H) (hd : d ≤ 6) :
    epfLiftDom (epfWeave L m u v H J b' z) d (2^N) := by
  unfold epfLiftDom epfVecWt epfWeave
  simp only [← prod_pow]
  exact epfBound.tuple _ (fun _ x => epfWt (1/2^N) x^d)
    (fun i => epf_coating_bound (hb _).1 (hb _).2 hu hv hm hh _ hd)
    (fun _ x => pow_nonneg (epf_wt_pos (by positivity) x).le _)

lemma epf_weave_mass (hv : v ≤ m) :
    (epfWeave L m u v H J b' z).p.mass ≤ Real.exp (Fintype.card ι * (7*epfGrain H J)) := by
  simp only [epfWeave,epfSigned.tuple,epLaw.tuple_mass]
  rw [Real.exp_nat_mul,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => epLaw.mass_nn _) (fun _ _ => epf_coating_mass hv)

lemma epf_weave_silent (hv : v ≤ m)
    (hx : epLaw.epfWireHat hm (epfWeave L m u v H J b' z).p T ≠ 0) (i : ι) :
    epfLen ((epfQ (b' i) u:epfG m)*T i) ≤ (2:ℝ)^(m-(v-u)+2*H+10) := by
  simp only [epLaw.epfWireHat,epfWeave,epfSigned.tuple,epfWire] at hx
  rw [epLaw.tuple_ce _ (fun i x => stdAddChar (epfDown hm x*T i))] at hx
  exact epf_coating_silent hv ((prod_ne_zero_iff.mp hx) i (mem_univ i))

lemma epf_weave_mesh {x : epfVec ι L} (hx : (epfWeave L m u v H J b' z).w x ≠ 0)
    (i : ι) : (epfQ (b' i) u:ZMod L) ∣ x i :=
  epf_coating_mesh ((prod_ne_zero_iff.mp hx) i (mem_univ i))

lemma epf_weave_one (hm : 2^m ∣ L) (hv : v ≤ m)
    (hx : ∀ i, epfLen ((epfQ (b' i) u:epfG m)*T i-z i) ≤ epfBridgeJ m (v-u) H) :
    (epfWeave L m u v H J b' z).val (fun x => epfWire hm x T) = 1 := by
  unfold epfWeave epfWire
  rw [epfSigned.tuple_val _ (fun i x => stdAddChar (epfDown hm x*T i))]
  exact prod_eq_one fun i _ => epf_coating_one hm hv (hx i)

lemma epf_weave_nonneg (hm : 2^m ∣ L) (hv : v ≤ m) :
    ∃ r : ℝ, 0 ≤ r ∧
      (epfWeave L m u v H J b' z).val (fun x => epfWire hm x T) = r := by
  choose r hr he using fun i => epf_coating_nonneg (b:=b' i) (u:=u) (H:=H) (J:=J)
    hm hv (z i) (T i)
  refine ⟨∏ i,r i,prod_nonneg fun i _ => hr i,?_⟩
  unfold epfWeave epfWire
  rw [epfSigned.tuple_val _ (fun i x => stdAddChar (epfDown hm x*T i)),Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => he i

end EPFWeave

section EPFWire
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

def epfDMask (T : epfVec (epfLiftCoord B) (2^m)) : epfVec (epfR × B) (2^m) :=
  fun i => T (.inr i)

def epfDDigit (T : epfVec (epfLiftCoord B) (2^m)) (e : epfR × epfR) :
    epfVec B (2^m) := fun b => T (.inl e) + epfSign e.2 (T (.inr (e.1,b)))

lemma epf_wire_totals (hm : 2^m ∣ L) (x : epfColumns B L) (s : epfVec (epfR × B) (2^m)) :
    epfWire hm (epfTotals x) s =
      (∏ i : epfR × epfR, ∏ b : B, stdAddChar
        (epfDown hm (x.1 i b) * epfSign i.2 (s (i.1,b)))) * epfWire hm x.2 s := by
  have he (z : ZMod L) (t : epfG m) (j : epfR) :
      epfDown hm (epfSign j z) * t = epfDown hm z * epfSign j t := by
    unfold epfSign
    split <;> simp only [map_neg,neg_mul,mul_neg]
  simp only [epfWire,epfTotals,map_add,map_sum,add_mul,sum_mul,map_add_eq_mul,
    epf_char_sum,prod_mul_distrib,he]
  congr 1
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => prod_comm

lemma epf_wire_projection (hm : 2^m ∣ L) (x : epfColumns B L)
    (T : epfVec (epfLiftCoord B) (2^m)) :
    epfWave (epfProjection hm x) T =
      (∏ e : epfR × epfR, epfWire hm (x.1 e) (epfDDigit T e)) *
        epfWire hm x.2 (epfDMask T) := by
  rw [epfWave,Fintype.prod_sum_type]
  change (∏ e, stdAddChar (epfTotal hm (x.1 e) * T (.inl e))) *
    epfWire hm (epfTotals x) (epfDMask T) = _
  rw [epf_wire_totals,← mul_assoc,← prod_mul_distrib]
  simp only [epfWire,epfDDigit,epfDMask,epfTotal,sum_mul,epf_char_sum,
    mul_add,map_add_eq_mul,prod_mul_distrib]

lemma epLaw.epf_ce_prod {α β : Type} [Fintype α] [Fintype β]
    (p : epLaw α) (q : epLaw β) (F : α → ℂ) (G : β → ℂ) :
    (p.prod q).ce (fun z => F z.1 * G z.2) = p.ce F * q.ce G := by
  simp only [epLaw.ce,epLaw.prod,Fintype.sum_prod_type,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

lemma epf_wire_lift (hm : 2^m ∣ L) (A : epLaw (epfDeck B L))
    (C : epLaw (epfTray B L)) (T : epfVec (epfLiftCoord B) (2^m)) :
    (epfLiftLaw hm A C).vhat T =
      (∏ e : epfR × epfR, epLaw.epfWireHat hm A (epfDDigit T e)) *
        epLaw.epfWireHat hm C (epfDMask T) := by
  simp only [epLaw.vhat,epfLiftLaw,epLaw.push_ce,epf_wire_projection,epfBatch]
  rw [epLaw.epf_ce_prod _ _ (fun (x : epfR × epfR → epfDeck B L) => ∏ e, epfWire hm (x e) (epfDDigit T e))
    (fun z => epfWire hm z (epfDMask T)),epLaw.tuple_ce _ (fun e x => epfWire hm x (epfDDigit T e))]
  rfl

lemma epf_wire_live (ht : (epfLiftLaw hm A C).vhat T ≠ 0) :
    (∀ e : epfR × epfR, epLaw.epfWireHat hm A (epfDDigit T e) ≠ 0) ∧
    epLaw.epfWireHat hm C (epfDMask T) ≠ 0 := by
  rw [epf_wire_lift] at ht
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp ht
  exact ⟨fun i => (prod_ne_zero_iff.mp hl) i (mem_univ i),hr⟩

end EPFWire

section EPFQuiet
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {s r k : ℕ}

lemma epf_qidx_scale (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ v) :
    (b:ℝ)^(epfQIdx b v - epfQIdx b u) ≤ 2^(v-u+J) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (epfQ_pos hb u))
  rw [← epfQ_ratio_real b hu]
  refine (epfQ_lt_real hb v).le.trans ?_
  have hb₀ : (b:ℝ) ≤ 2^J := by exact_mod_cast hb'
  refine (mul_le_mul hb₀ (le_refl ((2:ℝ)^v)) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (epfQ_ge_real hb u) (by positivity))
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

lemma epf_quiet_pull (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ s) (hs : s ≤ r)
    (hr : r ≤ v) (hv : v ≤ m)
    (hx : epfLen ((epfQ b u:epfG m)*x) ≤ (2:ℝ)^(m-(v-u)+k)) :
    epfLen ((epfQ b s:epfG m)*x) ≤ (2:ℝ)^(m-(r-s)+k+J) := by
  rw [epfQ_ratio b hu,Nat.cast_mul,mul_comm (epfQ b u:epfG m),mul_assoc]
  refine (epf_len_mul _ _).trans ((mul_le_mul
    ((epf_len_cast _).trans (by push_cast;exact epf_qidx_scale hb hb' hu))
    hx (epf_len_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

def epfAllQuiet (B : Finset ℕ) (u v m J H : ℕ) (U : Finset ℕ)
    (t : epfVec B (2^m)) : Prop :=
  ∀ s r, u ≤ s → s ≤ r → r ≤ v → (∀ i, s ≤ i → i < r → i ∉ U) →
    ∀ b : B, epfLen ((epfQ b s:epfG m)*t b) ≤ (2:ℝ)^(m-(r-s)+(2*H+10)+J)

noncomputable def epfSilentTest (B : Finset ℕ) (L m u v H J : ℕ) [NeZero L] :=
  epfWeave L m u v H J (fun b : B => b.val) 0

lemma epf_test_quiet (hb : epfBounded B J) (hv : v ≤ m) {U : Finset ℕ}
    {t : epfVec B (2^m)}
    (ht : epLaw.epfWireHat hm (epfSilentTest B L m u v H J).p t ≠ 0) :
    epfAllQuiet B u v m J H U t := by
  intro s r hu hs hr _ b
  exact epf_quiet_pull (hb _ b.2).1 (hb _ b.2).2 hu hs hr hv
    (by simpa only [add_assoc] using epf_weave_silent hv ht b)

lemma epf_test_one (hb : epfBounded B J) (hu : u ≤ v) (hv : v ≤ m) (hh : J ≤ H)
    (hx : ∀ i, u ≤ i → i < v → ¬epfFires B (epfAngle x) i) :
    epfPattern hm (epfSilentTest B L m u v H J) x = 1 := by
  have he (z : epfDeck B L) :
      stdAddChar (epfTotal hm z*x) = epfWire hm z (fun _ => x) := by
    rw [epfTotal,sum_mul,epf_char_sum];rfl
  simp only [epfPattern,he,epfSilentTest]
  apply epf_weave_one hm hv
  intro b
  rw [Pi.zero_apply,sub_zero]
  have h₁ := hb _ b.2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^v)
  refine (epf_silent_len h₁.1 b.2 hu hx).trans ?_
  have h₂ : (epfQ b u:ℝ) ≤ 2^(H+u) := by
    rw [pow_add]
    exact_mod_cast (epfQ_lt h₁.1 u).le.trans (Nat.mul_le_mul_right _
      (h₁.2.trans (Nat.pow_le_pow_right (by decide) hh)))
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  unfold epfBridgeJ
  push_cast
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end EPFQuiet

section EPFHush
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {k s : ℕ} {U V : Finset ℕ}
    {f f' : epfSigned (epfDeck B L)}

noncomputable def epfHushRate (B : Finset ℕ) (H J : ℕ) :=
  Fintype.card B * (7*epfGrain H J)

structure epfHush (hm : 2^m ∣ L) (B : Finset ℕ) (u v N H J : ℕ) (U : Finset ℕ)
    (f : epfSigned (epfDeck B L)) : Prop where
  dom : epfLiftDom f 6 (2^N)
  mesh : ∀ z, f.w z ≠ 0 → epfMesh B u z
  mass : f.p.mass ≤ Real.exp (epfHushRate B H J * (U.card + (1:ℝ)))
  exact : ∀ x, (∀ i, u ≤ i → i < v → epfFires B (epfAngle x) i → i ∈ U) →
    epfPattern hm f x = 1
  quiet : ∀ t, epLaw.epfWireHat hm f.p t ≠ 0 → epfAllQuiet B u v m J H U t

lemma epf_hush_empty (hb : epfBounded B J) (hu : u ≤ v) (hv : v ≤ N) (hm' : v ≤ m)
    (hh : J ≤ H) : epfHush hm B u v N H J ∅ (epfSilentTest B L m u v H J) := by
  refine ⟨epf_weave_bound (fun i : B => hb _ i.2) hu hv hm' hh le_rfl,
    fun x hx b => epf_weave_mesh hx b,?_,?_,fun _ ht => epf_test_quiet hb hm' ht⟩
  · rw [card_empty,Nat.cast_zero,zero_add,mul_one]
    exact epf_weave_mass hm'
  · intro x hx
    exact epf_test_one hb hu hm' hh fun i h₁ h₂ h => notMem_empty _ (hx _ h₁ h₂ h)

lemma epf_hush_next (hb : epfBounded B J) (hu : u ≤ s) (hs : s < v) (hv : v ≤ N)
    (hm' : v ≤ m) (hh : J ≤ H) (hV : V ⊆ Ico (s+1) v)
    (hf : epfHush hm B (s+1) v N H J V f) :
    epfHush hm B u v N H J (insert s V) ((epfSilentTest B L m u s H J).mix f) := by
  have he := epf_hush_empty (hm:=hm) hb hu (hs.le.trans hv) (hs.le.trans hm') hh
  refine ⟨epfLiftDom.mix (by positivity) he.dom hf.dom,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,z,hy,hz,rfl⟩ := epfSigned.mix_nonzero hx
    exact (he.mesh _ hy).add ((hf.mesh _ hz).mono (by omega))
  · have hn : s ∉ V := fun h => by have := mem_Ico.mp (hV h);omega
    simp only [epfSigned.mix,epLaw.mix_mass,card_insert_of_notMem hn,Nat.cast_succ]
    refine (mul_le_mul he.mass hf.mass (epLaw.mass_nn _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,card_empty,Nat.cast_zero]
    congr 1
    ring
  · intro x hx
    rw [epf_pattern_mix,he.exact x,hf.exact x,one_mul]
    · intro i hi hi' h
      exact (mem_insert.mp (hx i (by omega) hi' h)).resolve_left (by omega)
    · intro i hi hi' h
      have hh := (mem_insert.mp (hx i hi (by omega) h)).resolve_left (by omega)
      have := mem_Ico.mp (hV hh)
      omega
  · intro t ht a b ha hab hb' hn
    simp only [epfSigned.mix,epf_wire_mix] at ht
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp ht
    by_cases h : b ≤ s
    · exact he.quiet t hl a b ha hab h (fun _ _ _ => notMem_empty _)
    · have h' : s < a := by
        by_contra! h'
        exact hn _ h' (by omega) (mem_insert_self _ _)
      exact hf.quiet t hr a b h' hab hb' (fun i hi hi' h => hn _ hi hi' (mem_insert_of_mem h))

end EPFHush

section EPFHushMake
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U : Finset ℕ} {f : epfSigned (epfDeck B L)}

lemma epf_hush_exists (hb : epfBounded B J) (hu : u ≤ v) (hv : v ≤ N)
    (hm' : v ≤ m) (hh : J ≤ H) (hU : U ⊆ Ico u v) :
    ∃ f, epfHush hm B u v N H J U f := by
  induction U using Finset.strongInductionOn generalizing u with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨_,epf_hush_empty hb hu hv hm' hh⟩
    let s := U.min' h
    have hs : s ∈ U := min'_mem U h
    obtain ⟨hs₁,hs₂⟩ := mem_Ico.mp (hU hs)
    have hV : U.erase s ⊆ Ico (s+1) v := by
      intro i hi
      obtain ⟨hi',hi⟩ := mem_erase.mp hi
      exact mem_Ico.mpr ⟨lt_of_le_of_ne (min'_le _ _ hi) (Ne.symm hi'),
        (mem_Ico.mp (hU hi)).2⟩
    obtain ⟨f,hf⟩ := ih _ (erase_ssubset hs) hs₂ hV
    exact ⟨_,by simpa only [insert_erase hs] using epf_hush_next hb hs₁ hs₂ hv hm' hh hV hf⟩

lemma epfHush.channel (hf : epfHush hm B u v N H J U f)
    (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N) :
    epfChannel hm B p (fun x => epfSupport B u v (epfAngle x) ⊆ U)
      u v N (f.mix (epfPrimal hb u v L)) := by
  have hp := epf_primal_channel (hm:=hm) (L:=L) (P:=fun _ => True) hb hu hv
  refine ⟨epfLiftDom.mix (by positivity) hf.dom hp.1,?_,?_⟩
  · intro x hx
    obtain ⟨y,z,hy,hz,rfl⟩ := epfSigned.mix_nonzero hx
    exact (hf.mesh _ hy).add (hp.2.1 _ hz)
  · intro t ht
    rw [epf_pattern_mix,hf.exact t (fun i h h' hf =>
      ht (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,h'⟩,hf⟩)),hp.2.2 _ trivial,one_mul]

lemma epfHush.rate (hf : epfHush hm B u v N H J U f)
    (hb : epfModel B p) :
    (f.mix (epfPrimal hb u v L)).p.mass ≤
      Real.exp (epfHushRate B H J * (U.card + (1:ℝ)) + Real.log (epfBaseFactor B)) := by
  rw [Real.exp_add,Real.exp_log (epf_base_factor_pos _)]
  simp only [epfSigned.mix,epLaw.mix_mass,epf_primal_mass]
  exact mul_le_mul_of_nonneg_right hf.mass (epf_base_factor_pos _).le

lemma epfHush.support (hf : epfHush hm B u v N H J U f)
    (hb : epfModel B p) {t : epfVec B (2^m)} (ht : epLaw.epfWireHat hm (f.mix (epfPrimal
      hb u v L)).p t ≠ 0) : epfAllQuiet B u v m J H U t := by
  simp only [epfSigned.mix,epf_wire_mix] at ht
  exact hf.quiet t (mul_ne_zero_iff.mp ht).1

end EPFHushMake

section EPFWordShadow
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

noncomputable def epfIntWord (b n k : ℕ) (x : ℝ) : ℤ :=
  epfRound ((b:ℝ)^(n+k)*x) - (b:ℤ)^k * epfRound ((b:ℝ)^n*x)

noncomputable def epfRayWord (b u v : ℕ) (x : ℝ) : ℤ :=
  epfIntWord b (epfQIdx b u) (epfRadLen b u v) x

noncomputable def epfRayRecord (B : Finset ℕ) (u v : ℕ) (x : epfR → ℝ) :
    epfR × B → ℤ :=
  fun i => epfRayWord i.2 u v (x i.1)

lemma epf_rayword_formula (hu : u ≤ v) (b : ℕ) (x : ℝ) :
    epfRayWord b u v x = epfRound ((epfQ b v:ℝ)*x) -
      (b:ℤ)^(epfRadLen b u v) * epfRound ((epfQ b u:ℝ)*x) := by
  simp only [epfRayWord,epfIntWord,epfRadLen,epfQ_real,
    Nat.add_sub_of_le (epfQIdx_mono _ hu)]

lemma epf_rayword_float (hu : u ≤ v) (b : ℕ) (x : ℝ) :
    (epfRayWord b u v x : ℝ) =
      (b:ℝ)^(epfRadLen b u v) * epfRem b u x - epfRem b v x := by
  rw [epf_rayword_formula hu,epfRem,epfRem]
  push_cast
  rw [epfQ_ratio_real b hu,epfRadLen]
  ring

lemma epf_rayword_pull {x y : ℝ} (hb : 2 ≤ b) (hu : u ≤ v)
    (hx : epfRayWord b u v x = epfRayWord b u v y) :
    2^v * |epfRem b u x - epfRem b u y| ≤ (epfQ b u:ℝ) := by
  have he : (b:ℝ)^(epfRadLen b u v) * (epfRem b u x - epfRem b u y) =
      epfRem b v x - epfRem b v y := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) hx
    rw [epf_rayword_float hu,epf_rayword_float hu] at hh
    linarith
  have h₁ := (abs_sub _ _).trans (add_le_add (epfRem_bound b v x) (epfRem_bound b v y))
  rw [← he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^epfRadLen b u v)] at h₁
  refine (mul_le_mul_of_nonneg_right (epfQ_ge_real hb v) (abs_nonneg _)).trans ?_
  rw [epfQ_ratio_real b hu,mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by unfold epfRadLen at h₁;linarith)

noncomputable def epfShadow (m b u : ℕ) (y : ℝ) : epfG m :=
  (epfRound (2^m * epfRem b u y):epfG m)

lemma epf_shadow_len (t : epfG m) (b u : ℕ) (x y : ℝ) :
    epfLen ((epfQ b u:epfG m)*t-epfShadow m b u y) ≤
      2^m * ((epfQ b u:ℝ)*|epfAngle t-x|+|epfRem b u x - epfRem b u y|) + 1 := by
  let z := epfRound (2^m * epfRem b u y)
  let r := epfRound ((epfQ b u:ℝ)*x)
  have he := epf_len_zcast (M:=2^m) ((epfQ b u:ℤ)*t.valMinAbs-r*(↑(2^m:ℕ))-z)
  rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast,coe_valMinAbs,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] at he
  refine he.trans ?_
  push_cast
  have he' : (epfQ b u:ℝ)*t.valMinAbs-r*2^m-z =
      2^m*((epfQ b u:ℝ)*(epfAngle t-x)+(epfRem b u x - epfRem b u y)) +
        (2^m*epfRem b u y - z) := by
    unfold r
    rw [epfAngle,epfRem]
    field_simp
    ring
  rw [he']
  refine (abs_add_le _ _).trans (add_le_add ?_ ((epfRound_err _).trans (by norm_num)))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)])) (by positivity)

end EPFWordShadow

section EPFShadowPass
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

lemma epf_shadow_pass {x y : ℝ} (t : epfG m) (hb : 2 ≤ b) (hb' : b ≤ 2^J)
    (hu : u ≤ v) (hv : v ≤ N) (hm : v ≤ m) (hh : J+2 ≤ H)
    (hx : epfRayWord b u v x = epfRayWord b u v y)
    (ht : |epfAngle t-x| * 2^N ≤ 1) :
    epfLen ((epfQ b u:epfG m)*t-epfShadow m b u y) ≤ epfBridgeJ m (v-u) H := by
  refine (epf_shadow_len _ _ _ x _).trans ?_
  have h₁ := epf_rayword_pull hb hu hx
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hv)
    (abs_nonneg (epfAngle t-x))).trans ht
  have h₃ : (epfQ b u:ℝ) ≤ 2^(J+u) := by
    rw [pow_add]
    exact_mod_cast (epfQ_lt hb u).le.trans (Nat.mul_le_mul_right _ hb')
  have h₄ : (2:ℝ)^v*((epfQ b u:ℝ)*|epfAngle t-x|+|epfRem b u x - epfRem b u y|) ≤
      2 * 2^(J+u) := by
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (epfQ b u))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^v)
  have h₅ : (2:ℝ)^v ≤ 2^m * 2^(J+u) := (pow_le_pow_right₀ one_le_two hm).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  refine le_trans (b:=(2:ℝ)^m * 2^(J+u) * 2^2) ?_ ?_
  · linarith only [h₅,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (2:ℝ)^m),
      show (0:ℝ) ≤ 2^m*2^(J+u) by positivity]
  · unfold epfBridgeJ
    push_cast
    rw [← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)

noncomputable def epfShadows (B : Finset ℕ) (m u : ℕ) (y : epfR → ℝ) :
    epfVec (epfR × B) (2^m) := fun i => epfShadow m i.2 u (y i.1)

noncomputable def epfShadowMask (B : Finset ℕ) (L m u v H J : ℕ) [NeZero L]
    (y : epfR → ℝ) :=
  epfWeave L m u v H J (fun i : epfR × B => i.2.val) (epfShadows B m u y)

lemma epf_mask_wire (hm : 2^m ∣ L) (x : epfTray B L) (t : epfVec epfR (2^m)) :
    epfWaveRow hm x t = epfWire hm x (fun i => t i.1) := by
  rw [epfWire,Fintype.prod_prod_type]
  simp only [epfWaveRow,epfTotal,epfRowVec,sum_mul,epf_char_sum]

lemma epf_shadow_mask (hm : 2^m ∣ L) (hb : epfBounded B J)
    (hu : u ≤ v) (hv : v ≤ N) (hm' : v ≤ m) (hh : J+2 ≤ H) (y : epfR → ℝ) :
    epfMaskData (epfShadowMask B L m u v H J y) u N ∧
    epfPaint hm (epfShadowMask B L m u v H J y) ∧
    ∀ x, epfRayRecord B u v x = epfRayRecord B u v y →
      epfAccept hm N (epfShadowMask B L m u v H J y) x := by
  refine ⟨⟨epf_weave_bound (fun i : epfR × B => hb _ i.2.2) hu hv hm' (by omega)
    (by norm_num),fun x hx i b => epf_weave_mesh hx (i,b)⟩,?_,?_⟩
  · intro t
    unfold epfShade
    simp only [epfMaskPattern,epf_mask_wire,epfShadowMask]
    obtain ⟨r,hr,he⟩ := epf_weave_nonneg (b':=fun i : epfR × B => i.2.val)
      (z:=epfShadows B m u y) (T:=fun i => t i.1) (u:=u) (H:=H) (J:=J) hm hm'
    rw [he,Complex.ofReal_re]
    exact ⟨rfl,hr⟩
  · intro x hx t ht
    simp only [epfShade,epfMaskPattern,epf_mask_wire,epfShadowMask]
    rw [epf_weave_one hm hm' (H:=H) (J:=J) (b':=fun i : epfR × B => i.2.val)
      (z:=epfShadows B m u y) (T:=fun i => t i.1) (u:=u) ?_,Complex.one_re]
    intro i
    exact epf_shadow_pass _ (hb _ i.2.2).1 (hb _ i.2.2).2 hu hv hm' hh
      (congrFun hx i) (ht i.1)

end EPFShadowPass

section EPFHashAPI
open Finset
open scoped Classical

def epfDecodeAt (B : Finset ℕ) (c : epfR → ℕ) (J : ℕ) (γ D : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ {U V : Finset ℕ} {u v : ℕ}, u ≤ v →
    epfOrdinary U V u v J γ → ∀ z z' : ℤ,
    ∃ I : Finset (epfR × B → ℤ),
      (I.card:ℝ) ≤ Real.exp (A + D * epfCount V u v) ∧
      ∀ y : epfR → ℝ, (∀ j, epfSupport B u v (y j) ⊆ U) →
      epfSTag c u y = z → epfSTag c v y = z' → epfRayRecord B u v y ∈ I

def epfDecoder (B : Finset ℕ) : Prop :=
  ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ ∀ J : ℕ, ∃ M : ℕ, 0 < M ∧ ∃ w : epfR → ℕ,
    ∀ c : epfR → ℕ, (∀ i, 0 < c i ∧ c i % M = w i % M) → epfDecodeAt B c J γ D

end EPFHashAPI
section EPHshDiv
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

lemma eh_dvd (hb : 2 ≤ b) (hR : 0 < R) (hn : ¬b ∣ n) (hm : b^R ∣ n*m)
    (hp : 0 < m) : 2^R ≤ m := by
  let g := Nat.gcd b n
  let d := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have h₁ : g ∣ b := Nat.gcd_dvd_left b n
  have h₂ : g ∣ n := Nat.gcd_dvd_right b n
  have h₃ : g*d = b := Nat.mul_div_cancel' h₁
  have hd : 2 ≤ d := by
    by_contra! h
    have := Nat.zero_le d
    rcases (show d = 0 ∨ d = 1 by omega) with h|h
    · simp [h] at h₃; omega
    · rw [h,mul_one] at h₃; exact hn (h₃ ▸ h₂)
  have he : g*d^R ∣ b^R := by
    conv_rhs => rw [← h₃,mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ hR.ne') (dvd_refl _)
  have hh : d^R ∣ n/g*m := Nat.dvd_of_mul_dvd_mul_left hg (by
    rw [← mul_assoc,Nat.mul_div_cancel' h₂]
    exact he.trans hm)
  have hc : Nat.Coprime d (n/g) := Nat.coprime_div_gcd_div_gcd hg
  exact (Nat.pow_le_pow_left hd R).trans
    (Nat.le_of_dvd hp ((hc.pow_left R).dvd_of_dvd_mul_left hh))

lemma eh_separate (hb : 2 ≤ b) (hR : 0 < R) (hz : ¬(b:ℤ) ∣ z)
    (hm : (b:ℤ)^R ∣ z*z') (ht : z'.natAbs < 2^R) : z' = 0 := by
  by_contra hn
  rw [←Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at hm
  rw [Int.natCast_dvd] at hz
  exact ht.not_ge (eh_dvd hb hR hz hm (Int.natAbs_pos.mpr hn))

end EPHshDiv

section EPHshAvoid
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

noncomputable def ehDot (z : epfR → ℤ) (x : epfR → ZMod M) : ZMod M :=
  ∑ i, (z i : ZMod M)*x i

noncomputable def ehBad (M b R : ℕ) [NeZero M] (z : epfR → ℤ) :=
  univ.filter (fun x : epfR → ZMod M => (∃ i, ¬(b:ℤ) ∣ z i) ∧
    ∃ h : b^R ∣ M, ZMod.castHom h (ZMod (b^R)) (ehDot z x) = 0)

noncomputable def ehPush {M : ℕ} (i : epfR) (j : ℕ) (x : epfR → ZMod M) :=
  fun l => x l + if l = i then (j:ZMod M) else 0

lemma eh_dot_push (z : epfR → ℤ) (i : epfR) (j : ℕ) (x : epfR → ZMod M) :
    ehDot z (ehPush i j x) = ehDot z x + z i*j := by
  simp [ehDot,ehPush,mul_add,mul_ite,sum_add_distrib]

lemma eh_bad [NeZero M] (hb : 2 ≤ b) (hR : 0 < R) (z : epfR → ℤ) :
    (ehBad M b R z).card * 2^R ≤ Fintype.card (epfR → ZMod M) := by
  let T := ehBad M b R z
  rcases T.eq_empty_or_nonempty with ht|ht
  · rw [show ehBad M b R z = ∅ from ht,card_empty,zero_mul]; omega
  obtain ⟨x,hx⟩ := ht
  obtain ⟨_,⟨i,hi⟩,h,_⟩ := mem_filter.mp hx
  let F : ZMod M →+* ZMod (b^R) := ZMod.castHom h _
  have he (y) (hy : y ∈ T) (j : Fin (2^R)) : F (ehDot z (ehPush i j.val y)) =
      z i*(j.val:ZMod (b^R)) := by
    obtain ⟨_,_,h',hf⟩ := mem_filter.mp hy
    rw [eh_dot_push,map_add,show F (ehDot z y) = 0 from hf,zero_add,map_mul,
      map_intCast,map_natCast]
  let g (p : (epfR → ZMod M) × Fin (2^R)) := ehPush i p.2.val p.1
  have hn : Set.InjOn g (↑(T ×ˢ (univ : Finset (Fin (2^R)))) : Set ((epfR → ZMod M) × Fin (2^R))) := by
    rintro ⟨u,j⟩ hu ⟨v,k⟩ hv hh
    have hu' := he u (mem_product.mp hu).1 j
    have hv' := he v (mem_product.mp hv).1 k
    change ehPush i j.val u = ehPush i k.val v at hh
    rw [hh,hv'] at hu'
    have h₁ : (b:ℤ)^R ∣ z i*((k.val:ℤ)-j.val) := by
      rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_sub,hu',sub_self]
    have h₂ : k = j := Fin.ext (by
      have hh := eh_separate hb hR hi h₁ (by have := k.isLt; have := j.isLt; omega)
      omega)
    subst k
    exact Prod.ext (funext fun l => add_right_cancel (congrFun hh l)) rfl
  have hc := card_le_card_of_injOn g (fun _ _ => mem_univ _) hn
  rw [card_product,card_univ,Fintype.card_fin,card_univ] at hc
  exact hc

end EPHshAvoid

section EPHshPick
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

noncomputable def ehZ (c : epfR → ℕ) (z : epfR → ℤ) := ∑ i, z i * (c i:ℤ)

lemma eh_lift [NeZero M] (h : b^R ∣ M) {a : epfR → ZMod M}
    (hc : ∀ i, 0 < c i ∧ c i % M = (a i).val % M) (z : epfR → ℤ)
    (hz : (b:ℤ)^R ∣ ehZ c z) :
    ZMod.castHom h (ZMod (b^R)) (ehDot z a) = 0 := by
  have he (i : epfR) : (c i : ZMod M) = a i := by
    apply ZMod.val_injective M
    rw [ZMod.val_natCast,(hc i).2,Nat.mod_eq_of_lt (a i).val_lt]
  have hh : ehDot z a = ((ehZ c z:ℤ):ZMod M) := by
    unfold ehDot ehZ
    push_cast
    simp only [he]
  rw [hh,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  exact hz

lemma eh_pick (hb : ∀ b ∈ B, 2 ≤ b) (hR : 0 < R)
    (Y : ℕ → Finset (epfR → ℤ)) (hy : ∑ b ∈ B, (Y b).card < 2^R) :
    ∃ M : ℕ, 0 < M ∧ ∃ w : epfR → ℕ,
    ∀ c : epfR → ℕ, (∀ i, 0 < c i ∧ c i % M = w i % M) →
      ∀ b ∈ B, ∀ z ∈ Y b, (b:ℤ)^R ∣ ehZ c z → ∀ i, (b:ℤ) ∣ z i := by
  let M := ∏ b ∈ B, b^R
  have hM : 0 < M := prod_pos fun b hb' => pow_pos (by have := hb b hb'; omega) _
  let : NeZero M := ⟨hM.ne'⟩
  let V := Fintype.card (epfR → ZMod M)
  let S b := (Y b).biUnion (ehBad M b R)
  have he : (B.biUnion S).card * 2^R < V*2^R := calc
    _ ≤ (∑ b ∈ B, (S b).card) * 2^R := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ b ∈ B, (Y b).card*V := by
      rw [sum_mul]
      apply sum_le_sum
      intro b h
      calc
        _ ≤ (∑ z ∈ Y b, (ehBad M b R z).card)*2^R := Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ z ∈ Y b, (ehBad M b R z).card*2^R := sum_mul _ _ _
        _ ≤ ∑ _ ∈ Y b, V := sum_le_sum fun z _ => eh_bad (hb b h) hR z
        _ = _ := by simp
    _ < _ := by
      rw [←sum_mul,mul_comm V]
      exact Nat.mul_lt_mul_of_pos_right hy Fintype.card_pos
  have hs : (B.biUnion S).card < univ.card (α:=epfR → ZMod M) :=
    Nat.lt_of_mul_lt_mul_right he
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨M,hM,fun i => (a i).val,fun c hc b h z hz hh i => ?_⟩
  by_contra hn
  have h' : b^R ∣ M := dvd_prod_of_mem _ h
  exact ha (mem_biUnion.mpr ⟨b,h,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
    ⟨mem_univ _,⟨i,hn⟩,h',eh_lift h' hc z hh⟩⟩⟩)

end EPHshPick

section EPHshTilt
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

def ehSlots (w : Fin R → ℤ) := univ.filter (fun i => w i ≠ 0)

noncomputable def ehLight (W D R : ℕ) :=
  (Fintype.piFinset (fun _ : Fin R => Icc (-(W:ℤ)) (W:ℤ))).filter
    (fun w => D*(ehSlots w).card ≤ R)

variable {D : ℕ} {q A : ℝ}

lemma eh_light {w : Fin R → ℤ} :
    w ∈ ehLight W D R ↔ (∀ i, (w i).natAbs ≤ W) ∧ D*(ehSlots w).card ≤ R := by
  rw [ehLight,mem_filter,Fintype.mem_piFinset]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  rw [mem_Icc]; omega

noncomputable def ehTilt (A : ℝ) (z : ℤ) := if z = 0 then A else 1

lemma eh_tilt_sum (W : ℕ) (A : ℝ) :
    ∑ i ∈ Icc (-(W:ℤ)) (W:ℤ), ehTilt A i = A+2*W := by
  have he (i : ℤ) : ehTilt A i = (if 0=i then A-1 else 0)+1 := by
    unfold ehTilt
    by_cases h : i = 0 <;> simp [h,eq_comm]
  have hc : (Icc (-(W:ℤ)) (W:ℤ)).card = 2*W+1 := by rw [Int.card_Icc]; omega
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_Icc.mpr ⟨by omega,by omega⟩),
    sum_const,nsmul_eq_mul,hc]
  push_cast
  ring

lemma eh_tilt_cost (hq : 1 < q) (ha : 1 ≤ A) (ha' : A ≤ q^D)
    (w : Fin R → ℤ) (hh : D*(ehSlots w).card ≤ R) :
    A^R ≤ (∏ i, ehTilt A (w i)) * q^R := by
  let T := univ.filter fun i => w i = 0
  have he : T.card + (ehSlots w).card = R := by
    have hc := card_filter_add_card_filter_not (s:=univ) (fun i => w i = 0)
    rwa [card_univ,Fintype.card_fin] at hc
  have hp : (∏ i, ehTilt A (w i)) = A^T.card := by
    unfold ehTilt
    rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
  rw [hp]
  calc
    _ = A^T.card * A^(ehSlots w).card := by rw [←pow_add,he]
    _ ≤ A^T.card * (q^D)^(ehSlots w).card := by gcongr
    _ ≤ _ := by rw [←pow_mul]; gcongr; exact hq.le

lemma eh_light_bound (hq : 1 < q) (ha : 1 ≤ A) (ha' : A ≤ q^D) (hw : A+2*W ≤ A*q)
    (R : ℕ) : ((ehLight W D R).card:ℝ) ≤ q^(2*R) := by
  let T := Fintype.piFinset (fun _ : Fin R => Icc (-(W:ℤ)) (W:ℤ))
  let F (w : Fin R → ℤ) := ∏ i, ehTilt A (w i)
  have he : ∑ w ∈ T, F w = (A+2*W)^R := by
    unfold T F
    rw [←prod_univ_sum (fun _ : Fin R => Icc (-(W:ℤ)) (W:ℤ)) (fun _ => ehTilt A)]
    simp only [eh_tilt_sum,prod_const,card_univ,Fintype.card_fin]
  apply le_of_mul_le_mul_right _ (show 0 < A^R by positivity)
  calc
    _ = ∑ _ ∈ ehLight W D R, A^R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ w ∈ ehLight W D R, F w*q^R :=
      sum_le_sum fun w hw => eh_tilt_cost hq ha ha' w (eh_light.mp hw).2
    _ ≤ (∑ w ∈ T, F w)*q^R := by
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro w _ _
      exact prod_nonneg fun i _ => by unfold ehTilt; split <;> positivity
    _ ≤ (A*q)^R*q^R := by rw [he]; gcongr
    _ = _ := by rw [mul_pow,mul_comm 2 R,pow_mul,sq]; ring

end EPHshTilt

section EPHshPack
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

noncomputable def ehCode (b : ℕ) (w : Fin R → ℤ) := ∑ i, (b:ℤ)^(R-1-i.val)*w i
noncomputable def ehPacked (W D R b : ℕ) :=
  ((ehLight W D R) ×ˢ Icc (-2:ℤ) 2).image (fun t => ehCode b t.1 + t.2)
noncomputable def ehCodes (W D R b : ℕ) :=
  Fintype.piFinset (fun _ : epfR => ehPacked W D R b)
noncomputable def ehChanges (W D R b : ℕ) :=
  ((ehCodes W D R b) ×ˢ (ehCodes W D R b)).image (fun x => x.1 - x.2)

variable {D : ℕ} {q A : ℝ}

lemma eh_changes (hq : 1 < q) (ha : 1 ≤ A) (ha' : A ≤ q^D) (hw : A+2*W ≤ A*q)
    (R b : ℕ) : ((ehChanges W D R b).card:ℝ) ≤ 5^24*(q^48)^R := by
  have he : (ehPacked W D R b).card ≤ (ehLight W D R).card * 5 := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact le_rfl
  have he' : ((ehPacked W D R b).card:ℝ) ≤ q^(2*R)*5 :=
    (show ((ehPacked W D R b).card:ℝ) ≤ (ehLight W D R).card * 5 by exact_mod_cast he).trans
      (mul_le_mul_of_nonneg_right (eh_light_bound hq ha ha' hw R) (by norm_num))
  have hh : (ehCodes W D R b).card = (ehPacked W D R b).card^12 := by
    simp [ehCodes,Fintype.card_piFinset,epfR]
  have hc : (ehChanges W D R b).card ≤ (ehPacked W D R b).card^24 := by
    refine card_image_le.trans ?_
    rw [card_product,hh,←pow_add]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) he' 24).trans
  rw [mul_pow,←pow_mul,←pow_mul,show 2*R*24=48*R by ring,mul_comm]

def ehLock (B : Finset ℕ) (W D R : ℕ) (c : epfR → ℕ) :=
  ∀ b ∈ B, ∀ z ∈ ehChanges W D R b, (b:ℤ)^R ∣ ehZ c z → ∀ i, (b:ℤ) ∣ z i

lemma eh_lock (hb : ∀ b ∈ B, 2 ≤ b) (W : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ R in atTop, ∃ M : ℕ, 0 < M ∧ ∃ w : epfR → ℕ,
    ∀ c : epfR → ℕ, (∀ i, 0 < c i ∧ c i % M = w i % M) → ehLock B W D R c := by
  let q : ℝ := 1001/1000
  have hq : 1 < q := by norm_num [q]
  have ht : q^48 < 2 := by norm_num [q]
  let A : ℝ := 1+2000*W
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hw : A+2*W ≤ A*q := by unfold q A; linarith
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt A hq
  have hD' : A ≤ q^(D+1) := hD.le.trans (pow_le_pow_right₀ hq.le (by omega))
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((B.card:ℝ)*5^24) ((one_lt_div (by positivity)).mpr ht)
  refine ⟨D+1,by omega,?_⟩
  filter_upwards [eventually_gt_atTop N] with R hR
  apply eh_pick hb (by omega : 0 < R) (ehChanges W (D+1) R)
  have hh := hN.trans_le (pow_le_pow_right₀ ((one_lt_div (by positivity)).mpr ht).le hR.le)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hh
  have he : (∑ b ∈ B, ((ehChanges W (D+1) R b).card:ℝ)) < 2^R := by
    apply lt_of_le_of_lt (sum_le_sum (fun b _ => eh_changes hq ha hD' hw R b))
    rw [sum_const,nsmul_eq_mul,←mul_assoc]
    exact hh
  exact_mod_cast he

end EPHshPack

section EPHshWord
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}

lemma eh_word_split (b n k j : ℕ) (x : ℝ) :
    epfIntWord b n (k+j) x =
      epfIntWord b (n+k) j x + (b:ℤ)^j * epfIntWord b n k x := by
  simp only [epfIntWord,add_assoc,pow_add]
  ring

lemma eh_word (b n R : ℕ) (x : ℝ) :
    epfIntWord b n R x = ehCode b (fun i : Fin R => epfDigit b (n+i.val) x) := by
  induction R with
  | zero => simp [epfIntWord,ehCode]
  | succ R ih =>
    rw [eh_word_split,ih]
    simp only [ehCode,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]
    rw [mul_sum]
    have he (i : Fin R) : R+1-1-i.val = R-1-i.val+1 := by omega
    simp_rw [he,pow_succ',mul_assoc]
    simp [epfIntWord,epfDigit,add_comm]

lemma eh_word_bound (hb : 2 ≤ b) (n k : ℕ) (x : ℝ) :
    |epfIntWord b n k x| ≤ (b:ℤ)^k := by
  have hh : |(epfIntWord b n k x:ℝ)| ≤ (b:ℝ)^k := by
    have h₁ := epfRound_err ((b:ℝ)^(n+k)*x)
    have h₂ := mul_le_mul_of_nonneg_left (epfRound_err ((b:ℝ)^n*x))
      (show 0 ≤ (b:ℝ)^k by positivity)
    have hu : (1:ℝ) ≤ (b:ℝ)^k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
    rw [pow_add] at h₁
    rw [epfIntWord,pow_add]
    push_cast
    obtain ⟨hl,hr⟩ := abs_le.mp h₁
    rw [←abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),←abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k)] at h₂
    obtain ⟨hl',hr'⟩ := abs_le.mp h₂
    apply abs_le.mpr
    constructor <;> linarith
  exact_mod_cast hh

lemma eh_floor (hb : 2 ≤ b) (n k : ℕ) (x : ℝ) :
    epfIntWord b n k x / (b:ℤ)^k ∈ Icc (-2:ℤ) 2 := by
  have hp : (0:ℤ) < (b:ℤ)^k := by positivity
  obtain ⟨hl,hr⟩ := abs_le.mp (eh_word_bound hb n k x)
  rw [mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le hp]; omega
  rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hp]; omega

lemma eh_window (hb : 2 ≤ b) (h : j+R ≤ k) (n : ℕ) (x : ℝ) :
    epfIntWord b n k x / (b:ℤ)^j ≡
      epfIntWord b (n+(k-j-R)) R x + epfIntWord b (n+(k-j)) j x / (b:ℤ)^j
        [ZMOD (b:ℤ)^R] := by
  have he := eh_word_split b n (k-j) j x
  rw [Nat.sub_add_cancel (by omega)] at he
  rw [he,Int.add_mul_ediv_left _ _ (by positivity : (b:ℤ)^j ≠ 0)]
  have he' := eh_word_split b n (k-j-R) R x
  rw [Nat.sub_add_cancel (by omega)] at he'
  rw [he',Int.modEq_iff_dvd]
  rw [show ∀ a b c d : ℤ, a+c-(c+(a+b*d))=b*(-d) by intros;ring]
  exact dvd_mul_right _ _

end EPHshWord

section EPHshClock
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

def ehLo (b v R j : ℕ) := epfQIdx b v - j - R
def ehStart (b v R j : ℕ) := epfTime b (ehLo b v R j)
def ehEnd (b v R j : ℕ) := epfTime b (ehLo b v R j + (R-1)) + 1

lemma eh_time_gap (hb : 2 ≤ b) (i j : ℕ) :
    epfTime b (i+j) ≤ epfTime b i + b*j := by
  let t := epfTime b i
  have he : b^(i+j) < 2^(t+b*j+1) := by
    rw [add_right_comm t,pow_add 2 _ (b*j),pow_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by positivity)
  have := Nat.log_lt_of_lt_pow (by positivity : b^(i+j) ≠ 0) he
  exact Nat.le_of_lt_succ this

lemma eh_interval (hb : 2 ≤ b) (hR : 0 < R) (hj : j+R ≤ epfRadLen b u v) :
    u ≤ ehStart b v R j ∧ ehEnd b v R j ≤ v ∧
    ehStart b v R j + R ≤ ehEnd b v R j ∧ ehEnd b v R j ≤ ehStart b v R j + b*R := by
  unfold ehStart ehEnd
  have hh : epfQIdx b u ≤ ehLo b v R j := by unfold ehLo; unfold epfRadLen at hj; omega
  have hh' : ehLo b v R j + (R-1) < epfQIdx b v := by
    unfold ehLo; unfold epfRadLen at hj; omega
  refine ⟨(epfQIdx_le_time hb).mp hh,(epfTime_lt_QIdx hb).mp hh',?_,?_⟩
  · have hs := epfTime_strict hb
    have := hs.id_le (ehLo b v R j)
    have h₁ := epfQIdx_diff_upper hb (hs.monotone (Nat.le_add_right (ehLo b v R j) (R-1)))
    rw [epfQIdx_time hb,epfQIdx_time hb] at h₁
    have h₂ := hs.monotone (Nat.le_add_right (ehLo b v R j) (R-1))
    omega
  have := eh_time_gap hb (ehLo b v R j) (R-1)
  have he : b*R = b*(R-1)+b := by rw [←Nat.mul_succ,show (R-1).succ=R by omega]
  omega

lemma eh_window_slots (hb : 2 ≤ b) (hB : b ∈ B) (hR : 0 < R)
    (hj : j+R ≤ epfRadLen b u v) (hx : epfSupport B u v x ⊆ U) :
    (ehSlots (fun i : Fin R => epfDigit b (ehLo b v R j+i.val) x)).card ≤
    (epfSlice U (ehStart b v R j) (ehEnd b v R j)).card := by
  obtain ⟨hl,hu,_,_⟩ := eh_interval hb hR hj
  apply card_le_card_of_injOn (fun i : Fin R => epfTime b (ehLo b v R j+i.val))
  · intro i hi
    have ht : ehStart b v R j ≤ epfTime b (ehLo b v R j+i.val) :=
      (epfTime_strict hb).monotone (Nat.le_add_right _ _)
    have hv : epfTime b (ehLo b v R j+i.val) < ehEnd b v R j :=
      Nat.lt_succ_of_le ((epfTime_strict hb).monotone (Nat.add_le_add_left (by omega) _))
    exact epf_slice_mem.mpr ⟨ht,hv,hx (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hl.trans ht,hv.trans_le hu⟩,b,hB,_,rfl,(mem_filter.mp hi).2⟩)⟩
  exact fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel ((epfTime_strict hb).injective h))

end EPHshClock

section EPHshHeavy
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

noncomputable def ehCrowd (U : Finset ℕ) (u v b D R : ℕ) :=
  (range (epfRadLen b u v)).filter fun j =>
    j+R ≤ epfRadLen b u v ∧ R < D*(epfSlice U (ehStart b v R j) (ehEnd b v R j)).card

noncomputable def ehMark (U : Finset ℕ) (u v b D R : ℕ) :=
  ehCrowd U u v b D R ∪ Ico (epfRadLen b u v - R) (epfRadLen b u v)

lemma eh_mark {j : ℕ} (hj : j < epfRadLen b u v) (hm : j ∉ ehMark U u v b D R) :
    j+R ≤ epfRadLen b u v ∧ D*(epfSlice U (ehStart b v R j) (ehEnd b v R j)).card ≤ R := by
  rw [ehMark,mem_union,ehCrowd,mem_filter,mem_range,mem_Ico] at hm
  omega

lemma eh_pay (hb : 2 ≤ b) (hR : 0 < R) (hD : 1 ≤ D)
    (hg : 2*(D:ℝ)*(b:ℝ)*γ ≤ 1) (hJ : J ≤ R) (ho : epfOrdinary U V u v J γ)
    (hg' : 0 ≤ γ) (hj : j ∈ ehCrowd U u v b D R) :
    (R:ℝ) ≤ 2*D*epfCount V (ehStart b v R j) (ehEnd b v R j) := by
  obtain ⟨_,hj,hh⟩ := mem_filter.mp hj
  obtain ⟨hl,hu,hl',hu'⟩ := eh_interval hb hR hj
  let t := ehStart b v R j
  let n := ehEnd b v R j-t
  have he : t+n = ehEnd b v R j := by unfold n t; omega
  have h := ho t hl n (by unfold n t; omega) (by rwa [he])
  rw [he] at h
  have hh' : (R:ℝ) ≤ D*epfCount U t (ehEnd b v R j) := by
    unfold epfCount
    exact_mod_cast hh.le
  have hh'' : (n:ℝ) ≤ b*(R:ℝ) := by exact_mod_cast (show n ≤ b*R by unfold n t; omega)
  change _ ≤ 2*D*epfCount V t _
  linarith only [hh',mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) D),
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hh'' (by positivity : 0 ≤ (D:ℝ)*γ)]

lemma eh_crowd_sum (hb : 2 ≤ b) (hR : 0 < R) (D : ℕ) (U V : Finset ℕ) (u v : ℕ) :
    ∑ j ∈ ehCrowd U u v b D R, epfCount V (ehStart b v R j) (ehEnd b v R j) ≤
      ((b:ℝ)*R)*epfCount V u v := by
  let S := ehCrowd U u v b D R
  let P (j d : ℕ) := ehStart b v R j+d ∈ epfSlice V (ehStart b v R j) (ehEnd b v R j)
  have he (j) (hj : j ∈ S) :
      epfCount V (ehStart b v R j) (ehEnd b v R j) ≤
      ∑ d ∈ range (b*R), if P j d then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,epfCount]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun t => t-ehStart b v R j)
    · intro t ht
      obtain ⟨ht',ht'',_⟩ := epf_slice_mem.mp ht
      have := (eh_interval hb hR (mem_filter.mp hj).2.1).2.2.2
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by dsimp only [P]; rwa [Nat.add_sub_of_le ht']⟩
    · intro x hx y hy he
      have := (epf_slice_mem.mp hx).1
      have := (epf_slice_mem.mp hy).1
      dsimp at he
      omega
  apply (sum_le_sum he).trans
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ range (b*R), epfCount V u v)
  · apply sum_le_sum
    intro d _
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,epfCount]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun j => ehStart b v R j+d)
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      obtain ⟨_,hj,_⟩ := mem_filter.mp hj
      obtain ⟨hl,hu,_⟩ := eh_interval hb hR hj
      obtain ⟨ht,ht',ht''⟩ := epf_slice_mem.mp hp
      exact epf_slice_mem.mpr ⟨hl.trans ht,ht'.trans_le hu,ht''⟩
    intro i hi j hj he
    have hi' := (mem_filter.mp (mem_filter.mp hi).1).2.1
    have hj' := (mem_filter.mp (mem_filter.mp hj).1).2.1
    have h : ehLo b v R i = ehLo b v R j :=
      (epfTime_strict hb).injective (Nat.add_right_cancel he)
    unfold ehLo at h
    unfold epfRadLen at hi' hj'
    omega
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul]

end EPHshHeavy

section EPHshCoupon
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

lemma eh_count (hb : 2 ≤ b) (hR : 0 < R) (hD : 1 ≤ D)
    (hg : 2*(D:ℝ)*(b:ℝ)*γ ≤ 1) (hJ : J ≤ R) (ho : epfOrdinary U V u v J γ)
    (hg' : 0 ≤ γ) :
    ((ehMark U u v b D R).card:ℝ) ≤ R + 2*D*b*epfCount V u v := by
  let S := ehCrowd U u v b D R
  have he : S.card*(R:ℝ) ≤ 2*D*((b:ℝ)*R*epfCount V u v) := by
    have hh := sum_le_sum (s:=S) (fun _ hj => eh_pay hb hR hD hg hJ ho hg' hj)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (eh_crowd_sum hb hR D U V u v) (by positivity))
  have hs : (S.card:ℝ) ≤ 2*D*b*epfCount V u v := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<R by positivity)
    exact he.trans_eq (by ring)
  have hc : (ehMark U u v b D R).card ≤ S.card+R := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Ico]
    exact Nat.add_le_add_left (by omega) _
  exact (show ((ehMark U u v b D R).card:ℝ) ≤ (S.card:ℝ)+R by exact_mod_cast hc).trans
    ((add_le_add_left hs _).trans_eq (add_comm _ _))

lemma eh_coupon (hb : 2 ≤ b) (hB : b ∈ B) (hw : b ≤ W) (hR : 0 < R)
    (hj : j < epfRadLen b u v) (hm : j ∉ ehMark U u v b D R)
    (hx : epfSupport B u v x ⊆ U) :
    ∃ z ∈ ehPacked W D R b, epfRayWord b u v x / (b:ℤ)^j ≡ z [ZMOD (b:ℤ)^R] := by
  obtain ⟨hl,hu⟩ := eh_mark hj hm
  let n := epfQIdx b u
  let k := epfRadLen b u v
  have ha : n+(k-j-R) = ehLo b v R j := by
    unfold n k ehLo
    unfold epfRadLen at *
    omega
  let w (i : Fin R) := epfDigit b (ehLo b v R j+i.val) x
  have he : w ∈ ehLight W D R := by
    apply eh_light.mpr
    refine ⟨fun i => ?_,(Nat.mul_le_mul_left D (eh_window_slots hb hB hR hl hx)).trans hu⟩
    have hh := epfDigit_bound hb (ehLo b v R j+i.val) x
    rw [Int.abs_eq_natAbs] at hh
    exact le_trans (by exact_mod_cast hh : (w i).natAbs ≤ b) hw
  have hh := eh_window hb hl n x
  change _ ≡ epfIntWord b (n+(k-j-R)) R x + _ [ZMOD (b:ℤ)^R] at hh
  rw [ha,eh_word b (ehLo b v R j) R x] at hh
  exact ⟨_,mem_image.mpr ⟨(w,_),mem_product.mpr ⟨he,eh_floor hb (n+(k-j)) j x⟩,rfl⟩,hh⟩

end EPHshCoupon
