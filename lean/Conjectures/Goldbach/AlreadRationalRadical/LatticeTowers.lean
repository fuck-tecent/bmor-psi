import Conjectures.Goldbach.AlreadRationalRadical.LabelledTensors
import Conjectures.Goldbach.AlreadRationalRadical.JointRankEstimates

/-! 定义格的对数指数和层间映射，研究子模塔与直和的相容性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M24585 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- LatSys含o及L -/
structure LatSys (R:Type) [CommRing R] extends CMS.{u} R where
  o:toSMS.Sub Unit
  L: ∀ (ι:Type) [Fintype ι], Sublattice (toSMS.Sub ι)
  pow_mem: ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin: ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comap t ∈ L ι
  map_sup_mem: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem': ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t:Matrix κ ι R) (s:Matrix ι κ R), t*s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap s ∈ L κ
  directSum_mem: ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.directSum B ∈ L (ι ⊕ κ)
  closed: ∀ {ι} [Fintype ι] (A:ℕ → toSMS.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B+rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift:ℝ → ∀ (ι:Type) [Fintype ι], L ι ≃o L ι
  shift_add: ∀ s t ι [Fintype ι] A, shift (s+t) ι A = shift s ι (shift t ι A)
  rel_shift_shift: ∀ s ι [Fintype ι] (A B:L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  pow_le_shift_and_rel_eq: ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, pow_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, pow_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s*Fintype.card ι)
  shift_map_sup: ∀ s {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:L ι) (B:L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_inf_comap: ∀ s {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:L ι) (B:L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap t
  shift_map_and_comap: ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t:Matrix κ ι R) (s:Matrix ι κ R)
    (h:t*s = 1) (A:L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap s
  shift_directSum: ∀ r {ι κ} [Fintype ι] [Fintype κ] (A:L ι) (B:L κ),
    (shift r (ι ⊕ κ) ⟨_, directSum_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.directSum (shift r κ B).1
namespace LatSys
variable {R:Type} [CommRing R] (N:LatSys.{u} R) (ι:Type) [Fintype ι]
/-- 用差定义logIdx -/
def logIdx {ι:Type} [Fintype ι] (A:N.toSMS.Sub ι):ℝ :=
  (N.rel A (N.o.pow ι)).toReal-(N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B:N.toSMS.Sub ι}
/-- 子模系中有N.rel A B≠∞ -/
private theorem relNe28 (hA:A ∈ N.L ι) (hB:B ∈ N.L ι):N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.relBd2 A _ B)
/-- 由inf_comm推得rel85 -/
private theorem rel85 {D:N.toSMS.Sub ι} (hA:A ∈ N.L ι) (hB:B ∈ N.L ι) (hD:D ∈ N.L ι) (h:D ≤ A)
    (h':D ≤ B):(N.rel A B).toReal-(N.rel B A).toReal = (N.rel A D).toReal-(N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf]] at e'
  rw [e, e', ENNReal.toReal_add (relNe28 hA hB) (relNe28 hAB hD), ENNReal.toReal_add (relNe28 hB hA) (relNe28 hAB hD)]
  ring
/-- 由logIdx推得intEqRel3 -/
private theorem intEqRel3 (hA:A ∈ N.L ι) (hB:B ∈ N.L ι) :
    N.logIdx A-N.logIdx B = (N.rel A B).toReal-(N.rel B A).toReal := by
  have ho := N.pow_mem ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have submoduleSubfield_3:A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have li56:A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [logIdx, logIdx, rel85 hA ho hD submoduleSubfield_3 inf_le_right, rel85 hB ho hD li56 inf_le_right, rel85 hA hB hD submoduleSubfield_3 li56]
  ring
/-- 把差化为实数值 -/
private theorem intEqRel2 (hA:A ∈ N.L ι) (hB:B ∈ N.L ι) (h:B ≤ A) :
    N.logIdx A-N.logIdx B = (N.rel A B).toReal := by
  rw [intEqRel3 hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
/-- 把N.rel A B化为实数嵌入 -/
private theorem relEqReal44 (hA:A ∈ N.L ι) (hB:B ∈ N.L ι) (h:B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.logIdx A-N.logIdx B) := by
  rw [intEqRel2 hA hB h, ENNReal.ofReal_toReal (relNe28 hA hB)]
/-- 改写得N.shift 0 ι A=A -/
private theorem shiftEqA (A:N.L ι):N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
/-- 将N.logIdx化为和 -/
private theorem int40 (s:ℝ) (A:N.L ι) :
    N.logIdx (N.shift s ι A).1 = N.logIdx A.1+N.logIdx (N.shift s ι ⟨_, N.pow_mem ι⟩).1 := by
  have h := intEqRel3 (N.shift s ι A).2 (N.shift s ι ⟨_, N.pow_mem ι⟩).2
  rw [N.rel_shift_shift, N.rel_shift_shift] at h
  rw [logIdx.eq_1 N A.1, ← h, sub_add_cancel]
/-- 将N.logIdx化为和 -/
private theorem int37 {s:ℝ} (hs:0 ≤ s) (A:N.L ι) :
    N.logIdx (N.shift s ι A).1 = N.logIdx A.1+s*Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.pow_le_shift_and_rel_eq s ι hs
  rw [int40, logIdx.eq_1 N (N.shift s ι _).1, h', N.rel_eq_zero_of_le h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
/-- 线性组合证logIdx保持加法 -/
theorem add78 (A B:N.L ι):N.logIdx (A ⊔ B).1+N.logIdx (A ⊓ B).1 = N.logIdx A.1+N.logIdx B.1 := by
  have h := intEqRel2 (A ⊔ B).2 B.2 le_sup_right
  have h' := intEqRel2 A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toMSys.relE] at h
  rw [Sublattice.coe_inf, N.rel_inf] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
/-- 改写证函数严格单调 -/
theorem strictGtInt:StrictMono fun A:N.L ι => N.logIdx A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (relNe28 B.2 A.2)
  rwa [← intEqRel2 B.2 A.2 h.le, sub_pos] at this
/-- 选取b控制a n -/
theorem tendstoBd12 (a:ℕ → N.L ι) (h:Monotone a) (hb:BddAbove (Set.range fun n => N.logIdx (a n).1)) :
    ∃ b:N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.logIdx (a n).1) atTop (𝓝 (N.logIdx b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C-N.logIdx (a 0).1)) <| iSup_le fun n => by
      rw [relEqReal44 (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem:B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.logIdx B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← intEqRel2 mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
/-- 选取b控制b -/
theorem tendstoBd7 (a:ℕ → N.L ι) (h:Antitone a) (hb:BddBelow (Set.range fun n => N.logIdx (a n).1)) :
    ∃ b:N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.logIdx (a n).1) atTop (𝓝 (N.logIdx b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.logIdx (a 0).1-C)) <| iSup_le fun n => by
      rw [relEqReal44 (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem:B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.logIdx B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← intEqRel2 (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
/-- 分情形，将N.logIdx化为和 -/
theorem int9 (s:ℝ) (A:N.L ι):N.logIdx (N.shift s ι A).1 = N.logIdx A.1+s*Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact int37 hs A
  · have h := int37 (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shiftEqA] at h
    linarith
/-- 推出N.logIdx (N.o.pow ι)=0 -/
theorem intEqZero:N.logIdx (N.o.pow ι) = 0 := sub_self _
/-- 为N.L ι给出ShiftLat -/
instance:ShiftLat (N.L ι) where
  val A := N.logIdx A.1
  val_sup_add_val_inf := add78
  strict := N.strictGtInt ι
  up := N.tendstoBd12 ι
  down := N.tendstoBd7 ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift := N.int9 ι
  base := ⟨_, N.pow_mem ι⟩
  val_base := N.intEqZero ι
  base_le_shift s hs := (N.pow_le_shift_and_rel_eq s ι hs).1
/-- 取X为L2Pt (N.L Unit) -/
abbrev X := L2Pt (N.L Unit)
section Laws
variable {N ι} {κ:Type} [Fintype κ]
/-- 推出N.rel A.1 B.1≠∞ -/
theorem relNe (A B:N.L ι):N.rel A.1 B.1 ≠ ∞ := relNe28 A.2 B.2
/-- 把N.rel化为实数嵌入 -/
theorem relEqReal2 (A B:N.L ι):N.rel A.1 B.1 = ENNReal.ofReal (RLat.rel A B) := by
  rw [← N.rel_inf]
  exact relEqReal44 A.2 (A ⊓ B).2 inf_le_left
/-- 核验子模系中的logIdx -/
theorem intEqRel (A B:N.L ι):N.logIdx A.1-N.logIdx B.1 = (N.rel A.1 B.1).toReal-(N.rel B.1 A.1).toReal :=
  intEqRel3 A.2 B.2
/-- 用外延性，把映射化为交 -/
private theorem comapSubmEqSubmSys3 {μ:Type} [Fintype μ] [DecidableEq ι] {j:Matrix ι μ R} {p:Matrix κ ι R}
    {r:Matrix μ ι R} {s:Matrix ι κ R} (h₃:j*r+s*p = 1) (h₄:p*j = 0) (X:N.toSMS.Sub ι) :
    (X.comap j).map j = X ⊓ SMS.Sub.comap p ⊥ := by
  refine SMS.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 (by rw [arAct4, h₄, arEqZero]))⟩
  · have e:arAct N.W j (arAct N.W r x) = x := by
      have := arEqEval (R := R) x
      rwa [← h₃, arAct5, arActE, arActE, SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hp), map_zero, add_zero] at this
    exact ⟨arAct N.W r x, SMS.Sub.sysActIff.2 (e.symm ▸ hx), e⟩
/-- 线性组合，将N.logIdx化为和 -/
theorem intEqDeg {μ:Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j:Matrix ι μ R)
    (p:Matrix κ ι R) (r:Matrix μ ι R) (s:Matrix ι κ R) (h₁:r*j = 1) (h₂:p*s = 1)
    (h₃:j*r+s*p = 1) (h₄:p*j = 0) {A:N.toSMS.Sub ι} (hA:A ∈ N.L ι) :
    N.logIdx A = N.logIdx (A.comap j)+N.logIdx (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have hRelBd3: ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.logIdx X-N.logIdx D =
      N.logIdx (X.map p)-N.logIdx (D.map p)+(N.logIdx (X.comap j)-N.logIdx (D.comap j)) := fun X hX D hD h => by
    rw [intEqRel2 hX hD h, intEqRel2 (hp X hX) (hp D hD) (SMS.Sub.monoE p h),
      intEqRel2 (hj X hX) (hj D hD) (SMS.Sub.monotoneSetoid j h),
      ← ENNReal.toReal_add (relNe28 (hp X hX) (hp D hD)) (relNe28 (hj X hX) (hj D hD)),
      ← N.toMSys.rel6 j, comapSubmEqSubmSys3 h₃ h₄, ← N.toMSys.rel8 p h]
  have hD := (N.L ι).inf_mem hA (N.pow_mem ι)
  have e := hRelBd3 A hA _ hD inf_le_left
  have e' := hRelBd3 _ (N.pow_mem ι) _ hD inf_le_right
  rw [SMS.Sub.powEqObj h₂, SMS.Sub.comapSm16 h₁, intEqZero, intEqZero, intEqZero] at e'
  linarith
omit [Fintype ι] in
/-- 改写得selA R e.symm*selA R e=1 -/
private theorem selEqOne [DecidableEq ι] (e:κ ≃ ι):selA R e.symm*selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
/-- 推出X.comap (selA R e)∈N.L ι -/
private theorem comapSmMem6 (e:κ ≃ ι) {X:N.toSMS.Sub κ} (hX:X ∈ N.L κ):X.comap (selA R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX
/-- 核验子模系中的shift -/
private theorem shift31 (s:ℝ) (e:κ ≃ ι) (X:N.L κ) :
    (N.shift s ι ⟨_, comapSmMem6 e X.2⟩).1 = (N.shift s κ X).1.comap (selA R e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2
/-- 由toFun和p构造toFunElim17 -/
private def toFunElim17 (ι J:Type):(ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
/-- 改写得SMS.Sub.pi A∈N.L (ι×J) -/
theorem comapMem {J:Type} [Fintype J] {A:J → N.toSMS.Sub ι} (h: ∀ j, A j ∈ N.L ι) :
    SMS.Sub.pi A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A:J → N.toSMS.Sub ι}, (∀ j, A j ∈ N.L ι) → SMS.Sub.pi A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _:Fintype α := Fintype.ofEquiv β e.symm
    convert comapSmMem6 ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine SMS.Sub.ext fun x => ?_
    rw [SMS.Sub.comapSmIff2, SMS.Sub.smsIff, SMS.Sub.smsIff]
    exact e.surjective.forall
  · intro A _
    rw [SMS.Sub.sId2 (SMS.Sub.pi A) (N.o.pow _)]
    exact N.pow_mem _
  · intro α _ ih A h
    convert comapSmMem6 (toFunElim17 ι α) (N.directSum_mem _ (ih fun a => h (some a)) _ (h none)) using 1
    refine SMS.Sub.ext fun x => ?_
    rw [SMS.Sub.comapSmIff2, SMS.Sub.dirIffInl, SMS.Sub.smsIff, SMS.Sub.smsIff, Option.forall, and_comm]
    rfl
/-- 把逆像化为U.pow ι -/
private theorem comapSm100 (e:κ ≃ ι) (U:N.toSMS.Sub Unit):(U.pow κ).comap (selA R e) = U.pow ι := by
  classical
  exact SMS.Sub.comapSm16 (selEqOne e) U
/-- 选取h实现N.shift等式 -/
private theorem shift29 (A:N.L Unit): ∃ h:A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv: ∀ {α β:Type} [Fintype α] [Fintype β] (_:α ≃ β),
      (∃ h:A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h:A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨comapSm100 e A.1 ▸ comapSmMem6 e h, fun s => ?_⟩
    have := shift31 s e ⟨_, h⟩
    simpa only [hs, comapSm100] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h:A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _:Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => SMS.Sub.sId2 _ _⟩
    rw [SMS.Sub.sId2 (A.1.pow _) (N.o.pow _)]
    exact N.pow_mem _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e: ∀ U:N.toSMS.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).directSum U := fun U => by
      rw [SMS.Sub.dirSubmodules2, SMS.Sub.nId]
    refine ⟨e A.1 ▸ N.directSum_mem _ h _ A.2, fun s => ?_⟩
    have := N.shift_directSum s ⟨_, h⟩ A
    simpa only [hs, e] using this
/-- 推出A.pow ι∈N.L ι -/
theorem comapLinMap {A:N.toSMS.Sub Unit} (h:A ∈ N.L Unit):A.pow ι ∈ N.L ι := (shift29 ⟨A, h⟩).1
end Laws
end LatSys
end APF
end
end

/- P.M55962 -/
section
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R:Type} [CommRing R] {M:SMS.{u} R} (P:ℕ → M.Sub Unit) {ι κ:Type}
/-- 构造子模cardEqLinMap -/
def cardEqLinMap (q:ℕ):Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)
/-- 定义SingleH -/
abbrev SingleH:Type u := ∀ q, M.W ⧸ cardEqLinMap P q
/-- 由toFun构造transitionMapA -/
def transitionMapA (ι:Type):(ℕ → ι → M.W) →ₗ[R] ι → SingleH P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 逐点证transitionMapA为满射 -/
theorem surjMap:Function.Surjective (transitionMapA P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (cardEqLinMap P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩
/-- 用映射定义sm217 -/
def sm217 (A:ℕ → M.Sub ι):Submodule R (ι → SingleH P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (transitionMapA P ι)
/-- transitionMapA属于sm217 P A -/
theorem transitionSm {A:ℕ → M.Sub ι} {y:ℕ → ι → M.W} (h: ∀ q, y q ∈ (A q).1):transitionMapA P ι y ∈ sm217 P A :=
  ⟨y, fun q _ => h q, rfl⟩
variable [Fintype ι] [Fintype κ]
omit [Fintype κ] in
/-- 逐点证arAct与transitionMapA换序 -/
theorem arEqMap (t:Matrix κ ι R) (y:ℕ → ι → M.W) :
    arAct (SingleH P) t (transitionMapA P ι y) = transitionMapA P κ fun q => arAct M.W t (y q) := by
  funext k q
  simp only [arEqSum, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (cardEqLinMap P q).mkQ (fun i => t k i • y q i) Finset.univ).symm
/-- 用量化式刻画transitionMapA -/
theorem transitionIffSub {y z:ℕ → ι → M.W}:transitionMapA P ι y = transitionMapA P ι z ↔ ∀ q, y q-z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, evalSm3]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)
/-- 改写证属于sm217 P A的判据 -/
theorem transitionMapIff2 {A:ℕ → M.Sub ι} {y:ℕ → ι → M.W} :
    transitionMapA P ι y ∈ sm217 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact addIff3.2 ⟨z q, hz q trivial, _, (transitionIffSub P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => addIff3.1 (h q)
    refine ⟨a, fun q _ => ha q, ((transitionIffSub P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q
/-- 用量化式刻画sm217 -/
theorem smIff55 {A B:ℕ → M.Sub ι}:sm217 P A ≤ sm217 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA: ∀ q', (Pi.single q y:ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e:q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (transitionMapIff2 P).1 (h (transitionSm P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (transitionMapIff2 P).2 fun q => h q (hy q trivial)
/-- 将sm217值化为sm217 P A -/
theorem sm158 (A:ℕ → M.Sub ι):sm217 P (fun q => A q ⊔ (P q).pow ι) = sm217 P A :=
  le_antisymm ((smIff55 P).2 fun _ => le_rfl) ((smIff55 P).2 fun _ => le_sup_left.trans le_sup_left)
/-- 逐点证sm217为底元 -/
theorem smEqBot:sm217 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.subIff3.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _
/-- 逐点证sm217保持并 -/
theorem smId72 (A B:ℕ → M.Sub ι):sm217 P (fun q => A q ⊔ B q) = sm217 P A ⊔ sm217 P B := by
  refine le_antisymm ?_ (sup_le ((smIff55 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((smIff55 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => addIff3.1 (hy q trivial)
  rw [show y = a+b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (transitionSm P ha) (transitionSm P hb)
/-- 逐点，把sm217化为映射 -/
theorem smId63 (t:Matrix κ ι R) (A:ℕ → M.Sub ι) :
    sm217 P (fun q => (A q).map t) = (sm217 P A).map (arAct (SingleH P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => specIffTop.1 (hy q trivial)
    exact ⟨_, transitionSm P ha, by rw [arEqMap, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [arEqMap]
    exact transitionSm P fun q => ⟨_, hy q trivial, rfl⟩
/-- 要求SubTow含anti及ge -/
structure SubTow (A:ℕ → M.Sub ι):Prop where
  anti:Antitone A
  ge: ∀ q, (P q).pow ι ≤ A q
variable {P} {A B:ℕ → M.Sub ι} {C:ℕ → M.Sub κ}
/-- 推出A q⊔(P q).pow ι=A q -/
theorem SubTow.limE3 (hA:SubTow P A) (q:ℕ):A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
/-- SubTow对交的封闭性 -/
theorem SubTow.degLeN (hA:SubTow P A) (hB:SubTow P B):SubTow P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩
/-- 取逆像保持SubTow -/
theorem SubTow.comapSm (t:Matrix κ ι R) (hC:SubTow P C):SubTow P fun q => (C q).comap t :=
  ⟨fun _ _ h => monotoneSetoid t (hC.anti h), fun q => comapSmIff.1 ((arMemLe t _).trans (hC.ge q))⟩
/-- 验证并满足SubTow -/
theorem supLeSupBdGt (hP:Antitone P) (hA:Antitone A):SubTow P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (spanBd2 (hP h)), fun _ => le_sup_right⟩
/-- 逐点证sm217保持交 -/
theorem sm62 (hA:SubTow P A) (hB:SubTow P B) :
    sm217 P (fun q => A q ⊓ B q) = sm217 P A ⊓ sm217 P B := by
  ext x
  obtain ⟨y, rfl⟩ := surjMap P x
  simp only [Submodule.mem_inf, transitionMapIff2, (hA.degLeN hB).limE3, hA.limE3, hB.limE3, iffIff, forall_and]
/-- 用外延性，把sm217化为逆像 -/
theorem sm56 (t:Matrix κ ι R) (hC:SubTow P C) :
    sm217 P (fun q => (C q).comap t) = (sm217 P C).comap (arAct (SingleH P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := surjMap P x
  simp only [Submodule.mem_comap, arEqMap, transitionMapIff2, (hC.comapSm t).limE3, hC.limE3, sysActIff]
variable (P) in
/-- 用条件集定义sm43 -/
def sm43 (ι:Type):Set (Submodule R (ι → SingleH P)) :=
  {S | ∃ A:ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ sm217 P A = S}
/-- 推出∃A,SubTow P A∧sm217 P A=S -/
theorem smEqS4 (hP:Antitone P) {S:Submodule R (ι → SingleH P)} (h:S ∈ sm43 P ι) :
    ∃ A, SubTow P A ∧ sm217 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, supLeSupBdGt hP hA, sm158 P A⟩
/-- 构造SmBotInfBotMem所需见证 -/
theorem rangeGt (hP:Antitone P):SmBotInfBotMem R (SingleH P) (sm43 P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, smEqBot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := smEqS4 hP hS
    obtain ⟨B, hB, rfl⟩ := smEqS4 hP hT
    exact ⟨_, (hA.degLeN hB).anti, sm62 hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, smId72 P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => monoE t (hA h), smId63 P t A⟩
  aMemComap t _ hT := by
    obtain ⟨B, hB, rfl⟩ := smEqS4 hP hT
    exact ⟨_, (hB.comapSm t).anti, sm56 t hB⟩
/-- 由SMS.srMap构造liEqInl -/
abbrev liEqInl (hP:Antitone P):SMS.{u} R := SMS.srMap (SingleH P) (sm43 P) (rangeGt hP)
variable (hP:Antitone P)
/-- 以sm217 P A为首项构造mk -/
def mk (A:ℕ → M.Sub ι) (hA:Antitone A):(liEqInl hP).Sub ι := ⟨sm217 P A, A, hA, rfl⟩
/-- 取值为(smEqS4 hP S.2).choose -/
def tow (S:(liEqInl hP).Sub ι):ℕ → M.Sub ι := (smEqS4 hP S.2).choose
/-- 推出SubTow P (tow hP S) -/
theorem towA (S:(liEqInl hP).Sub ι):SubTow P (tow hP S) := (smEqS4 hP S.2).choose_spec.1
/-- 推出sm217 P (tow hP S)=S.1 -/
theorem sm187 (S:(liEqInl hP).Sub ι):sm217 P (tow hP S) = S.1 := (smEqS4 hP S.2).choose_spec.2
/-- 推出tow hP S q=A q⊔(P q).pow ι -/
theorem towE {S:(liEqInl hP).Sub ι} (h:sm217 P A = S.1) (q:ℕ):tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← sm187] at h
  refine le_antisymm ((smIff55 P).1 h.ge q) (sup_le ?_ ((towA hP S).ge q))
  exact ((smIff55 P).1 h.le q).trans ((towA hP S).limE3 q).le
/-- 改写得tow hP S q≤tow hP T q -/
theorem towBd {S T:(liEqInl hP).Sub ι} (h:S ≤ T) (q:ℕ):tow hP S q ≤ tow hP T q := by
  have h':sm217 P (tow hP S) ≤ sm217 P (tow hP T) := by rwa [sm187, sm187]
  exact ((smIff55 P).1 h' q).trans ((towA hP T).limE3 q).le
/-- 证明tow保持交 -/
theorem tow3 (S T:(liEqInl hP).Sub ι) (q:ℕ):tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := towA hP S
  have hT := towA hP T
  rw [towE hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [sm62 hS hT, sm187, sm187]; rfl),
    (hS.degLeN hT).limE3]
/-- 按定义，把tow化为逆像 -/
theorem tow2 (t:Matrix κ ι R) (T:(liEqInl hP).Sub κ) (q:ℕ) :
    tow hP (T.comap t) q = (tow hP T q).comap t := by
  have hT := towA hP T
  rw [towE hP (A := fun q => (tow hP T q).comap t) (by rw [sm56 t hT, sm187]; rfl),
    (hT.comapSm t).limE3]
/-- 证明tow保持并 -/
theorem tow4 (t:Matrix κ ι R) (S:(liEqInl hP).Sub ι) (T:(liEqInl hP).Sub κ) (q:ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [towE hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [smId72, smId63, sm187, sm187]; rfl), sup_assoc, (towA hP T).limE3]
end APF.DepCondL
end
end

/- P.M62723 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace AppSubTh
open SMS SMS.Sub FMS RMA
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ] (C:M.AntiD)
/-- 由CMS.rkBd构造smE -/
def smE (Y:Fin C.n → M.Sub ι):C.grA.Sub ι := CMS.rkBd C.smsBd (relNe _ _) (detCol Y)
/-- 改写得lift C (smE C Y)=detCol Y -/
theorem lift25 {Y:Fin C.n → M.Sub ι} (hb: ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha: ∀ j, Y j ≤ (C.c j.castSucc).pow ι):lift C (smE C Y) = detCol Y :=
  (CMS.liftE4 _).trans (by
    rw [subE29, subE29, inf_eq_left.2 (monotoneSubLe ha), sup_eq_left.2 (monotoneSubLe hb)])
/-- 将lift化为并 -/
theorem lift20 (t:Matrix κ ι R) (X:C.grA.Sub ι):lift C (X.map t) =
    (lift C X).map (suppLeCard _ t) ⊔ detCol fun j:Fin C.n => (C.c j.succ).pow κ :=
  (liftIdL t X).trans (congrArg _ (subE29 _))
/-- 将lift化为交 -/
theorem lift26 (t:Matrix κ ι R) (X:C.grA.Sub κ):lift C (X.comap t) =
    (lift C X).comap (suppLeCard _ t) ⊓ detCol fun j:Fin C.n => (C.c j.castSucc).pow ι :=
  (lift6 t X).trans (congrArg _ (subE29 _))
/-- 定义evalE12 -/
abbrev evalE12 (j:Fin C.n):FMS.{u} R := M.relDistinctSubmSys _ _ (coeffLeCard C j)
/-- 由smE构造sub163 -/
def sub163 (S: ∀ j, (evalE12 C j).Sub ι):C.grA.Sub ι := smE C fun j => evalEqZero3 (S j)
/-- 把提升化为detCol -/
theorem lift30 (S: ∀ j, (evalE12 C j).Sub ι):lift C (sub163 C S) = detCol fun j => evalEqZero3 (S j) :=
  lift25 C (fun j => leIffLeLiftLe2 (S j)) fun j => leIffLeLiftLe (S j)
/-- 逐点证sub163保持交 -/
theorem homLiftEq (S T: ∀ j, (evalE12 C j).Sub ι):sub163 C (S ⊓ T) = sub163 C S ⊓ sub163 C T :=
  homext (by simp only [infEqRk, lift30, Pi.inf_apply, above2, subGt2])
/-- 逐点证sub163保持并 -/
theorem homLiftEq2 (S T: ∀ j, (evalE12 C j).Sub ι):sub163 C (S ⊔ T) = sub163 C S ⊔ sub163 C T :=
  homext (by simp only [lift3, lift30, Pi.sup_apply, aboveE, leSupLeGt])
/-- 化简证sub163为顶元 -/
theorem evalEqTop:sub163 C (⊤ : ∀ j, (evalE12 C j).Sub ι) = ⊤ :=
  homext (by simp only [liftEqCastSucc, lift30, Pi.top_apply, subEqSucc])
/-- 化简证sub163为底元 -/
theorem evalIdEqBot:sub163 C (⊥ : ∀ j, (evalE12 C j).Sub ι) = ⊥ :=
  homext (by simp only [liftEqSucc, lift30, Pi.bot_apply, aboveEqLow])
/-- 把sub163化为映射 -/
theorem homLiftGt (t:Matrix κ ι R) (S: ∀ j, (evalE12 C j).Sub ι) :
    sub163 C (fun j => (S j).map t) = (sub163 C S).map t :=
  homext (by simp only [lift20, lift30, subE7, leSupLeGt, subGt5])
/-- 把sub163化为逆像 -/
theorem comapSm57 (t:Matrix κ ι R) (S: ∀ j, (evalE12 C j).Sub κ) :
    sub163 C (fun j => (S j).comap t) = (sub163 C S).comap t :=
  homext (by simp only [lift26, lift30, comap8, subGt2, comapSm29])
/-- 将rank (sub163 C S)展开为求和 -/
theorem sum256 (S: ∀ j, (evalE12 C j).Sub ι):rank (sub163 C S) = ∑ j, rank (S j) := by
  simp only [sum169 C (lift30 C S), sub47]
/-- 将sub163值化为C.sub32 ι S -/
theorem homLiftGt2 (S:M.Sub ι):sub163 C (fun j => sub31 (coeffLeCard C j) ι S) = C.sub32 ι S :=
  homext (by simp only [lift30, symmEqSubEq, lift12]; rfl)
/-- 选取φ实现φ.app等式 -/
theorem app52 {J:Type} {P:J → SMS.{u} R} {N:SMS.{u} R}
    (ψ: ∀ (ι:Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf: ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup: ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top: ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot: ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map: ∀ ι κ [Fintype ι] [Fintype κ] (t:Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap: ∀ ι κ [Fintype ι] [Fintype κ] (t:Matrix κ ι R) S,
      ψ ι (fun j => Sub.comap t (S j)) = (ψ κ S).comap t) :
    ∃ φ:(SMS.prodSubms P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (prodSubmsSub S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (sub52 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (sE10 S)⟩
  · rw [← sup, ← aE11 A, ← aE11 B, ← mapSupSubEq]; simp only [sE10]
  · dsimp only
    rw [← inf, ← aE11 A, ← aE11 B, ← mapInfSubEq]; simp only [sE10]
  · dsimp only
    rw [← subEqTop8, sE10, top]
  · dsimp only
    rw [← subEqBot11, sE10, bot]
  · change ψ _ (sub52 (A.map t)) = (ψ _ (sub52 A)).map t
    rw [← map, ← aE11 A, ← subTheoreGt]; simp only [sE10]
  · change ψ _ (sub52 (A.comap t)) = (ψ _ (sub52 A)).comap t
    rw [← comap, ← aE11 A, ← comapSm9]; simp only [sE10]
/-- 逐项，将rank A展开为求和 -/
theorem sum284 {J:Type} [Fintype J] {P:J → FMS.{u} R} (A:(FMS.prodSubms P).Sub ι) :
    rank A = ∑ j, rank (M := P j) (sub52 A j) := by
  have bot:sub52 (N := fun j => (P j).toSMS) (⊥ : (FMS.prodSubms P).Sub ι) = ⊥ :=
    (congrArg sub52 subEqBot11.symm).trans (sE10 _)
  refine (ENNReal.toReal_sum fun j _ => relNe _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (sub52 A j) B).toReal) (congrFun bot j)
/-- 选取φ满足SubAppH -/
theorem subE49: ∃ φ:(FMS.prodSubms fun j => M.relDistinctSubmSys _ _ (coeffLeCard C j)).toSMS.Hom C.grA.toSMS, SubAppH φ ∧
    ∀ ι [Fintype ι] (S:M.Sub ι), φ.app ι (prodSubmsSub fun j => sub31 (coeffLeCard C j) ι S) = C.sub32 ι S := by
  obtain ⟨φ, hφ⟩ := app52 (P := fun j => (evalE12 C j).toSMS) (N := C.grA.toSMS) (fun ι _ => sub163 C)
    (fun _ _ => homLiftEq C) (fun _ _ => homLiftEq2 C) (fun _ _ => evalEqTop C) (fun _ _ => evalIdEqBot C)
    (fun _ _ _ _ => homLiftGt C) fun _ _ _ _ => comapSm57 C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (homLiftGt2 C S)⟩
  have e:φ.app ι A = sub163 C (sub52 A) := (congrArg _ (aE11 A).symm).trans (hφ ι _)
  exact (congrArg rank e).trans ((sum256 C _).trans (sum284 A).symm)
end AppSubTh
end APF
end
end

/- P.M53795 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M N:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
open RMA
namespace LaxHom
variable (d:LaxHom M N)
/-- 按定义，把阶梯值化为d.app -/
@[simp] theorem stepEqApp (x:M.F) (a:ℝ):(d.mapF x).step a = d.app Unit (x.step a) := rfl
include d in
/-- 改写得N.mass=M.mass -/
theorem eNNRealLeMetric:N.mass = M.mass := by rw [FMS.mass, ← d.app_top, d.rank_app, FMS.mass]
/-- 子模系中有d.app ι⊥=⊥ -/
theorem subEqBot9:d.app ι ⊥ = ⊥ := L2F.bot2 _ (d.rank_app ι)
/-- 把d.app化为映射 -/
theorem subSubmSysEq [DecidableEq ι] [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (_h:t*s = 1)
    (h':s*t = 1) (A:M.Sub ι):d.app κ (A.map t) = (d.app ι A).map t := AppSubTh.subSubmSysEq d h' A
/-- app与pi换序 -/
theorem smsId15 {J:Type} [Fintype J] (A:J → M.Sub ι) :
    d.app (ι × J) (SMS.Sub.pi A) = SMS.Sub.pi fun j => d.app ι (A j) := AppSubTh.smsId15 d A
/-- 推出LipschitzWith 1 d.mapF -/
theorem lipschitzWith2:LipschitzWith 1 d.mapF := L2F.lipschitzWithA _ (d.rank_app Unit) (d.app_top Unit)
/-- 用cPair控制cPair x y -/
theorem matNonpos (x y:M.F):cPair x y ≤ cPair (d.mapF x) (d.mapF y) := (L2F.mat18 _ _ _ x y).1
/-- d.mapF x换成x不改变半径 -/
theorem matIdEq3 (x:M.F):radius (d.mapF x) = radius x := (L2F.mat18 _ _ _ x x).2
/-- 推出(d.mapF x).rankMes=x.rankMes -/
theorem matEq2 (x:M.F):(d.mapF x).rankMes = x.rankMes := L2F.stepIdEq _ _ _ x
/-- 推出(d.mapF x).mom1=x.mom1 -/
theorem matEq3 (x:M.F):(d.mapF x).mom1 = x.mom1 := L2F.msSndEq _ _ _ x
/-- 证明mapF与数乘相容 -/
theorem contContEq2 (t:ℝ≥0) (x:M.F):d.mapF (t • x) = t • d.mapF x := L2F.lipschitzOneEq _ _ _ t x
/-- 子模系中有d.mapF 0=0 -/
theorem valEqZero66:d.mapF 0 = 0 := L2F.valEqZero47 _ _ _
/-- mapF与box换序 -/
theorem contContEq {x y:M.F} (h:cPair (d.mapF x) (d.mapF y) = cPair x y):d.mapF (APF.RMA.box x y) = (APF.RMA.box (d.mapF x) (d.mapF y)) :=
  L2F.distIdEq _ _ _ x y h
/-- 验证d.mapF满足L2F.IsOpp -/
theorem supComm {x x':M.F} (h:L2F.IsOpp x x') (e:dist (d.mapF x) (d.mapF x') = dist x x') :
    L2F.IsOpp (d.mapF x) (d.mapF x') := h.isoOfDistEq _ _ _ e
end LaxHom
namespace AntiD
variable (C:M.AntiD)
/-- 推出C.c j.succ≤C.c j.castSucc -/
theorem coeffLeCard (j:Fin C.n):C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
/-- 将rank展开为系数和 -/
theorem mulOneAEq (S T:M.Sub ι):rank (C.sub32 ι S ⊓ C.sub32 ι T) =
    ∑ j, rank (sub31 (C.coeffLeCard j) ι S ⊓ sub31 (C.coeffLeCard j) ι T) := AppSubTh.mulOneAEq C S T
/-- 选取φ满足SubAppH -/
theorem subE49: ∃ φ:(FMS.prodSubms fun j => M.relDistinctSubmSys _ _ (C.coeffLeCard j)).toSMS.Hom C.grA.toSMS, SubAppH φ ∧
    ∀ ι [Fintype ι] (S:M.Sub ι), φ.app ι (SMS.prodSubmsSub fun j => sub31 (C.coeffLeCard j) ι S) = C.sub32 ι S :=
  AppSubTh.subE49 C
/-- 使提升与app相等 -/
theorem subEqApp {G:Type} [Group G] (a:AppD G M) (h: ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b:AppD G C.grA, C.valPolyLe.SubApp2 a b ∧
      ∀ g ι [Fintype ι] S, CMS.lift ((b.hom g).app ι S) = (a.hom g).app _ (CMS.lift S) :=
  AppSubTh.subEqApp C a h
/-- 验证C.stepH4满足L2F.IsOpp -/
theorem stepH8 {n n':M.F} (h:L2F.IsOpp n n') (hc: ∀ j, L2F.PairingsAt n n' (C.c j)) :
    L2F.IsOpp (C.stepH4 n) (C.stepH4 n') := AppSubTh.stepH8 C h hc
end AntiD
section leIffLe_2
variable {b a:M.Sub Unit} (h:b ≤ a)
/-- 按定义，把阶梯值化为sub31 -/
@[simp] theorem step53 (x:M.F) (c:ℝ):(topBotE h x).step c = sub31 h Unit (x.step c) := rfl
/-- 子模系中sub31 h ι为满射 -/
theorem surj9:Function.Surjective (sub31 h ι) := fun T => ⟨_, MapIffInf.tId5 T⟩
/-- 改写证sub31的等价判据 -/
theorem iffSupLeIffIffLeft {S T:M.Sub ι} :
    sub31 h ι S ≤ sub31 h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← MapIffInf.valLeOne8, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, sup_le_iff, and_iff_left le_sup_right]
/-- 证明sub31保持交 -/
theorem leInfSubmSysEq {S T:M.Sub ι} (hT:b.pow ι ≤ T) :
    sub31 h ι (S ⊓ T) = sub31 h ι S ⊓ sub31 h ι T := by
  have hb:b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SMS.Sub.spanBd2 h)
  refine MapIffInf.injSub ?_
  rw [MapIffInf.above2, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
/-- 证明sub31保持并 -/
theorem injAboveEq {S T:M.Sub ι} (hT:T ≤ a.pow ι) :
    sub31 h ι (S ⊔ T) = sub31 h ι S ⊔ sub31 h ι T := by
  refine MapIffInf.injSub ?_
  rw [MapIffInf.aboveE, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
/-- 用sub31控制映射 -/
theorem subSupLeLe (t:Matrix κ ι R) (S:M.Sub ι):(sub31 h ι S).map t ≤ sub31 h κ (S.map t) := by
  rw [← MapIffInf.valLeOne8, MapIffInf.subE7, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq]
  exact sup_le (MapIffInf.subSupLeSupLe t S a b) le_sup_right
/-- 双向比较，把sub31化为映射 -/
theorem leSubEq (t:Matrix κ ι R) {S:M.Sub ι} (hS:S ≤ a.pow ι) :
    sub31 h κ (S.map t) = (sub31 h ι S).map t := by
  refine le_antisymm ?_ (subSupLeLe h t S)
  rw [← MapIffInf.valLeOne8, MapIffInf.subE7, MapIffInf.symmEqSubEq, MapIffInf.symmEqSubEq, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (SMS.Sub.monoE t le_sup_left)) _
/-- 改写证:Fact (b≤a)满足haveI -/
theorem haveIBd (x y:M.F):haveI:Fact (b ≤ a) := ⟨h⟩
    L2F.rankMeas (topBotE h x) (topBotE h y) = L2F.rankMeas (L2F.rkBd b a x) (L2F.rkBd b a y) := by
  have:Fact (b ≤ a) := ⟨h⟩
  rw [MapIffInf.iccSubE, MapIffInf.iccSubE]
  exact L2F.matMatIdEq2 _ _ _ (MapIffInf.iccSub h).map_inf _ _
/-- 化简得LipschitzWith 1 (topBotE h) -/
theorem lipschitzWith7:LipschitzWith 1 (topBotE h) :=
  .mk_one fun x y => (L2F.distBd67 (sub31 h Unit) 1 _ _ _ x y).trans_eq (by simp)
end leIffLe_2
end FMS
end APF
end
end

/- P.M86931 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
section
namespace Sub
end Sub
open APF.SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι J:Type} [Fintype ι] [Fintype J]
/-- 用外延性得U.pow Unit=U -/
theorem Sub.uE22 (U:M.Sub Unit):U.pow Unit = U :=
  Sub.ext fun _ => evalSm3.trans ⟨fun h => h (), fun h _ => h⟩
/-- 用逆像定义detCol -/
def Sub.detCol (T:J → M.Sub ι):M.Sub (ι × Unit × J) := (Sub.pi T).comap (selA R fun p:ι × J => (p.1, (), p.2))
/-- 用量化式刻画x∈(detCol T).1 -/
theorem Sub.iffIffSubSub {T:J → M.Sub ι} {x}:x ∈ (detCol T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  comapSmIff2.trans smsIff
/-- 由subMatEq推得subGt2 -/
theorem Sub.subGt2 (S T:J → M.Sub ι):detCol S ⊓ detCol T = detCol fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [subMatEq, Submodule.mem_inf, iffIffSubSub, forall_and]
/-- 比较detCol在S和T处 -/
theorem Sub.monotoneSubLe {S T:J → M.Sub ι} (h: ∀ j, S j ≤ T j):detCol S ≤ detCol T := monotoneSetoid _ (subBd5 h)
/-- 由le_antisymm推得leSupLeGt -/
theorem Sub.leSupLeGt (S T:J → M.Sub ι):detCol S ⊔ detCol T = detCol fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (monotoneSubLe fun _ => le_sup_left) (monotoneSubLe fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (iffIffSubSub.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, iffIffSubSub.2 ha, fun p => b p.2.2 p.1, iffIffSubSub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩
/-- 把mvPIffEval化为detCol -/
theorem Sub.subE29 (U:J → M.Sub Unit):(Sub.pi U).mvPIffEval ι = detCol fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [subIff7, smsIff, iffIffSubSub, evalSm3]
    exact forall_comm
/-- 改写证app与detCol换序 -/
theorem Hom.app21 {N:SMS.{u} R} (φ:M.Hom N) (T:J → M.Sub ι) :
    φ.app _ (detCol T) = detCol fun j => φ.app ι (T j) := by
  rw [detCol, φ.app_comap, φ.appEqSub, detCol]
end
end SMS
namespace CMS
variable {R:Type} [CommRing R] {M:CMS.{u} R} {κ:Type} [Fintype κ] {A B:M.toSMS.Sub κ} {hBA:B ≤ A}
  {h:M.rel A B ≠ ∞} {ι:Type} [Fintype ι]
/-- 用量化式刻画x -/
theorem liftIff3 (U:(M.sNeMass A B hBA h).Sub Unit) (x:ι × κ → M.W) :
    x ∈ (lift (U.pow ι:(M.sNeMass A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p:Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, SMS.Sub.evalSm3.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), SMS.Sub.evalSm3.2 fun i => (hx i).2⟩⟩
end CMS
namespace FMS.AntiD
variable {R:Type} [CommRing R] {M:FMS.{u} R} (C:M.AntiD) {ι:Type} [Fintype ι]
open SMS.Sub RMA
/-- 取evalEqZero3为CMS.lift S -/
def evalEqZero3 (S:C.grA.Sub ι):M.Sub (ι × Unit × Fin C.n) := CMS.lift S
/-- 用S≤T刻画C.evalEqZero3 -/
theorem valLeOne8 {S T:C.grA.Sub ι}:C.evalEqZero3 S ≤ C.evalEqZero3 T ↔ S ≤ T := CMS.liftIff
/-- 子模系中C.evalEqZero3为单射 -/
theorem injSub:Function.Injective (C.evalEqZero3 (ι := ι)) := CMS.injGtCommute
/-- 证明evalEqZero3保持交 -/
theorem above2 (S T:C.grA.Sub ι):C.evalEqZero3 (S ⊓ T) = C.evalEqZero3 S ⊓ C.evalEqZero3 T := CMS.infEqRk S T
/-- 证明evalEqZero3保持并 -/
theorem aboveE (S T:C.grA.Sub ι):C.evalEqZero3 (S ⊔ T) = C.evalEqZero3 S ⊔ C.evalEqZero3 T := CMS.lift3 S T
/-- 用交与并展开evalEqZero3 -/
theorem castSucc5 (S:M.Sub ι) :
    C.evalEqZero3 (C.sub32 ι S) = detCol fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  SMS.Sub.ext fun x => (C.liftIffSubmSys S x).trans iffIffSubSub.symm
/-- 子模系中幂的上界 -/
theorem succLeSucc2 (j:Fin C.n):(C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := spanBd2 (C.coeffLeCard j)
/-- 逐点证sub32保持交 -/
theorem injAboveEq2 {S T:M.Sub ι} (h: ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.sub32 ι (S ⊓ T) = C.sub32 ι S ⊓ C.sub32 ι T := by
  refine C.injSub ?_
  rw [above2, castSucc5, castSucc5, castSucc5, subGt2]
  refine congrArg detCol (funext fun j => ?_)
  have l := C.succLeSucc2 (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]
/-- 改写核对L2F.rankMeas的等式 -/
theorem mes43 (x:M.F) {y:M.F} (h: ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    L2F.rankMeas (C.stepH4 x) (C.stepH4 y) = L2F.rankMeas x y :=
  L2F.mesE _ _ fun a b => by
    rw [L2F.jointIci]
    exact (C.valPolyLe.rank_app Unit _).symm.trans
      (congrArg rank (C.injAboveEq2 fun j => by rw [uE22]; exact h j b))
/-- 将cPair值化为cPair x y -/
theorem mat335 (x:M.F) {y:M.F} (h: ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    cPair (C.stepH4 x) (C.stepH4 y) = cPair x y := by rw [L2F.lowE, L2F.lowE, C.mes43 x h]
open Classical in
/-- 按条件分段定义sub92 -/
def sub92 (p:Fin C.n → Prop) (j:Fin C.n):M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ
/-- 分类得C.c j.succ≤C.sub92 p j -/
theorem succBd (p) (j:Fin C.n):C.c j.succ ≤ C.sub92 p j := by
  rw [sub92]; split_ifs; exacts [C.coeffLeCard j, le_rfl]
/-- 分类得C.sub92 p j≤C.c j.castSucc -/
theorem castBd2 (p) (j:Fin C.n):C.sub92 p j ≤ C.c j.castSucc := by
  rw [sub92]; split_ifs; exacts [le_rfl, C.coeffLeCard j]
/-- 推出C.sub92 p j=C.c j.castSucc -/
theorem castSucc7 {p} {j:Fin C.n} (h:p j):C.sub92 p j = C.c j.castSucc := ite_eq_left h
/-- 推出C.sub92 p j=C.c j.succ -/
theorem succ16 {p} {j:Fin C.n} (h: ¬p j):C.sub92 p j = C.c j.succ := ite_eq_right h
/-- 由CMS.rkBd构造zRange -/
def zRange (ι:Type) [Fintype ι] (p:Fin C.n → Prop):C.grA.Sub ι :=
  CMS.rkBd C.smsBd (relNe _ _) (detCol fun j => (C.sub92 p j).pow ι)
/-- 计算evalEqZero3在顶元处的值 -/
theorem subEqSucc:C.evalEqZero3 (⊤ : C.grA.Sub ι) = detCol fun j => (C.c j.castSucc).pow ι :=
  CMS.liftEqCastSucc.trans (subE29 _)
/-- 计算evalEqZero3在底元处的值 -/
theorem aboveEqLow:C.evalEqZero3 (⊥ : C.grA.Sub ι) = detCol fun j => (C.c j.succ).pow ι :=
  CMS.liftEqSucc.trans (subE29 _)
/-- 把C.evalEqZero3化为detCol -/
theorem liftSubGt (p:Fin C.n → Prop):C.evalEqZero3 (C.zRange ι p) = detCol fun j => (C.sub92 p j).pow ι := by
  refine (CMS.liftE4 _).trans ?_
  rw [subE29, subE29, inf_eq_left.2 (monotoneSubLe fun j => spanBd2 (C.castBd2 p j)),
    sup_eq_left.2 (monotoneSubLe fun j => spanBd2 (C.succBd p j))]
/-- 将幂写作C.zRange值 -/
theorem injectiveSubSubmSysEq (p:Fin C.n → Prop):(C.zRange Unit p).pow ι = C.zRange ι p := by
  refine C.injSub (SMS.Sub.ext fun x => (CMS.liftIff3 _ x).trans ?_)
  change (∀ i, _ ∈ (C.evalEqZero3 (C.zRange Unit p)).1) ↔ _
  simp only [liftSubGt, iffIffSubSub, evalSm3, forall_const]
  exact forall_comm
/-- 验证并满足C.zRange -/
theorem leSupLeEq2 (p q:Fin C.n → Prop):C.zRange ι p ⊔ C.zRange ι q = C.zRange ι fun j => p j ∨ q j := by
  refine C.injSub ?_
  rw [aboveE, liftSubGt, liftSubGt, liftSubGt, leSupLeGt]
  refine congrArg detCol (funext fun j => ?_)
  rw [← leSupLeEq]
  by_cases hp:p j <;> by_cases hq:q j <;> simp [sub92, hp, hq, C.coeffLeCard j]
/-- 验证交满足C.zRange -/
theorem injAboveGt (p q:Fin C.n → Prop):C.zRange ι p ⊓ C.zRange ι q = C.zRange ι fun j => p j ∧ q j := by
  refine C.injSub ?_
  rw [above2, liftSubGt, liftSubGt, liftSubGt, subGt2]
  refine congrArg detCol (funext fun j => ?_)
  rw [← subSmEq]
  by_cases hp:p j <;> by_cases hq:q j <;> simp [sub92, hp, hq, C.coeffLeCard j]
/-- 化简得C.zRange ι p=⊤ -/
theorem top52 {p:Fin C.n → Prop} (h: ∀ j, p j):C.zRange ι p = ⊤ :=
  C.injSub (by simp only [liftSubGt, subEqSucc, C.castSucc7 (h _)])
/-- 化简得C.zRange ι p=⊥ -/
theorem bot39 {p:Fin C.n → Prop} (h: ∀ j, ¬p j):C.zRange ι p = ⊥ :=
  C.injSub (by simp only [liftSubGt, aboveEqLow, C.succ16 (h _)])
/-- 由bot39推得indOnEmptyMem3 -/
theorem indOnEmptyMem3 (s:Finset (Fin C.n)) (p:Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _:p j, C.zRange ι (· = j) = C.zRange ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.bot39]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h:p k
    · rw [iSup_pos h, leSupLeEq2]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
/-- 用交与并展开sub32 -/
theorem leSupLeEq5 (S:M.Sub ι) {p q:Fin C.n → Prop} (h: ∀ j, p j ∨ q j) :
    C.sub32 ι S = C.sub32 ι S ⊓ C.zRange ι p ⊔ C.sub32 ι S ⊓ C.zRange ι q := by
  refine le_antisymm (C.valLeOne8.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [aboveE, above2, above2, castSucc5, liftSubGt, liftSubGt, subGt2, subGt2, leSupLeGt]
  refine monotoneSubLe fun j => ?_
  have l:S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.succLeSucc2 j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.castSucc7 e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.castSucc7 e]))
/-- 通过algIndepAlg构造univTop -/
def univTop (v:Fin C.n → ℝ):C.grA.F := L2F.algIndepAlg Finset.univ (fun j => C.zRange Unit (· = j)) v (by
  simpa [C.top52] using C.indOnEmptyMem3 (ι := Unit) Finset.univ fun _ => True)
/-- 把阶梯值化为C.zRange -/
theorem step81 (v:Fin C.n → ℝ) (a:ℝ):(C.univTop v).step a = C.zRange Unit fun j => a ≤ v j := by
  rw [univTop, L2F.step50, indOnEmptyMem3]; simp
/-- 把阶梯值化为C.zRange -/
theorem step62 (v:Fin C.n → ℝ) (a:ℝ):(sub49 ι (C.univTop v)).step a = C.zRange ι fun j => a ≤ v j := by
  rw [stepE9, step81, injectiveSubSubmSysEq]
/-- 用bot39推出IsCompl -/
theorem isComplGt {v:Fin C.n → ℝ} {a:ℝ} (ha:a ∉ Set.range v) :
    IsCompl (C.zRange ι fun j => a ≤ v j) (C.zRange ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, injAboveGt]
    exact C.bot39 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, leSupLeEq2]
    exact C.top52 fun j => (le_total a (v j)).imp_right neg_le_neg
/-- 用isComplGt推出L2F.IsOpp -/
theorem matRangeGt (v:Fin C.n → ℝ):L2F.IsOpp (C.univTop v) (C.univTop fun j => -v j) :=
  L2F.mat166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step81, step81]; exact C.isComplGt ha
/-- 用isComplGt推出L2F.IsOpp -/
theorem matRangeGt2 (v:Fin C.n → ℝ):L2F.IsOpp (sub49 ι (C.univTop v)) (sub49 ι (C.univTop fun j => -v j)) :=
  L2F.mat166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step62, step62]; exact C.isComplGt ha
/-- 用leSupLeEq5推出L2F.PairingsAt -/
theorem stepLeTotalGt2 (v:Fin C.n → ℝ) (S:M.Sub ι) :
    L2F.PairingsAt (sub49 ι (C.univTop v)) (sub49 ι (C.univTop fun j => -v j)) (C.sub32 ι S) :=
  ((C.matRangeGt2 v).sEqStep2 _).2 fun a _ => by
    rw [step62, step62]
    exact C.leSupLeEq5 S fun j => (le_total a (v j)).imp_right neg_le_neg
/-- 用leSupLeEq5推出L2F.PairingsAt -/
theorem stepLeTotalGt (v:Fin C.n → ℝ) (S:M.Sub Unit) :
    L2F.PairingsAt (C.univTop v) (C.univTop fun j => -v j) (C.sub32 Unit S) :=
  ((C.matRangeGt v).sEqStep2 _).2 fun a _ => by
    rw [step81, step81]
    exact C.leSupLeEq5 S fun j => (le_total a (v j)).imp_right neg_le_neg
/-- 逐点得C.stepH4 V=C.univTop v -/
theorem stepCondId4 {V:M.F} {v:Fin C.n → ℝ} (h₁: ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂: ∀ j a, v j < a → V.step a ≤ C.c j.succ):C.stepH4 V = C.univTop v := by
  refine L2F.ext (funext fun a => C.injSub ?_)
  rw [step81, liftSubGt]
  refine (C.castSucc5 _).trans (congrArg detCol (funext fun j => ?_))
  simp only [uE22]
  rcases le_or_gt a (v j) with e | e
  · rw [C.castSucc7 e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.coeffLeCard j)]
  · rw [C.succ16 e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]
/-- 逐点，将lmIff值化为C.univTop v -/
theorem injAppEq {G:Type} [Group G] {a:AppD G M} {b:AppD G C.grA}
    (ha: ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb: ∀ g ι [Fintype ι] S, CMS.lift ((b.hom g).app ι S) = (a.hom g).app _ (CMS.lift S)) (g:G)
    (v:Fin C.n → ℝ):b.lmIff g (C.univTop v) = C.univTop v := by
  refine L2F.ext (funext fun t => C.injSub ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.evalEqZero3 _) = C.evalEqZero3 _
  rw [step81, liftSubGt, SMS.Hom.app21]
  refine congrArg detCol (funext fun j => ?_)
  rw [SMS.Hom.app11, sub92, apply_ite ((a.hom g).app Unit), ha, ha]
end FMS.AntiD
end APF
end
end

/- P.M19448 -/
section
open Filter Topology
noncomputable section
namespace APF.BasisProd
open RLat SMS FMS
universe u
section Lattice
variable {L L':Type*} [Lattice L] [RLat L] [Lattice L'] [RLat L'] {P:L → L' → Prop}
/-- 选取c控制rkDist c x' -/
theorem exDnsOnePosNat (iso: ∀ {a a' b b'}, P a a' → P b b' → rkDist a' b' = rkDist a b)
    (dense: ∀ a, a ∈ isAlgIsRing {b | ∃ b', P b b'}) (a:L): ∃ c:L', ∀ x x', P x x' → rkDist c x' ≤ rkDist a x := by
  choose b hb opTgt using fun n:ℕ => dense a (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [relBd4 (b m) a (b n), supInfCommEq (b m) a, opTgt m, opTgt n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rkDist a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, relBd4 c (b' n) x', supInfCommEq c (b' n), relBd4 (b n) a x, supInfCommEq (b n) a, opTgt n]
/-- 使val (f a)与val a相等 -/
theorem exLatHom (val_eq: ∀ {a a'}, P a a' → val a' = val a)
    (sup: ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense: ∀ a, a ∈ isAlgIsRing {b | ∃ b', P b b'}) :
    ∃ f:LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso: ∀ {a a' b b'}, P a a' → P b b' → rkDist a' b' = rkDist a b := fun {a a' b b'} ha hb => by
    simp only [rkDist]
    linarith [val_sup_add_val_inf a b, val_sup_add_val_inf a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using exDnsOnePosNat iso dense
  have ext: ∀ a a', P a a' → f a = a' := fun a a' h =>
    aEqB5 (le_antisymm ((hf a a a' h).trans_eq (valEqZero30 a)) (valNonneg8 _ _))
  have evalBd: ∀ a b, rkDist (f a) (f b) ≤ rkDist a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, opTgt⟩ := dense b (ε/2) (half_pos hε)
    linarith [relBd4 (f a) x' (f b), supInfCommEq x' (f b), hf a x x' hx, hf b x x' hx, relBd4 a b x]
  have hvalAux: ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, opTgt⟩ := dense a (ε/2) (half_pos hε)
    have h₁ := abs_le.1 (subBd (f a) x')
    have h₂ := abs_le.1 (subBd a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup: ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine leLePosLeAddEq dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (evalBd _ _).trans (relLeAddLe2 ..)) (fun _ _ => (relLeAddLe2 ..).trans (evalBd _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine leLePosLeAddEq dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (evalBd _ _).trans (relLeAddLe2 ..)) (fun _ _ => (relLeAddLe2 ..).trans (evalBd _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono:Monotone f := OrderHomClass.mono (⟨f, hsup⟩:SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => aEqB3 (mono.map_inf_le a b) ?_⟩, ext, hvalAux⟩
  have h := val_sup_add_val_inf (f a) (f b)
  rw [← hsup, hvalAux, hvalAux, hvalAux] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [hvalAux (a ⊓ b), val_sup_add_val_inf a b]
end Lattice
variable {R:Type} [CommRing R] {N N':FMS.{u} R}
/-- 线性组合，将rank化为和 -/
theorem comapEqSub2 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (B:N.Sub κ) :
    rank (B.comap t:N.Sub ι) = rank (⊤ : N.Sub ι)+rank B-rank ((⊤ : N.Sub ι).map t ⊔ B:N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [relEqSub le_sup_right, relEqSub le_top] at e
  linarith
/-- 选取χ满足SubAppH -/
theorem app31 {P: ∀ (ι:Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (rel11: ∀ {ι} [Fintype ι] {A A'}, P ι A A' → rank A' = rank A) (top: ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup: ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense: ∀ ι [Fintype ι] (A:N.Sub ι), A ∈ isAlgIsRing {B | ∃ B', P ι B B'}) :
    ∃ χ:N.toSMS.Hom N'.toSMS, SubAppH χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι:Type) [Fintype ι] =>
    exLatHom (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) rel11 sup (dense ι)
  replace hlg: ∀ ι [Fintype ι] (A:N.Sub ι), rank (f ι A) = rank A := hlg
  have evalBd: ∀ ι [Fintype ι] (A B:N.Sub ι), rkDist (f ι A) (f ι B) ≤ rkDist A B := fun ι _ =>
    subBd4 (OrderHomClass.mono (f ι)) (hlg ι)
  have hmapAux: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine leLePosLeAddEq (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (evalBd κ (A.map t) (B.map t)).trans (subBd7 t A B)
    · exact (subBd7 t (f ι A) (f ι B)).trans (evalBd ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop: ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot: ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CRL.aEqBot ((hlg ι ⊥).trans FMS.rank_bot).le
  have hcomap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (B:N.Sub κ),
      f ι (B.comap t) = (f κ B).comap t := fun {ι κ} _ _ t B => by
    refine aEqB4 (Sub.comapSmIff.1 ?_) (le_of_eq ?_)
    · rw [← hmapAux]
      exact OrderHomClass.mono (f κ) (Sub.comapLeB t B)
    · have e:f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← hmapAux]
        exact SupHomClass.map_sup (f κ) _ B
      rw [comapEqSub2, ← e, ← htop, hlg, hlg, hlg, hlg, comapEqSub2]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, hmapAux, hcomap⟩, hlg, ext⟩
end APF.BasisProd
end
end

/- P.M88240 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- BaseChange含app及hSubGt -/
structure FMS.BaseChange {K K':Type} [Field K] [Field K'] [Algebra K K'] (M:FMS.{u} K) (N:FMS.{u} K') where
  app: ∀ (ι:Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  hSubGt: ∀ ι [Fintype ι] A, FMS.rank (app ι A) = FMS.rank A
  kroneckerMapApplyOneApplyEq: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  hAppE: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap K K'))
  reg: ∀ (F:IntermediateField K K') {n:Type} [Fintype n] [DecidableEq n] (b:Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι F) (A:M.Sub ι),
    Fintype.card n*FMS.rank (M := N) ((app ι A).map (t.map F.val)) = FMS.rank (M := M)
      ((SMS.Sub.pi fun _:n => A).map
        (Matrix.of fun (k:κ × n) (i:ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense: ∀ ι [Fintype ι] (B:N.Sub ι), ∀ ε > 0, ∃ (κ:Type) (_:Fintype κ) (A:M.Sub κ) (t:Matrix ι κ K'),
    RLat.rkDist B ((app κ A).map t) < ε
/-- 选取N满足Nonempty -/
theorem FMS.exBaseChange {K K':Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M:FMS.{u} K): ∃ N:FMS.{u} K', Nonempty (FMS.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (BasisProd.smsReal K' M).exSubmSys2
  have fin:N.rel (⊤ : N.toSMS.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.appEqTop, ← φ.appEqBot, rel]
    exact BasisProd.relNe _ _
  obtain ⟨N, rfl⟩: ∃ N':FMS.{u} K', N'.toCMS = N := ⟨⟨N, fin⟩, rfl⟩
  have hApp2: ∀ ι [Fintype ι] S, rank (M := N) (φ.app ι S) = ((BasisProd.smsReal K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.appEqBot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (BasisProd.bddHomSub4 K' M ι)
      hSubGt ι _ A := (hApp2 ι _).trans (BasisProd.rel50 A)
      kroneckerMapApplyOneApplyEq t A := (congrArg _ (BasisProd.algMap119 t A)).trans (φ.app_map _ _)
      hAppE t A := (congrArg _ (BasisProd.comapSm39 t A)).trans (φ.app_comap _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.app_map, hApp2]
    exact BasisProd.card51 b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := BasisProd.sE24 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map, RLat.rel2, ← rel4, ← rel4,
      ← ENNReal.toReal_add (relNe _ _) (relNe _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS
namespace FMS.BaseChange
variable {K K':Type} [Field K] [Field K'] [Algebra K K'] {M M':FMS.{u} K} {N N':FMS.{u} K'}
  (B:BaseChange M N) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 把B.app化为直和 -/
theorem app9 (A:M.Sub ι) (C:M.Sub κ):B.app _ (A.directSum C) = (B.app ι A).directSum (B.app κ C) := by
  rw [SMS.Sub.dirEqComap, SMS.Sub.dirEqComap, InfHomClass.map_inf, B.hAppE, B.hAppE, mulLin2, mulLin2]
/-- 化简证app与pi换序 -/
theorem appEqSub {J:Type} [Fintype J] (A:J → M.Sub ι) :
    B.app _ (SMS.Sub.pi A) = SMS.Sub.pi fun j => B.app ι (A j) := by
  simp only [SMS.Sub.subEqUniv, map_finset_inf, Function.comp_def, B.hAppE, mulLin2]
variable [Algebra.IsAlgebraic K K']
/-- 按定义，将rank化为秩 -/
private theorem smsSub22 (B':BaseChange M' N') (A:M.Sub ι) (A':M'.Sub ι) (t:Matrix κ ι K')
    (h: ∀ (F:IntermediateField K K') (n:ℕ) (b:Module.Basis (Fin n) K F) (s:Matrix κ ι F),
      rank (M := M) ((SMS.Sub.pi fun _:Fin n => A).map (BasisProd.mat179 b s)) =
        rank (M := M') ((SMS.Sub.pi fun _:Fin n => A').map (BasisProd.mat179 b s))) :
    rank (M := N) ((B.app ι A).map t) = rank (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisProd.algEqZero2 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (BasisProd.cardPos b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
/-- 按定义，将rank化为秩 -/
theorem smsSub19 (B':BaseChange M' N') {T:Type} (U:T → M.Sub Unit) (U':T → M'.Sub Unit)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (t:Matrix ρ κ K) (a:κ → T),
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun r => t r i) (U (a i))) =
      rank (M := M') (⨆ i, SMS.Sub.colImage (fun r => t r i) (U' (a i))))
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (t:Matrix ρ κ K') (a:κ → T) :
    rank (M := N) (⨆ i, SMS.Sub.colImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N') (⨆ i, SMS.Sub.colImage (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [sms2, sms2, ← B.appEqSub, ← B'.appEqSub]
  refine B.smsSub22 B' _ _ _ fun F n b s => ?_
  have e:s = Matrix.of fun k (p:Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, BasisProd.sub38, BasisProd.sub38]
  exact h _ fun p:κ × Fin n => a p.1
/-- 比较rank第2个输入 -/
theorem congr {T:Type} (U U':T → M.Sub Unit)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (t:Matrix ρ κ K) (a:κ → T),
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun r => t r i) (U (a i))) =
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun r => t r i) (U' (a i))))
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (t:Matrix ρ κ K') (a:κ → T) :
    rank (M := N) (⨆ i, SMS.Sub.colImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N) (⨆ i, SMS.Sub.colImage (fun r => t r i) (B.app Unit (U' (a i)))) := B.smsSub19 B U U' h t a
/-- 化简证使χ.app与B'.app相等 -/
theorem app46 (B':BaseChange M' N') (ψ:M.toSMS.Hom M'.toSMS) (hψ:SubAppH ψ) :
    ∃! χ:N.toSMS.Hom N'.toSMS, SubAppH χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P: ∀ (ι:Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ:Type) (_:Fintype κ) (A:M.Sub κ) (t:Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense: ∀ ι [Fintype ι] (S:N.Sub ι), S ∈ RLat.isAlgIsRing {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have rel11: ∀ {ι} [Fintype ι] {T T'}, P ι T T' → rank T' = rank T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.smsSub22 B _ _ t fun F n b s => ?_
    rw [← ψ.appEqSub, ← ψ.app_map, hψ]
  have top: ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup: ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.directSum A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.app9, SMS.Sub.directSumSubmsId]
    · rw [ψ.app9, B'.app9, SMS.Sub.directSumSubmsId]
  have map: ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s:Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s*t, SMS.Sub.hIdL .., SMS.Sub.hIdL ..⟩
  obtain ⟨χ, hχ, ext⟩ := BasisProd.app31 rel11 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (SMS.Sub.matEqS _).symm, (SMS.Sub.matEqS _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine SMS.Hom.ext fun ι _ => RLat.leLePosLeAddEq (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.inrLeCard S T).le) (fun S T => (hχ.inrLeCard S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.app_map, e]
/-- 选取b实现app等式 -/
theorem subEqApp {G:Type} [Group G] (a:AppD G M) :
    ∃ b:AppD G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.app46 B (a.hom g) (a.coneStep g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (SMS.Hom.idA _) ⟨SubAppH.idA N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g*h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [SMS.Hom.app10, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end FMS.BaseChange
end APF
end
end

/- P.M21928 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
variable {R:Type} [CommRing R] {ι ι':Type}
open Classical in
/-- 按条件分段定义mat307 -/
def mat307 (κ:Type) (t:Matrix ι' ι R):Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0
section Module
variable {W:Type u} [AddCommGroup W] [Module R W] {κ:Type}
/-- 构造子模sm469 -/
def sm469:Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm
/-- 按定义证属于sm469 A的判据 -/
theorem smIff50 {A:Submodule R (ι → κ → W)} {x:ι × κ → W} :
    x ∈ sm469 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl
variable [Fintype ι] [Fintype κ]
/-- 逐点证fun与arAct换序 -/
theorem arMat3 (t:Matrix ι' ι R) (x:ι × κ → W) :
    (fun j k => arAct W (mat307 κ t) x (j, k)) = arAct (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [arEqSum, mat307, Fintype.sum_prod_type, Finset.sum_apply]
/-- 用外延性，把sm469化为逆像 -/
theorem sm145 (t:Matrix ι' ι R) (B:Submodule R (ι' → κ → W)) :
    sm469 (B.comap (arAct (κ → W) t)) = (sm469 B).comap (arAct W (mat307 κ t)) := by
  ext x
  rw [smIff50, Submodule.mem_comap, Submodule.mem_comap, smIff50, arMat3]
/-- 逐点，把sm469化为映射 -/
theorem sm170 (t:Matrix ι' ι R) (A:Submodule R (ι → κ → W)) :
    sm469 (A.map (arAct (κ → W) t)) = (sm469 A).map (arAct W (mat307 κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (arMat3 t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (arMat3 t x).symm⟩
end Module
namespace SMS
variable (M:SMS.{u} R) (κ:Type) [Fintype κ]
/-- 用bot_mem推出SmBotInfBotMem -/
theorem smGt54:SmBotInfBotMem R (κ → M.W) fun ι => {A | sm469 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, sm170]; exact M.map_mem _ hA
  aMemComap t _ hB := by
    rw [Set.mem_ofPred_eq, sm145]; exact M.comap_mem _ hB
/-- 给出点与超平面条件 -/
def exSubalgAlgIndep:SMS.{u} R := srMap (κ → M.W) (fun ι => {A | sm469 A ∈ M.D (ι × κ)}) (smGt54 M κ)
variable {M κ} [Fintype ι] [Fintype ι']
/-- 由A和B构造flat -/
def flat:(M.exSubalgAlgIndep κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨sm469 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(sm469 (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (sm469.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((sm469 (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((sm469 (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (sm469 (W := M.W)).le_iff_le
/-- 按定义证属于(flat A).1的判据 -/
theorem flatIffElim {A:(M.exSubalgAlgIndep κ).Sub ι} {x:ι × κ → M.W}:x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl
/-- 改写证属于flat.symm的判据 -/
theorem flatIff {B:M.Sub (ι × κ)} {x:ι → κ → M.W} :
    x ∈ (flat.symm B:(M.exSubalgAlgIndep κ).Sub ι).1 ↔ (fun p:ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, flatIffElim, flat.symm_apply_apply]
/-- 用外延性，把flat化为映射 -/
theorem flatmap (t:Matrix ι' ι R) (A:(M.exSubalgAlgIndep κ).Sub ι):flat (A.map t) = (flat A).map (mat307 κ t) :=
  Subtype.ext (sm170 (W := M.W) t A.1)
/-- 用外延性，把flat化为逆像 -/
theorem flat2 (t:Matrix ι' ι R) (B:(M.exSubalgAlgIndep κ).Sub ι') :
    flat (B.comap t) = (flat B).comap (mat307 κ t) := Subtype.ext (sm145 (W := M.W) t B.1)
/-- 由flat.symm构造sub116 -/
def sub116 (κ:Type) [Fintype κ] (A:M.Sub ι):(M.exSubalgAlgIndep κ).Sub ι := flat.symm (Sub.pi fun _:κ => A)
/-- 把flat化为Sub.pi -/
theorem flatEqSub (A:M.Sub ι):flat (sub116 κ A) = Sub.pi fun _:κ => A := flat.apply_symm_apply _
/-- 属于(sub116 κ A).1的判据 -/
theorem iffFlatIffSub {A:M.Sub ι} {x:ι → κ → M.W}:x ∈ (sub116 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  flatIff.trans Sub.smsIff
omit [Fintype κ] [Fintype ι'] in
/-- 逐点证fun与arAct换序 -/
theorem arAct107 (t:Matrix ι' ι R) (x:ι → κ → M.W) (k:κ) :
    (fun j => arAct (κ → M.W) t x j k) = arAct M.W t fun i => x i k := by
  funext j
  simp [arEqSum, Finset.sum_apply]
/-- 用外延性，把sub116化为逆像 -/
theorem comapSm64 (t:Matrix ι' ι R) (B:M.Sub ι'):sub116 κ (B.comap t) = (sub116 κ B).comap t :=
  Sub.ext fun x => iffFlatIffSub.trans <| Iff.symm <| iffFlatIffSub.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (arAct107 t x k))
/-- 逐点，把sub116化为映射 -/
theorem subEq4 (t:Matrix ι' ι R) (A:M.Sub ι):sub116 κ (A.map t) = (sub116 κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.specIffTop.1 (iffFlatIffSub.1 hy k)
    exact ⟨fun i k => x k i, iffFlatIffSub.2 hx,
      funext fun j => funext fun k => congrFun ((arAct107 t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact iffFlatIffSub.2 fun k => ⟨_, iffFlatIffSub.1 hx k, (arAct107 t x k).symm⟩
/-- 由toFun和B构造appFun -/
def appFun (M:SMS.{u} R) (κ:Type) [Fintype κ]:M.Hom (M.exSubalgAlgIndep κ) where
  app _ _ :=
    { toFun := sub116 κ
      map_sup' A B := by rw [sub116, Sub.sub10, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [sub116, Sub.subE8, OrderIso.map_inf]; rfl
      map_top' := by rw [sub116, Sub.subEqTop7, OrderIso.map_top]
      map_bot' := by rw [sub116, Sub.subEqBot10, OrderIso.map_bot] }
  app_map := subEq4
  app_comap := comapSm64
end SMS
namespace FMS
variable (M:FMS.{u} R) (κ:Type) [Fintype κ]
open SMS
/-- 改写验证SMSMap2 -/
theorem relGt6:SMSMap2 (M.toSMS.exSubalgAlgIndep κ) fun A B => M.rel (flat A) (flat B) where
  relEqZero h := M.rel_eq_zero_of_le (flat.monotone h)
  hRelE A B := by rw [OrderIso.map_inf, M.rel_inf]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flatmap, flat2, M.rel_map]
/-- 构造StrictMap2所需见证 -/
theorem relGt10 :
    StrictMap2 (MSys.srMap (M.toSMS.exSubalgAlgIndep κ) (fun A B => M.rel (flat A) (flat B)) (relGt6 M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := relNe _ _
/-- 给出点与超平面条件 -/
def exSubalgAlgIndep:FMS.{u} R :=
  FMS.srMap (MSys.srMap (M.toSMS.exSubalgAlgIndep κ) (fun A B => M.rel (flat A) (flat B)) (relGt6 M κ)) (relGt10 M κ)
variable {M κ} [Fintype ι]
/-- 将rank化为秩 -/
theorem flatRel (A:(M.toSMS.exSubalgAlgIndep κ).Sub ι):rank (M := M.exSubalgAlgIndep κ) A = rank (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, rank]
end FMS
end APF
end
end

/- P.M90736 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {I:Type} {M:I → SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用下确界定义sub87 -/
def sub87 (S: ∀ i, (M i).Sub ι):Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
/-- 用量化式刻画x∈sub87 S -/
theorem inlIff4 {S: ∀ i, (M i).Sub ι} {x}:x ∈ sub87 S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
/-- 定义点与超平面中的Sub -/
def submSysProdSubms (S: ∀ i, (M i).Sub ι):(SMS.prodSubms M).Sub ι := ⟨sub87 S, S, fun _ => inlIff4⟩
omit [Fintype ι] in
/-- 用量化式刻画x -/
theorem iffInlIffSubmSys {S: ∀ i, (M i).Sub ι} {x}:x ∈ (submSysProdSubms S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := inlIff4
end SMS
namespace FMS.UFProd
variable {R:Type} [CommRing R] {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{u} R} {N:FMS.{u} R}
  (U:UFProd 𝒰 M N) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由toFun构造bddHomSub2 -/
def bddHomSub2 (ι:Type) [Fintype ι]:BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.idlInc
  map_sup' := U.idealInc
  map_inf' := U.idealInc2
  map_top' := U.idealIncEqTop
  map_bot' := U.clsEqBot
/-- 逐点，将U.idlInc化为下确界 -/
theorem idealInc15 {J:Type} [Fintype J] (S:J → ∀ i, (M i).Sub ι) :
    U.idlInc (fun i => ⨅ j, S j i) = ⨅ j, U.idlInc (S j) := by
  have e:(fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.bddHomSub2 ι) _ S
/-- 逐点，将U.idlInc化为上确界 -/
theorem idealInc16 {J:Type} [Fintype J] (S:J → ∀ i, (M i).Sub ι) :
    U.idlInc (fun i => ⨆ j, S j i) = ⨆ j, U.idlInc (S j) := by
  have e:(fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.bddHomSub2 ι) _ S
/-- 由cls和surj构造sub110 -/
def sub110 {C:ℝ} (hC: ∀ i, (M i).mass ≤ C):CRL.UFProd 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.bddHomSub2 Unit).toLatticeHom
  surj := U.surjComap
  hClsEqTendstoGt := U.idealInc3
  bdd := ⟨C, .of_forall hC⟩
end FMS.UFProd
end APF
end
end

/- P.M24769 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι:Type} [Fintype ι]
/-- 改写证证rel对并次可加 -/
theorem relBd9 (A A' B B':M.toSMS.Sub ι):M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A'+M.rel B B' := by
  refine (M.relBd2 _ (A' ⊔ B) _).trans (add_le_add (M.relLeReal _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.relLeReal _ _ _
/-- 改写证证rel对交次可加 -/
theorem relBd15 (A A' B B':M.toSMS.Sub ι):M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A'+M.rel B B' := by
  refine (M.relBd2 _ (A' ⊓ B) _).trans (add_le_add (M.relBd7 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.relBd7 _ _ _
/-- 推出M.rel A B≤M.rel A' B' -/
theorem relBd11 {A A' B B':M.toSMS.Sub ι} (hA:A ≤ A') (hB:B' ≤ B):M.rel A B ≤ M.rel A' B' :=
  (M.relBd3 hA B).trans (M.relBd A' hB)
/-- 用和控制M.rel X P' -/
theorem relBd48 {P P' Q X:M.toSMS.Sub ι} (hX:X ≤ P ⊔ Q) (hP:P' ≤ P) :
    M.rel X P' ≤ M.rel P P'+M.rel ((X ⊔ P') ⊓ Q) P' := by
  have hZImpl:X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.relBd3 le_sup_left P').trans
    ((M.relBd2 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf]
    exact (M.relBd3 hZImpl _).trans (M.relLeReal _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel7, inf_comm]
/-- 选取u控制s -/
theorem sLeRel {P:ℝ → M.toSMS.Sub ι} (hP:Antitone P) {s t:ℝ} (hst:s < t)
    (hfin:M.rel (P s) (P t) ≠ ∞) {ε:ℝ≥0∞} (hε:0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p:ℕ → ℝ := fun n => t-(t-s)/(n+1) with hp
  have hmono:StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0:p 0 = s := by simp [hp]
  have hs: ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht: ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum: ∀ n:ℕ, n*ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.relBd _ (hP (ht n))))
/-- 要求高斯模型中极限为零 -/
def SuccH {α:Type} (l:Filter α) (A B:α → M.toSMS.Sub ι):Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)
namespace SuccH
variable {M} {α:Type} {l:Filter α} {A A' B B' C:α → M.toSMS.Sub ι}
/-- 高斯模型中有M.SuccH l A B -/
theorem tendstoLeLe {f:α → ℝ≥0∞} (hf:Tendsto f l (𝓝 0)) (h: ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.SuccH l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h
/-- 由单调性得M.SuccH l A B -/
theorem lam2 (h: ∀ᶠ x in l, A x ≤ B x):M.SuccH l A B :=
  tendstoLeLe tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le hx).le)
/-- 化简得M.SuccH l A C -/
theorem trans (h:M.SuccH l A B) (h':M.SuccH l B C):M.SuccH l A C :=
  tendstoLeLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBd2 _ _ _)
/-- 高斯模型中有M.SuccH l A B -/
theorem mono (h:M.SuccH l A' B') (hA: ∀ᶠ x in l, A x ≤ A' x) (hB: ∀ᶠ x in l, B' x ≤ B x):M.SuccH l A B :=
  ((lam2 hA).trans h).trans (lam2 hB)
/-- 化简证M.SuccH对并的封闭性 -/
theorem smEqTop (h:M.SuccH l A A') (h':M.SuccH l B B'):M.SuccH l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  tendstoLeLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBd9 _ _ _ _)
/-- 化简证M.SuccH对交的封闭性 -/
theorem degLeN (h:M.SuccH l A A') (h':M.SuccH l B B'):M.SuccH l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  tendstoLeLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBd15 _ _ _ _)
/-- 化简传递M.SuccH条件 -/
theorem degBd (h:M.SuccH l A C) (h':M.SuccH l B C):M.SuccH l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.smEqTop h'
/-- 化简证M.SuccH对交的封闭性 -/
theorem infIdemGt (h:M.SuccH l A B) (h':M.SuccH l A C):M.SuccH l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.degLeN h'
/-- 取上确界保持M.SuccH -/
theorem supGt {J:Type*} {s:Finset J} {F:J → α → M.toSMS.Sub ι} (h: ∀ j ∈ s, M.SuccH l (F j) C) :
    M.SuccH l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lam2 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).degBd (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
/-- 取下确界保持M.SuccH -/
theorem infGt {J:Type*} {s:Finset J} {F:J → α → M.toSMS.Sub ι} (h: ∀ j ∈ s, M.SuccH l A (F j)) :
    M.SuccH l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lam2 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).infIdemGt (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
/-- 高斯模型中有M.rel X Y=0 -/
theorem relIff2 [l.NeBot] {X Y:M.toSMS.Sub ι} (h:M.SuccH l (fun _ => X) fun _ => Y):M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end SuccH
end MSys
namespace CMS
variable {R:Type} [CommRing R] (M:CMS.{u} R) {ι:Type} [Fintype ι] {A B:M.toSMS.Sub ι}
/-- 高斯模型中有A≤B -/
theorem aLeB3 (h: ∀ ε > (0:ℝ≥0∞), M.rel A B ≤ ε):A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))
/-- 高斯模型中有A≤B -/
theorem eLeDeg {α:Type} {l:Filter α} [l.NeBot] (h:M.toMSys.SuccH l (fun _ => A) fun _ => B):A ≤ B :=
  M.strict h.relIff2
end CMS
end APF
end
end

/- P.M33884 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R:Type} [CommRing R] {M:MSys.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 双向比较得⨅ n,f n=⨅ n,g n -/
theorem leLeInfEq {f g:ℕ → ℝ≥0∞} (hf:Antitone f) (hg:Antitone g) (q:ℕ)
    (h: ∀ n, q ≤ n → f n = g n): ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))
variable (M) in
/-- 用上确界定义lengthA -/
def lengthA (A B:ℕ → M.toSMS.Sub ι):ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)
variable {A B C:ℕ → M.toSMS.Sub ι}
/-- 高斯模型中有lengthA M A B=0 -/
theorem valEqZero527 (h: ∀ q, ∃ q', A q' ≤ B q):lengthA M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_eq_zero_of_le hq).le)
/-- 推出lengthA M A B=lengthA M A' B' -/
theorem keyBdEq {A' B':ℕ → M.toSMS.Sub κ} (hA:Antitone A) (hA':Antitone A')
    (h: ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)):lengthA M A B = lengthA M A' B' :=
  iSup_congr fun q => leLeInfEq (fun _ _ h => M.relBd3 (hA h) _)
    (fun _ _ h => M.relBd3 (hA' h) _) q (h q)
/-- 用和控制lengthA -/
theorem addBd346 (A B C:ℕ → M.toSMS.Sub ι):lengthA M A C ≤ lengthA M A B+lengthA M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.relBd2 _ _ _)
/-- 双向比较，将lengthA化为和 -/
theorem add181 (hA:Antitone A) (hB:Antitone B) (hC:Antitone C) (hCB: ∀ q, C q ≤ B q)
    (hBA: ∀ q, B q ≤ A q):lengthA M A C = lengthA M A B+lengthA M B C := by
  refine le_antisymm (addBd346 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.relBd _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.relBd _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq:q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.relBd3 (hA (le_max_right q n)) _))
  rw [← M.relE (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q):C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf]
  exact add_le_add (M.relBd3 le_sup_left _)
    (M.relBd3 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)
variable {P:ℕ → M.toSMS.Sub Unit} (hP:Antitone P)
/-- 用rel3推出SMSMap2 -/
theorem towGt:SMSMap2 (liEqInl hP) fun S T => lengthA M (tow hP S) (tow hP T) where
  relEqZero h := valEqZero527 fun q => ⟨q, towBd hP h q⟩
  hRelE S T := keyBdEq (towA hP S).anti (towA hP S).anti fun q q' h => by
    rw [tow3]
    exact M.rel3 (by rw [← inf_assoc, inf_eq_left.2 ((towA hP S).anti h)])
  rel_add {_ _ S T U} h h' := add181 (towA hP S).anti (towA hP T).anti (towA hP U).anti
    (towBd hP h) (towBd hP h')
  rel_map t S T := keyBdEq (towA hP _).anti (towA hP S).anti fun q q' h => by
    rw [tow4, tow2, sup_comm, M.rel9 ((towA hP T).anti h), M.rel6]
variable (M P) in
/-- InlH含N及lim -/
structure InlH where
  N:CMS.{u} R
  lim: ∀ {ι:Type} [Fintype ι], (ℕ → M.toSMS.Sub ι) → N.toSMS.Sub ι
  rel: ∀ {ι} [Fintype ι] {A B:ℕ → M.toSMS.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = lengthA M A fun q => B q ⊔ (P q).pow ι
  bot: ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSMS.Sub ι)) = ⊥
  sup: ∀ {ι} [Fintype ι] {A B:ℕ → M.toSMS.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A:ℕ → M.toSMS.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf: ∀ {ι} [Fintype ι] {A B:ℕ → M.toSMS.Sub ι}, SubTow P A → SubTow P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {B:ℕ → M.toSMS.Sub κ}, SubTow P B →
    lim (fun q => (B q).comap t) = (lim B).comap t
open Classical in
/-- 按条件分段定义mk' -/
def mk' (A:ℕ → M.toSMS.Sub ι):(liEqInl hP).Sub ι := if h:Antitone A then mk hP A h else ⊥
/-- 改写得(mk' hP A).1=sm217 P A -/
theorem isLocizationEqAeval (hA:Antitone A):(mk' hP A).1 = sm217 P A := by rw [mk', dite_eq_left hA]; rfl
include hP in
/-- 用外延性证InlH M P非空 -/
theorem idealBd2:Nonempty (InlH M P) := by
  obtain ⟨N, φ, hφ⟩ := (MSys.srMap _ _ (towGt hP)).algIndepLeCard
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (keyBdEq (towA hP _).anti hA fun q q' h => ?_)
    rw [towE hP (isLocizationEqAeval hP hA).symm, towE hP (isLocizationEqAeval hP hB).symm, sup_comm,
      M.rel9 ((spanBd2 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.appEqBot]
    exact congrArg _ (Subtype.ext ((isLocizationEqAeval hP antitone_const).trans (smEqBot P)))
  · intro ι _ A B hA hB
    rw [← φ.appE3]
    refine congrArg _ (Subtype.ext ?_)
    rw [subMatEq2, isLocizationEqAeval hP hA, isLocizationEqAeval hP hB, ← smId72]
    exact isLocizationEqAeval hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.app_map]
    refine congrArg _ (Subtype.ext ?_)
    rw [arAct14, isLocizationEqAeval hP hA, isLocizationEqAeval hP fun _ _ h => monoE t (hA h), smId63]
  · intro ι _ A B hA hB
    rw [← φ.appE]
    refine congrArg _ (Subtype.ext ?_)
    rw [subMatEq, isLocizationEqAeval hP hA.anti, isLocizationEqAeval hP hB.anti, isLocizationEqAeval hP (hA.degLeN hB).anti, sm62 hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.app_comap]
    refine congrArg _ (Subtype.ext ?_)
    rw [comapEqComap, isLocizationEqAeval hP hB.anti, isLocizationEqAeval hP (hB.comapSm t).anti, sm56 t hB]
namespace InlH
variable (r:InlH M P)
/-- 改写得r.lim A≤r.lim B -/
theorem limBd (hA:Antitone A) (hB:Antitone B)
    (h: ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)):r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')
/-- 高斯模型中极限为零 -/
theorem tendstoGtRel5 (hA:Antitone A) (hB:Antitone B) (h:r.lim A ≤ r.lim B) (q:ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀: ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.relBd3 (hA h) _
/-- 比较lim在A和B处 -/
theorem limBd2 (hA:Antitone A) (hB:Antitone B) (h: ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (valEqZero527 h))
/-- 比较lim在A和B处 -/
theorem mono (hA:Antitone A) (hB:Antitone B) (h: ∀ q, A q ≤ B q):r.lim A ≤ r.lim B :=
  r.limBd2 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩
/-- 双向比较得r.lim A=r.lim B -/
theorem lim9 (hA:Antitone A) (hB:Antitone B) (n:ℕ) (h: ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.limBd2 hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.limBd2 hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)
include hP in
/-- 双向比较，将lim值化为r.lim A -/
theorem limE3 (hA:Antitone A):r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.limBd2 (supLeSupBdGt hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (supLeSupBdGt hP hA).anti fun _ => le_sup_left)
end InlH
end APF.DepCondL
end
end

/- P.M64032 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace EEqEqZero
variable {R:Type} [CommRing R] {M:CMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 改写估计和的上界 -/
theorem relBd4 (A B C:M.toSMS.Sub ι) :
    M.rel A C+M.rel C A ≤ M.rel A B+M.rel B A+(M.rel B C+M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.relBd2 A B C) (M.relBd2 C B A)
/-- 双向比较得A=B -/
theorem aEqB5 {A B:M.toSMS.Sub ι} (h:M.rel A B+M.rel B A = 0):A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)
/-- 为M.toSMS.Sub给出EMetricSpace -/
scoped instance instEMetricSpaceSub:EMetricSpace (M.toSMS.Sub ι) where
  edist A B := M.rel A B+M.rel B A
  edist_self A := by rw [M.relEqZero2, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := relBd4
  eq_of_edist_eq_zero := aEqB5
/-- 推出edist A B=M.rel A B+M.rel B A -/
theorem edistEqRel (A B:M.toSMS.Sub ι):edist A B = M.rel A B+M.rel B A := rfl
/-- 推出M.rel A B≤edist A B -/
theorem relLeEdist (A B:M.toSMS.Sub ι):M.rel A B ≤ edist A B := le_self_add
/-- 推出M.rel A B≤edist B A -/
theorem relLeEdist2 (A B:M.toSMS.Sub ι):M.rel A B ≤ edist B A := le_add_self
/-- 由单调性证极限为零 -/
theorem filterIff {α:Type*} {l:Filter α} {A:α → M.toSMS.Sub ι} {B:M.toSMS.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B+M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edistEqRel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁
/-- 化简证环化简证函数连续 -/
theorem contGtRel:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1+(M.rel q.1 q.2+M.rel q.2 p.2) :=
        (M.relBd2 _ q.1 _).trans (add_le_add le_rfl (M.relBd2 _ _ _))
    _ ≤ edist p q+(M.rel q.1 q.2+edist p q) :=
        (add_le_add) ((relLeEdist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((relLeEdist2 _ _).trans (le_max_right _ _)))
    _ = _ := by ring
/-- 改写证f连续 -/
theorem cont21 {f:M.toSMS.Sub ι → M.toSMS.Sub κ} (h: ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)
/-- 改写证函数连续 -/
theorem contGt6 {μ:Type} [Fintype μ] {f:M.toSMS.Sub ι → M.toSMS.Sub κ → M.toSMS.Sub μ}
    (h: ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A'+M.rel B B') :
    Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))
/-- 高斯模型中映射连续 -/
theorem contSubmSys (t:Matrix κ ι R):Continuous (SMS.Sub.map (M := M.toSMS) t) :=
  cont21 (M.relBd5 t)
/-- 高斯模型中逆像连续 -/
theorem contSubmSys2 (t:Matrix κ ι R):Continuous (SMS.Sub.comap (M := M.toSMS) t) :=
  cont21 (M.relBd8 t)
/-- 高斯模型中函数连续 -/
theorem contGt10:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => p.1 ⊓ p.2 :=
  contGt6 M.relBd15
/-- 高斯模型中函数连续 -/
theorem contGt9:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => p.1 ⊔ p.2 :=
  contGt6 M.relBd9
/-- 高斯模型中函数连续 -/
theorem contGtSubmodules:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub κ => p.1.directSum p.2 :=
  contGt6 fun A A' B B' => (M.rel13 A A' B B').le
section Tendsto
variable {α:Type*} {l:Filter α} {A A':α → M.toSMS.Sub ι} {S S':M.toSMS.Sub ι} {B:α → M.toSMS.Sub κ}
  {T:M.toSMS.Sub κ}
/-- 验证tendstoGtRel -/
theorem tendstoGtRel (h:Tendsto A l (𝓝 S)) (h':Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (contGtRel.tendsto (S, S')).comp (h.prodMk_nhds h')
/-- 验证tendstoGt4 -/
theorem tendstoGt4 (t:Matrix κ ι R) (h:Tendsto A l (𝓝 S)):Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((contSubmSys t).tendsto S).comp h
/-- 验证tendstoGtSm -/
theorem tendstoGtSm (t:Matrix κ ι R) (h:Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap t) l (𝓝 (T.comap t)) := ((contSubmSys2 t).tendsto T).comp h
/-- 由comp_def推得tendstoGt2 -/
theorem tendstoGt2 (h:Tendsto A l (𝓝 S)) (h':Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (contGt10.tendsto (S, S')).comp (h.prodMk_nhds h')
/-- 化简核对Tendsto条件 -/
theorem tendstoGtSubmodules (h:Tendsto A l (𝓝 S)) (h':Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).directSum (B x)) l (𝓝 (S.directSum T)) := by
  simpa only [Function.comp_def] using (contGtSubmodules.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto
/-- 用外延性证条件集闭 -/
theorem clBd:IsClosed {p:M.toSMS.Sub ι × M.toSMS.Sub ι | p.1 ≤ p.2} := by
  have h:{p:M.toSMS.Sub ι × M.toSMS.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [h]
  exact isClosed_eq contGtRel continuous_const
/-- 逐分支定义sub176 -/
private def sub176 (u:ℕ → M.toSMS.Sub ι) (n:ℕ):ℕ → M.toSMS.Sub ι
  | 0 => u n
  | k+1 => sub176 u n k ⊔ u (k+1+n)
/-- 分情形得u (k+n)≤sub176 u n k -/
private theorem addBd574 (u:ℕ → M.toSMS.Sub ι) (n k:ℕ):u (k+n) ≤ sub176 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right
/-- 高斯模型中sub176 u n单调 -/
private theorem monotone76 (u:ℕ → M.toSMS.Sub ι) (n:ℕ):Monotone (sub176 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left
/-- 对k归纳比较sub176的取值 -/
private theorem addBd688 (u:ℕ → M.toSMS.Sub ι) (n k:ℕ):sub176 u (n+1) k ≤ sub176 u n (k+1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [sub176, add_comm])).trans (addBd574 u n (0+1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega
/-- 归纳时用和式控制M.rel -/
private theorem relLeRange (u:ℕ → M.toSMS.Sub ι) (n k:ℕ) :
    M.rel (sub176 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j+n+1)) (u (j+n)) := by
  induction k with
  | zero => exact (M.relEqZero2 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.relBd2 _ (sub176 u n k) _).trans (add_le_add ?_ ih)
    rw [sub176, M.rel7, Nat.add_right_comm]
    exact M.relBd _ (addBd574 u n k)
/-- 选取函数D满足Antitone -/
private theorem subLeRel4 (u:ℕ → M.toSMS.Sub ι) (h: ∑' j, M.rel (u (j+1)) (u j) ≠ ∞) :
    ∃ D:ℕ → M.toSMS.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j+n+1)) (u (j+n)) := by
  have hb: ∀ n k, M.rel (sub176 u n k) (u n) ≤ ∑' j, M.rel (u (j+n+1)) (u (j+n)) := fun n k =>
    (relLeRange u n k).trans (sum_le_tsum _)
  have hfin: ∀ n, ∑' j, M.rel (u (j+n+1)) (u (j+n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j+1)) (u j))
  choose D hD hlim using fun n => M.complete.up (sub176 u n) (monotone76 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle: ∀ n X c, (∀ k, M.rel (sub176 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (sub176 u n k)+c) ?_ fun k =>
      (M.relBd2 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.relBd3 (addBd688 u n k) _).trans (hD n (k+1)).le
/-- 推出∃E,Tendsto u atTop (𝓝 E) -/
theorem exTendstoTop (u:ℕ → M.toSMS.Sub ι) (h: ∑' j, edist (u j) (u (j+1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h': ∑' j, M.rel (u (j+1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (tsum_le_tsum fun j => relLeEdist2 _ _)
  obtain ⟨D, hanti, hD⟩ := subLeRel4 u h'
  have hValEqOne:Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have hbdAux: ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j+1)) (u j) + ∑' j, edist (u j) (u (j+1)) := fun n => by
    refine (M.relBd2 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.relBd _ (hD n).1).trans ((relLeEdist _ _).trans
      ((edist_le_range_sum_edist u n).trans (sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hbdAux))
  refine ⟨E, filterIff.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hValEqOne) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.relBd3 (hD n).1 _) (M.relBd3 (M.strict (hE n)) _)
/-- 为M.toSMS.Sub给出CompleteSpace -/
scoped instance instCompleteSpaceSub:CompleteSpace (M.toSMS.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹^n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => exTendstoTop u ?_
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j => (hu j j (j+1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end EEqEqZero
end APF
end
end

/- P.M22381 -/
section
open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.FlatR.InfPre
/-- 取G作下确界 -/
theorem isGLBGtRel {L:Type*} [SemilatticeInf L] [OrderTop L] (rel:L → L → ℝ≥0∞)
    (mono: ∀ {A A'} B, A ≤ A' → rel A B ≤ rel A' B) (anti: ∀ A {B B'}, B ≤ B' → rel A B' ≤ rel A B)
    (add: ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B+rel B C) (strict: ∀ {A B}, rel A B = 0 → A ≤ B)
    (down: ∀ A:ℕ → L, Antitone A → (⨆ n, rel (A 0) (A n)) ≠ ∞ →
      ∃ G, (∀ n, rel G (A n) = 0) ∧ Tendsto (fun n => rel (A n) G) atTop (𝓝 0))
    (s:Set L) (B A₀:L) (h₀:A₀ ∈ s) (hB: ∀ A ∈ s, B ≤ A) (hfin:rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0:ℝ≥0∞), ∃ t:Finset L, (t:Set L) ⊆ s ∧ rel (t.inf id) G ≤ ε := by
  classical
  let f:{t:Finset L // (t:Set L) ⊆ s} → ℝ≥0∞ := fun t => rel (t.1.inf id) B
  have hNeA:Nonempty {t:Finset L // (t:Set L) ⊆ s} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨u, -, lim, hu⟩ := exists_seq_tendsto_sInf (Set.range_nonempty f) (OrderBot.bddBelow _)
  choose t ht using hu
  set m := sInf (Set.range f)
  have natAbsLeSubgroup: ∀ T:Finset L, (T:Set L) ⊆ s → m ≤ rel (T.inf id) B := fun T hT => sInf_le ⟨⟨T, hT⟩, rfl⟩
  have hMNeNeTopOfLeNeTop:m ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using natAbsLeSubgroup {A₀} (by simpa using h₀))
  let T:ℕ → Finset L := fun n => insert A₀ ((range (n+1)).biUnion fun k => (t k).1)
  have hT: ∀ n, (T n:Set L) ⊆ s := fun n A hA => by
    rcases mem_insert.1 (mem_coe.1 hA) with rfl | hA
    · exact h₀
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hA
      exact (t k).2 hk
  have low: ∀ T:Finset L, (T:Set L) ⊆ s → B ≤ T.inf id := fun T hT => Finset.le_inf fun A hA => hB A (hT hA)
  have hAntitoneEqInfMono:Antitone fun n => (T n).inf id := fun n n' h => inf_mono <| insert_subset_insert _ <|
    biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 (Nat.succ_le_succ h))
  have le_u: ∀ n, rel ((T n).inf id) B ≤ u n := fun n => (ht n) ▸ mono B (inf_mono fun A hA =>
    mem_insert_of_mem (mem_biUnion.2 ⟨n, self_mem_range_succ n, hA⟩))
  obtain ⟨G, hG, opTgt⟩ := down _ hAntitoneEqInfMono <| ne_top_of_le_ne_top hfin <| iSup_le fun n =>
    (le_self_add.trans (add (low _ (hT n)) (hAntitoneEqInfMono (Nat.zero_le n))).ge).trans
      (mono B (inf_le (f := id) (mem_insert_self _ _)))
  refine ⟨G, ⟨fun A hA => ?_, fun H hH => ?_⟩, fun ε hε => ?_⟩
  ·
    have sub: ∀ n, ((insert A (T n):Finset L):Set L) ⊆ s := fun n => by
      rw [coe_insert]; exact Set.insert_subset hA (hT n)
    have step: ∀ n, rel G A+m ≤ u n := fun n =>
      calc rel G A+m ≤ rel ((T n).inf id) (A ⊓ (T n).inf id)+rel (A ⊓ (T n).inf id) B :=
            (add_le_add) ((mono A (strict (hG n))).trans (anti _ inf_le_left)) (by simpa using natAbsLeSubgroup _ (sub n))
        _ = rel ((T n).inf id) B := (add (le_inf (hB A hA) (low _ (hT n))) inf_le_right).symm
        _ ≤ u n := le_u n
    have:rel G A+m ≤ 0+m := by simpa using ge_of_tendsto' lim step
    exact strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right hMNeNeTopOfLeNeTop).1 this))
  · exact strict (le_zero_iff.1 (ge_of_tendsto' opTgt fun n => mono G (Finset.le_inf fun A hA => hH (hT n hA))))
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 opTgt) ε hε).exists
    exact ⟨T n, hT n, hn⟩
variable (M:CMS.{0} ℚ) {ι:Type} [Fintype ι]
/-- 取G作下确界 -/
theorem isGLBGtSub (s:Set (M.toSMS.Sub ι)) (B A₀:M.toSMS.Sub ι) (h₀:A₀ ∈ s) (hB: ∀ A ∈ s, B ≤ A)
    (hfin:M.rel A₀ B ≠ ∞): ∃ G, IsGLB s G ∧ ∀ ε > (0:ℝ≥0∞), ∃ t:Finset (M.toSMS.Sub ι),
      (t:Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε :=
  isGLBGtRel M.rel (fun B h => M.relBd3 h B) M.relBd M.rel_add M.strict M.complete.down
    s B A₀ h₀ hB hfin
end APF.FlatR.InfPre
end
end

/- P.M81702 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open SMS SMS.Sub
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 对s归纳，将rank展开为求和 -/
theorem smsSub26 {J:Type} [Fintype J] (X:J → M.Sub ι) :
    rank (M := M) (SMS.Sub.pi X) = ∑ j, rank (X j) := by
  classical
  have key: ∀ s:Finset J, rank (M := M) (SMS.Sub.pi fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, rank (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, rankMapKer (selA R fun i => (i, j))]
      congr 2
      · refine aEqB fun y => ?_
        simp only [selIff, smsIff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk:k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine aEqB fun x => ?_
        simp only [iffIff, smsIff, comapSmIff2, subIff3]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk:k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0:(fun i => x (i, j)) = 0 := by simpa [hj, subIff3] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk:k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ
/-- 逐点证逆像保持秩 -/
theorem comapSel2 (e:κ ≃ ι) (X:M.Sub κ):rank (M := M) (X.comap (selA R e)) = rank X := by
  rw [rankMapKer (selA R e)]
  have h₁:(X.comap (selA R e)).map (selA R e) = X := aEqB fun y => by
    simp only [selIff, comapSmIff2]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂:X.comap (selA R e) ⊓ SMS.Sub.comap (selA R e) ⊥ = ⊥ := bot_unique fun x hx => subIff3.2 <| by
    have:x ∘ e = 0 := subIff3.1 (comapSmIff2.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, rank_bot, add_zero]
namespace AntiD
variable (C:M.AntiD)
/-- 用幂定义up -/
abbrev up (ι:Type) [Fintype ι] (j:Fin C.n):M.Sub ι := SMS.Sub.pow ι (C.c j.castSucc)
/-- 用幂定义low -/
abbrev low (ι:Type) [Fintype ι] (j:Fin C.n):M.Sub ι := SMS.Sub.pow ι (C.c j.succ)
/-- 推出C.low ι j≤C.up ι j -/
theorem lowBd8 (j:Fin C.n):C.low ι j ≤ C.up ι j := spanBd2 (C.anti j.castSucc_lt_succ.le)
/-- 用并定义oneLeVal -/
def oneLeVal (j:Fin C.n) (S:M.Sub ι):M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
/-- 推出C.low ι j≤C.oneLeVal j S -/
theorem lowBd4 (j:Fin C.n) (S:M.Sub ι):C.low ι j ≤ C.oneLeVal j S := le_sup_right
/-- 推出C.oneLeVal j S≤C.up ι j -/
theorem supLeInfLeRightLe (j:Fin C.n) (S:M.Sub ι):C.oneLeVal j S ≤ C.up ι j := sup_le inf_le_right (C.lowBd8 j)
/-- 比较oneLeVal在S和S'处 -/
theorem cellBd (j:Fin C.n) {S S':M.Sub ι} (h:S ≤ S'):C.oneLeVal j S ≤ C.oneLeVal j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
/-- 改写得C.oneLeVal j S=S -/
theorem sE28 {j:Fin C.n} {S:M.Sub ι} (h:C.low ι j ≤ S) (h':S ≤ C.up ι j):C.oneLeVal j S = S := by
  rw [oneLeVal, inf_eq_left.2 h', sup_eq_left.2 h]
/-- 将oneLeVal值化为C.oneLeVal j S -/
theorem sBdEq (j:Fin C.n) (S:M.Sub ι):C.oneLeVal j (C.oneLeVal j S) = C.oneLeVal j S :=
  C.sE28 (C.lowBd4 j S) (C.supLeInfLeRightLe j S)
/-- 改写得C.oneLeVal j S=C.up ι j -/
theorem infEqRightSupEqLeftEq {j:Fin C.n} {S:M.Sub ι} (h:C.up ι j ≤ S):C.oneLeVal j S = C.up ι j := by
  rw [oneLeVal, inf_eq_right.2 h, sup_eq_left.2 (C.lowBd8 j)]
/-- 推出C.oneLeVal j S=C.low ι j -/
theorem low14 {j:Fin C.n} {S:M.Sub ι} (h:S ≤ C.low ι j):C.oneLeVal j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
/-- 线性组合证rank保持减法 -/
theorem cellEqFIff (j:Fin C.n) (S:M.Sub ι) :
    rank (C.oneLeVal j S)-rank (C.low ι j) = rank (S ⊓ C.up ι j)-rank (S ⊓ C.low ι j) := by
  have := rankinf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.lowBd8 j)] at this
  rw [oneLeVal]; linarith
/-- 定义suppLeUniv -/
abbrev suppLeUniv:Type u := (SMS.Sub.pi fun j:Fin C.n => C.c j.castSucc).1
/-- 通过compLeft构造idlInc -/
def idlInc (ι:Type):(ι → C.suppLeUniv) →ₗ[R] (ι → C.grA.W) :=
  LinearMap.compLeft ((SMS.Sub.pi fun j:Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
/-- 由toFun构造detCol -/
def detCol (ι:Type) (j:Fin C.n):(ι → C.suppLeUniv) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [Fintype ι] in
/-- 逐点证C.idlInc ι为满射 -/
theorem surjComap:Function.Surjective (C.idlInc ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
/-- 推出C.detCol ι j x∈(C.up ι j).1 -/
theorem rangeIncMem (x:ι → C.suppLeUniv) (j:Fin C.n):C.detCol ι j x ∈ (C.up ι j).1 :=
  evalSm3.2 fun i => smsIff.1 (x i).2 j
/-- 推出∃x,∀j,C.detCol ι j x=y j -/
theorem rangeE (y:Fin C.n → ι → M.W) (hy: ∀ j, y j ∈ (C.up ι j).1): ∃ x, ∀ j, C.detCol ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, smsIff.2 fun j => evalSm3.1 (hy j) i⟩, fun _ => rfl⟩
/-- 用量化式刻画C.idlInc -/
theorem idealIffLow (x x':ι → C.suppLeUniv) :
    C.idlInc ι x = C.idlInc ι x' ↔ ∀ j, C.detCol ι j x-C.detCol ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, evalSm3]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact smsIff
omit [Fintype κ] in
/-- 逐项证idlInc与arAct换序 -/
theorem idealEqAct (t:Matrix κ ι R) (x:ι → C.suppLeUniv):C.idlInc κ (arAct C.suppLeUniv t x) = arAct C.grA.W t (C.idlInc ι x) := by
  funext k
  simp only [arEqSum]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
/-- 逐点证detCol与arAct换序 -/
theorem arAct90 (t:Matrix κ ι R) (j:Fin C.n) (x:ι → C.suppLeUniv) :
    C.detCol κ j (arAct C.suppLeUniv t x) = arAct M.W t (C.detCol ι j x) := by
  funext k
  simp [detCol, arEqSum]
/-- 用映射定义sm402 -/
def sm402 (S:Fin C.n → M.Sub ι):Submodule R (ι → C.grA.W) :=
  (⨅ j, (C.oneLeVal j (S j)).1.comap (C.detCol ι j)).map (C.idlInc ι)
/-- 化简证属于C.sm402 S的判据 -/
theorem idealIncIff2 (S:Fin C.n → M.Sub ι) (x:ι → C.suppLeUniv) :
    C.idlInc ι x ∈ C.sm402 S ↔ ∀ j, C.detCol ι j x ∈ (C.oneLeVal j (S j)).1 := by
  simp only [sm402, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.lowBd4 j (S j) ((C.idealIffLow x' x).1 e j))
/-- 由p和p构造comapNe -/
def comapNe (ι:Type):ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
/-- 用外延性求SMS.sm129的值 -/
theorem sms45 (S:Fin C.n → M.Sub ι):SMS.sm129 _ _ (C.sm402 S) =
    ((SMS.Sub.pi fun j => C.oneLeVal j (S j)).comap (selA R (C.comapNe ι))).1 := by
  ext x
  rw [comapSmIff2, smsIff]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.idealIncIff2 S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h: ∀ i, (fun k => x (i, k)) ∈ (SMS.Sub.pi fun j:Fin C.n => C.c j.castSucc).1 := fun i =>
      smsIff.2 fun j => evalSm3.1 (C.supLeInfLeRightLe j _ (hx j)) i
    exact ⟨h, (C.idealIncIff2 S fun i => ⟨_, h i⟩).2 hx⟩
/-- 改写得C.sm402 S∈C.grA.D ι -/
theorem smMem80 (S:Fin C.n → M.Sub ι):C.sm402 S ∈ C.grA.D ι := by
  change SMS.sm129 _ _ (C.sm402 S) ∈ M.D _
  rw [sms45]
  exact Subtype.property _
/-- 以C.sm402 S为首项构造framePre -/
def framePre (S:Fin C.n → M.Sub ι):C.grA.Sub ι := ⟨C.sm402 S, C.smMem80 S⟩
/-- 用量化式刻画C.idlInc -/
theorem frameIffMul {S:Fin C.n → M.Sub ι} {x:ι → C.suppLeUniv} :
    C.idlInc ι x ∈ (C.framePre S).1 ↔ ∀ j, C.detCol ι j x ∈ (C.oneLeVal j (S j)).1 := C.idealIncIff2 S x
/-- 按定义得A≤B -/
theorem aLeB21 {A B:C.grA.Sub ι} (h: ∀ x, C.idlInc ι x ∈ A.1 → C.idlInc ι x ∈ B.1):A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surjComap z
  exact h x hz
/-- 双向比较得A=B -/
theorem gId6 {A B:C.grA.Sub ι} (h: ∀ x, C.idlInc ι x ∈ A.1 ↔ C.idlInc ι x ∈ B.1):A = B :=
  le_antisymm (C.aLeB21 fun x => (h x).1) (C.aLeB21 fun x => (h x).2)
/-- 比较framePre在S和S'处 -/
theorem framePreBd {S S':Fin C.n → M.Sub ι} (h: ∀ j, C.oneLeVal j (S j) ≤ C.oneLeVal j (S' j)) :
    C.framePre S ≤ C.framePre S' := C.aLeB21 fun _ hx => C.frameIffMul.2 fun j => h j (C.frameIffMul.1 hx j)
/-- S换成S'不改变framePre -/
theorem framePre9 {S S':Fin C.n → M.Sub ι} (h: ∀ j, C.oneLeVal j (S j) = C.oneLeVal j (S' j)) :
    C.framePre S = C.framePre S' := le_antisymm (C.framePreBd fun j => (h j).le) (C.framePreBd fun j => (h j).ge)
/-- 将framePre值化为C.framePre S -/
theorem framePre7 (S:Fin C.n → M.Sub ι):C.framePre (fun j => C.oneLeVal j (S j)) = C.framePre S :=
  C.framePre9 fun j => C.sBdEq j _
/-- 推出C.framePre S=⊤ -/
theorem frameEqTop {S:Fin C.n → M.Sub ι} (h: ∀ j, C.up ι j ≤ S j):C.framePre S = ⊤ :=
  top_unique (C.aLeB21 fun x _ => C.frameIffMul.2 fun j => C.infEqRightSupEqLeftEq (h j) ▸ C.rangeIncMem x j)
/-- 化简得C.framePre S=⊥ -/
theorem frameEqBot {S:Fin C.n → M.Sub ι} (h: ∀ j, S j ≤ C.low ι j):C.framePre S = ⊥ :=
  bot_unique (C.aLeB21 fun x hx => subIff3.2 <| by
    rw [← (C.idlInc ι).map_zero, idealIffLow]
    intro j
    simpa [C.low14 (h j)] using C.frameIffMul.1 hx j)
/-- 把C.sub32化为C.framePre -/
theorem framePre2 (S:M.Sub ι):C.sub32 ι S = C.framePre fun _ => S := C.gId6 fun x => by
  have h := (C.smsIff2 ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [frameIffMul]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩
/-- 用外延性，将rank展开为求和 -/
theorem frameLow (S:Fin C.n → M.Sub ι) :
    rank (M := C.grA) (C.framePre S) = ∑ j, (rank (C.oneLeVal j (S j))-rank (C.low ι j)) := by
  have e: ∀ T:Fin C.n → M.Sub ι, (⟨SMS.sm129 _ _ (C.framePre T).1, (C.framePre T).2⟩:M.Sub (ι × Unit × Fin C.n)) =
      (SMS.Sub.pi fun j => C.oneLeVal j (T j)).comap (selA R (C.comapNe ι)) := fun T => Subtype.ext (C.sms45 T)
  rw [rank, ← C.frameEqBot (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨SMS.sm129 _ _ (C.framePre S).1, (C.framePre S).2⟩
    ⟨SMS.sm129 _ _ (C.framePre (C.low ι)).1, (C.framePre (C.low ι)).2⟩).toReal = _
  simp only [e, C.low14 le_rfl]
  rw [relEqSub (monotoneSetoid _ (subBd5 fun j => C.lowBd4 j _)), comapSel2, comapSel2,
    smsSub26, smsSub26, Finset.sum_sub_distrib]
/-- 由iffIff推得framePreE -/
theorem framePreE (S S':Fin C.n → M.Sub ι) :
    C.framePre S ⊓ C.framePre S' = C.framePre fun j => C.oneLeVal j (S j) ⊓ C.oneLeVal j (S' j) := C.gId6 fun x => by
  have e: ∀ j, C.oneLeVal j (C.oneLeVal j (S j) ⊓ C.oneLeVal j (S' j)) = C.oneLeVal j (S j) ⊓ C.oneLeVal j (S' j) := fun j =>
    C.sE28 (le_inf (C.lowBd4 _ _) (C.lowBd4 _ _)) (inf_le_left.trans (C.supLeInfLeRightLe _ _))
  simp only [iffIff, frameIffMul, e, forall_and]
/-- 由le_antisymm推得framePre5 -/
theorem framePre5 (S S':Fin C.n → M.Sub ι) :
    C.framePre S ⊔ C.framePre S' = C.framePre fun j => C.oneLeVal j (S j) ⊔ C.oneLeVal j (S' j) := by
  have e: ∀ j, C.oneLeVal j (C.oneLeVal j (S j) ⊔ C.oneLeVal j (S' j)) = C.oneLeVal j (S j) ⊔ C.oneLeVal j (S' j) := fun j =>
    C.sE28 ((C.lowBd4 _ _).trans le_sup_left) (sup_le (C.supLeInfLeRightLe _ _) (C.supLeInfLeRightLe _ _))
  refine le_antisymm (sup_le (C.framePreBd fun j => (e j).symm ▸ le_sup_left)
    (C.framePreBd fun j => (e j).symm ▸ le_sup_right)) (C.aLeB21 fun x hx => ?_)
  simp only [frameIffMul, e, addIff3] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.rangeE y fun j => C.supLeInfLeRightLe j _ (hy j)
  refine addIff3.2 ⟨C.idlInc ι y', C.frameIffMul.2 fun j => hy' j ▸ hy j, C.idlInc ι (x-y'), C.frameIffMul.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j
/-- 把映射化为C.framePre -/
theorem framePre6 (t:Matrix κ ι R) (S:Fin C.n → M.Sub ι) :
    (C.framePre S).map t = C.framePre fun j => (S j ⊓ C.up ι j).map t := by
  have e: ∀ j, C.oneLeVal j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [oneLeVal, inf_eq_left.2 ((monoE t inf_le_right).trans (arMemLe t _))]
  refine le_antisymm (comapSmIff.2 (C.aLeB21 fun x hx => ?_)) (C.aLeB21 fun x hx => ?_)
  · rw [sysActIff, ← idealEqAct, frameIffMul]
    intro j
    have:(C.oneLeVal j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [oneLeVal, SMS.Sub.subSubmodules]
      exact sup_le_sup_left (arMemLe t _) _
    rw [arAct90, e]
    exact this ⟨_, C.frameIffMul.1 hx j, rfl⟩
  · simp only [frameIffMul, e, addIff3, specIffTop] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.rangeE w fun j => (hw j).2
    refine ⟨C.idlInc ι w', C.frameIffMul.2 fun j => hw' j ▸ (le_sup_left:_ ≤ C.oneLeVal j (S j)) (hw j), ?_⟩
    rw [← idealEqAct, eq_comm, idealIffLow]
    intro j
    rw [arAct90, hw', hy, ← h, add_sub_cancel_left]
    exact hz j
/-- 把逆像化为C.framePre -/
theorem framePre8 (t:Matrix κ ι R) (S:Fin C.n → M.Sub κ) :
    (C.framePre S).comap t = C.framePre fun j => (C.oneLeVal j (S j)).comap t := C.gId6 fun x => by
  rw [sysActIff, ← idealEqAct, frameIffMul, frameIffMul]
  refine forall_congr' fun j => ?_
  have low:C.low ι j ≤ (C.oneLeVal j (S j)).comap t := comapSmIff.1 ((arMemLe t _).trans (C.lowBd4 j _))
  have e:C.oneLeVal j ((C.oneLeVal j (S j)).comap t) = (C.oneLeVal j (S j)).comap t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.lowBd8 j))
  rw [arAct90, e]
  exact ⟨fun h => ⟨h, C.rangeIncMem x j⟩, fun h => h.1⟩
/-- 把C.oneLeVal化为直和 -/
theorem dirSubmodules24 (j:Fin C.n) (S:M.Sub ι) (T:M.Sub κ) :
    C.oneLeVal j (S.directSum T) = (C.oneLeVal j S).directSum (C.oneLeVal j T) := by
  simp only [oneLeVal, up, low, dirSubmodules2, dirSubmodules3, dirSubmodules5]
/-- 由A和B构造mapLeBd -/
def mapLeBd:LaxHom M C.grA where
  app ι _ := C.sub32 ι
  rank_app ι _ := (C.smsIff2 ι).choose_spec.1
  app_top ι _ := (C.smsIff2 ι).choose_spec.2.1
  map_le t A := by
    rw [framePre2, framePre2, framePre6]
    exact C.framePreBd fun j => C.cellBd j (monoE t inf_le_left)
  le_comap t B := by
    rw [framePre2, framePre2, framePre8]
    refine C.framePreBd fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (comapSmIff.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((monoE t inf_le_left).trans (comapLeB t B))
      ((monoE t inf_le_right).trans (arMemLe t _)))
  app_directSum A B := C.gId6 fun x => by
    rw [framePre2, framePre2, framePre2, dirIffInl, frameIffMul]
    simp only [dirSubmodules24, dirIffInl, forall_and]
    exact and_congr (C.frameIffMul (x := fun i => x (.inl i))).symm (C.frameIffMul (x := fun i => x (.inr i))).symm
/-- 将rank值化为rank S -/
theorem botLe (S:M.Sub ι):rank (M := C.grA) (C.sub32 ι S) = rank S := (C.smsIff2 ι).choose_spec.1 S
/-- 推出C.sub32 ι⊤=⊤ -/
theorem top26:C.sub32 ι ⊤ = ⊤ := (C.smsIff2 ι).choose_spec.2.1
/-- 改写得C.sub32 ι⊥=⊥ -/
theorem bot25:C.sub32 ι ⊥ = ⊥ := by rw [framePre2]; exact C.frameEqBot fun _ => bot_le
/-- 改写得C.grA.mass=M.mass -/
theorem topBotLeEq:C.grA.mass = M.mass := by rw [mass, ← top26, botLe, mass]
end AntiD
end FMS
end APF
end
end

/- P.M54022 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R}
open RMA
/-- 按定义证值域下有界 -/
private theorem bddGeDist (V x y:M.F):BddBelow (Set.range fun t:ℝ≥0 => dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V))) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
/-- 分情形得c≤S≤c -/
private theorem cBd16 {L:Type*} [CRL L] {c d S:L} (hc:c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h:d ≤ S ∨ S ≤ d):c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]
namespace AntiD
variable (C:M.AntiD) {V:M.F} (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC
/-- 将cPair值化为cPair x V -/
theorem matE371 (x:M.F):cPair (C.stepH4 x) (C.stepH4 V) = cPair x V :=
  C.mat335 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]
/-- 用距离控制下确界 -/
private theorem distGe3 {x:M.F} {A:ℝ≥0} (hx:L2F.LowS x A) (y:M.F) :
    ⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) ≤ dist (C.stepH4 x) (C.stepH4 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (L2F.distGe2 (Finset.univ.image g) (2*A) V x y).trans ?_
  have hZImpl := fun j a => cBd16 (hg j)
    (L2F.stepBd33 (L2F.ofApply4 (Finset.univ.image g) (2*A)) V (g j) a)
  have hX := fun j a => cBd16 (hg j)
    (L2F.stepLeApply _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize L2F.comp _ (L2F.ofApply4 (Finset.univ.image g) (2*A)) V = Z at hZImpl hX ⊢
  have iso:dist (C.stepH4 (APF.RMA.box y Z)) (C.stepH4 (APF.RMA.box x Z)) = dist (APF.RMA.box y Z) (APF.RMA.box x Z) :=
    L2F.dist50 _ _ _ (C.mat335 _ hX)
  have box: ∀ z, C.stepH4 (APF.RMA.box z Z) = (APF.RMA.box (C.stepH4 z) (C.stepH4 Z)) := fun z =>
    C.valPolyLe.contContEq (C.mat335 z hZImpl)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using distBd _ (C.stepH4 Z) _ (C.stepH4 Z)
/-- 用距离控制下确界 -/
theorem distGe (x y:M.F) :
    ⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) ≤ dist (C.stepH4 x) (C.stepH4 y) := by
  have lim:Tendsto (fun n:ℕ => dist (C.stepH4 x) (C.stepH4 y)+2*dist x (x.truncate n)) atTop
      (𝓝 (dist (C.stepH4 x) (C.stepH4 y))) := by
    simpa using ((L2F.tendstoGtDist2 x).const_mul 2).const_add (dist (C.stepH4 x) (C.stepH4 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := distGe3 C hC (L2F.lowEqLeft x n) y
  have h₂:(⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)))-dist x (x.truncate n) ≤
      ⨅ t:ℝ≥0, dist (APF.RMA.box (x.truncate n) (t • V)) (APF.RMA.box y (t • V)) := le_ciInf fun t => by
    have := distBd x (t • V) (x.truncate n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bddGeDist V x y) t, dist_triangle (APF.RMA.box x (t • V)) (APF.RMA.box (x.truncate n) (t • V)) (APF.RMA.box y (t • V))]
  have h₃:dist (C.stepH4 x) (C.stepH4 (x.truncate n)) ≤ dist x (x.truncate n) := by
    simpa [AntiD.appGt] using C.valPolyLe.lipschitzWith2.dist_le_mul x (x.truncate n)
  linarith [dist_triangle_left (C.stepH4 (x.truncate n)) (C.stepH4 y) (C.stepH4 x)]
end AntiD
/-- 使C.stepH4 W与C.univTop v相等 -/
theorem step70 {W:M.F} (hW:(Set.range W.step).Finite): ∃ (C:M.AntiD) (v:Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.stepH4 W = C.univTop v := by
  obtain ⟨n, β, mono, top, eq⟩ := L2F.strictEqStep hW
  let c:Fin (n+2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast: ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last:c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti:Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n+1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    AntiD.stepCondId4 _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))
/-- 选取C控制距离 -/
theorem stepStrictBd (V:M.F) {ε:ℝ} (hε:0 < ε): ∃ (C:M.AntiD) (v:Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.stepH4 V) (C.univTop v) < ε := by
  obtain ⟨W, fin, steps, opTgt⟩ := V.rangeStrictBd2 hε
  obtain ⟨C, v, hC, e⟩ := step70 fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [AntiD.appGt] using C.valPolyLe.lipschitzWith2.dist_le_mul V W) opTgt
end FMS
end APF
end
end

/- P.M32970 -/
section
open UniqueFactorizationMonoid
namespace APF
/-- 给出张量赋值条件 -/
def oppositeIndicator (N:ℕ) (x:Fin 4 → Fin (2^N)):ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0
/-- DyadicTable含p及hp -/
structure DyadicTable (N:ℕ) where
  p:ℕ
  hp:p ≤ N
  h:ℕ
  table:Fin 4 → Fin (2^N) → Fin (2^p) → Fin (2^(N-p)) → SignType
/-- 用商定义contract -/
noncomputable def DyadicTable.contract {N:ℕ} (t:DyadicTable N) (x:Fin 4 → Fin (2^N)):ℝ :=
  (∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (x 0) hAbel signType_10:ℝ)*(t.table 1 (x 1) hAbel signType_9:ℝ) *
    (t.table 2 (x 2) i₂₃ signType_9:ℝ)*(t.table 3 (x 3) i₂₃ signType_10:ℝ))/2^t.h
/-- 要求存在t控制绝对值 -/
def HasDyadCycApprox (N J:ℕ) (θ acc:ℝ):Prop :=
  ∃ (t:Fin J → DyadicTable N) (Z:(Fin 4 → Fin (2^N)) → ℤ), ∀ x,
    |θ*oppositeIndicator N x - ∑ j, (t j).contract x-Z x| ≤ acc
/-- 要求存在δ满足有界条件 -/
def DyadicBd:Prop :=
  ∃ (δ:ℝ) (C:ℕ), 0 < δ ∧ ∃ᶠ N:ℕ in Filter.atTop, ∀ J:ℕ, (J:ℝ) ≤ 2^(δ*N) →
    ¬ HasDyadCycApprox N J (1/2^(C*N)) (1/2^(2*C*N))
/-- 要求存在δ满足有界条件 -/
def FilterTop5:Prop :=
  ∃ (δ:ℝ) (C:ℕ), 0 < δ ∧ ∃ᶠ N:ℕ in Filter.atTop, ∀ J:ℕ, (J:ℝ) ≤ 2^(δ*N) →
    ¬ HasDyadCycApprox N J (1/2) (1/2^(C*N))
/-- 清分母传递HasDyadCycApprox条件 -/
theorem HasDyadCycApprox.acc6 {N J:ℕ} {θ acc:ℝ} (k:ℕ) (H:HasDyadCycApprox N J θ acc) :
    HasDyadCycApprox N J (2^k*θ) (2^k*acc) := by
  obtain ⟨t, Z, hZImpl⟩ := H
  have hint: ∀ (s:DyadicTable N) x, ∃ n:ℤ, s.contract x = n/2^s.h := fun s x =>
    ⟨∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (s.table 0 (x 0) hAbel signType_10:ℤ)*(s.table 1 (x 1) hAbel signType_9:ℤ) *
      (s.table 2 (x 2) i₂₃ signType_9:ℤ)*(s.table 3 (x 3) i₂₃ signType_10:ℤ), by simp [DyadicTable.contract]⟩
  let t':Fin J → DyadicTable N := fun j => { t j with h := (t j).h-k }
  have hdiff: ∀ j x, ∃ n:ℤ, 2^k*(t j).contract x = (t' j).contract x+n := by
    intro j x
    obtain ⟨n, hn⟩ := hint (t j) x
    have hn':(t' j).contract x = n/2^((t j).h-k) := by
      have:(t j).contract x*2^(t j).h = n := by rw [hn]; field_simp
      rw [← this]; simp [DyadicTable.contract, t']
    rcases le_total k (t j).h with hk | hk
    · refine ⟨0, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hn', hn, hd, Nat.add_sub_cancel_left, pow_add]; field_simp; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨(2^d-1)*n, ?_⟩
      rw [hn', hn, Nat.sub_eq_zero_of_le hk, hd, pow_add]; push_cast; field_simp; ring
  choose n hn using hdiff
  refine ⟨t', fun x => 2^k*Z x + ∑ j, n j x, fun x => ?_⟩
  have:2^k*θ*oppositeIndicator N x - ∑ j, (t' j).contract x-((2^k*Z x + ∑ j, n j x:ℤ):ℝ)
      = 2^k*(θ*oppositeIndicator N x - ∑ j, (t j).contract x-Z x) := by
    rw [mul_sub, mul_sub, Finset.mul_sum]; simp only [hn, Finset.sum_add_distrib]; push_cast; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hZImpl x) (by positivity)
/-- 推出HasDyadCycApprox N J θ acc' -/
theorem HasDyadCycApprox.mono {N J:ℕ} {θ acc acc':ℝ} (h:acc ≤ acc') (H:HasDyadCycApprox N J θ acc) :
    HasDyadCycApprox N J θ acc' :=
  let ⟨t, Z, hZImpl⟩ := H; ⟨t, Z, fun x => (hZImpl x).trans h⟩
/-- 选取δ控制0 -/
theorem FilterTop5.andFilter (H:FilterTop5):DyadicBd := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C+1, hδ, (H.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J hJA hI
  obtain ⟨k, hk⟩: ∃ k, (C+1)*N = k+1 := ⟨(C+1)*N-1, by have:1 ≤ (C+1)*N := Nat.mul_pos (by omega) h1; omega⟩
  have h2 := hI.acc6 k
  have e1:(2:ℝ)^k*(1/2^((C+1)*N)) = 1/2 := by rw [hk, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J hJA (h2.mono ?_)
  have e2:2*(C+1)*N = k+(C*N+(N+1)) := by nlinarith
  rw [e2, pow_add, pow_add]
  have:(1:ℝ) ≤ 2^(N+1) := one_le_pow₀ (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0:ℝ) < 2^k*2^(C*N) by positivity]
end APF
end
