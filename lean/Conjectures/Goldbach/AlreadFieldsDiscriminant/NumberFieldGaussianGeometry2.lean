import Conjectures.Goldbach.AlreadFieldsDiscriminant.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison3

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M93410 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 由ha'推出a.SrLam的上界。 -/
theorem arithAux_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SrLam k → a.SrLam k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))
/-- 验证l.sum的上界。 -/
theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)
/-- 由整数约束推出和式至少为一。 -/
theorem oneBound_440 {α : Type} : ∀ (x : sm6 α), 1 ≤ saMvP2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
/-- 验证saMvP2的上界。 -/
theorem submBound_117 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), ∀ x ∈ l, saMvP2 x ≤ saMvP2 (sm6.sm45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show saMvP2 x ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)
/-- 由整数约束推出l.length的上界。 -/
theorem submBound_96 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), l.length ≤ saMvP2 (sm6.sm45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    have h1 := submBound_96 x₀ l
    have h2 := oneBound_440 y
    omega
/-- 由线性关系推出ArithRulesCond。 -/
theorem ruleForAllData : ArithRulesCond := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataEq : (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam T.k) := sm6.ForAllA.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmAtom : (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllA (Arithmetic.IhCases.SrLam T.k) := hForAllDataEq
  have hKs := (sm6.forAllD _ _ _).1 hSubmAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have htLeRk : saMvP2 (r.K T.o) ≤ T.k :=
    (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : saMvP2 (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := htLeRk
  refine ⟨sm6.ForAllA.mono (arithAux_350 hk) hS, sm6.ForAllA.mono (arithAux_350 hk) hForAllDataEq, htLeRk, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submBound_96 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllA (Arithmetic.IhCases.SrLam T.k) ∧
        (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], sm6.ForAllA.mono (arithAux_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submBound_117 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : saMvP2 f.P ≤ saMvP2 (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (saMvP2 f.P) (saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M81095 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 由线性关系推出LatticeRelCond。 -/
theorem relAbsSub : LatticeRelCond := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : RLat.rel a b - RLat.rel a' b' =
      (RLat.val a - RLat.val a') - (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')) := by
    simp only [RLat.rel]; ring
  rw [e]
  have h := abs_sub (RLat.val a - RLat.val a') (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b'))
  linarith
/-- 用归纳法证明乘积的上界。 -/
theorem sumBound_155 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have hSum := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith
/-- 由多项式不等式推出SumCond_3。 -/
theorem sumCond_3 : SumCond_3 := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hmainA
  have hs := sumBound_155 pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ :=
          mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' =
      ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hmainA, hD]
/-- 用反证法证明ArithCond_174。 -/
theorem leTransPushNeg : ArithCond_174 := by
  intro k m C γ spanList hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hExpBound_11 : (k : ℝ) ≤ m := by exact_mod_cast injRingHom
  have hM : (1 : ℝ) ≤ m := le_trans hK hExpBound_11
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hkkCore : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList =
      490 / (1200 * (m : ℝ) ^ 2 * spanList) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * spanList) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith
end Arithmetic.E.AtomRulesTh
end

/- P.M81235 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
/-- 化简后证明L.ixA非正。 -/
private theorem RelativeAr.valueNonpos_33 (L : RelativeAr T s m dp w ε) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixA r f S S' ≤ 0 := by
  have h0 : RLat.rel S S' = 0 := by simp [RLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBd2 r hr f hf S S'
/-- 由多项式不等式推出该结论。 -/
theorem eqZeroOrPosAbsurd_2 : ArithOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argumentAux_2 atomAux_2 atomAux_3 ihxAux_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneEq_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : sm6 (RelativeAt T) := G.UFRep.M T.dep s (V := Pt T)
  set O : sm6 (RelativeAt T) := G.UFRep.psIdl T.dep s (V := Pt T)
  set Y : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxAux_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    argumentAux_2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomAux_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : saMvP2 (M ⊓ Y) + saMvP2 O ≤ w := by
    have h : saMvP2 (M ⊓ Y) + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : saMvP2 M + saMvP2 Y' ≤ w := by
    have h : saMvP2 M + saMvP2 Y' + saMvP2 O ≤ 7 * m ^ 2 * 1 :=
      atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixA r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valLeAdd2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submMemSupRightMem := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [sm6.eval20, sm6.eval23] at cardBound_14 cardBound_43 split meet
  have hLeTransEq_51 : ε ≤ w * ε := by nlinarith
  show L.ixA r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M85996 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
section DyadSample
variable {α β : Type}
/-- 由定义得交恒等式。 -/
theorem arithEq_9 (g : α → β) (x y : sm6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl
/-- 由定义得并恒等式。 -/
theorem arithEq_6 (g : α → β) (x y : sm6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl
/-- 由定义得sm6.atom恒等式。 -/
theorem submEq_99 (g : α → β) (a : α) : (sm6.atom a).map g = sm6.atom (g a) := rfl
/-- 用归纳法证明sm6.sm118恒等式。 -/
theorem submEq_71 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih
/-- 用归纳法证明sm6.sm45恒等式。 -/
theorem submEq_66 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih
/-- 由sm6.accCardE推出x.accCard恒等式。 -/
theorem accCardEq_4 {γ : Type} (g : α → sm6 β) (h : β → γ) (x : sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  sm6.accCardE _ _ _
end DyadSample
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UFRep) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf
/-- 改写后证明a.map恒等式。 -/
theorem depEq_52 (a : G.DepTight dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]
/-- 逐点验证G.UFRep.M恒等式。 -/
theorem depAux_65 : (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDepEq_5 : ∀ b, (G.UFRep.dep7 dep s b : sm6 (G.DepTight dep V)).map (G.DepTight.map f) = G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depEq_52 f hf _ rfl))
      (congrArg sm6.atom (depEq_52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ : Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depEq_52 f hf _ rfl)
  | cons b l =>
    rw [submEq_71, hDepEq_5, List.map_map, show (sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s) = G.UFRep.dep7 dep s from
      funext hDepEq_5]
/-- 改写后证明G.UFRep.psIdl恒等式。 -/
theorem depAux_73 : (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arithEq_9, depAux_65 s f hf, submEq_66, List.map_map, submEq_99, depEq_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg sm6.atom (depEq_52 f hf _ rfl)
/-- 改写后证明G.UFRep.S恒等式。 -/
theorem depEq_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithEq_6, arithEq_9, depAux_65 s f hf, depAux_73 s f hf, submEq_99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithEq_6, arithEq_9, depAux_65 s f hf, depAux_73 s f hf, submEq_99, depEq_52 f hf _ rfl]
    rfl
end UFRep
end Arithmetic.E.AtomRulesTh
end
end

/- P.M75054 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 用归纳法证明该结论。 -/
theorem atomSup : ArithRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.inf x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (sm6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.sup x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (sm6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith
/-- 由多项式不等式推出ArithCond_169。 -/
theorem hxSubm : ArithCond_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : sm6 (RelativeAt T), y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → y.ForAllA (RelativeAt.SrLam T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (sm6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (sm6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((saMvP2 x : ℝ) + (saMvP2 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M92978 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 改写后证明求值的上界。 -/
theorem depAux_119 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) :
    (G.UFRep.psIdl T.dep s (V := Pt T)).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  rw [G.UFRep.psIdl, sm6.eval20]
  exact inf_le_left
/-- 改写后证明求值的上界。 -/
theorem depBound_26 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20]
    exact sup_le inf_le_left (depAux_119 T s val)
/-- 用归纳法证明ArithLatticeCond_3。 -/
theorem submEvalEq : ArithLatticeCond_3 := by
  intro T s 𝔏 _ val b x
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
/-- 改写后证明求值的上界。 -/
theorem depAux_97 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (β : G.InrD T.dep) :
    (G.UFRep.dep7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
  exact inf_le_right
/-- 改写后证明ArithLatticeCond。 -/
theorem univDep : ArithLatticeCond := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.InrD T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UFRep.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (sm6.smIffEval2 val).1
      (le_refl ((sm6.sm118 (G.UFRep.dep7 T.dep s β₀ (V := Pt T)) (l.map (G.UFRep.dep7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depAux_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depAux_97 T s val _)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M85664 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用反证法证明PrimeCond_15。 -/
theorem primeCond : PrimeCond_15 := by
  intro q J hq hJA hle
  by_contra hNeA
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeA) hJA
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith
/-- 用归纳法证明SumCond。 -/
theorem sumCond : SumCond := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]
end Arithmetic.E.AtomRulesTh
end

/- P.M63969 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 化简后证明求值的上界。 -/
theorem evalLeSubm (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (b : Bool) (x₀ : sm6 (Arithmetic.IhCases T.ι T.V)) (l : List (sm6 (Arithmetic.IhCases T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val := by
  simp only [up, sm6.evalId8]
  exact (sm6.smIffEval _).1 (le_refl _)
/-- 由定义得ArithLatticeCond_2。 -/
theorem atomMemMap : ArithLatticeCond_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubm T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M08147 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用归纳法证明l.map的上界。 -/
private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith
/-- 用归纳法证明乘积恒等式。 -/
private theorem sumEq_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
/-- 清分母后证明ArithCond_189。 -/
theorem leRflValuePos : ArithCond_189 := by
  intro hPl hTSubsetIcc hValuationEq_2 hZAux hWs hUp hML ruleAux_3 hW1Core ruleAux_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Core T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataEq_4 : (up T s true r.S).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    hZAux T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataEq : (up T s false (r.K T.o)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    hValuationEq_2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : saMvP2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SmRules.S, saMvP2] using hWs T s m hH true r.S
  have hPowEqBy_9 : saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : saMvP2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * saMvP2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have htLeRk : saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (ruleAux_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataEq_4.mono fun _ h => h.1) (hForAllDataEq.mono fun _ h => h.1) (hForAllDataEq_4.mono fun _ h => h.2)
      (hForAllDataEq.mono fun _ h => h.2) htLeRk
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (saMvP2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataEq_4 (by omega)
  have hTK : -((3 * (saMvP2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTSubsetIcc T s m dp w ε L none _ hForAllDataEq (by omega)
  have hAddEq_67 : (saMvP2 (up T s true r.S) : ℝ) + saMvP2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddEq_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumEq_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumEq_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M43995 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 化简后证明RLat.rel为零。 -/
private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]
/-- 由线性关系推出该结论。 -/
theorem unfoldAtom : ArithOrderReductionHypotheses_9 := by
  unfold ArithOrderReductionHypotheses_9 ArithOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneEq_19 epAux_3 _ atomAux_2 hRS hW ruleAux_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubm_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixEq_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflEq_9 : saMvP2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := epAux_3 T s m hH f.P hMatrixEq_10
  have hAtomEq := epAux_3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk : saMvP2 (up T s false f.P) + saMvP2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomAux_2 T s m hH false f.P
    have h2 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * saMvP2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflEq_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * saMvP2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hValueEq_4 : P ⊓ O ≤ K := (ruleAux_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueEq_4, mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubm_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubm_2
  have e7Core := hOneEq_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomEq htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P + L.ixA r f S O + L.io P O at e3A
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixA r f S K ≤ c * (RLat.rel S P + RLat.rel S aevalMemSubm_2) + 10 * w * ε
  rw [mul_add]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M46294 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M24715 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用反证法证明ArithCond_181。 -/
theorem eqZeroOrPos : ArithCond_181 := by
  intro k F m C γ l₀ hk hm depAux_134 hC0Aux hC hValueNonneg_24 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKpAux : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt hKpAux
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at depAux_134
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have subgroupAux_124 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg hKpAux.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith
/-- 由多项式不等式推出ArithCond_141。 -/
theorem eqZeroOrPosLeSelfPow : ArithCond_141 := by
  intro k F m A spanList hk hm hA hs hFs
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * spanList by linarith)]
/-- 用反证法证明ArithCond_182。 -/
theorem eqZeroOrPos_2 : ArithCond_182 := by
  intro k F m p spanList σ hk hm hFs hs hσ hp
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hKLeF : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have hSBound_9 : spanList * (2 * k * F) ≤ spanList * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have hk1Aux : (k:ℝ) ≤ spanList * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : spanList * σ ≤ σ := by nlinarith
  refine ⟨hk1Aux, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith
end Arithmetic.E.AtomRulesTh
end

/- P.M54510 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
/-- 用归纳法证明乘积的上界。 -/
theorem sumBound_247 {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) →
    (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith
/-- 由线性关系推出SumCond_2。 -/
theorem sumCond_2 : SumCond_2 := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := sumBound_247 c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hDerivativeEq_3
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with differentiableOnBall_3
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmainA : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmainA hl
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M31223 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 逐点定义funcGtCardEq。 -/
def funcGtCardEq {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R :=
        Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2
/-- 按条件分段定义matrixAux_109。 -/
def matrixAux_109 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) :
    Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0
/-- 汇集e、map等数据。 -/
structure ClosedSubMatrixActData (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) =
      (e ι S).map (matrixAux_109 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) =
      (e κ S).comap (matrixAux_109 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  scale : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale t S) = T.scale t (e ι S)
/-- 要求所需的T'存在。 -/
def ClosedCond_3 : Prop := ∀ (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : CSys, Nonempty (ClosedSubMatrixActData T T' n)
/-- 要求所需的a'存在。 -/
def ClosedSubgroupEquivCond : Prop := ∀ (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI)), ∃ a' : T'.Action (renamingGroup MAI), ∀ g ι [Fintype ι] (S : T'.Sub ι),
      h.e ι (a'.app g S) = a.app g (h.e ι S)
/-- 汇集e、logAbs等数据。 -/
structure BasisBoundedLatticeHomSubActData {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ)
    (N : FMS.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  logAbs : ∀ {ι} [Fintype ι] (S : N.Sub ι), FMS.rank (e ι S) = Fintype.card n * FMS.rank S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) =
      (e ι S).map (funcGtCardEq b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) =
      (e κ S).comap (funcGtCardEq b t)
  gEqInl : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S
/-- 要求所需的N存在。 -/
def BasisCond : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ), ∃ N : FMS.{0} 𝔽, Nonempty (BasisBoundedLatticeHomSubActData b M N)
/-- 汇集b、b_eq等数据。 -/
structure NumberFieldBasisFinrankActData (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : GsGeo 𝔽
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  zEqW : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SMS.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)
/-- 要求Nonempty。 -/
def BasisCondNumberFieldCond : Prop := BasisCond →
    ∀ (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumberFieldBasisFinrankActData A 𝔽 ω)
section BirationalData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 要求Fintype等条件同时成立。 -/
def NumberFieldBasisFinrankActData.SubCond_3 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.StepGen S → A.StepGen (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.StepGen U → E.B.StepGen (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.StepGen S' ∧ RLat.rkDist S S' < ε
/-- 要求A.localReal恒等式。 -/
def NumberFieldBasisFinrankActData.PrimesSubCond_9 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localReal ℓ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S)
/-- 按条件分段定义matrixFinrank。 -/
def matrixFinrank (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (AlgClosZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.rkBd (ω i.2) else 0
/-- 由A.red构造polyE。 -/
def NumberFieldBasisFinrankActData.polyE (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)
/-- 要求秩恒等式。 -/
def NumberFieldBasisFinrankActData.PairSubCond : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FMS.rank (M := (A.res π.1).M) (E.polyE π S) = FMS.rank S
/-- 要求Fintype等条件同时成立。 -/
def NumberFieldBasisFinrankActData.PairSubCond_2 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.polyE π ((E.B.act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (E.polyE π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.polyE π S).map (t.map π.rkBd) ≤ E.polyE π (S.map (mvPolyFractionRing t))) ∧
  ∀ U, E.polyE π (E.ext Unit U) = A.red π.1 U
/-- 要求属于A.res。 -/
def NumberFieldBasisFinrankActData.PrimesMatrixCond_9 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittField P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((E.polyE ⟨P, τ⟩ S).map (matZ _ t)) ≤
      A.localReal P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end BirationalData
/-- 要求该结论。 -/
def NumberFieldBasisCond_5 (Q : ∀ {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω → Prop) : Prop :=
  ∀ (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω), Q E
/-- 要求秩恒等式。 -/
def NumberFieldNormFinrankCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * localHeight a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * intHt q) → ∀ a, a ≠ 0 → χ a = c * normFinrank a
/-- 要求WittField等条件同时成立。 -/
def NumberFieldPrimesCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittField P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittField P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'
/-- 要求所需的τ存在。 -/
def NumberFieldPrimesCond_3 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittField P, Pair.rkBd ⟨P, τ⟩ = ψ
/-- 要求该结论。 -/
def SubCondCond_2 : Prop := NumberFieldPrimesCond_2 → NumberFieldPrimesCond_3 → NumberFieldPrimesCond
/-- 要求E.SubCond_3。 -/
def SubCondCond : Prop := NumberFieldBasisCond_5 fun E => E.SubCond_3
/-- 要求E.PrimesSubCond_9。 -/
def ArithAllDegreesFormCond_48 : Prop := NumberFieldNormFinrankCond_2 → SubCondCond → NumberFieldBasisCond_5 fun E =>
    E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S
/-- 要求E.PrimesSubCond_9。 -/
def ArithAllDegreesFormCond_43 : Prop := SubCondCond →
    (NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S) →
  NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True
/-- 要求E.PairSubCond。 -/
def ArithAllDegreesFormCond_42 : Prop := NumberFieldPrimesCond_2 → (NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True) →
  NumberFieldBasisCond_5 fun {A} _ _ _ _ E => PrimesMatrixCond A → E.PairSubCond
/-- 要求E.PairSubCond_2。 -/
def ArithAllDegreesFormCond_38 : Prop := NumberFieldBasisCond_5 fun E => E.PairSubCond_2
/-- 要求E.PrimesMatrixCond_9。 -/
def ArithAllDegreesFormCond_49 : Prop := NumberFieldPrimesCond_2 → NumberFieldBasisCond_5 fun E => E.PrimesMatrixCond_9
/-- 汇集b、b_eq等数据。 -/
structure NumberFieldBasisFinrankActData_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : NumberFieldPrimesPlaceDegData A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.StepGen S → A.StepGen (st.e ι S)
  zEqW : ∀ U, st.e Unit (B.ext U) = SMS.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.localReal ℓ t S = A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)
end Arithmetic.AllDegreesForm
end
end

/- P.M17923 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace StableProdCongrApply
section wordAux_7
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEq_70 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arAct W (matZ R (matrixAux_109 n t)) y = fun p => arAct W (matZ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arEqSum, arEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matZ, matrixAux_109, Ne.symm hc]) (by simp)]
  simp [matZ, matrixAux_109]
/-- 分情形证明matrixAux_109恒等式。 -/
theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]
/-- 分情形证明matrixAux_109恒等式。 -/
theorem prodCongrEq (e : ι ≃ κ) : matrixAux_109 n (reindexMat ℤ e) = reindexMat ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, reindexMat, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end wordAux_7
section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}
/-- 分情形证明funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq_2 (t : Matrix κ ι ℤ) : funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply, matrixAux_109]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]
/-- 由mulLin2推出matZ恒等式。 -/
theorem sel2 (R : Type) [CommRing R] (f : κ → ι) : matZ R (selA ℤ f) = selA R f := mulLin2 (Int.castRingHom R) f
/-- 逐点验证matZ恒等式。 -/
theorem applyCastEq (R : Type) [CommRing R] (e : ι ≃ κ) : matZ R (reindexMat ℤ e) = reindexMat R e := by
  funext k i; simp [matZ, reindexMat, apply_ite (Int.cast : ℤ → R)]
/-- 改写后证明funcGtCardEq恒等式。 -/
theorem selEq_3 (f : κ → ι) : funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← sel2, matrixOfApplyEq_2, selAux, sel2]
end Regular
section Stable
variable {A : AGG} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FMS.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st
/-- 改写后证明st.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ n).symm (AGG.dirSp (st.e ι S) (st.e κ S')) := by
  have h : (S.directSum S' : N.Sub (ι ⊕ κ)) = S.comap (selA 𝔽 Sum.inl) ⊓ S'.comap (selA 𝔽 Sum.inr) :=
    SMS.Sub.aEqB fun x => by
      simp only [SMS.Sub.dirIffInl, SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7]; rfl
  rw [h, map_inf, st.comap, st.comap, selEq_3, selEq_3]
  refine SMS.Sub.aEqB fun x => ?_
  simp only [SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7, MatCalculus.iffSub, SMS.Sub.dirIffInl]
  rfl
end Stable
/-- 分情形证明A.globalDefect恒等式。 -/
theorem equivEq_11 {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.globalDefect (projLeftMat (ι × n) (κ × n)) (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) = A.globalDefect (matrixAux_109 n (projLeftMat ι κ)) X := by
  have h : (matrixAux_109 n (projLeftMat ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeftMat (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixAux_109, projLeftMat, eq_comm]
    · simp [matrixAux_109, projLeftMat]
  rw [← h]
  exact WordComm.submatId10 _ _ _ _
section NumHt
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 化简后证明maxAbs恒等式。 -/
theorem leAntisymmSupLeEq_3 [Nonempty n] (g : Matrix κ ι ℤ) : maxAbs (matrixAux_109 n g) = maxAbs g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixAux_109, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixAux_109 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixAux_109]
omit [Fintype κ] in
/-- 化简后证明matrixAux_109恒等式。 -/
theorem mulVecEq_3 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_109 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixAux_109, ite_mul]
omit [Fintype κ] in
/-- 逐点验证Function.Injective。 -/
theorem injectiveMulVec_6 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_109 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVecEq_3, ← mulVecEq_3, h]
  exact congrFun (hg h') i
/-- 分情形证明logCost恒等式。 -/
theorem cardEq_50 (g : Matrix κ ι ℤ) : logCost (matrixAux_109 n g) = Fintype.card n * logCost g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixAux_109 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i h
      simp_all [matrixAux_109]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i _
      rfl
  unfold logCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end NumHt
section LamInsertRangeParData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include parAux_2
/-- 逐点验证B.globalReal不等。 -/
theorem summRankNe (d : ArakDeg A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.StepGen S) : B.globalReal t S ≠ ∞ := by
  have h := d.summable (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) (parAux_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalReal (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) = finrank ℚ 𝔽 * B.globalReal t S := by
    simp only [AGG.globalReal, ← parAux_2.tau, NumberFieldPrimesPlaceDegData.globalReal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end LamInsertRangeParData
section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]
/-- 逐点定义matrixAux_597。 -/
def matrixAux_597 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2
omit [Fintype ι] [DecidableEq n] in
/-- 改写后证明b.repr恒等式。 -/
theorem reprEq_3 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]
omit [Fintype ι] in
/-- 逐点验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing g) = matZ ℚ (matrixAux_597 ω g) := by
  funext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, matrixAux_597, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    reprEq_3 ω hb]
omit [NumberField 𝔽] in
/-- 改写后证明matrixAux_597恒等式。 -/
theorem matrixEqRepr_2 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_597 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hvAux : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hvAux] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, matrixAux_597]
omit [NumberField 𝔽] in
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_16 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_597 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrixEqRepr_2, ← matrixEqRepr_2, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral
section Bounds
/-- 借助单调性证明logCost的上界。 -/
theorem cardBd11 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logCost
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_84 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ localHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 由discr推出logRootDiscriminant非负。 -/
theorem valueNonneg_48 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscriminant 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good
end Bounds
section Main
variable {A : AGG} (d : ArakDeg A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B)
/-- 由finrank_pos推出维数的上界。 -/
theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))
end Main
end StableProdCongrApply
end Arithmetic.AllDegreesForm
end
end

/- P.M60283 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明系数非零。 -/
private lemma WittField.coeffNeZero_2 (P : Nat.Primes) {x : WittField P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittField P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero
/-- 分情形证明属于Ideal.span。 -/
theorem WittField.idealIffCoeff (P : Nat.Primes) (x : WittField P) :
    x ∈ Ideal.span {((P : ℕ) : WittField P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (WittField.coeffNeZero_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittField P), mul_assoc]
      exact dvd_mul_right _ _
/-- 由coeffNeZero_2推出IsUnit的等价刻画。 -/
theorem WittField.isUnitIffCoeff (P : Nat.Primes) (x : WittField P) : IsUnit x ↔
    x.coeff 0 ≠ 0 :=
  ⟨WittField.coeffNeZero_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩
/-- 用反证法证明两项为零。 -/
theorem WittField.xEqZero_25 (P : Nat.Primes) (x : WittField P)
    (h : ∀ k : ℕ, ((P : ℕ) : WittField P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittField P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : WittField P) ∣ (b : WittField P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 改写后证明不属于RingHom.ker。 -/
theorem ringHomNotMem (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmapAux : (RingHom.ker (Pair.rkBd ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittField P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittField.idealIffCoeff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittField P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmapAux 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittField P).coeff 0 = 0 :=
    (WittField.idealIffCoeff P _).mp (Ideal.mem_span_singleton_self _)
  have hNeA : ((P : ℕ) : WittField P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have honeA : ((P : ℕ) : WittField P) * w = 1 := by
    refine (mul_left_cancel₀ hNeA ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittField.isUnitIffCoeff P _).mp (IsUnit.of_mul_eq_one _ honeA) hz
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 由整数约束推出该结论。 -/
private theorem powDivisibility_23 {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2
omit [NumberField 𝔽] in
/-- 改写后证明属于RingHom.ker。 -/
private theorem ringHomMembership_3 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _
/-- 改写后证明所需的y存在。 -/
private theorem powMemRingHom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := ringHomMembership_3 P τ
  have hNeA : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot hNeA
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]
/-- 用归纳法证明τ'恒等式。 -/
theorem ringHomKerEq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* WittField P)
    (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hcoeff : ∀ x y : WittField P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : WittField P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, WittField.idealIffCoeff, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hsmCore⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (ringHomMembership_3 P τ)
    obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.2 hle
    have hPair : ¬ J ≤ 𝔭 := fun hJpCore => ringHomNotMem P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := hJA ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right hJpCore h1)
    obtain ⟨s, hsJCore, hs⟩ := Set.not_subset.1 hPair
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := hJA ▸ Ideal.mul_mem_mul hm hsJCore
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (WittField.isUnitIffCoeff P _).2 fun h0 =>
      hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : WittField P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, WittField.idealIffCoeff, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hsmCore m hm
        have h1 : ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := powMemRingHom P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (powDivisibility_23 _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (WittField.xEqZero_25 P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由ringHomNotMem推出该结论。 -/
theorem arithAllDegreesForm_13 : NumberFieldPrimesCond_2 := fun _ _ _ P =>
  ⟨fun τ => ringHomNotMem P τ, fun τ τ' h => ringHomKerEq P τ τ' h⟩
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 分情形证明所需的J存在。 -/
theorem idealEqRingHom_2 (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P)
    (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤
        RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWeightedHomogeneousComponent
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hNeA : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hMvPolyEq_4; simpa using hMvPolyEq_4)
  obtain ⟨J, hJA⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4)
  have hPair : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hJA, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjJCore, hj⟩ := SetLike.not_le_iff_exists.mp hPair
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hNeA
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hRangeNeSubtype : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hRangeNeSubtype
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hgjAux : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : AlgClosZMod P), this, mul_one]
  refine ⟨J, t * j, hJA, hPair, J.mul_mem_left t hjJCore, ?_, fun x => ?_⟩
  · rw [hgjAux]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvAux⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvAux))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : AlgClosZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hgjAux, this]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
open scoped TensorProduct
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明algebraMap恒等式。 -/
private lemma algebraMapEqN {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl
/-- 用外延性验证LinearMap.mul恒等式。 -/
private lemma linearMapEq_26 (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) :=
      e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]
/-- 用反证法证明LinearMap.mul等条件同时成立。 -/
theorem linearMapNeZero (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hRingHomBound : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J)
    (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
          (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with hWeightedHomogeneousComponent
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← hJA]
    exact Ideal.mem_span_singleton_self _
  have hIdealEq_26 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have hIsMaximalEqBy : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at hIdealEq_26
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact hRingHomBound ((hIsMaximalEqBy.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, hJA, Ideal.mul_eq_inf_of_coprime hsup]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebraMapEqN, algebraMapEqN, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have ht0Aux : t ≠ 0 := fun h => hValueNeZero_46 <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, hWeightedHomogeneousComponent, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [linearMapEq_26, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (AlgClosZMod P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have hAddEqSubm : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have hmapAux : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [hmapAux, hAddEqSubm]
  constructor
  · refine Polynomial.IsRoot.map φ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ ht0Aux)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明所需的b存在。 -/
theorem aevalEqCoeff_5 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : AlgClosZMod P)
    (hy : (f.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (AlgClosZMod P))).derivative.eval y ≠ 0) :
    ∃ b : WittField P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : WittField P), ((h.map (Int.castRingHom (WittField P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (AlgClosZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (WittField P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (WittField P)))
      (Int.castRingHom (AlgClosZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (WittField P)[X] := f.map (Int.castRingHom (WittField P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := AlgClosZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : WittField P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : WittField P)})
      (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub
end Arithmetic.AllDegreesForm
end
end

/- P.M24180 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 取对数定义logFinrank_6。 -/
def logFinrank_6 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2
/-- 要求所需的w存在。 -/
def InfinitePlaceDiscrCond {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F
/-- 要求所需的x存在。 -/
def NumberFieldFractionalIdealCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), InfinitePlaceDiscrCond x ε I ∧ InfinitePlaceDiscrCond x ε I'
/-- 要求所需的b'存在。 -/
def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖
/-- 要求e.repr的上界。 -/
def ReprExpCond {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
/-- 要求所需的e存在。 -/
def NumberFieldBasisCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e
section Laws
variable {A : AGG} {F : Type} [Field F] [NumberField F]
/-- 汇集pow、hGrpOverEq_5等数据。 -/
structure BasisFinrankSubMixedEmbeddingData {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : NumberFieldPrimesPlaceDegData A F) extends NumberFieldBasisFinrankActData_2 (ω := ω) B where
  pow : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  hGrpOverEq_5 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.realize ℓ S) = A.realize ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (funcGtCardEq ω t)
namespace NumberFieldPrimesPlaceDegData
variable (B : NumberFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由B.pl构造relGrpOver_4。 -/
def relGrpOver_4 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.realize ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.realize ℓ S))
/-- 要求B.op的上界。 -/
def MatrixCond_4 (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end NumberFieldPrimesPlaceDegData
/-- 汇集rel、hMulEq_2等数据。 -/
structure RelMatrixSubMixedEmbeddingData (B : NumberFieldPrimesPlaceDegData A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hMulEq_2 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.MatrixCond_4 ℓ n → B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.IsFinGenerated y → B.MatrixCond_4 ℓ ((B.pl ℓ).isUnitIffEval y)
/-- 要求B.relGrpOver_4等条件同时成立。 -/
def MatrixSubCond_2 {d : ArakDeg A} {B : NumberFieldPrimesPlaceDegData A F} (dg : NumberFieldDegSubDegData d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.StepGen S →
    0 ≤ c → (∀ k i, localHeight (t k i) ≤ c) → (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (mvPolyFractionRing t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal ≤ FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws
/-- 要求所需的B存在。 -/
def NumberFieldCond_23 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F], PrimesMatrixCond A →
  ∃ (B : NumberFieldPrimesPlaceDegData A F) (dg : NumberFieldDegSubDegData d B), RelMatrixSubMixedEmbeddingData B ∧ MatrixSubCond_2 dg
/-- 要求该结论。 -/
def ClosedCondSubCondCond : Prop := NormedAddCommGroupInnerProduct_11 → NormedAddCommGroupInnerProduct_12 → NormedAddCommGroupInnerProduct_10 → MatrixCastCond_3 →
  NormedAddCommGroupInnerProduct_5
/-- 要求该结论。 -/
def NumberFieldBasisCond_6 : Prop := NumberFieldFractionalIdealCond_4 → NormedAddCommGroupInnerProduct_5 → NumberFieldBasisCond_7
/-- 要求所需的B存在。 -/
def NumberFieldBasisCond : Prop := ClosedCond_3 → ClosedSubgroupEquivCond → NumberFieldBasisCond_5 fun {A} {𝔽} _ _ {ω} E => E.SubCond_3 →
  (E.PrimesSubCond_9 fun _ _ _ => True) → E.PairSubCond → E.PairSubCond_2 → E.PrimesMatrixCond_9 →
  ∃ B : NumberFieldPrimesPlaceDegData A 𝔽, Nonempty (BasisFinrankSubMixedEmbeddingData (ω := ω) B)
/-- 要求该结论。 -/
def NumberFieldBasisCond_8 : Prop := ∀ (A : AGG) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), BasisFinrankSubMixedEmbeddingData (ω := ω) B → RelMatrixSubMixedEmbeddingData B
/-- 要求所需的dg存在。 -/
def NumberFieldBasisCond_3 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), ReprExpCond e → BasisFinrankSubMixedEmbeddingData (ω := ω) B → ∃ dg : NumberFieldDegSubDegData d B, MatrixSubCond_2 dg
/-- 改写后证明NumberFieldCond_23。 -/
theorem frobBasis (finsuppEqAdd : NumberFieldBasisCond_7) (power : ClosedCond_3) (act : ClosedSubgroupEquivCond) (midNumbers : BasisCond)
    (filterLoc : BasisCondNumberFieldCond) (char : NumberFieldNormFinrankCond_2) (prime : NumberFieldPrimesCond_2) (unifEqRoot : SubCondCond) (equivPerm : ArithAllDegreesFormCond_48)
    (mulBd : ArithAllDegreesFormCond_43) (pderivGt : ArithAllDegreesFormCond_42) (rw : ArithAllDegreesFormCond_38) (sm2 : ArithAllDegreesFormCond_49) (powers : NumberFieldBasisCond)
    (mixedEmbeddingAux : NumberFieldBasisCond_8) (degree : NumberFieldBasisCond_3) : NumberFieldCond_23 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := filterLoc midNumbers A.toGsGeo F ω
  have index := mulBd unifEqRoot (equivPerm char unifEqRoot)
  obtain ⟨B, ⟨parAux_2⟩⟩ := powers power act A F ω E (unifEqRoot A F ω E) (index A F ω E) (pderivGt prime index A F ω E frob)
    (rw A F ω E) (sm2 prime A F ω E)
  obtain ⟨e, he⟩ := finsuppEqAdd F
  obtain ⟨dg, torsionPoints⟩ := degree A d F ω e B he parAux_2
  exact ⟨B, dg, mixedEmbeddingAux A F ω B parAux_2, torsionPoints⟩
end Arithmetic.AllDegreesForm
end
end
