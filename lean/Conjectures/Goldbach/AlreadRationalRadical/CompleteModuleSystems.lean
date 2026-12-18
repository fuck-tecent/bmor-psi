import Conjectures.Goldbach.AlreadRationalRadical.FiltrationDistance

/-! 用柯西列的收敛刻画子模系统的完备性，并讨论质量与秩的控制。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M03434 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- MSys含rel及rel_inf -/
structure MSys (R:Type) [CommRing R] extends SMS.{u} R where
  rel: ∀ {ι:Type} [Fintype ι], toSMS.Sub ι → toSMS.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le: ∀ {ι} [Fintype ι] {A B:toSMS.Sub ι}, A ≤ B → rel A B = 0
  rel_inf: ∀ {ι} [Fintype ι] (A B:toSMS.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add: ∀ {ι} [Fintype ι] {A B C:toSMS.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B+rel B C
  rel_map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:toSMS.Sub ι) (B:toSMS.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)
/-- 要求IsComplete含up及down -/
structure MSys.IsComplete {R:Type} [CommRing R] (M:MSys.{u} R):Prop where
  up: ∀ {ι} [Fintype ι] (A:ℕ → M.toSMS.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down: ∀ {ι} [Fintype ι] (A:ℕ → M.toSMS.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)
/-- CMS含strict及complete -/
structure CMS (R:Type) [CommRing R] extends MSys.{u} R where
  strict: ∀ {ι} [Fintype ι] {A B:toSMS.Sub ι}, rel A B = 0 → A ≤ B
  complete:toMSys.IsComplete
/-- FMS含fin等字段 -/
structure FMS (R:Type) [CommRing R] extends CMS.{u} R where
  fin:rel (⊤ : toSMS.Sub Unit) ⊥ ≠ ∞
/-- 要求SMSMap2含relEqZero及hRelE -/
structure SMSMap2 {R:Type} [CommRing R] (M:SMS.{u} R)
    (rel: ∀ {ι:Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞):Prop where
  relEqZero: ∀ {ι} [Fintype ι] {A B:M.Sub ι}, A ≤ B → rel A B = 0
  hRelE: ∀ {ι} [Fintype ι] (A B:M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add: ∀ {ι} [Fintype ι] {A B C:M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B+rel B C
  rel_map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι) (B:M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)
/-- 由toSMS和rel构造srMap -/
abbrev MSys.srMap {R:Type} [CommRing R] (M:SMS.{u} R)
    (rel: ∀ {ι:Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h:SMSMap2 M rel):MSys.{u} R where
  toSMS := M
  rel := rel
  rel_eq_zero_of_le := h.relEqZero
  rel_inf := h.hRelE
  rel_add := h.rel_add
  rel_map := h.rel_map
/-- 要求StrictMap2含strict及complete -/
structure StrictMap2 {R:Type} [CommRing R] (M:MSys.{u} R):Prop where
  strict: ∀ {ι} [Fintype ι] {A B:M.toSMS.Sub ι}, M.rel A B = 0 → A ≤ B
  complete:M.IsComplete
  fin:M.rel (⊤ : M.toSMS.Sub Unit) ⊥ ≠ ∞
/-- 由toMSys和strict构造srMap -/
abbrev FMS.srMap {R:Type} [CommRing R] (M:MSys.{u} R) (h:StrictMap2 M):FMS.{u} R where
  toMSys := M
  strict := h.strict
  complete := h.complete
  fin := h.fin
end APF
end
end

/- P.M99580 -/
section
open scoped ENNReal
noncomputable section
namespace APF.PreTop
variable {R:Type} [CommRing R] {M:SMS.{0} R}
/-- 要求ValMvP含mono等字段 -/
structure ValMvP (l: ∀ {ι:Type} [Fintype ι], M.Sub ι → ℝ):Prop where
  mono: ∀ {ι} [Fintype ι] {A B:M.Sub ι}, A ≤ B → l A ≤ l B
  matrixSub_14: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι),
    l A = l (A ⊓ SMS.Sub.comap t ⊥)+l (A.map t)
namespace ValMvP
variable {l: ∀ {ι:Type} [Fintype ι], M.Sub ι → ℝ} (h:ValMvP l) {ι κ:Type} [Fintype ι] [Fintype κ]
include h
/-- 改写证线性组合证l为零 -/
theorem numEqOne:l (⊥ : M.Sub ι) = 0 := by
  have := h.matrixSub_14 (0:Matrix ι ι R) ⊥
  rw [bot_inf_eq, SMS.Sub.subEqBot2] at this
  linarith
/-- 改写得l (A.map t)=l A -/
theorem smsSubEq5 (t:Matrix κ ι R) (A:M.Sub ι) (hA: ∀ x ∈ A.1, arAct M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have:A ⊓ SMS.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.matrixSub_14 t A, this, h.numEqOne, zero_add]
/-- 逐点得l X=l A -/
theorem selInlEq (X:M.Sub (ι ⊕ κ)) (A:M.Sub ι) (hX: ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA: ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y):l X = l A := by
  rw [← h.smsSubEq5 (selA R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (SMS.Sub.ext fun y => SMS.Sub.selIff.trans (hA y).symm)
  · rw [arAct7] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k
/-- 改写得l (A.directSum B)=l A+l B -/
theorem dirSubmodules (A:M.Sub ι) (B:M.Sub κ):l (A.directSum B) = l A+l B := by
  have hkerAux: ∀ x:ι ⊕ κ → M.W, x ∈ (SMS.Sub.comap (selA R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => SMS.Sub.comapSmIff2
  rw [h.matrixSub_14 (selA R Sum.inr) (A.directSum B)]
  congr 1
  · refine h.selInlEq _ A (fun x hx _ => (hkerAux x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (hkerAux _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (SMS.Sub.ext fun y => SMS.Sub.selIff.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩
/-- 用外延性证l保持加法 -/
theorem subSubmodules (t:Matrix κ ι R) (A:M.Sub ι) (B:M.Sub κ) :
    l (A.map t ⊔ B)+l (A ⊓ B.comap t) = l A+l B := by
  classical
  have hact: ∀ x:ι ⊕ κ → M.W, arAct M.W (Matrix.fromCols t 1) x = arAct M.W t (x ∘ Sum.inl)+x ∘ Sum.inr :=
    fun x => by rw [arAct6, arEqEval]; rfl
  rw [← h.dirSubmodules A B, h.matrixSub_14 (Matrix.fromCols t 1) (A.directSum B), add_comm]
  congr 1
  · refine (h.selInlEq _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have:arAct M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-arAct M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e:arAct M.W t (x ∘ Sum.inl)+x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, SMS.Sub.sysActIff.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (SMS.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hvAux, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, hvAux⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩
/-- 由单调性验证SMSMap2 -/
theorem towGt:SMSMap2 M fun A B => ENNReal.ofReal (l A-l (A ⊓ B)) where
  relEqZero e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  hRelE A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right:B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.subSubmodules t A B]
end ValMvP
end APF.PreTop
end
end

/- P.M11853 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u
variable {R:Type} [CommRing R]
/-- 规定inrE的归纳类型 -/
inductive inrE (M:SMS.{u} R):Type u
  | elimBd (n m:ℕ) (T:M.Sub (Fin n ⊕ Fin m)) (x:Fin n → inrE M) (j:Fin m):inrE M
/-- SMSInrDepth含n及m -/
structure SMSInrDepth (M:SMS.{u} R):Type u where
  n:ℕ
  m:ℕ
  T:M.Sub (Fin n ⊕ Fin m)
  x:Fin n → inrE M
variable {M:SMS.{u} R}
/-- 逐分支定义depth -/
def inrE.depth:inrE M → ℕ
  | .elimBd _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth)+1
/-- 逐分支定义elimInr49 -/
def inrE.elimInr49:inrE M → SMSInrDepth M
  | .elimBd n m T x _ => ⟨n, m, T, x⟩
namespace SMSInrDepth
variable (g:SMSInrDepth M)
/-- 定义elimBd -/
def elimBd (j:Fin g.m):inrE M := .elimBd g.n g.m g.T g.x j
/-- 将(g.x i).depth代入Finset.univ.sup -/
def depth:ℕ := Finset.univ.sup fun i => (g.x i).depth
/-- 由pull构造natDeg -/
def natDeg:Submodule R (inrE M → M.W) := pull (Sum.elim g.x g.elimBd) g.T
/-- 由pull构造pre -/
def pre:Submodule R (inrE M → M.W) := pull g.x (g.T.map (selA R Sum.inl))
/-- 化简证g.elimBd为单射 -/
theorem injElimBd:Injective g.elimBd := fun _ _ h => by simpa [elimBd] using h
/-- 推出(g.x i).elimInr49.depth<g.depth -/
theorem elimInrLtDepth (i:Fin g.n):(g.x i).elimInr49.depth < g.depth := by
  have h:(g.x i).depth = (g.x i).elimInr49.depth+1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))
/-- 用条件集定义elimInr4 -/
def elimInr4:Set (inrE M) := {a | a.elimInr49 ≠ g}
variable {g} {h:SMSInrDepth M}
/-- 反证得range h.x⊆g.elimInr4 -/
theorem rangeSubsetInr (hd:h.depth ≤ g.depth):range h.x ⊆ g.elimInr4 := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.elimInrLtDepth i) (not_lt.2 hd)
/-- 改写得sr3 M g.elimInr4 h.natDeg -/
theorem srInr (hd:h.depth ≤ g.depth) (hNeA:h ≠ g):sr3 M g.elimInr4 h.natDeg :=
  srPull (by rw [Sum.range_eq]; exact union_subset (rangeSubsetInr hd) (range_subset_iff.2 fun _ => hNeA)) _
end SMSInrDepth
variable (c:M.RealZMODCond)
/-- 用下确界定义conj -/
def conj (G:Finset (SMSInrDepth M)):Submodule R (inrE M → M.W) := G.inf SMSInrDepth.natDeg
/-- 比较conj在H和G处 -/
theorem conjBd {G H:Finset (SMSInrDepth M)} (h:G ⊆ H):conj H ≤ conj G := Finset.inf_mono h
/-- 验证子模系的Le -/
def ValH (G:Finset (SMSInrDepth M)):Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre
variable {c} {G H:Finset (SMSInrDepth M)} {A B:Submodule R (inrE M → M.W)}
/-- 分情形得ValH c (G ∪ H) -/
theorem ValH.mvPNeEval2 [DecidableEq (SMSInrDepth M)] (hG:ValH c G) (hH:ValH c H):ValH c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).relBd17 (conjBd (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).relBd17 (conjBd (Finset.filter_subset_filter _ Finset.subset_union_right))
/-- 按定义得ValH c (insert g G) -/
theorem ValH.insertUpdate [DecidableEq (SMSInrDepth M)] (hG:ValH c G) {g:SMSInrDepth M}
    (hg:Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre):ValH c (insert g G) := by
  intro h hh
  refine Le.relBd17 ?_ (conjBd (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh
/-- 反证得ValH c H -/
theorem ValH.valH3 (hG:ValH c G) (hHG:H ⊆ G) (hd: ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth):ValH c H := by
  refine fun h hh => (hG h (hHG hh)).relBd17 (conjBd fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩
/-- 反证证删点保持Le -/
theorem ValH.conjErase [DecidableEq (SMSInrDepth M)] (hG:ValH c G) {g:SMSInrDepth M} (hg:g ∈ G)
    (hd: ∀ h ∈ G, h.depth ≤ g.depth) (hA:sr3 M g.elimInr4 A) (h:Le c (conj G) A):Le c (conj (G.erase g)) A := by
  have hC:sr3 M g.elimInr4 (conj (G.erase g)) := srInf _ fun h hh =>
    SMSInrDepth.srInr (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e:conj G = conj (G.erase g) ⊓ g.natDeg := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre:Le c (conj (G.erase g)) g.pre := (hG g hg).relBd17 <| conjBd fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (SMSInrDepth.rangeSubsetInr le_rfl) g.injElimBd (fun j h => h rfl) (e ▸ h)
  exact (hC.pullLe.degLeN hpre).trans key
/-- 对G归纳得Le c (conj H) A -/
theorem ValH.conj60 (hG:ValH c G) (hHG:H ⊆ G) (hd: ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA: ∀ g ∈ G, g ∉ H → sr3 M g.elimInr4 A) (h:Le c (conj G) A):Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | hNeA
    · exact h.relBd17 (conjBd (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image SMSInrDepth.depth hNeA
      obtain ⟨hg, hMulEqMulNonneg⟩ := Finset.mem_sdiff.1 hg
      have hmax': ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases hkH:k ∈ H
        · exact hd g hg hMulEqMulNonneg k hkH
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, hkH⟩)
      have hsub := Finset.erase_subset g G
      have hgood:ValH c (G.erase g) := hG.valH3 hsub fun k hk hn l hl => by
        obtain rfl:k = g := by_contra fun hNeA => hn (Finset.mem_erase.2 ⟨hNeA, hk⟩)
        exact hmax' l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hgood (Finset.subset_erase.2 ⟨hHG, hMulEqMulNonneg⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.conjErase hg hmax' (hA g hg hMulEqMulNonneg) h)
/-- 要求∃G,ValH c G∧Le c (conj G) A -/
def ValConj (c:M.RealZMODCond) (A:Submodule R (inrE M → M.W)):Prop := ∃ G, ValH c G ∧ Le c (conj G) A
/-- 反证得ValConj c⊤ -/
theorem valSr33:ValConj c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), srTopUniv⟩
/-- 子模系中有ValConj c B -/
theorem ValConj.depth13 (h:ValConj c A) (hAB:Le c A B):ValConj c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩
/-- 子模系中有ValConj c B -/
theorem ValConj.mono (h:ValConj c A) (hAB:A ≤ B):ValConj c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.pullA hAB⟩
/-- 推出ValConj c (A⊓B) -/
theorem ValConj.degLeN (hA:ValConj c A) (hB:ValConj c B):ValConj c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.mvPNeEval2 hH, (hA.relBd17 (conjBd Finset.subset_union_left)).degLeN
    (hB.relBd17 (conjBd Finset.subset_union_right))⟩
/-- 推出Le c (conj G) g.natDeg -/
theorem conj49 {g:SMSInrDepth M} (hg:g ∈ G):Le c (conj G) g.natDeg :=
  (srPull (subset_univ _) g.T).pullLe.relBd17 (Finset.inf_le hg)
/-- 推出ValConj c g.natDeg -/
theorem ValConj.natDeg {g:SMSInrDepth M} (h:ValConj c g.pre):ValConj c g.natDeg := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insertUpdate (hG.conj60 (Finset.filter_subset _ _) ?_ ?_ h),
    conj49 (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have hKLeG: ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 hKLeG)
  · intro k hk hn
    exact srPull (SMSInrDepth.rangeSubsetInr (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _
/-- 由单调性得Le c g.natDeg A -/
theorem ValConj.eval74 {g:SMSInrDepth M} (hg:g.n = 0) (hA:sr3 M (range g.elimBd) A) (h:ValConj c A):Le c g.natDeg A := by
  classical
  have:IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd:g.depth = 0 := by simp [SMSInrDepth.depth]
  have hpre:g.pre = ⊤ := top_unique fun ω _ => by
    rw [SMSInrDepth.pre, frameIff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG':ValH c (insert g G) := hG.insertUpdate (hpre ▸ srTopUniv)
  have key := hG'.conj60 (H := {g}) (by simp) (by simp [hd]) ?_ (h.relBd17 (conjBd (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))
end APF.ElimPull
end
end

/- P.M12098 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function
universe u
variable {R:Type} [CommRing R]
/-- SMSSm含ψ及sub121 -/
structure SMSSm (M:SMS.{u} R) (F:Type u) [AddCommGroup F] [Module R F] where
  ψ: ∀ {ι:Type}, M.Sub ι → Submodule R (ι → F)
  sub121: ∀ {ι} [Fintype ι] (A B:M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  hComapEqComap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (B:M.Sub κ), ψ (B.comap t) = (ψ B).comap (arAct F t)
  matrixSub_12: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arAct F t) ⊔ ψ (⊥ : M.Sub κ)
section
namespace SMSSm
end SMSSm
open APF.ElimPull.SMSSm
variable {M:SMS.{u} R} {F:Type u} [AddCommGroup F] [Module R F] (P:SMSSm M F)
  {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 改写得P.ψ A≤P.ψ B -/
theorem SMSSm.infEqLeftLe {A B:M.Sub ι} (h:A ≤ B):P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.sub121, inf_eq_left.2 h]
/-- 改写证P.ψ为顶元 -/
theorem SMSSm.subEqTop21:P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comapEqTop (κ := ι) ⊥, P.hComapEqComap, arEqZero2, Submodule.comap_zero]
/-- 用逆像定义cardEqLinMap -/
def SMSSm.cardEqLinMap:Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)
/-- 化简证属于P.ψ的判据 -/
theorem SMSSm.subIff50 {v:ι → F}:v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.cardEqLinMap := by
  rw [← Sub.subEqBot8, Sub.powEqReal,
    Finset.apply_inf_eq_inf_comp (fun A:M.Sub ι => P.ψ A) P.sub121 P.subEqTop21, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.hComapEqComap, Submodule.mem_comap, arAct7]
  rfl
/-- 取值为F ⧸ P.cardEqLinMap -/
abbrev SMSSm.W:Type u := F ⧸ P.cardEqLinMap
/-- 通过compLeft构造q -/
def SMSSm.q (α:Type):(α → F) →ₗ[R] (α → P.W) := P.cardEqLinMap.mkQ.compLeft α
/-- 逐点证P.q α为满射 -/
theorem SMSSm.surj24 (α:Type):Surjective (P.q α) := fun w => by
  choose v hvAux using fun i => P.cardEqLinMap.mkQ_surjective (w i)
  exact ⟨v, funext hvAux⟩
/-- 用外延性，把核化为P.ψ -/
theorem SMSSm.linEqSub:LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [subIff50, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _
omit [Fintype κ] in
/-- 逐点证q与arAct换序 -/
theorem SMSSm.arAct25 (t:Matrix κ ι R) (v:ι → F):P.q κ (arAct F t v) = arAct P.W t (P.q ι v) := by
  funext k
  change P.cardEqLinMap.mkQ (arAct F t v k) = _
  simp only [arEqSum, map_sum, map_smul]
  rfl
/-- 取值为(P.ψ A).map (P.q α) -/
def SMSSm.φ {α:Type} (A:M.Sub α):Submodule R (α → P.W) := (P.ψ A).map (P.q α)
/-- 推出(P.φ A).comap (P.q ι)=P.ψ A -/
theorem SMSSm.comap26 (A:M.Sub ι):(P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, linEqSub, sup_eq_left.2 (P.infEqLeftLe bot_le)]
/-- 推出P.q ι v∈P.φ A↔v∈P.ψ A -/
theorem SMSSm.iffComapSm {A:M.Sub ι} {v:ι → F}:P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap26, Submodule.mem_comap]
/-- 用P.ψ A≤P.ψ B刻画P.φ -/
theorem SMSSm.iffLeIffLeComap {A B:M.Sub ι}:P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap26]
/-- 改写证P.φ为底元 -/
theorem SMSSm.subEqBot20:P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← linEqSub, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
/-- 改写证P.φ为顶元 -/
theorem SMSSm.subEqTop20:P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, subEqTop21, Submodule.map_top, LinearMap.range_eq_top.2 (P.surj24 ι)]
/-- 逐点证φ保持交 -/
theorem SMSSm.surjSmEq (A B:M.Sub ι):P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.surj24 ι w
  simp only [Submodule.mem_inf, iffComapSm, P.sub121]
/-- 用外延性，把P.φ化为逆像 -/
theorem SMSSm.comapEqComap3 (t:Matrix κ ι R) (B:M.Sub κ):P.φ (B.comap t) = (P.φ B).comap (arAct P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surj24 ι w
  simp only [Submodule.mem_comap, ← arAct25, iffComapSm, P.hComapEqComap]
/-- 双向比较，把P.φ化为映射 -/
theorem SMSSm.arAct123 (t:Matrix κ ι R) (A:M.Sub ι):P.φ (A.map t) = (P.φ A).map (arAct P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hvAux, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrixSub_12 t A hvAux)
    rw [← linEqSub, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.iffComapSm.2 ha, by rw [map_add, hz, add_zero, arAct25]⟩
  · rw [Submodule.map_le_iff_le_comap, ← comapEqComap3, iffLeIffLeComap]
    exact P.infEqLeftLe (Sub.comapSmIff.1 le_rfl)
/-- 用外延性，把并化为映射 -/
theorem dirSubmodules11 {W:Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B:Submodule R (ι → W)):A ⊔ B = (directSum A B).map (arAct W (Matrix.fromCols (1:Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, arAct6, arEqEval, dirIffInl3]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩
/-- 逐点证φ保持并 -/
theorem SMSSm.dirMatEq (A B:M.Sub ι):P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e:A ⊔ B = (A.directSum B).map (Matrix.fromCols (1:Matrix ι ι R) 1) := Subtype.ext (dirSubmodules11 A.1 B.1)
  rw [e, arAct123, Sub.dirEqComap, surjSmEq, comapEqComap3, comapEqComap3, dirSubmodules11, arEqMap2, arEqMap2, directSum]
/-- 构造SmBotInfBotMem所需见证 -/
theorem SMSSm.rangeGt:SmBotInfBotMem R P.W fun α => Set.range fun A:M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.subEqBot20⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.surjSmEq A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.dirMatEq A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.arAct123 t A⟩
  aMemComap := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap t, P.comapEqComap3 t B⟩
/-- 由SMS.srMap构造cardE -/
def SMSSm.cardE:SMS.{u} R := SMS.srMap P.W _ P.rangeGt
/-- 由A和B构造hom -/
def SMSSm.hom:M.Hom P.cardE where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.dirMatEq A B)
      map_inf' A B := Subtype.ext (P.surjSmEq A B)
      map_top' := Subtype.ext P.subEqTop20
      map_bot' := Subtype.ext P.subEqBot20 }
  app_map t A := Subtype.ext (P.arAct123 t A)
  app_comap t B := Subtype.ext (P.comapEqComap3 t B)
/-- 用外延性证P.hom.app ι为满射 -/
theorem SMSSm.surjApp:Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩
/-- 用P.ψ A≤P.ψ B刻画P.hom.app -/
theorem SMSSm.appIff {A B:M.Sub ι}:P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.iffLeIffLeComap
end
end APF.ElimPull
end
end

/- P.M16174 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u
variable {R:Type} [CommRing R] {M:SMS.{u} R} {c:M.RealZMODCond} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 选取g满足Injective -/
theorem elimInrEqInj {n:ℕ} (x:Fin n → inrE M) (T:M.Sub (Fin n ⊕ ι)): ∃ (g:SMSInrDepth M) (y:ι → inrE M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.elimBd ∧ g.natDeg = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selA R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g:SMSInrDepth M := ⟨n, Fintype.card ι, T.comap (selA R (Sum.map id e)), x⟩
  refine ⟨g, g.elimBd ∘ e, rfl, g.injElimBd.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [SMSInrDepth.natDeg, ← pull9, Sum.elim_comp_map]
    rfl
  · have h := comapEqS (f := Sum.map (id:Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selA R Sum.inl)) h, Sub.hIdL, selE]
    rfl
/-- 用条件集定义mvPNe8 -/
def mvPNe8 (c:M.RealZMODCond) {α:Type} (S:M.Sub α):Submodule R (α → inrE M →₀ R) := {
  carrier := {v | ValConj c (midFldGt v S)}
  zero_mem' := valSr33.mono fun ω _ => iffSelf.2 (by rw [depEqConstCoeff]; exact zero_mem _), add_mem' h h' :=
    (ValConj.degLeN h h').mono fun ω hω => iffSelf.2 (by rw [add16]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := ValConj.mono h fun ω hω => iffSelf.2 (by rw [mvP11]; exact S.1.smul_mem r hω) }
/-- 按定义证属于mvPNe8的判据 -/
theorem iffIff9 {α:Type} {S:M.Sub α} {v:α → inrE M →₀ R}:v ∈ mvPNe8 c S ↔ ValConj c (midFldGt v S) := Iff.rfl
/-- 逐点证mvPNe8保持交 -/
theorem smMonoEq (A B:M.Sub ι):mvPNe8 c (A ⊓ B) = mvPNe8 c A ⊓ mvPNe8 c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨ValConj.mono h fun _ hω => hω.1, ValConj.mono h fun _ hω => hω.2⟩, fun h => ValConj.degLeN h.1 h.2⟩
/-- 用外延性，把mvPNe8化为逆像 -/
theorem comapEqComap4 (t:Matrix κ ι R) (B:M.Sub κ) :
    mvPNe8 c (B.comap t) = (mvPNe8 c B).comap (arAct (inrE M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, iffIff9, iffIff9, arEqSm]
/-- 用并控制mvPNe8 -/
theorem arActBd2 (t:Matrix κ ι R) (A:M.Sub ι) :
    mvPNe8 c (A.map t) ≤ (mvPNe8 c A).map (arAct (inrE M →₀ R) t) ⊔ mvPNe8 c (⊥ : M.Sub κ) := by
  intro v hvAux
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  let T:M.Sub (Fin n ⊕ ι) := A.comap (selA R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (Matrix.fromCols V (-t))
  have hT: ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ arAct M.W V (a ∘ Sum.inl)-arAct M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.comapSmIff2 ?_
    rw [SetLike.mem_coe, Sub.sysActIff, arAct6, arAct11, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hform, hpre⟩ := elimInrEqInj x T
  have hg:ValConj c g.pre := ValConj.mono hvAux fun ω hω => by
    rw [iffSelf, arAct61, lift14] at hω
    obtain ⟨b, hb, e⟩ := Sub.specIffTop.1 hω
    rw [hpre, frameIff]
    exact Sub.selIff.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hform ▸ hg.natDeg
  refine Submodule.mem_sup.2 ⟨_, ⟨lift4 R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    (add_sub_cancel) _ _⟩
  · rw [liftEqPull]
    exact ((hT _).1 hω).1
  · rw [iffSelf, evalE16, arAct61, arAct61, lift14, lift14]
    exact ((hT _).1 hω).2
/-- 由ψ和sub121构造elimInr67 -/
def elimInr67 (c:M.RealZMODCond):SMSSm M (inrE M →₀ R) where
  ψ := mvPNe8 c
  sub121 := smMonoEq
  hComapEqComap := comapEqComap4
  matrixSub_12 := arActBd2
/-- 用c.le A B刻画mvPNe8 -/
theorem iffHformSm {A B:M.Sub ι}:mvPNe8 c A ≤ mvPNe8 c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hvAux => ValConj.depth13 hvAux (pullComap v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hform, hpre⟩ := elimInrEqInj (M := M) Fin.elim0 (A.comap (selA R Sum.inr))
  have hCoeff5:g.natDeg = pull y A := by rw [hform, ← pull9, Sum.elim_comp_inr]
  have hg:ValConj c g.pre := valSr33.mono fun ω _ => by
    rw [hpre, frameIff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA:lift4 R y ∈ mvPNe8 c A := by rw [iffIff9, liftEqPull, ← hCoeff5]; exact hg.natDeg
  have hB:ValConj c (pull y B) := liftEqPull y B ▸ iffIff9.1 (h hA)
  exact (hCoeff5 ▸ hB.eval74 hn (srPull hyg B)).congr hy
/-- 选取N满足等价条件 -/
theorem surjIff (M:SMS.{u} R) (c:M.RealZMODCond): ∃ (N:SMS.{u} R) (φ:M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B:M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(elimInr67 c).cardE, (elimInr67 c).hom, fun _ _ => (elimInr67 c).surjApp,
    fun _ _ _ _ => (elimInr67 c).appIff.trans iffHformSm⟩
end APF.ElimPull
end
end

/- P.M93497 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R]
/-- 选取N满足等价条件 -/
theorem surjIff (M:SMS.{u} R) (c:M.RealZMODCond): ∃ (N:SMS.{u} R) (φ:M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B:M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := ElimPull.surjIff M c
end SMS
end APF
end
end

/- P.M84607 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 选取n满足U -/
theorem GeneratedBy.subEqSubmSys {𝒰:Set (M.Sub Unit)} {ι:Type} [Fintype ι] {A:M.Sub ι} (h:GeneratedBy 𝒰 ι A) :
    ∃ (n m:ℕ) (U:Fin n → M.Sub Unit) (k:Matrix (Fin m) (Unit × Fin n) R) (p:Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p := (CompLeftRows.genBot2 h).fin
end SMS
/-- 选取χ实现χ.app等式 -/
theorem SMS.Hom.szBd {R:Type} [CommRing R] {M N P:SMS.{u} R} (φ:M.Hom N) (ψ:M.Hom P)
    (hs: ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk: ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ:N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend: ∀ ι [Fintype ι], ∃ χ:N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.appE3, hχ, hχ, hχ, ψ.appE3]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.appE, hχ, hχ, hχ, ψ.appE]
  · change χ ι _ = _
    rw [← φ.appEqTop, hχ, ψ.appEqTop]
  · change χ ι _ = _
    rw [← φ.appEqBot, hχ, ψ.appEqBot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.app_map, hχ, hχ, ψ.app_map]
  · change χ _ _ = (χ _ _).comap t
    rw [← φ.app_comap, hχ, hχ, ψ.app_comap]
end APF
end
end

/- P.M19928 -/
section
noncomputable section
namespace APF.UFLeLim
universe u
open SMS
variable {R:Type} [CommRing R] {I:Type} {M:I → SMS.{u} R} {ι:Type} [Fintype ι]
/-- 将prodSubmsSub化为幂 -/
theorem subCongrGt (S: ∀ i, (M i).Sub Unit):prodSubmsSub (fun i => (S i).pow ι) = (prodSubmsSub S).pow ι :=
  Sub.ext fun _ => iffInf2.trans <| (forall_congr' fun _ => Sub.evalSm3).trans <| forall_comm.trans <|
    (Sub.evalSm3.trans (forall_congr' fun _ => iffInf2)).symm
end APF.UFLeLim
end
end

/- P.M47759 -/
section
open scoped BigOperators
noncomputable section
namespace APF
universe u
section act
variable {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν:Type} [Fintype ι] [Fintype κ]
/-- 把arAct W t x化为x (f k) -/
theorem arAct10 (f:μ → ι) (t:Matrix μ ι R) (h₁: ∀ k, t k (f k) = 1) (h₀: ∀ k i, i ≠ f k → t k i = 0)
    (x:ι → W):arAct W t x = fun k => x (f k) := by
  ext k
  rw [arEqSum, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul]) (by simp), h₁, one_smul]
end act
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] in
/-- 用外延性得A=B -/
theorem aEqB {A B:M.Sub ι} (h: ∀ x, x ∈ A.1 ↔ x ∈ B.1):A = B := Subtype.ext (Submodule.ext h)
/-- 推出A≤B↔∀x,x∈A.1→x∈B.1 -/
theorem xMem4 {A B:M.Sub ι}:A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl
/-- x属于(⊤:M.Sub ι).1 -/
theorem xMemSub (x:ι → M.W):x ∈ (⊤ : M.Sub ι).1 := Submodule.mem_top
/-- 属于(⊥:M.Sub ι).1的判据 -/
theorem subIff3 {x:ι → M.W}:x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R
/-- 按定义证属于(A⊓B).1的判据 -/
theorem iffIff {A B:M.Sub ι} {x:ι → M.W}:x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl
/-- 用存在性刻画x -/
theorem addIff3 {A B:M.Sub ι} {x:ι → M.W}:x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y+z = x :=
  Submodule.mem_sup
/-- 推出A.map t≤B↔A≤B.comap t -/
theorem comapSmIff3 {t:Matrix κ ι R} {A:M.Sub ι} {B:M.Sub κ}:A.map t ≤ B ↔ A ≤ B.comap t :=
  Submodule.map_le_iff_le_comap
/-- 改写得A.map (c•t)=A.map t -/
theorem smulSmulEq {c:R} (hc:IsUnit c) (t:Matrix κ ι R) (A:M.Sub ι):A.map (c • t) = A.map t := by
  obtain ⟨c, rfl⟩ := hc
  refine aEqB fun y => ⟨fun ⟨x, hx, e⟩ => ⟨(c:R) • x, A.1.smul_mem _ hx, ?_⟩,
    fun ⟨x, hx, e⟩ => ⟨((c⁻¹:Rˣ):R) • x, A.1.smul_mem _ hx, ?_⟩⟩
  · rw [map_smul, ← actE, e]
  · rw [actE, map_smul, smul_smul, Units.mul_inv, one_smul, e]
/-- 改写得B.comap (c•t)=B.comap t -/
theorem comapSm6 {c:R} (hc:IsUnit c) (t:Matrix κ ι R) (B:M.Sub κ) :
    B.comap (c • t) = B.comap t := by
  refine aEqB fun x => ?_
  rw [sysActIff, sysActIff, actE]
  obtain ⟨c, rfl⟩ := hc
  exact Submodule.smul_mem_iff' _ c
omit [Fintype ι] in
/-- 改写得A=B -/
theorem sId2 [IsEmpty ι] (A B:M.Sub ι):A = B :=
  aEqB fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem
end SMS.Sub
end APF
end
end

/- P.M99453 -/
section
namespace APF.AddNsmulMem
variable {V:Type*} [AddCommGroup V]
/-- 要求子模系中t非正 -/
def AddSMon3 (S:AddSubmonoid (V × ℝ)):Prop := ∀ t:ℝ, ((0:V), t) ∈ S → t ≤ 0
/-- 推出∃M,S≤M∧Maximal AddSMon3 M -/
theorem AddSMon3.indepNotMem {S:AddSubmonoid (V × ℝ)} (hS:AddSMon3 S) :
    ∃ M, S ≤ M ∧ Maximal AddSMon3 M := by
  refine zorn_le_nonempty₀ {M | AddSMon3 M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, hNormEqLtOfLeOfLt⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t hNormEqLtOfLeOfLt
/-- 选取s控制0 -/
theorem add372 {M:AddSubmonoid (V × ℝ)} (hM:Maximal AddSMon3 M) {x:V × ℝ} (hx:x ∉ M) :
    ∃ s ∈ M, ∃ k:ℕ, 0 < k ∧ ∃ ε:ℝ, 0 < ε ∧ s+k • x = (0, ε) := by
  have hSphereMem: ¬ AddSMon3 (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [AddSMon3, not_forall, not_le] at hSphereMem
  obtain ⟨ε, hmem, hε⟩ := hSphereMem
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0:s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)
/-- 反证得x∈M∨-x∈M -/
theorem xMem27 {M:AddSubmonoid (V × ℝ)} (hM:Maximal AddSMon3 M) (x:V × ℝ):x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := add372 hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := add372 hM hx'
  have hsum:k' • s+k • s' = (0, k'*ε+k*ε') := by
    calc k' • s+k • s' = k' • (s+k • x)+k • (s'+k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k'*ε+k*ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos:(0:ℝ) < k'*ε+k*ε' := by positivity
  exact absurd hle (not_le.2 hpos)
/-- 化简得t+t'≤0 -/
theorem AddSMon3.addNonpos {M:AddSubmonoid (V × ℝ)} (hM:AddSMon3 M) {v:V} {t t':ℝ}
    (h:(v, t) ∈ M) (h':(-v, t') ∈ M):t+t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')
/-- 用上确界定义top -/
noncomputable def top (M:AddSubmonoid (V × ℝ)) (v:V):ℝ := sSup {t | (v, t) ∈ M}
section Top
variable {M:AddSubmonoid (V × ℝ)} (hM:AddSMon3 M) (hallAux: ∀ v, ∃ t, (v, t) ∈ M)
include hM hallAux
/-- 线性组合得t≤top M v -/
theorem eLeTop {v:V} {t:ℝ} (h:(v, t) ∈ M):t ≤ top M v := by
  obtain ⟨t', ht'⟩ := hallAux (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.addNonpos hu ht']⟩ h
omit hM in
/-- 线性组合得top M v+top M w≤r -/
theorem topLeR {v w:V} {r:ℝ} (h: ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t+t' ≤ r) :
    top M v+top M w ≤ r := by
  have hvAux: ∀ t', (w, t') ∈ M → top M v ≤ r-t' := fun t' ht' =>
    csSup_le (hallAux v) fun t ht => by linarith [h t t' ht ht']
  have hw:top M w ≤ r-top M v := csSup_le (hallAux w) fun t' ht' => by linarith [hvAux t' ht']
  linarith
/-- 推出top M v+top M w≤top M (v+w) -/
theorem topBd16 (v w:V):top M v+top M w ≤ top M (v+w) :=
  topLeR hallAux fun _ _ h h' => eLeTop hM hallAux (M.add_mem h h')
end Top
/-- 反证得top M (-v)=-top M v -/
theorem top43 {M:AddSubmonoid (V × ℝ)} (hM:Maximal AddSMon3 M) (hallAux: ∀ v, ∃ t, (v, t) ∈ M) (v:V) :
    top M (-v) = -top M v := by
  have hle:top M v+top M (-v) ≤ 0 := topLeR hallAux fun _ _ h h' => hM.prop.addNonpos h h'
  have hgeAux: -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases xMem27 hM (v, t) with h | h
    · exact absurd (eLeTop hM.prop hallAux h) (not_le.2 ht)
    · linarith [eLeTop hM.prop hallAux (v := -v) (t := -t) h]
  linarith
/-- 选取函数f控制t -/
theorem AddSMon3.exLogPos {S:AddSubmonoid (V × ℝ)} (hS:AddSMon3 S) (hallAux: ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f:V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.indepNotMem
  have hImp2: ∀ v, ∃ t, (v, t) ∈ M := fun v => (hallAux v).imp fun t ht => hSM ht
  have haddAux: ∀ v w, top M (v+w) = top M v+top M w := fun v w => by
    have h₁ := topBd16 hM.prop hImp2 v w
    have h₂ := topBd16 hM.prop hImp2 (-v) (-w)
    rw [← neg_add, top43 hM hImp2, top43 hM hImp2, top43 hM hImp2] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) haddAux, fun v t h => eLeTop hM.prop hImp2 (hSM h)⟩
end APF.AddNsmulMem
end

/- P.M20111 -/
section
namespace APF.AddNsmulMem
variable {A B:Type*}
/-- 用数乘定义gramEqDet -/
noncomputable def gramEqDet (c:A → B →₀ ℤ) (n:A →₀ ℕ):B →₀ ℤ := n.sum fun a k => k • c a
/-- 用积定义mvP4 -/
private noncomputable def mvP4 (γ:A → ℝ) (n:A →₀ ℕ):ℝ := n.sum fun a k => (k:ℝ)*γ a
/-- 证明gramEqDet保持加法 -/
private theorem add7 (c:A → B →₀ ℤ) (n n':A →₀ ℕ):gramEqDet c (n+n') = gramEqDet c n+gramEqDet c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
/-- 将gramEqDet值化为k•c a -/
private theorem finsupp3 (c:A → B →₀ ℤ) (a:A) (k:ℕ):gramEqDet c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)
/-- 证明mvP4保持加法 -/
private theorem mvP49 (γ:A → ℝ) (n n':A →₀ ℕ):mvP4 γ (n+n') = mvP4 γ n+mvP4 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])
/-- 将mvP4值化为k*γ a -/
private theorem mvPEqMul12 (γ:A → ℝ) (a:A) (k:ℕ):mvP4 γ (Finsupp.single a k) = k*γ a :=
  Finsupp.sum_single_index (by simp)
/-- 由toFun构造toFunZero5 -/
private noncomputable def toFunZero5 (c:A → B →₀ ℤ):(A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := gramEqDet c
  map_zero' := Finsupp.sum_zero_index
  map_add' := add7 c
/-- 由toFun构造toFunMvP -/
private noncomputable def toFunMvP (γ:A → ℝ):(A →₀ ℕ) →+ ℝ where
  toFun := mvP4 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := mvP49 γ
/-- 对v归纳得∃n,gramEqDet c n=v -/
private theorem vE44 {c:A → B →₀ ℤ} (pos: ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1)
    (neg: ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) (v:B →₀ ℤ): ∃ n, gramEqDet c n = v := by
  change v ∈ AddMonoidHom.mrange (toFunZero5 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hvAux hw => exact add_mem hvAux hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunZero5 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunZero5 c) from neg b) m
/-- 逐项，将F化为积 -/
private theorem sum335 (F:(B →₀ ℤ) →+ ℝ) (v:B →₀ ℤ) :
    F v = v.sum fun b k => (k:ℝ)*F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
section Symmetry
variable {G:Type*} [Group G]
/-- 通过addMonoidHom构造move -/
private noncomputable def move {X R:Type*} [MulAction G X] [AddCommMonoid R] (g:G):(X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)
/-- 核对move与Finsupp.single相等 -/
private theorem moveEqFinsupp {X R:Type*} [MulAction G X] [AddCommMonoid R] (g:G) (x:X) (r:R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single
/-- 用求和定义trace -/
private noncomputable def trace {X R:Type*} [MulAction G X] [AddCommMonoid R] (H:Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h:H, move (h:G)
/-- 将trace H v展开为求和 -/
private theorem trEqMove {X R:Type*} [MulAction G X] [AddCommMonoid R] (H:Subgroup G) [Fintype H]
    (v:X →₀ R):trace H v = ∑ h:H, move (h:G) v :=
  AddMonoidHom.finsetSum_apply _ _ _
variable [MulAction G B]
/-- 用闭包定义addSg22 -/
private noncomputable def addSg22 (B:Type*) [MulAction G B] (s:Set G):AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b:B, v = Finsupp.single (g • b) 1-Finsupp.single b 1}
/-- 比较addSg22在s和t处 -/
private theorem addSgBd7 {s t:Set G} (hst:s ⊆ t):addSg22 B s ≤ addSg22 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩
/-- 化简得trace H v=0 -/
private theorem trEqZero25 {s:Set G} {H:Subgroup G} [Fintype H] (hs:s ⊆ H) {v:B →₀ ℤ}
    (hvAux:v ∈ addSg22 B s):trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ hvAux
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift:trace H (Finsupp.single (g • b) (1:ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trEqMove, moveEqFinsupp]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩:H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]
variable [MulAction G A]
/-- 用外延性得move g (c a)=c (g•a) -/
private theorem move28 {c:A → B →₀ ℤ} (hc: ∀ (g:G) a b, c (g • a) (g • b) = c a b) (g:G) (a:A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _
/-- 归纳证gramEqDet与move换序 -/
private theorem move33 {c:A → B →₀ ℤ} (hc: ∀ (g:G) a b, c (g • a) (g • b) = c a b) (g:G)
    (n:A →₀ ℕ):gramEqDet c (move g n) = move g (gramEqDet c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [gramEqDet]
  | add n n' hn hn' => simp only [map_add, add7, hn, hn']
  | single a k => rw [moveEqFinsupp, finsupp3, finsupp3, map_nsmul, move28 hc]
omit [MulAction G B] in
/-- 归纳证move g n换成n不改变mvP4 -/
private theorem mvP199 {γ:A → ℝ} (hγ: ∀ (g:G) a, γ (g • a) = γ a) (g:G) (n:A →₀ ℕ) :
    mvP4 γ (move g n) = mvP4 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, mvP49, hn, hn']
  | single a k => rw [moveEqFinsupp, mvPEqMul12, mvPEqMul12, hγ]
/-- 逐项得mvP4 γ n≤0 -/
private theorem mvPNonpos3 {c:A → B →₀ ℤ} {γ:A → ℝ}
    (hc: ∀ (g:G) a b, c (g • a) (g • b) = c a b) (hγ: ∀ (g:G) a, γ (g • a) = γ a)
    (algMap130: ∀ n:A →₀ ℕ, gramEqDet c n = 0 → mvP4 γ n ≤ 0)
    {s:Set G} {H:Subgroup G} [Fintype H] (hs:s ⊆ H) {n:A →₀ ℕ} (hn:gramEqDet c n ∈ addSg22 B s) :
    mvP4 γ n ≤ 0 := by
  have hCombE:gramEqDet c (trace H n) = 0 := by
    rw [← trEqZero25 hs hn, trEqMove, trEqMove]
    exact (map_sum (toFunZero5 c) _ _).trans (Finset.sum_congr rfl fun h _ => move33 hc h n)
  have hSphereMem:mvP4 γ (trace H n) = Fintype.card H*mvP4 γ n := by
    rw [trEqMove, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (toFunMvP γ) _ _).trans (Finset.sum_congr rfl fun h _ => mvP199 hγ h n)
  have hcard:(0:ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (hSphereMem ▸ algMap130 _ hCombE) hcard
omit [MulAction G A] in
/-- 用条件集定义addSMon3 -/
private noncomputable def addSMon3 (G:Type*) [Group G] [MulAction G B] (c:A → B →₀ ℤ) (γ:A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) := {
  carrier := {x | ∃ (s:Finset G) (n:A →₀ ℕ), gramEqDet c n-x.1 ∈ addSg22 B (s:Set G) ∧ mvP4 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [gramEqDet], by simp [mvP4]⟩, add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n+m, ?_, by rw [mvP49, hn', hm', Prod.snd_add]⟩
    rw [add7, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (addSgBd7 Set.subset_union_left hn) (addSgBd7 Set.subset_union_right hm) }
omit [MulAction G A] in
/-- 化简证gramEqDet属于addSMon3 -/
private theorem mvPMemSMon2 (c:A → B →₀ ℤ) (γ:A → ℝ) (n:A →₀ ℕ) :
    (gramEqDet c n, mvP4 γ n) ∈ addSMon3 G c γ :=
  ⟨∅, n, by simp, rfl⟩
omit [MulAction G A] in
/-- 化简证差属于addSMon3 G c γ -/
private theorem finsuppSMon (c:A → B →₀ ℤ) (γ:A → ℝ) (g:G) (b:B) :
    (Finsupp.single b 1-Finsupp.single (g • b) 1, (0:ℝ)) ∈ addSMon3 G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [gramEqDet]⟩, by simp [mvP4]⟩
end Symmetry
/-- 选取函数f控制γ a -/
theorem sum166 {G:Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG: ∀ s:Finset G, Finite (Subgroup.closure (s:Set G)))
    (c:A → B →₀ ℤ) (γ:A → ℝ)
    (hc: ∀ (g:G) a b, c (g • a) (g • b) = c a b) (hγ: ∀ (g:G) a, γ (g • a) = γ a)
    (algMap130: ∀ n:A →₀ ℕ, gramEqDet c n = 0 → (n.sum fun a k => (k:ℝ)*γ a) ≤ 0)
    (pos: ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1) (neg: ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) :
    ∃ f:B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k:ℝ)*f b) ∧ ∀ (g:G) b, f (g • b) = f b := by
  have hSphereMem:AddSMon3 (addSMon3 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s:Set G))
    exact mvPNonpos3 hc hγ algMap130 Subgroup.subset_closure (by simpa using hn)
  have hallAux: ∀ v, ∃ t, (v, t) ∈ addSMon3 G c γ := fun v => by
    obtain ⟨n, rfl⟩ := vE44 pos neg v
    exact ⟨_, mvPMemSMon2 c γ n⟩
  obtain ⟨F, hF⟩ := hSphereMem.exLogPos hallAux
  have hdrop: ∀ (g:G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (finsuppSMon c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (hdrop g b) ?_⟩
  · rw [← sum335]
    simpa [finsupp3, mvPEqMul12] using hF _ _ (mvPMemSMon2 c γ (Finsupp.single a 1))
  · simpa using hdrop g⁻¹ (g • b)
end APF.AddNsmulMem
end

/- P.M60539 -/
section
open scoped BigOperators
noncomputable section
namespace APF
universe u
open Classical in
/-- 按条件分段定义mat76 -/
def mat76 (R:Type) [CommRing R] {ι κ:Type} (f:κ → ι):Matrix κ ι R := fun k i => if i = f k then 1 else 0
/-- 分类得(mat76 R f).map φ=mat76 S f -/
theorem matE112 {R S:Type} [CommRing R] [CommRing S] {ι κ:Type} (φ:R →+* S) (f:κ → ι) :
    (mat76 R f).map φ = mat76 S f := by
  ext k i; simp only [mat76, Matrix.map_apply]; split_ifs <;> simp
/-- 化简得mat76 R f*t=t.submatrix f id -/
theorem matEqSubmat {R:Type} [CommRing R] {ι κ μ:Type} [Fintype ι] (f:κ → ι) (t:Matrix ι μ R) :
    mat76 R f*t = t.submatrix f id := by
  classical
  ext k m; simp [mat76, Matrix.mul_apply]
/-- 用外延性证积为一 -/
theorem matEqOne21 {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [DecidableEq κ] {f:κ → ι}
    (hf:Function.Injective f):mat76 R f*(mat76 R f).transpose = 1 := by
  ext k m; simp [matEqSubmat, mat76, Matrix.one_apply, hf.eq_iff]
/-- 用外延性证求和为一 -/
theorem matEqOne32 (R:Type) [CommRing R] (ι J:Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j:J, (mat76 R fun i:ι => (i, j)).transpose*mat76 R (fun i:ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi:i = i' <;> by_cases hj:j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, mat76, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
/-- 用外延性证求和为一 -/
theorem matEqOne16 (R:Type) [CommRing R] (ι:Type) [Fintype ι] [DecidableEq ι] :
    ∑ j:ι, (mat76 R fun _:Unit => j).transpose*mat76 R (fun _:Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, mat76, Matrix.one_apply, @eq_comm _ i']
section Action
variable {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W]
  {ι κ μ:Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
/-- 逐点，把arAct化为x (f k) -/
theorem arAct19 (f:κ → ι) (x:ι → W):arAct W (mat76 R f) x = fun k => x (f k) := by
  classical
  funext k; simp [arEqSum, mat76]
end Action
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 归纳证属于(s.inf A).1的判据 -/
theorem infIff {J:Type} {s:Finset J} {A:J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.inf_insert, ih]
/-- 推出(B.comap t).map t≤B -/
theorem comapLeB (t:Matrix κ ι R) (B:M.Sub κ):(B.comap t).map t ≤ B := comapSmIff3.2 le_rfl
/-- 推出A≤(A.map t).comap t -/
theorem aLeSm (t:Matrix κ ι R) (A:M.Sub ι):A ≤ (A.map t).comap t := comapSmIff3.1 le_rfl
/-- 用交控制映射 -/
theorem leInfInfLeLeftLe (t:Matrix κ ι R) (A B:M.Sub ι):(A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (monoE t inf_le_left) (monoE t inf_le_right)
/-- 改写得A.map (c•t)≤A.map t -/
theorem matLeS (c:R) (t:Matrix κ ι R) (A:M.Sub ι):A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [actE, map_smul]⟩
/-- 改写证逆像为底元 -/
theorem comapSmEqBot [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1) :
    comap t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => subIff3.2 <| by
    rw [← arEqEval (R := R) x, ← h, arActE, subIff3.1 (sysActIff.1 hx), LinearMap.map_zero]
/-- 改写证映射为顶元 -/
theorem subEqTop5 [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:t*s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨arAct M.W s y, xMemSub _, by rw [← arActE, h, arEqEval]⟩
/-- 将A.map化为交 -/
theorem comapSm13 [DecidableEq ι] [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (A:M.Sub ι):A.map t = comap (1-t*s) ⊥ ⊓ A.comap s := by
  refine aEqB fun y => ?_
  simp only [specIffTop, iffIff, sysActIff, subIff3, arAct8, arEqEval, arActE, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← arActE s, h, arEqEval]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩
/-- 改写证属于B.comap的判据 -/
theorem comapSmIff4 {f:κ → ι} {B:M.Sub κ} {x} :
    x ∈ (B.comap (mat76 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [sysActIff, arAct19]
/-- 逐点得(pow ι U).map t≤pow κ U -/
theorem arMemLe (t:Matrix κ ι R) (U:M.Sub Unit):(pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine evalSm3.2 fun k => ?_
  have:(fun _:Unit => arAct M.W t x k) = ∑ i, t k i • fun _:Unit => x i := by
    funext; simp [arEqSum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (evalSm3.1 hx i)
/-- 改写得(pow ι U).map t=pow κ U -/
theorem powEqObj [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:t*s = 1) (U:M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (arMemLe t U) <| by
    rw [← matEqS (pow κ U), ← h, ← hIdL]
    exact monoE t (arMemLe s U)
/-- 改写得pow Unit U=U -/
theorem nId (U:M.Sub Unit):pow Unit U = U :=
  aEqB fun x => by rw [evalSm3]; exact ⟨fun h => h (), fun h _ => h⟩
/-- 逐点，把映射化为直和 -/
theorem dirSubmodules6 {ι' κ':Type} [Fintype ι'] [Fintype κ'] (t:Matrix κ ι R) (t':Matrix κ' ι' R)
    (A:M.Sub ι) (A':M.Sub ι') :
    (A.directSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).directSum (A'.map t') := by
  refine aEqB fun y => ?_
  simp only [specIffTop, dirIffInl, arEqElim2, arEqZero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
/-- 按定义，把映射化为并 -/
theorem directSumSubmsId {ι':Type} [Fintype ι'] (t:Matrix κ ι R) (t':Matrix κ ι' R)
    (A:M.Sub ι) (A':M.Sub ι'):(A.directSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine aEqB fun y => ?_
  simp only [specIffTop, dirIffInl, addIff3, arAct6]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
/-- 把pi A化为下确界 -/
theorem prodEqUniv {J:Type} [Fintype J] (A:J → M.Sub ι) :
    pi A = Finset.univ.inf fun j => (A j).comap (mat76 R fun i => (i, j)) :=
  aEqB fun x => by simp only [smsIff, infIff, sysActIff, Finset.mem_univ, forall_true_left, arAct19]
/-- 用B控制下确界 -/
theorem univLeB [DecidableEq κ] {J:Type} [Fintype J] (P:J → Matrix ι κ R) (I:J → Matrix κ ι R)
    (h: ∑ j, I j*P j = 1) {A:J → M.Sub ι} {B:M.Sub κ} (hA: ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap (P j)) ≤ B := by
  intro x hx
  have hsum: ∀ s:Finset J, arAct M.W (∑ j ∈ s, I j*P j) x = ∑ j ∈ s, arAct M.W (I j) (arAct M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, arAct5, arActE, ih]
  rw [← arEqEval (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, infIff.1 hx j hj, rfl⟩
/-- 分类时用pi A控制映射 -/
theorem matLeProdSubms {J:Type} [Fintype J] (A:J → M.Sub ι) (j:J) :
    (A j).map (mat76 R fun i => (i, j)).transpose ≤ pi A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine smsIff.2 fun j' => ?_
  by_cases h:j' = j
  · simpa [arEqSum, mat76, h] using hx
  · simp only [arEqSum, mat76, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
/-- 分类时用下确界控制映射 -/
theorem matLeUniv (U:ι → M.Sub Unit) (j:ι):(U j).map (mat76 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap (mat76 R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine infIff.2 fun j' _ => comapSmIff4.2 ?_
  by_cases h:j' = j
  · simpa [arEqSum, mat76, h] using hx
  · simp only [arEqSum, mat76, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end SMS.Sub
end APF
end
end

/- P.M51352 -/
section
open scoped ENNReal BigOperators
noncomputable section
namespace APF.RelEdist
universe u
open SMS SMS.Sub
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 子模系中有M.rel A A=0 -/
theorem relEqZero2 (A:M.toSMS.Sub ι):M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl
/-- 化简得M.rel (A⊔B) B=M.rel A B -/
theorem relE (A B:M.toSMS.Sub ι):M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matEqS, comapIffVal4] using M.rel_map 1 A B
/-- 改写得M.rel A B=M.rel A B' -/
theorem rel3 {A B B':M.toSMS.Sub ι} (h:A ⊓ B = A ⊓ B'):M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]
/-- 改写得M.rel A B≤M.rel A' B -/
theorem relBd3 {A A':M.toSMS.Sub ι} (h:A ≤ A') (B:M.toSMS.Sub ι):M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel3 M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (relE M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B)+M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf _ _
/-- 改写得M.rel A B'≤M.rel A B -/
theorem relBd (A:M.toSMS.Sub ι) {B B':M.toSMS.Sub ι} (h:B ≤ B'):M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add
/-- 推出M.rel A B≤M.rel A' B' -/
theorem relBd11 {A A' B B':M.toSMS.Sub ι} (hA:A ≤ A') (hB:B' ≤ B):M.rel A B ≤ M.rel A' B' :=
  (relBd3 M hA B).trans (relBd M A' hB)
/-- 推出M.rel A C≤M.rel A B+M.rel B C -/
theorem relBd2 (A B C:M.toSMS.Sub ι):M.rel A C ≤ M.rel A B+M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := relBd M A inf_le_right
    _ = M.rel A (A ⊓ B)+M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B+M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B+M.rel B C := add_le_add le_rfl (relBd3 M inf_le_right C)
/-- 用M.rel A B控制M.rel -/
theorem relBd7 (A B C:M.toSMS.Sub ι):M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel3 M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (relBd3 M inf_le_left B)
/-- 用M.rel A B控制M.rel -/
theorem relLeReal (A B C:M.toSMS.Sub ι):M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (relBd3 M (sup_le_sup_left le_sup_right A) _).trans
    ((relE M A (B ⊔ C)).trans_le (relBd M A le_sup_left))
/-- 改写证证rel对并次可加 -/
theorem relBd9 (A A' B B':M.toSMS.Sub ι):M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A'+M.rel B B' := by
  refine (relBd2 M _ (A' ⊔ B) _).trans (add_le_add (relLeReal M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact relLeReal M _ _ _
/-- 改写证证rel对交次可加 -/
theorem relBd15 (A A' B B':M.toSMS.Sub ι):M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A'+M.rel B B' := by
  refine (relBd2 M _ (A' ⊓ B) _).trans (add_le_add (relBd7 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact relBd7 M _ _ _
/-- 改写证映射后rel不变 -/
theorem rel6 (t:Matrix κ ι R) (A:M.toSMS.Sub ι) (B:M.toSMS.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, relE]
/-- 用M.rel A B控制M.rel -/
theorem relBd5 (t:Matrix κ ι R) (A B:M.toSMS.Sub ι):M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel6 M t A _).trans_le (relBd M A (aLeSm t B))
/-- 用M.rel A B控制M.rel -/
theorem relBd8 (t:Matrix κ ι R) (A B:M.toSMS.Sub κ):M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  (rel6 M t _ B).ge.trans (relBd3 M (comapLeB t A) B)
/-- 逐点证逆像保持M.rel -/
theorem rel80 (e:κ ≃ ι) (A B:M.toSMS.Sub κ) :
    M.rel (A.comap (selA R e)) (B.comap (selA R e)) = M.rel A B := by
  have top:(⊤ : M.toSMS.Sub ι).map (selA R e) = ⊤ :=
    top_unique fun y _ => selIff.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel6, comapEqSub, top, top_inf_eq]
/-- 用外延性，把映射化为C j -/
theorem mapEqSubmodules {J:Type} [Fintype J] {N:SMS.{u} R} (C:J → N.Sub ι) (j:J) :
    (Sub.pi C).map (selA R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => selIff.trans ⟨fun ⟨x, hx, e⟩ => e ▸ smsIff.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, smsIff.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h:j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem
/-- 分类证属于Sub.pi的判据 -/
theorem subIff47 {J:Type} [Fintype J] [DecidableEq J] {N:SMS.{u} R} {A B:J → N.Sub ι} {s:Finset J}
    {x}:x ∈ (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.pi A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [smsIff, smsIff, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h:j ∈ s <;> simp [h]
/-- 将M.rel展开为有限和 -/
theorem rel74 {J:Type} [Fintype J] [DecidableEq J] (A B:J → M.toSMS.Sub ι) (s:Finset J) :
    M.rel (Sub.pi A) (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using relEqZero2 M _
  | insert j s hj ih =>
    have cut:(Sub.pi fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).comap (selA R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [iffIff, subIff47, subIff47, Finset.forall_mem_insert, comapSmIff2]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le:(Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.pi A :=
      fun x hx => (subIff47.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf, ← rel6, mapEqSubmodules, Finset.sum_insert hj, add_comm]
    simp [hj]
/-- 将M.rel展开为求和 -/
theorem rel12 {J:Type} [Fintype J] (A B:J → M.toSMS.Sub ι) :
    M.rel (Sub.pi A) (Sub.pi B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel74, ← M.rel_inf, ← subE8]
  simp
/-- 将M.rel化为积 -/
theorem relEqCard2 (A B:M.toSMS.Sub κ):M.rel (A.mvPIffEval ι) (B.mvPIffEval ι) = Fintype.card ι*M.rel A B := by
  refine (rel80 M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel12, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 用外延性，将M.rel化为积 -/
theorem relEqCard3 (ι:Type) [Fintype ι] (U V:M.toSMS.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι*M.rel U V := by
  have pow: ∀ X:M.toSMS.Sub Unit, X.pow ι = (Sub.pi fun _:ι => X).comap (selA R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [evalSm3, comapSmIff2, smsIff]; rfl
  rw [pow, pow, rel80, rel12, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 将rel的底元值化为rel -/
theorem rel43 (A:M.toSMS.Sub ι) (B:M.toSMS.Sub κ):M.rel (A.directSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left:(A.directSum B).map (selA R Sum.inl) = A := Sub.ext fun y => selIff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right:((⊥ : M.toSMS.Sub ι).directSum B).map (selA R Sum.inr) = B := Sub.ext fun y => selIff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toSMS.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁:M.rel (A.directSum B) ((⊥ : M.toSMS.Sub ι).directSum B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel6]
    refine rel3 M ?_
    simp only [dirEqComap]
    ac_rfl
  have h₂:M.rel ((⊥ : M.toSMS.Sub ι).directSum B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel6]
    refine rel3 M ?_
    rw [← subEqBot12, dirSubmodules3]
    simp only [dirEqComap, inf_idem, comapSmId3, inf_assoc]
  rw [M.rel_add bot_le (dirBd bot_le le_rfl), h₁, h₂]
/-- 用外延性得M.rel A' B=M.rel A B' -/
theorem rel75 {g:(ι → M.W) →ₗ[R] (κ → M.W)} {Γ:M.toSMS.Sub (ι ⊕ κ)}
    (hΓ: ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B':M.toSMS.Sub ι}
    {A' B:M.toSMS.Sub κ} (hA:A'.1 = A.1.map g) (hB:B'.1 = B.1.comap g):M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.comap (selA R Sum.inl)
  have hG: ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) comapSmIff2
  have left:G.map (selA R Sum.inl) = A := Sub.ext fun y => selIff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right:G.map (selA R Sum.inr) = A' := Sub.ext fun y => by
    rw [selIff, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel6, rel6]
  refine rel3 M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine comapSmIff2.trans (Iff.trans ?_ comapSmIff2.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]
/-- 按定义核对M.rel的等式 -/
theorem rel52 (t:Matrix κ ι M.toSMS.saEnd) (A:M.toSMS.Sub ι) (B:M.toSMS.Sub κ) :
    M.rel (A.sub34 t) B = M.rel A (B.sub53 t) := by
  obtain ⟨Γ, hΓ, mem⟩ := inrIff3 t
  exact rel75 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl
/-- 逐点核对M.rel的等式 -/
theorem rel24 (f:M.toSMS.saEnd) (A B:M.toSMS.Sub ι) :
    M.rel (A.sub3 f) B = M.rel A (B.sub18 f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := inrIff3 (Matrix.diagonal fun _:ι => f)
  have diag:linProj (Matrix.diagonal fun _:ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [sum15, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel75 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl
end APF.RelEdist
end
end

/- P.M71159 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.RelEdist
universe u
variable {R:Type} [CommRing R] {M:MSys.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 改写估计和的上界 -/
theorem relBd4 (A B C:M.toSMS.Sub ι) :
    M.rel A C+M.rel C A ≤ M.rel A B+M.rel B A+(M.rel B C+M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (relBd2 M A B C) (relBd2 M C B A)
/-- 给出子模系条件 -/
scoped instance instEMetricSpaceSub:PseudoEMetricSpace (M.toSMS.Sub ι) where
  edist A B := M.rel A B+M.rel B A
  edist_self A := by rw [relEqZero2, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := relBd4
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
/-- 用存在性刻画CauchySeq -/
theorem cauchyIffRel {A:ℕ → M.toSMS.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (relLeEdist _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ/2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)
/-- 双向比较得B=C -/
theorem bEqC2 {N:CMS.{u} R} {α:Type*} {l:Filter α} [l.NeBot] {A:α → N.toSMS.Sub ι}
    {B C:N.toSMS.Sub ι} (hB:Tendsto A l (𝓝 B)) (hC:Tendsto A l (𝓝 C)):B = C := by
  have h:edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)
/-- 化简证环化简证函数连续 -/
theorem contGtRel:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1+(M.rel q.1 q.2+M.rel q.2 p.2) :=
        (relBd2 M _ q.1 _).trans (add_le_add le_rfl (relBd2 M _ _ _))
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
theorem contGt6 {f:M.toSMS.Sub ι → M.toSMS.Sub ι → M.toSMS.Sub ι}
    (h: ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A'+M.rel B B') :
    Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))
section Tendsto
variable {α:Type*} {l:Filter α} {A A':α → M.toSMS.Sub ι} {S S':M.toSMS.Sub ι} {B:α → M.toSMS.Sub κ}
  {T:M.toSMS.Sub κ}
/-- 验证tendstoGtRel -/
theorem tendstoGtRel (h:Tendsto A l (𝓝 S)) (h':Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (contGtRel.tendsto (S, S')).comp (h.prodMk_nhds h')
/-- 验证tendstoGt4 -/
theorem tendstoGt4 (t:Matrix κ ι R) (h:Tendsto A l (𝓝 S)):Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((cont21 (relBd5 M t)).tendsto S).comp h
/-- 验证tendstoGtSm -/
theorem tendstoGtSm (t:Matrix κ ι R) (h:Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap t) l (𝓝 (T.comap t)) :=
  ((cont21 (relBd8 M t)).tendsto T).comp h
/-- 由comp_def推得tendstoGt2 -/
theorem tendstoGt2 (h:Tendsto A l (𝓝 S)) (h':Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((contGt6 (relBd15 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
/-- 由comp_def推得tendstoGt11 -/
theorem tendstoGt11 (h:Tendsto A l (𝓝 S)) (h':Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((contGt6 (relBd9 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto
/-- 选取函数D控制M.rel -/
private theorem subLeRel4 (hM:M.IsComplete) (u:ℕ → M.toSMS.Sub ι) (h: ∑' j, M.rel (u (j+1)) (u j) ≠ ∞) :
    ∃ D:ℕ → M.toSMS.Sub ι, ∀ n, (∀ k, M.rel (u (k+n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j+n+1)) (u (j+n)) := by
  have run: ∀ n k, M.rel (partialSups (fun j => u (j+n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j+n+1)) (u (j+n)) := fun n k => by
    induction k with
    | zero => simpa using relEqZero2 M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (relBd2 M _ (partialSups (fun j => u (j+n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, relE, Nat.add_right_comm]
      exact relBd M _ (le_partialSups (fun j => u (j+n)) k)
  have hb: ∀ n k, M.rel (partialSups (fun j => u (j+n)) k) (u n) ≤ ∑' j, M.rel (u (j+n+1)) (u (j+n)) :=
    fun n k => (run n k).trans (sum_le_tsum _)
  have hfin: ∀ n, ∑' j, M.rel (u (j+n+1)) (u (j+n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j+1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j+n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (relBd3 M (le_partialSups (fun j => u (j+n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (relBd2 M _ _ _).trans (add_le_add le_rfl (hb n k))
/-- 推出∃E,Tendsto u atTop (𝓝 E) -/
private theorem exTendstoTop (hM:M.IsComplete) (u:ℕ → M.toSMS.Sub ι)
    (h: ∑' j, edist (u j) (u (j+1)) ≠ ∞): ∃ E, Tendsto u atTop (𝓝 E) := by
  have h': ∑' j, M.rel (u (j+1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (tsum_le_tsum fun j => relLeEdist2 _ _)
  obtain ⟨D, hD⟩ := subLeRel4 hM u h'
  have hValEqOne:Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E:ℕ → M.toSMS.Sub ι := fun n => (Finset.range (n+1)).inf D
  have hE:Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hWittVecGt: ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have algebraMapRatFunc_6: ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.rel_eq_zero_of_le le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using relBd15 M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n-k)
  have hbdAux: ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j+1)) (u j) + ∑' j, edist (u j) (u (j+1)) := fun n => by
    refine (relBd2 M _ (u 0) _).trans (add_le_add ((relBd3 M (hWittVecGt 0) _).trans (hD 0).2) ?_)
    refine (relBd2 M _ (u n) _).trans ?_
    rw [algebraMapRatFunc_6, add_zero]
    exact (relLeEdist _ _).trans ((edist_le_range_sum_edist u n).trans (sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hbdAux))
  refine ⟨F, filterIff.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hValEqOne) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [algebraMapRatFunc_6] using relBd2 M (u n) (E n) F
  · simpa [hF] using (relBd2 M F (E n) (u n)).trans (add_le_add le_rfl (relBd3 M (hWittVecGt n) _))
/-- 推出CompleteSpace (M.toSMS.Sub ι) -/
theorem instCompleteSpaceSub (hM:M.IsComplete):CompleteSpace (M.toSMS.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹^n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => exTendstoTop hM u ?_
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j => (hu j j (j+1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
/-- 推出∃B,Tendsto A atTop (𝓝 B) -/
theorem exLimSig (hM:M.IsComplete) {A:ℕ → M.toSMS.Sub ι} (hA:CauchySeq A): ∃ B, Tendsto A atTop (𝓝 B) :=
  have := instCompleteSpaceSub (ι := ι) hM
  cauchySeq_tendsto_of_complete hA
/-- 反证得∃k,∀m,a m≤ε+a k -/
private theorem addBd430 {a:ℕ → ℝ≥0∞} (h:(⨆ n, a n) ≠ ∞) {ε:ℝ≥0∞} (hε:0 < ε) :
    ∃ k, ∀ m, a m ≤ ε+a k := by
  obtain ⟨k, hk⟩: ∃ k, ⨆ n, a n < a k+ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩
/-- 改写得CauchySeq A -/
theorem cauchySeq6 {A:ℕ → M.toSMS.Sub ι} (hA:Monotone A) (h:(⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine cauchyIffRel.2 fun ε hε => (addBd430 h hε).imp fun k hk m hm n hn => ?_
  refine (relBd M _ (hA hn)).trans ?_
  have fin:M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m
/-- 改写得CauchySeq A -/
theorem cauchySeq4 {A:ℕ → M.toSMS.Sub ι} (hA:Antitone A) (h:(⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine cauchyIffRel.2 fun ε hε => (addBd430 h hε).imp fun k hk m hm n hn => ?_
  refine (relBd3 M (hA hm) _).trans ?_
  have fin:M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n
/-- 由单调性证M完备 -/
theorem cauchyNhds (h: ∀ ι [Fintype ι] (A:ℕ → M.toSMS.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.IsComplete where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeq6 hA hb)
    refine ⟨B, fun n => ?_, by simpa [relEqZero2] using tendstoGtRel (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtRel (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeq4 hA hb)
    refine ⟨B, fun n => ?_, by simpa [relEqZero2] using tendstoGtRel hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtRel hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le (hA hm)
end APF.RelEdist
end
end

/- P.M54279 -/
section
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.RelEdist
universe u
variable {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由B和of_le构造congr -/
def congr (M:MSys.{u} R):M.toSMS.RealZMODCond where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((relBd2 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((relBd7 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((relLeReal M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((relBd5 M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((relBd8 M t _ _).trans h.le)
/-- 化简得M.rel A B≤M.rel A' B' -/
theorem relBd63 {M:MSys.{u} R} {A A' B B':M.toSMS.Sub ι} (hA:M.rel A A' = 0) (hB:M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (relBd2 M A A' B).trans (add_le_add le_rfl (relBd2 M A' B' B))
/-- 改写得SMSMap2 N r -/
theorem infEqLeftInfLeRight {M:MSys.{u} R} {N:SMS.{u} R} (φ:M.toSMS.Hom N)
    (hs: ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r: ∀ {ι:Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr: ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B):SMSMap2 N r where
  relEqZero {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.appE, hr, M.rel_eq_zero_of_le inf_le_right]
  hRelE {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.appE, hr, hr, M.rel_inf]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.appE, ← φ.appE, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.app_map, ← φ.appE3, ← φ.app_comap, hr, hr, M.rel_map]
/-- 化简证N完备 -/
theorem appFilterIff {M N:MSys.{u} R} (hM:M.IsComplete) (φ:M.toSMS.Hom N.toSMS)
    (hs: ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr: ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B):N.IsComplete :=
  cauchyNhds fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exLimSig hM (A := A) (by simpa only [cauchyIffRel, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [filterIff, ← hA, hr] using hB⟩
/-- 使N.rel与M.rel A B相等 -/
theorem surjEqRel (M:MSys.{u} R) (h:M.IsComplete): ∃ (N:CMS.{u} R) (φ:M.toSMS.Hom N.toSMS),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toSMS.surjIff (congr M)
  choose σ hσ using hs
  have hr: ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (relBd63 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (relBd63 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs: ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P:MSys.{u} R := .srMap N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (infEqLeftInfLeRight φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, appFilterIff (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀
section Extend
variable {M:SMS.{u} R} {N:MSys.{u} R} {P:CMS.{u} R} {φ:M.Hom N.toSMS} {ψ:M.Hom P.toSMS} {c:ℝ≥0}
/-- 选取函数A满足Tendsto -/
theorem subGtApp2 (hφ: ∀ B:N.toSMS.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B:N.toSMS.Sub ι) :
    ∃ A:ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h:B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩
/-- 验证tendstoGtMul3 -/
theorem tendstoGtMul3 {α:Type*} {l:Filter α} {a:α → ℝ≥0∞} {b:ℝ≥0∞} (c:ℝ≥0) (h:Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c*a x) l (𝓝 (c*b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)
/-- 选取函数C满足Tendsto -/
theorem subGtApp (h: ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c*N.rel (φ.app ι A) (φ.app ι B))
    {B:N.toSMS.Sub ι} (hB: ∃ A:ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C:P.toSMS.Sub ι, ∀ A:ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have rangeBd2:CauchySeq fun n => ψ.app ι (A₀ n) := cauchyIffRel.2 fun ε hε => by
    have lim := tendstoGtMul3 c (tendstoGtRel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [relEqZero2, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exLimSig P.complete rangeBd2
  refine ⟨C, fun A hA => filterIff.2 ?_⟩
  have opTgt:Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edistEqRel, h, ← mul_add, relEqZero2, add_zero, mul_zero] using tendstoGtMul3 c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edistEqRel] using opTgt.add (filterIff.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C
/-- 使χ.app与ψ.app ι A相等 -/
theorem appEqRel (hφ: ∀ ι [Fintype ι] (B:N.toSMS.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h: ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c*N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ:N.toSMS.Hom P.toSMS, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c*N.rel A B := by
  have seq := fun ι [Fintype ι] => subGtApp2 (hφ ι)
  choose f hf using fun ι [Fintype ι] B => subGtApp (h ι) (seq ι B)
  have ext: ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    bEqC2 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ:N.toSMS.Hom P.toSMS :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine bEqC2 (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendstoGt11 hA hB)) ?_
            simpa using tendstoGt11 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine bEqC2 (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendstoGt2 hA hB)) ?_
            simpa using tendstoGt2 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      app_map {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine bEqC2 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.app_map] using tendstoGt4 t hA)) ?_
        simp only [ψ.app_map]
        exact tendstoGt4 t (hf ι X A hA)
      app_comap {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine bEqC2 (hf ι _ (fun n => (A n).comap t)
          (by simpa only [φ.app_comap] using tendstoGtSm t hA)) ?_
        simp only [ψ.app_comap]
        exact tendstoGtSm t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => SMS.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendstoGtRel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendstoGtMul3 c (tendstoGtRel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine bEqC2 ?_ (hf ι X A hA)
    simpa only [filterIff, ← ext', scale, ← mul_add, mul_zero] using tendstoGtMul3 c (filterIff.1 hA)
end Extend
end APF.RelEdist
end
end

/- P.M68011 -/
section
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.RelEdist
universe u
open SMS
variable {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [Fintype κ]
section Ultra
variable {I:Type} (𝒰:Ultrafilter I)
/-- 取tendstoGt为(𝒰.map a).lim -/
def tendstoGt (a:I → ℝ≥0∞):ℝ≥0∞ := (𝒰.map a).lim
/-- 子模系中a的收敛性 -/
theorem tendstoTendstoGt (a:I → ℝ≥0∞):Tendsto a 𝒰 (𝓝 (tendstoGt 𝒰 a)) := (𝒰.map a).le_nhds_lim
/-- 将tendstoGt值化为c -/
theorem tendstoGtEqC (c:ℝ≥0∞):tendstoGt 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) tendsto_const_nhds
/-- 证明tendstoGt保持加法 -/
theorem tendstoGtE3 (a b:I → ℝ≥0∞):tendstoGt 𝒰 (fun i => a i+b i) = tendstoGt 𝒰 a+tendstoGt 𝒰 b :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) ((tendstoTendstoGt 𝒰 a).add (tendstoTendstoGt 𝒰 b))
variable (M:I → MSys.{u} R)
/-- 由tendstoGt构造tendstoGtRel15 -/
def tendstoGtRel15 {ι:Type} [Fintype ι] (X Y:(SMS.prodSubms fun i => (M i).toSMS).Sub ι):ℝ≥0∞ :=
  tendstoGt 𝒰 fun i => (M i).rel (sub52 X i) (sub52 Y i)
/-- 改写求tendstoGtRel15的值 -/
theorem tendstoGtE2 (S T: ∀ i, (M i).toSMS.Sub ι) :
    tendstoGtRel15 𝒰 M (prodSubmsSub S) (prodSubmsSub T) = tendstoGt 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [tendstoGtRel15, sE10, sE10]
/-- 构造SMSMap2所需见证 -/
theorem smsGtRel:SMSMap2 (SMS.prodSubms fun i => (M i).toSMS) (tendstoGtRel15 𝒰 M) where
  relEqZero {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := bijSub.2 X
    obtain ⟨T, rfl⟩ := bijSub.2 Y
    simp only [tendstoGtE2, fun i => (M i).rel_eq_zero_of_le (iffSubIffSub.1 h i), tendstoGtEqC]
  hRelE X Y := by
    obtain ⟨S, rfl⟩ := bijSub.2 X
    obtain ⟨T, rfl⟩ := bijSub.2 Y
    simp only [← mapInfSubEq, tendstoGtE2, Pi.inf_apply, MSys.rel_inf]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := bijSub.2 X
    obtain ⟨T, rfl⟩ := bijSub.2 Y
    obtain ⟨U, rfl⟩ := bijSub.2 Z
    simp only [tendstoGtE2, fun i => (M i).rel_add (iffSubIffSub.1 h i) (iffSubIffSub.1 h' i), tendstoGtE3]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := bijSub.2 X
    obtain ⟨T, rfl⟩ := bijSub.2 Y
    simp only [← subTheoreGt, ← comapSm9, ← mapSupSubEq, tendstoGtE2, Pi.sup_apply, MSys.rel_map]
/-- 定义ultra -/
def ultra:MSys.{u} R := .srMap _ (tendstoGtRel15 𝒰 M) (smsGtRel 𝒰 M)
end Ultra
section Closure
variable {M:SMS.{u} R} {Q:MSys.{u} R} (φ:M.Hom Q.toSMS)
/-- 由单调性验证SMSMap2 -/
theorem relGt9:SMSMap2 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  relEqZero h := Q.rel_eq_zero_of_le (φ.mono h)
  hRelE A B := by rw [φ.appE, Q.rel_inf]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.appE3, φ.app_map, φ.app_comap, Q.rel_map]
/-- 要求存在A满足所列等式 -/
def StepIci (X:Q.toSMS.Sub ι):Prop := ∃ A:ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)
/-- 用条件集定义sm416 -/
def sm416 (ι:Type):Set (Submodule R (ι → Q.W)) := {X | ∃ h:X ∈ Q.D ι, ∀ [Fintype ι], StepIci φ ⟨X, h⟩}
variable {φ} in
omit [Fintype ι] in
/-- 分情形证属于sm416的判据 -/
theorem smIff59 [i:Fintype ι] {X:Q.toSMS.Sub ι}:X.1 ∈ sm416 φ ι ↔ StepIci φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩
/-- 推出StepIci φ (φ.app ι A) -/
theorem appA4 (A:M.Sub ι):StepIci φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩
/-- 推出SmBotInfBotMem R Q.W (sm416 φ) -/
theorem sm428:SmBotInfBotMem R Q.W (sm416 φ) where
  bot_mem ι _ := (smIff59 (X := ⊥)).2 (by simpa using appA4 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (smIff59 (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendstoGt2 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (smIff59 (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendstoGt11 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (smIff59 (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.app_map] using tendstoGt4 t hA⟩
  aMemComap t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (smIff59 (X := Sub.comap t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap t, by simpa only [φ.app_comap] using tendstoGtSm t hA⟩
/-- 定义sms18 -/
def sms18:SMS.{u} R := .srMap Q.W (sm416 φ) (sm428 φ)
/-- 由app构造sms15 -/
def sms15:(sms18 φ).Hom Q.toSMS where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
/-- 由A和B构造submSys17 -/
def submSys17:M.Hom (sms18 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, smIff59.2 (appA4 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appE3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appE A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
/-- 定义smsRelGt -/
def smsRelGt:MSys.{u} R := .srMap (sms18 φ) _ (relGt9 (sms15 φ))
/-- 选取A控制扩展距离 -/
theorem genEqEval (X:(smsRelGt φ).toSMS.Sub ι) {ε:ℝ≥0∞} (hε:0 < ε) :
    ∃ A, edist (φ.app ι A) ((sms15 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (smIff59 (X := (sms15 φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩
/-- 改写得CauchySeq a -/
theorem cauchySeq2 {α:Type*} [UniformSpace α] {a b:ℕ → α} (hb:CauchySeq b)
    (h:Tendsto (fun n => (a n, b n)) atTop (uniformity α)):CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm
/-- 推出(smsRelGt φ).IsComplete -/
theorem eNNRealInvPos (h: ∀ ι [Fintype ι] (A:ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)):(smsRelGt φ).IsComplete :=
  cauchyNhds fun ι _ X hX => by
    choose A hA using fun n:ℕ => genEqEval φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have opTgt:Tendsto (fun n => (φ.app ι (A n), (sms15 φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX':CauchySeq fun n => (sms15 φ).app ι (X n) := cauchyIffRel.2 (cauchyIffRel.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeq2 hX' opTgt)
    exact ⟨⟨Y.1, smIff59.2 ⟨A, hY⟩⟩, filterIff.2 (filterIff.1 (hY.congr_uniformity opTgt) :)⟩
end Closure
/-- 通过prodSubms2构造wittVec3 -/
def wittVec3 (𝒰:Ultrafilter ℕ) (M:MSys.{u} R):M.toSMS.Hom (ultra 𝒰 fun _ => M).toSMS :=
  Hom.prodSubms2 fun _ => Hom.idA M.toSMS
/-- 把rel化为M.rel A B -/
theorem ultraEqRel (𝒰:Ultrafilter ℕ) (M:MSys.{u} R) (A B:M.toSMS.Sub ι) :
    (ultra 𝒰 fun _ => M).rel ((wittVec3 𝒰 M).app ι A) ((wittVec3 𝒰 M).app ι B) = M.rel A B :=
  (tendstoGtE2 𝒰 (fun _ => M) _ _).trans (tendstoGtEqC 𝒰 _)
/-- 由单调性证(β的收敛性 -/
theorem tendsto9 {𝒰:Ultrafilter ℕ} (h𝒰:(𝒰:Filter ℕ) ≤ atTop) {M:MSys.{u} R}
    {A:ℕ → M.toSMS.Sub ι} (hA:CauchySeq A) :
    Tendsto (β := (ultra 𝒰 fun _ => M).toSMS.Sub ι) (fun n => (wittVec3 𝒰 M).app ι (A n)) atTop
      (𝓝 (prodSubmsSub A)) := by
  refine filterIff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (tendstoGtE2 𝒰 (fun _ => M) _ _) (tendstoGtE2 𝒰 (fun _ => M) _ _)).trans
    (tendstoGtE3 𝒰 _ _).symm).trans_le (le_of_tendsto (tendstoTendstoGt 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰
/-- 选取N控制扩展距离 -/
theorem algIndepLeCard (M:MSys.{u} R): ∃ (N:CMS.{u} R) (φ:M.toSMS.Hom N.toSMS),
    (∀ ι [Fintype ι] (B:N.toSMS.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := wittVec3 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := surjEqRel (smsRelGt δ) <| eNNRealInvPos δ fun ι _ A hA =>
    ⟨_, tendsto9 Nat.hyperfilter_le_atTop (by simpa only [cauchyIffRel, δ, ultraEqRel] using hA)⟩
  refine ⟨N, φ.comp (submSys17 δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (ultraEqRel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := genEqEval δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩
end APF.RelEdist
end
end

/- P.M96151 -/
section
open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace APF.RelEdist
universe u
open SMS SMS.Sub
section CMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 将rel的底元值化为card -/
theorem relEqCard4:M.rel (⊤ : M.toSMS.Sub ι) ⊥ = Fintype.card ι*M.rel (⊤ : M.toSMS.Sub Unit) ⊥ := by
  rw [← relEqCard3, subEqTop3, subEqBot8]
/-- 改写证M.rel与∞不等 -/
theorem relNe23:M.rel (⊤ : M.toSMS.Sub ι) ⊥ ≠ ∞ := by
  rw [relEqCard4]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin
/-- 子模系中有M.rel A B≠∞ -/
theorem relNe (A B:M.toSMS.Sub ι):M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top relNe23 (relBd11 _ le_top bot_le)
/-- 推出(⨆ n,M.rel (A n) (B n))≠∞ -/
theorem relNe22 (A B:ℕ → M.toSMS.Sub ι):(⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top relNe23 (iSup_le fun _ => relBd11 _ le_top bot_le)
/-- 取lengthA为(M.rel A⊥).toReal -/
abbrev lengthA (A:M.toSMS.Sub ι):ℝ := (M.rel A ⊥).toReal
/-- 将lengthA化为和 -/
theorem rel41 (A B:M.toSMS.Sub ι):lengthA A = (M.rel A B).toReal+lengthA (A ⊓ B) := by
  rw [lengthA, M.rel_add bot_le (inf_le_left:A ⊓ B ≤ A), M.rel_inf,
    ENNReal.toReal_add (relNe _ _) (relNe _ _)]
/-- 将lengthA化为和 -/
theorem rel69 {A B:M.toSMS.Sub ι} (h:B ≤ A):lengthA A = (M.rel A B).toReal+lengthA B := by
  rw [rel41 A B, inf_eq_right.2 h]
/-- 改写证lengthA保持加法 -/
theorem add263 (A B:M.toSMS.Sub ι):lengthA (A ⊔ B)+lengthA (A ⊓ B) = lengthA A+lengthA B := by
  rw [rel69 (le_sup_right:B ≤ A ⊔ B), relE, rel41 A B, add_right_comm]
/-- 改写证lengthA严格单调 -/
theorem strictMonoSub2:StrictMono (lengthA:M.toSMS.Sub ι → ℝ) := fun A B h => by
  rw [rel69 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (relNe _ _)
/-- 选取B控制A n -/
theorem tendstoBd10 (A:ℕ → M.toSMS.Sub ι) (h:Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => lengthA (A n)) atTop (𝓝 (lengthA B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (relNe22 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (lengthA B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (rel69 (M.strict (hB n)))
/-- 选取B控制B -/
theorem tendstoBd11 (A:ℕ → M.toSMS.Sub ι) (h:Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => lengthA (A n)) atTop (𝓝 (lengthA B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (relNe22 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (lengthA B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (rel69 (M.strict (hB n))).symm
/-- 由val和strict构造sub125 -/
abbrev sub125:RLat (M.toSMS.Sub ι) where
  val := lengthA
  val_sup_add_val_inf := add263
  strict := strictMonoSub2
  up A h _ := tendstoBd10 A h
  down A h _ := tendstoBd11 A h
/-- 选取B使IsLUB s B -/
theorem exIsLUB (s:Set (M.toSMS.Sub ι)): ∃ B, IsLUB s B :=
  letI := sub125 (M := M) (ι := ι)
  RLat.exIsLUB2 s
/-- 选取B使IsGLB s B -/
theorem exIsGLB (s:Set (M.toSMS.Sub ι)): ∃ B, IsGLB s B :=
  letI := sub125 (M := M) (ι := ι)
  RLat.exIsGLB2 s
/-- 将lengthA化为和 -/
theorem add220 {A K:M.toSMS.Sub ι} {A':M.toSMS.Sub κ} (h:M.rel A' ⊥ = M.rel A K) :
    lengthA A = lengthA A'+lengthA (A ⊓ K) := by rw [rel41 A K, ← h]
end CMS
/-- 核对上确界与Sub.pi相等 -/
theorem sms2 {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R)
    (U:ι → M.Sub Unit): ⨆ i, (Sub.colImage (fun k => t k i) (U i)).1 =
      ((Sub.pi U).map (Matrix.of fun k (p:Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := scalarImIff.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, smsIff.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h:j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [arEqSum, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum:arAct M.W (Matrix.of fun k (p:Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [arEqSum, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (scalarImIff.2 ⟨_, smsIff.1 hx i, rfl⟩)
section strict6
variable {L L':Type*} [CRL L] [CRL L'] (f:BoundedLatticeHom L L') (hvAux: ∀ a, val (f a) = val a)
include hvAux
/-- 改写得f (⨆ j,a j)=⨆ j,f (a j) -/
theorem iSupLeClassEq {J:Sort*} (a:J → L):f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (RLat.aEqB3 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CRL.supStrictBd (fun j:PLift J => a j.down) hε
  rw [iSup_plift_down, ← hvAux (s.sup _), map_finset_sup] at hs
  rw [hvAux]
  exact hs.le.trans (add_le_add (RLat.strictMonotoneLe (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)
/-- 改写得f (⨅ j,a j)=⨅ j,f (a j) -/
theorem leInfClassEq {J:Sort*} (a:J → L):f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine RLat.aEqB3 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CRL.infLtAdd (fun j:PLift J => a j.down) hε
  rw [iInf_plift_down, ← hvAux (s.inf _), map_finset_inf] at hs
  rw [hvAux]
  exact (RLat.strictMonotoneLe (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end strict6
end APF.RelEdist
end
end

/- P.M76425 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 推出M.rel A C≤M.rel A B+M.rel B C -/
theorem relBd2 (A B C:M.toSMS.Sub ι):M.rel A C ≤ M.rel A B+M.rel B C := RelEdist.relBd2 M A B C
/-- 用M.rel A B控制M.rel -/
theorem relBd7 (A B C:M.toSMS.Sub ι):M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := RelEdist.relBd7 M A B C
/-- 用M.rel A B控制M.rel -/
theorem relLeReal (A B C:M.toSMS.Sub ι):M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := RelEdist.relLeReal M A B C
/-- 用M.rel A B控制M.rel -/
theorem relBd5 (t:Matrix κ ι R) (A B:M.toSMS.Sub ι):M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  RelEdist.relBd5 M t A B
/-- 用M.rel A B控制M.rel -/
theorem relBd8 (t:Matrix κ ι R) (A B:M.toSMS.Sub κ):M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  RelEdist.relBd8 M t A B
end MSys
section
namespace MSys
end MSys
open APF.MSys
variable {R:Type} [CommRing R]
/-- 使N.rel与M.rel A B相等 -/
theorem MSys.surjEqRel (M:MSys.{u} R) (h:M.IsComplete): ∃ (N:CMS.{u} R) (φ:M.toSMS.Hom N.toSMS),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelEdist.surjEqRel M h
/-- 要求存在A控制和 -/
def SMS.Hom.OverVal2 {M:SMS.{u} R} {N:MSys.{u} R} (φ:M.Hom N.toSMS):Prop :=
  ∀ ι [Fintype ι] (B:N.toSMS.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B+N.rel B (φ.app ι A) < ε
/-- 选取B满足Tendsto -/
theorem MSys.IsComplete.exLimSig {M:MSys.{u} R} (h:M.IsComplete) {ι:Type} [Fintype ι]
    (A:ℕ → M.toSMS.Sub ι) (hA: ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B+M.rel B (A n)) atTop (𝓝 0) :=
  (RelEdist.exLimSig h (RelEdist.cauchyIffRel.2 hA)).imp fun _ => RelEdist.filterIff.1
/-- 子模系中M完备 -/
theorem MSys.cauchyNhds {M:MSys.{u} R} (h: ∀ ι [Fintype ι] (A:ℕ → M.toSMS.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B+M.rel B (A n)) atTop (𝓝 0)):M.IsComplete :=
  RelEdist.cauchyNhds fun ι _ A hA => (h ι A (RelEdist.cauchyIffRel.1 hA)).imp fun _ => RelEdist.filterIff.2
/-- 使χ.app与ψ.app ι A相等 -/
theorem SMS.Hom.OverVal2.castEqLast {M:SMS.{u} R} {N P:CMS.{u} R} {φ:M.Hom N.toSMS}
    (hφ:SMS.Hom.OverVal2 (N := N.toMSys) φ) (ψ:M.Hom P.toSMS) (c:ℝ≥0)
    (h: ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c*N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ:N.toSMS.Hom P.toSMS, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c*N.rel A B := RelEdist.appEqRel hφ h
/-- 子模系中核对M.rel的等式 -/
theorem MSys.rel26 (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι M.toSMS.saEnd)
    (A:M.toSMS.Sub ι) (B:M.toSMS.Sub κ):M.rel (A.sub34 t ⊔ B) B = M.rel A (B.sub53 t) :=
  (RelEdist.relE M _ B).trans (RelEdist.rel52 M t A B)
/-- 子模系中核对M.rel的等式 -/
theorem MSys.rel56 (M:MSys.{u} R) {ι:Type} [Fintype ι] (f:M.toSMS.saEnd) (A B:M.toSMS.Sub ι) :
    M.rel (A.sub3 f ⊔ B) B = M.rel A (B.sub18 f) :=
  (RelEdist.relE M _ B).trans (RelEdist.rel24 M f A B)
/-- 将M.rel展开为求和 -/
theorem MSys.rel12 (M:MSys.{u} R) {ι J:Type} [Fintype ι] [Fintype J] (A B:J → M.toSMS.Sub ι) :
    M.rel (SMS.Sub.pi A) (SMS.Sub.pi B) = ∑ j, M.rel (A j) (B j) := RelEdist.rel12 M A B
/-- 将M.rel化为积 -/
theorem MSys.relEqCard2 (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ] (A B:M.toSMS.Sub κ) :
    M.rel (A.mvPIffEval ι) (B.mvPIffEval ι) = Fintype.card ι*M.rel A B := RelEdist.relEqCard2 M A B
/-- 选取N满足SMS.Hom.OverVal2 -/
theorem MSys.exSubmSys2 (M:MSys.{u} R) :
    ∃ (N:CMS.{u} R) (φ:M.toSMS.Hom N.toSMS), SMS.Hom.OverVal2 (N := N.toMSys) φ ∧
      ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelEdist.algIndepLeCard M
/-- 选取N实现N.rel等式 -/
theorem MSys.algIndepLeCard (M:MSys.{u} R): ∃ (N:CMS.{u} R) (φ:M.toSMS.Hom N.toSMS),
    ∀ ι [Fintype ι] (A B:M.toSMS.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exSubmSys2
  ⟨N, φ, h.2⟩
end
end APF
end
end

/- P.M39212 -/
section
namespace APF
/-- 反证证Nat.Primes的和式公式 -/
theorem hasInt (q:ℤ) :
    HasSum (fun ℓ:Nat.Primes => Real.log ℓ*padicValInt ℓ q) (Real.log |(q:ℝ)|) := by
  have h:HasSum (fun p:ℕ => (q.natAbs.factorization p:ℝ)*Real.log p) (Real.log |(q:ℝ)|) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by rw [Finsupp.notMem_support_iff.1 hp]; simp
  have h' := (hasSum_subtype_iff_of_support_subset (s := {p | p.Prime}) fun p hp => by
    by_contra hpr
    exact hp (by simp [Nat.factorization_eq_zero_of_not_prime _ hpr])).2 h
  refine HasSum.congr_fun h' fun ℓ => ?_
  rw [padicValInt, ← Nat.factorization_def _ ℓ.2, mul_comm]
  rfl
end APF
end

/- P.M52947 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace IsCoprimeInt
/-- 用对数控制对数和 -/
theorem infLeC (s:Finset Nat.Primes) (u:ℤ) :
    ∑ ℓ ∈ s, padicValInt ℓ u*Real.log ℓ ≤ Real.log |(u:ℝ)| := by
  simp only [mul_comm _ (Real.log _)]
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasInt u)
/-- 把对数和化为对数 -/
theorem logE5 {s:Finset Nat.Primes} {u:ℤ} (hs: ∀ ℓ:Nat.Primes, ((ℓ:ℕ):ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u*Real.log ℓ = Real.log |(u:ℝ)| := by
  simp only [mul_comm _ (Real.log _)]
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasInt u)
  rw [padicValInt.eq_zero_of_not_dvd (mt (hs ℓ) hℓ), Nat.cast_zero, mul_zero]
/-- 核验算术度数中的Primes -/
theorem primesDvd {u:ℤ} (hu:u ≠ 0):{ℓ:Nat.Primes | ((ℓ:ℕ):ℤ) ∣ u}.Finite :=
  ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ =>
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
/-- 比较padicValInt在u和D处 -/
theorem padicBd6 (ℓ:Nat.Primes) {u u' D:ℤ} (hD:D ≠ 0) (h: ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le:padicValInt ℓ u ≤ padicValInt ℓ u'):padicValInt ℓ u ≤ padicValInt ℓ D := by
  have:Fact (ℓ:ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ D).1 (h _ (padicValInt_dvd u) ((padicValInt_dvd_iff _ u').2 (.inr le)))).resolve_left hD
/-- 选取𝔓满足Pairwise -/
theorem primesLeInt {k:ℕ} {u:Fin k → ℤ} (hu: ∀ v, u v ≠ 0) {B:ℝ} (hB:0 ≤ B)
    (h:Pairwise fun v w => ∃ D:ℤ, D ≠ 0 ∧ Real.log |(D:ℝ)| ≤ B ∧ ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔:Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ:Nat.Primes, ((ℓ:ℕ):ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v)*Real.log ℓ ≤ k*B := by
  rcases isEmpty_or_nonempty (Fin k) with _ | _
  · exact ⟨isEmptyElim, isEmptyElim, fun v => isEmptyElim v, isEmptyElim⟩
  choose a ha using fun ℓ:Nat.Primes => Finite.exists_max fun v => padicValInt ℓ (u v)
  refine ⟨fun v => {ℓ ∈ (primesDvd (hu v)).toFinset | a ℓ = v}, fun v => {ℓ ∈ (primesDvd (hu v)).toFinset | a ℓ ≠ v},
    fun v w hvw => ?_, fun v => ⟨Finset.disjoint_filter_filter_not _ _ _, fun ℓ => ?_, ?_⟩⟩
  · exact Finset.disjoint_left.2 fun ℓ h h' => hvw ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2)
  · simp [← and_or_left, em]
  · rw [← Finset.sum_fiberwise _ a]
    refine (Finset.sum_le_card_nsmul _ _ B fun w _ => ?_).trans_eq (by simp)
    rcases eq_or_ne v w with rfl | hvw
    · rwa [Finset.sum_eq_zero fun ℓ hℓ => ?_]
      exact absurd (Finset.mem_filter.1 hℓ).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2
    · obtain ⟨D, hD, le, dvd⟩ := h hvw
      refine (Finset.sum_le_sum fun ℓ hℓ => ?_).trans ((infLeC _ D).trans le)
      have := padicBd6 ℓ hD dvd ((Finset.mem_filter.1 hℓ).2 ▸ ha ℓ v)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (Real.log_natCast_nonneg _)
/-- 线性组合得m∣a*b'-b*a' -/
theorem mDvdMul {a b a' b' m:ℤ} {p:ℤ × ℤ} (hp:IsCoprime p.1 p.2) (h:m ∣ a*p.1+b*p.2)
    (h':m ∣ a'*p.1+b'*p.2):m ∣ a*b'-b*a' := by
  obtain ⟨x, y, hxy⟩ := hp
  have e:a*b'-b*a' = (a*p.1+b*p.2)*(x*b'-y*a')+(a'*p.1+b'*p.2)*(y*a-x*b) := by
    linear_combination (b*a'-a*b')*hxy
  exact e ▸ (h.mul_right _).add (h'.mul_right _)
end IsCoprimeInt
end APF
end
end

/- P.M15486 -/
section
open Finset
namespace APF.NumRk10
variable {L:Type*} [Lattice L] [OrderBot L]
/-- 用交定义matAckMem -/
def matAckMem (S S':ℕ → L) (i:ℕ):L := (range (i+1)).sup fun j => S j ⊓ S' (i-j)
section Out
variable {S S':ℕ → L} {i:ℕ} {t:L}
/-- 推出S j⊓S' j'≤matAckMem S S' i -/
theorem polyLeInl {j j':ℕ} (h:j+j' = i):S j ⊓ S' j' ≤ matAckMem S S' i := by
  obtain rfl:j' = i-j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i-j)) (mem_range.2 (by omega))
/-- 整数运算得matAckMem S S' i≤t -/
theorem tBd9 (h: ∀ j j', j+j' = i → S j ⊓ S' j' ≤ t):matAckMem S S' i ≤ t :=
  Finset.sup_le fun j hj => h j _ (by have := mem_range.1 hj; omega)
/-- 化简得matAckMem S S' 0=S 0⊓S' 0 -/
theorem infLeRightLeEq:matAckMem S S' 0 = S 0 ⊓ S' 0 := by simp [matAckMem]
/-- 推出matAckMem S S' i≤S j⊔S' j' -/
theorem tLeGtLe (hS:Antitone S) (hS':Antitone S') {j j':ℕ} (h:j+j' = i+1) :
    matAckMem S S' i ≤ S j ⊔ S' j' :=
  tBd9 fun k k' hk => by
    rcases le_or_gt j k with hj | hj
    · exact le_sup_of_le_left (inf_le_of_left_le (hS hj))
    · exact le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))
/-- 推出matAckMem S S' i≤S 0 -/
theorem tInfLeLeftLeLe (hS:Antitone S):matAckMem S S' i ≤ S 0 :=
  tBd9 fun j _ _ => inf_le_of_left_le (hS j.zero_le)
/-- 推出matAckMem S S' i≤S' 0 -/
theorem tInfLeRightLeLe (hS':Antitone S'):matAckMem S S' i ≤ S' 0 :=
  tBd9 fun _ j' _ => inf_le_of_right_le (hS' j'.zero_le)
/-- 对i归纳得t≤matAckMem S S' i -/
theorem tBd10 [IsModularLattice L] (hS:Antitone S) (hS':Antitone S') (h₀:t ≤ S 0) (h₀':t ≤ S' 0)
    (h: ∀ j j', j+j'+1 = i → t ≤ S (j+1) ⊔ S' (j'+1)):t ≤ matAckMem S S' i := by
  induction i generalizing S t with
  | zero => exact infLeRightLeEq (S := S) (S' := S') ▸ le_inf h₀ h₀'
  | succ i ih =>
    set c := S 0 ⊓ S' (i+1) with hc
    have hrestA:(t ⊔ c) ⊓ S 1 ≤ matAckMem (fun j => S (j+1)) S' i := by
      refine ih (fun a b hab => hS (Nat.succ_le_succ hab)) inf_le_right
        (inf_le_of_left_le (sup_le h₀' (inf_le_of_right_le (hS' (Nat.zero_le _))))) fun j j' hj => ?_
      exact inf_le_of_left_le (sup_le (h (j+1) j' (by omega))
        (le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))))
    have ht:t ≤ S 1 ⊔ c := by
      rw [hc, inf_comm, ← sup_inf_assoc_of_le _ (hS (Nat.zero_le 1))]
      exact le_inf (h 0 i (by omega)) h₀
    calc t ≤ (c ⊔ S 1) ⊓ (t ⊔ c) := le_inf (sup_comm (S 1) c ▸ ht) le_sup_left
      _ = c ⊔ S 1 ⊓ (t ⊔ c) := sup_inf_assoc_of_le _ le_sup_right
      _ ≤ matAckMem S S' (i+1) := sup_le (polyLeInl (by omega)) <| (inf_comm _ _).le.trans <| hrestA.trans <|
          tBd9 fun j j' hj => polyLeInl (S := S) (by omega)
/-- 整数运算得matAckMem S S' i=⊥ -/
theorem bot34 {m:ℕ} (hb: ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi:2*m < i):matAckMem S S' i = ⊥ :=
  le_bot_iff.1 <| tBd9 fun j j' hj => by
    rcases lt_or_ge m j with h | h
    · exact inf_le_of_left_le (hb j h).1.le
    · exact inf_le_of_right_le (hb j' (by omega)).2.le
/-- 推出P (matAckMem S S' i) -/
theorem supOut {P:L → Prop} (hbot:P ⊥) (hP: ∀ j, P (S j) ∧ P (S' j))
    (hsup: ∀ a b, P a → P b → P (a ⊔ b)) (hinf: ∀ a b, P a → P b → P (a ⊓ b)) (i:ℕ):P (matAckMem S S' i) :=
  sup_induction hbot (fun a ha b hb => hsup a b ha hb) fun j _ => hinf _ _ (hP j).1 (hP _).2
end Out
/-- 取infLeOfRightLe为S (2*j-1) -/
def infLeOfRightLe (S:ℕ → L) (j:ℕ):L := S (2*j-1)
/-- 取infLeRightLe2为S (2*j) -/
def infLeRightLe2 (S:ℕ → L) (j:ℕ):L := S (2*j)
section GaussianGeometryMethod
variable {S S':ℕ → L} (hS:Antitone S) (hS':Antitone S')
include hS
omit [OrderBot L] in
/-- infLeOfRightLe反单调 -/
theorem antitone19:Antitone (infLeOfRightLe S) := fun _ _ h => hS (by omega)
omit [OrderBot L] in
/-- 整数运算证infLeRightLe2反单调 -/
theorem antitone13:Antitone (infLeRightLe2 S) := fun _ _ h => hS (by omega)
include hS'
omit hS hS' in
/-- 化简核对matAckMem的等式 -/
theorem rangeOneEq:matAckMem (infLeOfRightLe S) (infLeOfRightLe S') 1 = matAckMem S S' 1 := by
  simp [matAckMem, infLeOfRightLe, range_add_one]
/-- 将并写作matAckMem值 -/
theorem addEqMul32 (i:ℕ) :
    matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1) ⊔ matAckMem (infLeRightLe2 S) (infLeRightLe2 S') i = matAckMem S S' (2*i) := by
  refine le_antisymm (sup_le (tBd9 fun j j' h => ?_)
    (tBd9 fun j j' h => polyLeInl (j := 2*j) (j' := 2*j') (by omega))) (tBd9 fun k k' h => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_trans ?_ (polyLeInl (j := 0) (j' := 2*i) (by omega))
      exact inf_le_inf le_rfl (hS' (by omega))
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · refine le_trans ?_ (polyLeInl (j := 2*i) (j' := 0) (by omega))
      exact inf_le_inf (hS (by omega)) le_rfl
    exact polyLeInl (j := 2*j-1) (j' := 2*j'-1) (by omega)
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain rfl:k' = 2*(i-j) := by omega
      exact le_sup_of_le_right (polyLeInl (S := infLeRightLe2 S) (S' := infLeRightLe2 S') (by omega))
    · refine le_sup_of_le_left (le_trans ?_ (polyLeInl (j := j+1) (j' := i-j) (by omega)))
      exact inf_le_inf (hS (by omega)) (hS' (by omega))
/-- 将交写作matAckMem值 -/
theorem add551 [IsModularLattice L] (i:ℕ) :
    matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1) ⊓ matAckMem (infLeRightLe2 S) (infLeRightLe2 S') i = matAckMem S S' (2*i+1) := by
  refine le_antisymm (tBd10 hS hS' ?_ ?_ fun k k' h => ?_) (tBd9 fun k k' h => le_inf ?_ ?_)
  · exact inf_le_of_right_le (tInfLeLeftLeLe (antitone13 hS))
  · exact inf_le_of_right_le (tInfLeRightLeLe (antitone13 hS'))
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine inf_le_of_left_le ((tLeGtLe (antitone19 hS) (antitone19 hS') (j := j+1) (j' := i+1-j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · refine inf_le_of_right_le ((tLeGtLe (antitone13 hS) (antitone13 hS') (j := j+1) (j' := i-j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · refine le_trans ?_ (polyLeInl (j := (k+1)/2) (j' := (k'+1)/2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
  · refine le_trans ?_ (polyLeInl (j := k/2) (j' := k'/2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
end GaussianGeometryMethod
/-- 归纳，把有限和化为二重和 -/
theorem range76 (f:ℕ → ℝ) (m:ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ j ∈ range m, f (2*j) + ∑ j ∈ range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring
/-- 由bot_sup_eq推得rangeBd49 -/
theorem rangeBd49 [IsModularLattice L] {S S':ℕ → L} (hS:Antitone S) (hS':Antitone S')
    (m:ℕ) (hb:matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (m+2) = ⊥) (χ:L → ℝ) (e:ℝ)
    (hχ: ∀ i, χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1))+χ (matAckMem (infLeRightLe2 S) (infLeRightLe2 S') i)-e ≤
      χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1) ⊔ matAckMem (infLeRightLe2 S) (infLeRightLe2 S') i) +
        χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1) ⊓ matAckMem (infLeRightLe2 S) (infLeRightLe2 S') i)) :
    ∑ i ∈ range (m+1), χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1)) +
        ∑ i ∈ range (m+1), χ (matAckMem (infLeRightLe2 S) (infLeRightLe2 S') (i+1))-m*e ≤
      ∑ i ∈ range (2*(m+1)), χ (matAckMem S S' (i+1)) := by
  have hlast:matAckMem (infLeRightLe2 S) (infLeRightLe2 S') (m+1) = matAckMem S S' (2*m+1+1) := by
    rw [← bot_sup_eq (matAckMem (infLeRightLe2 S) _ _), ← hb, addEqMul32 hS hS']; rfl
  have hmid: ∑ i ∈ range m, (χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1+1))+χ (matAckMem (infLeRightLe2 S) (infLeRightLe2 S') (i+1))-e) ≤
      ∑ i ∈ range m, (χ (matAckMem S S' (2*i+1+1))+χ (matAckMem S S' (2*(i+1)+1))) :=
    sum_le_sum fun i _ => by
      have := hχ (i+1)
      rwa [addEqMul32 hS hS', add551 hS hS'] at this
  rw [range76, sum_range_succ' (fun i => χ (matAckMem (infLeOfRightLe S) (infLeOfRightLe S') (i+1))),
    sum_range_succ' (fun i => χ (matAckMem S S' (2*i+1))), sum_range_succ, sum_range_succ, hlast, zero_add,
    rangeOneEq]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hmid
  simp only [mul_zero, zero_add]
  linarith
/-- 由le_antisymm推得rangeBd44 -/
theorem rangeBd44 [IsModularLattice L] (q:ℕ) (S S':ℕ → L) (hS:Antitone S) (hS':Antitone S')
    (h0:S 0 = S' 0) (hb: ∀ j, 2^q < j → S j = ⊥ ∧ S' j = ⊥)
    (P:L → Prop) (hP: ∀ j, P (S j) ∧ P (S' j))
    (hsup: ∀ a b, P a → P b → P (a ⊔ b)) (hinf: ∀ a b, P a → P b → P (a ⊓ b))
    (χ:L → ℝ) (e:ℝ) (hχ: ∀ a b, P a → P b → χ a+χ b-e ≤ χ (a ⊔ b)+χ (a ⊓ b)) :
    ∑ j ∈ range (2^q), (χ (S (j+1))+χ (S' (j+1)))-2^q*(q+1)*e ≤
      ∑ i ∈ range (2^(q+1)), χ (matAckMem S S' (i+1)) := by
  have hbot:P ⊥ := (hb (2^q+1) (Nat.lt_succ_self _)).1 ▸ (hP _).1
  have he:0 ≤ e := by
    have := hχ ⊥ ⊥ hbot hbot
    rw [sup_idem, inf_idem] at this
    linarith
  induction q generalizing S S' with
  | zero =>
    have h₁:matAckMem S S' 1 = S 1 ⊔ S' 1 := by
      refine le_antisymm (tLeGtLe hS hS' rfl) (sup_le ?_ ?_)
      · exact (le_inf le_rfl ((hS zero_le_one).trans h0.le)).trans (polyLeInl (j := 1) (j' := 0) rfl)
      · exact (le_inf ((hS' zero_le_one).trans h0.ge) le_rfl).trans (polyLeInl (j := 0) (j' := 1) rfl)
    have h₂:matAckMem S S' 2 = S 1 ⊓ S' 1 := by
      simp [matAckMem, range_add_one, (hb 2 (by norm_num)).1, (hb 2 (by norm_num)).2]
    simpa [sum_range_succ, h₁, h₂] using hχ _ _ (hP 1).1 (hP 1).2
  | succ q ih =>
    have hbo: ∀ j, 2^q < j → infLeOfRightLe S j = ⊥ ∧ infLeOfRightLe S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hbe: ∀ j, 2^q < j → infLeRightLe2 S j = ⊥ ∧ infLeRightLe2 S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hXDistinct: ∀ j, P (infLeOfRightLe S j) ∧ P (infLeOfRightLe S' j) := fun j => hP _
    have hPe: ∀ j, P (infLeRightLe2 S j) ∧ P (infLeRightLe2 S' j) := fun j => hP _
    have ho := ih (infLeOfRightLe S) (infLeOfRightLe S') (antitone19 hS) (antitone19 hS') h0 hbo hXDistinct
    have htRank := ih (infLeRightLe2 S) (infLeRightLe2 S') (antitone13 hS) (antitone13 hS') h0 hbe hPe
    obtain ⟨m, hm⟩: ∃ m, 2^(q+1) = m+1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have hRangeBd := rangeBd49 hS hS' m (bot34 hbo (by rw [pow_succ] at hm; omega)) χ e fun i =>
      hχ _ _ (supOut hbot hXDistinct hsup hinf _) (supOut hbot hPe hsup hinf _)
    have hm':(m:ℝ)+1 = 2*2^q := by rw [← pow_succ']; exact_mod_cast hm.symm
    rw [← hm, ← pow_succ'] at hRangeBd
    have hinAux: ∑ j ∈ range (2^(q+1)), (χ (S (j+1))+χ (S' (j+1))) =
        ∑ j ∈ range (2^q), (χ (infLeOfRightLe S (j+1))+χ (infLeOfRightLe S' (j+1))) +
          ∑ j ∈ range (2^q), (χ (infLeRightLe2 S (j+1))+χ (infLeRightLe2 S' (j+1))) := by
      rw [pow_succ', range76]; rfl
    rw [hinAux]
    push_cast
    have:(2:ℝ)^(q+1)*(q+1+1)*e = 2*(2^q*(q+1)*e)+m*e+e := by
      rw [pow_succ']; linear_combination (-e)*hm'
    linarith
/-- 用交定义conv -/
def conv (r:ℕ) (Y Z:ℤ → L) (i:ℤ):L := (Icc (-(r:ℤ)) r).sup fun j => Y j ⊓ Z (i-j)
/-- 要求组合anti与top等条件 -/
structure AntiTopInfLeRightLe (r:ℕ) (Y:ℤ → L):Prop where
  anti:Antitone Y
  top: ∀ j, Y j ≤ Y (-r)
  bot: ∀ j, (r:ℤ) < j → Y j = ⊥
section Int
variable {r:ℕ} {Y Z:ℤ → L} (hY:AntiTopInfLeRightLe r Y) (hZImpl:AntiTopInfLeRightLe r Z)
include hY in
/-- 推出Y j⊓Z (i-j)≤conv r Y Z i -/
theorem subLeConv (hZImpl:Antitone Z) (i j:ℤ):Y j ⊓ Z (i-j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r:ℤ) j with h | h
  · exact inf_le_of_left_le ((hY.bot j h).le.trans bot_le)
  rcases le_total (-(r:ℤ)) j with h' | h'
  · exact le_sup (f := fun j => Y j ⊓ Z (i-j)) (mem_Icc.2 ⟨h', h⟩)
  · exact le_trans (inf_le_inf (hY.top j) (hZImpl (by omega)))
      (le_sup (f := fun j => Y j ⊓ Z (i-j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))
include hZImpl in
/-- 整数运算得conv r Y Z i=⊥ -/
theorem convEqBot {i:ℤ} (hi:2*(r:ℤ) < i):conv r Y Z i = ⊥ :=
  le_bot_iff.1 <| Finset.sup_le fun j hj =>
    inf_le_of_right_le (hZImpl.bot _ (by have := (mem_Icc.1 hj).2; omega)).le
include hY hZImpl in
/-- 双向比较，把matAckMem化为conv -/
theorem subEqConv (i:ℕ):matAckMem (fun j => Y (j-r)) (fun j => Z (j-r)) i = conv r Y Z (i-2*r) := by
  refine le_antisymm (tBd9 fun j j' h => ?_) (Finset.sup_le fun j hj => ?_)
  · exact le_trans (inf_le_inf le_rfl (hZImpl.anti (by omega))) (subLeConv hY hZImpl.anti _ (j-r))
  · have hj := mem_Icc.1 hj
    rcases le_total (j+r) i with h | h
    · refine le_trans ?_ (polyLeInl (j := (j+r).toNat) (j' := (i-(j+r)).toNat) (by omega))
      exact inf_le_inf (hY.anti (by omega)) (hZImpl.anti (by omega))
    · refine le_trans ?_ (polyLeInl (j := i) (j' := 0) rfl)
      exact inf_le_inf (hY.anti (by omega)) (by simpa using hZImpl.top _)
/-- 双射换元核对两个和式 -/
theorem rangeEqIoc2 (f:ℤ → ℝ) {r n:ℕ} (hn:2*r ≤ n) (hf: ∀ j, (r:ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j+1:ℕ)-r) = ∑ i ∈ Ioc (-(r:ℤ)) r, f i := by
  rw [← sum_subset (range_mono hn) fun j _ hj => hf _ (by rw [mem_range] at hj; omega)]
  refine sum_bij (fun j _ => ((j+1:ℕ):ℤ)-r) (fun j hj => ?_) (fun j _ k _ h => by omega) (fun i hi => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · rw [mem_Ioc] at hi
    exact ⟨(i+r-1).toNat, mem_range.2 (by omega), by omega⟩
include hY hZImpl in
/-- 由subEqConv推得iocBd -/
theorem iocBd [IsModularLattice L] {q:ℕ} (hq:2*r ≤ 2^q) (h0:Y (-r) = Z (-r))
    (P:L → Prop) (hP: ∀ j, P (Y j) ∧ P (Z j))
    (hsup: ∀ a b, P a → P b → P (a ⊔ b)) (hinf: ∀ a b, P a → P b → P (a ⊓ b))
    (χ:L → ℝ) (h₀:χ ⊥ = 0) (e:ℝ) (hχ: ∀ a b, P a → P b → χ a+χ b-e ≤ χ (a ⊔ b)+χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r:ℤ)) r, (χ (Y i)+χ (Z i))-2^q*(q+1)*e ≤
      ∑ i ∈ Ioc (-(2*r:ℤ)) (2*r), χ (conv r Y Z i) := by
  have h := rangeBd44 q (fun j => Y (j-r)) (fun j => Z (j-r)) (fun a b h => hY.anti (by omega))
    (fun a b h => hZImpl.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), hZImpl.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  simp only [subEqConv hY hZImpl] at h
  rw [rangeEqIoc2 (fun i => χ (Y i)+χ (Z i)) hq fun j hj => by simp [hY.bot j hj, hZImpl.bot j hj, h₀]] at h
  have h' := rangeEqIoc2 (fun i => χ (conv r Y Z i)) (r := 2*r) (n := 2^(q+1))
    (by rw [pow_succ]; omega) fun j hj => by rw [convEqBot hZImpl (by omega), h₀]
  push_cast at h h'
  rwa [h'] at h
end Int
end APF.NumRk10
end

/- P.M11322 -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace APF
/-- 证明-(1/2)*x^2可积 -/
private theorem intgGtExp5 (n:ℕ):Integrable fun x:ℝ => x^n*Real.exp (-(1/2)*x^2) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n) (by norm_num)
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg n))
/-- 环化简，把积分化为积 -/
private theorem exp289 (n:ℕ): ∫ x:ℝ, x^(n+2)*Real.exp (-(1/2)*x^2) =
    (n+1) * ∫ x:ℝ, x^n*Real.exp (-(1/2)*x^2) := by
  have hu: ∀ x:ℝ, HasDerivAt (fun x:ℝ => x^(n+1)) ((n+1)*x^n) x := fun x => by
    simpa using hasDerivAt_pow (n+1) x
  have hvAux: ∀ x:ℝ, HasDerivAt (fun x:ℝ => -Real.exp (-(1/2)*x^2)) (x*Real.exp (-(1/2)*x^2)) x :=
    fun x => by
      convert (((hasDerivAt_pow 2 x).const_mul (-(1/2))).exp).neg using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hvAux x)
    ((intgGtExp5 (n+2)).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (((intgGtExp5 n).const_mul (-(n+1))).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    ((intgGtExp5 (n+1)).neg.congr (.of_forall fun x => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
  rw [← integral_neg] at parts
  rw [← integral_const_mul]
  convert parts using 3 <;> ring
/-- 化简证gaussianReal可积 -/
theorem intgGtReal2 (n:ℕ):Integrable (fun z:ℝ => z^n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun z => z) (by simp) n
/-- 环化简，把积分化为积 -/
theorem gsReal9 (n:ℕ) :
    ∫ z, z^(n+2) ∂gaussianReal 0 1 = (n+1) * ∫ z, z^n ∂gaussianReal 0 1 := by
  have dens: ∀ m:ℕ, ∫ z, z^m ∂gaussianReal 0 1 =
      (√(2*Real.pi))⁻¹ * ∫ x:ℝ, x^m*Real.exp (-(1/2)*x^2) := fun m => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -x^2/2 = -(1/2)*x^2 by ring]
    ring
  rw [dens, dens, exp289]
  ring
/-- 核对积分与doubleFactorial相等 -/
theorem gsEqFac (k:ℕ) :
    ∫ z, z^(2*k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2*k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, gsReal9, ih, show 2*k+2-1 = 2*k+1 from rfl,
      Nat.doubleFactorial_add_one, show 2*k-1 = 2*k-1 from rfl]
    push_cast
    ring
/-- 用(2*k)^k控制doubleFactorial -/
theorem doubleLePow (k:ℕ):Nat.doubleFactorial (2*k-1) ≤ (2*k)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)-1 = 2*k+1 from rfl, Nat.doubleFactorial_add_one, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))
end APF
end
end

/- P.M62246 -/
section
open Filter Topology
noncomputable section
namespace APF.LatInfComm
open RLat
universe u
variable {I:Type} (𝒰:Ultrafilter I) (L:I → Type u) [∀ i, CRL (L i)]
/-- 要求超积中极限为零 -/
def SuccH (a b: ∀ i, L i):Prop := Tendsto (fun i => rkDist (a i) (b i)) 𝒰 (𝓝 0)
variable {𝒰 L}
/-- 由单调性得SuccH 𝒰 L a b -/
theorem SuccH.tendstoCongr {a b: ∀ i, L i} (h: ∀ᶠ i in (𝒰:Filter I), a i = b i):SuccH 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, valEqZero30])
variable (𝒰 L)
variable {L}
variable {𝒰}
variable {C:ℝ} (hC: ∀ᶠ i in (𝒰:Filter I), totalRank (L i) ≤ C)
include hC
/-- 由单调性证明tendstoGt25 -/
theorem tendstoGt25 (a: ∀ i, L i):Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultralimit 𝒰 fun i => val (a i))) :=
  tendstoTendstoGt 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CRL.padicNonneg _)).trans_le ((CRL.leTopNonnegLe _).trans hi))
end APF.LatInfComm
end
end
