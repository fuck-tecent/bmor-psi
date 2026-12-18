import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.MatrixLimits

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 以矩阵记录子模系的复合运算，考察秩的序关系与极限。 对各层的阿拉凯洛夫次数积分，比较二元型特化前后的滤过高度。 以域的次数和理想的包含关系比较矩阵及饱和格的界。 -/

/- P.M12190 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

theorem valuePos_42 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := WordFromColsTheory.expPos_2 u ϑ
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ

structure SubMatrixWordWordData (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.StepGen (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))

namespace SubMatrixWordWordData
open AGG WordFromColsTheory
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}

def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SMS.Sub.comap (l'.t J - l.t J * g J) ⊥

private theorem cardGt2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SmSmH2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordFromColsTheory.SmSmH2] using l.rank
private abbrev eval2 (l : SubMatrixWordWordData A σ) : smSMon A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt2⟩
private theorem aevalEqIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCond 0 l'.eval2 l'.t l.eval2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCond, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SMS.Sub.comapSmIff]
  simp only [SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCond σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound

theorem Le.reflA (l : SubMatrixWordWordData A σ) : Le l l := aevalEqIff_2.2 (.reflA _ _)
theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalEqIff_2.2 ((aevalEqIff_2.1 h).trans (aevalEqIff_2.1 h'))
instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflA
  le_trans _ _ _ := Le.trans

theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLog2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJA k _ => hJA k _
def srMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.StepGen (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSp (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => sub16 _ (word J), rank, existsFilterSubmatrix norm⟩

theorem filterLeMul2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def midFldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : SubMatrixWordWordData A σ :=
  srMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul2 σ) (existsFilterMatrix σ)
def o : SubMatrixWordWordData A σ := midFldGt (fun _ => ⊤) fun _ => sub24

theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (expAux_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
def mvPPoly2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expAux_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
def valStrictBd (g : ℕ → renamingGroup MAI) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
def WordCond (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPPoly2 (-φ) o ≤ l

private theorem aevalEqTop_2 (φ : ℝ) :
    MatrixFilterCond 0 (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SMS.Sub.xMemSub _, by
    rw [arithmeticActionEq_34]
    exact (actE _ _ x).trans (congrArg _ ((arAct18 _ _ _ x).trans (arEqEval _)))⟩
private theorem topAevalEq (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SMS.Sub.xMemSub _, arAct10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithmeticActionEq_34]
      refine ((actE _ _ _).trans (congrArg _ ((arAct18 _ _ _ _).trans ?_))).symm
      exact arEqEval (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def sub87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  dirSp (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrixAux_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expAux_19 (σ.u J) (-φ) • 1)
variable (d : ArakDeg A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J
theorem wordAux_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (sub87 ρ l J) :=
  smsSubmodules (smsSub fun i => comapSmSub _ ((l i).word J)) sub24

private abbrev integralEqAevalEq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  intE d (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)
private theorem matrixEq_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) = integralEqAevalEq d φ v l J := by
  have : sub87 ρ l J = (matrixGtTop ρ fun i => (l i).eval2).S J := by
    refine congrArg (dirSp · ⊤) (iInf_congr fun i => congrArg (SMS.Sub.comap · _) ?_)
    ext a p
    simp [selA]
  rw [this]
  rfl
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralEqAevalEq d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixEq_554]
  exact tendstoGtIntegralEq_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCond a (matrixGtTop ρ fun i => (l' i).eval2) (subA φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBd d (fullAux_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]

theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixEq_554] using tendstoGtCard_2 d φ v l
theorem actAppGt (g : ℕ → renamingGroup MAI) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valStrictBd g (l i)) = r d φ v l := by
  have sub : ∀ J, sub87 ρ (fun i => valStrictBd g (l i)) J = (A.act.hom (g J)).app _ (sub87 ρ l J) := fun J => by
    rw [sub87, sub87, SMS.Hom.app9, SMS.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (dirSp · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actEq_9 (g J) (wordAux_4 l J) _
end Family

theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SmSmH2.filterCondGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJA using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valNonneg22 _)) hJA

private theorem aevalEq_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond ϑ (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t l.eval2 l.t :=
  .squareAlt (X := l.eval2) (expGt_9 σ ϑ) fun _ => rfl
private theorem aevalEq_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond (-ϑ) l.eval2 l.t (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t :=
  .squareAlt (X := l.eval2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm

variable (d : ArakDeg A)
theorem monotone6 (ϑ : ℝ) : Monotone (mvPPoly2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalEqIff_2.2 ((aevalEqIff_2.1 h).smul _)
theorem addBd27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) ≤ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) :=
  ⟨aevalEqIff_2.2 ((((aevalEq_293 sumSubtypeAddSumSubtype _).trans' (aevalEq_293 ϑ l)).trans' (aevalEq_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalEqIff_2.2 ((((aevalEq_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalEq_413 ϑ l)).trans' (aevalEq_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
theorem lBd (l : SubMatrixWordWordData A σ) : mvPPoly2 0 l ≤ l := aevalEqIff_2.2 (aevalEq_293 0 l)
theorem lBd2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPPoly2 ϑ l := aevalEqIff_2.2 ((aevalEq_413 ϑ l).mono (neg_nonpos.2 h))

private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCond σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBd d (fullTop φ) (tendstoGtIntegralEq_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).eval2) v h (neg_neg φ).le).limBd d (fullAux_3 φ v) lim
    (tendstoGtIntegralEq_2 d _)
  linarith
theorem valEqZero86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
theorem matEqCard3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).eval2)
    (t := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).t) h v (fun _ => aevalEqTop_2 φ) fun _ => topAevalEq φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
theorem subE32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPPoly2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPPoly2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem matEqAdd7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralEqAevalEq d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J := by
    intro J
    refine (integralEqEq_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.ratDefect _) ?_)
      (d.matEqAdd5 (smSMon.word _ J) (smSMon.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
theorem mulBd37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalEqIff_2.1 (h i i' hq)) (sub_self φ).le)
theorem addLeMat3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triA : FilterCond_4 σ (fun J => integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J)
      (integralEqAevalEq d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralEqAevalEq, integralEqAevalEq, integralEqAevalEq, funext (integralEqEq_16 d _ φ v w v')]
    exact integralEqGt d _ (fullAux_3 φ v) (fullAux_3 φ v')
  have := triA.limBd (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem mulBd36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubMatrixWordWordData A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMat3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBd37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterCondIntegralEq d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBd
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBd37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matEqAdd7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valEqZero86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendstoGtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def liEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreShift (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPPoly2
  monotone6 := monotone6
  addBd27 := addBd27
  lBd := lBd
  lBd2 := lBd2
  r φ := fun v l => r d φ v l
  valEqZero86 := valEqZero86 d
  matEqCard3 := matEqCard3 d
  subE32 := subE32 d
  matEqAdd7 := matEqAdd7 d
  mulBd37 := mulBd37 d
  mulBd36 := mulBd36 d
  addLeMat3 := addLeMat3 d
  tendstoGtBot := tendstoGtBot d

variable {d} (R : (liEqInl d σ).Real)
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MAI), ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l) := by
  refine R.subEqApp valStrictBd (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valStrictBd, Pi.one_apply, A.act.one]
  · simp only [valStrictBd, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [liEqInl, valStrictBd, o, midFldGt, srMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
private theorem WordCond.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∃ φ, mvPPoly2 (-φ) o ≤ l ∧ MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) l.eval2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalEq φ).trans (aevalEqIff_2.1 hφ)⟩
theorem WordCond.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.smMem2 (fullTop φ)
/-- 利用外延性证明 R.U l ∈ R.C.L Unit 等条件。 -/
theorem WordCond.U {l : SubMatrixWordWordData A σ} (h : l.WordCond) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemEq : R.C.o ∈ R.C.C Unit := R.unitA ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPPoly2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitA]
    exact (R.hEq6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o :=
    hWord_2 (-c) ▸ R.mono (aevalEqIff_2.2 ((hc.topMatrix (X := l.eval2)).trans (topAevalEq (-c))))
  have shift13 : R.C.subA φ (R.U l) = R.U l := by rwa [CSys.subA, CSys.nId, sup_eq_left]
  refine ⟨shift13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (CSys.subNonnegLe (le_max_left _ _) hMemEq).trans low,
    high.trans (CSys.subNonnegLe (neg_le_neg (le_max_right _ _)) hMemEq)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SMS.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SMS.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SMS.Sub.matEqS (R.U l)
  have one : ∀ J, single2 (X := l.eval2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [single2, v]
  have up := (MatrixFilterCond.ofeqA fun J => (one J).symm).trans
    (singleEq_46 (X := fun _ => l.eval2) (t := fun _ => l.t) φ v ())
  have down := matGt10 (X := fun _ => l.eval2) (t := fun _ => l.t) (v := v) (fun _ => .ofeqA one) floor
  rw [← shift13, ← span, R.value]
  exact tendstoGt_13 (down.integralEq_7 d (fullAux_3 φ v)) (up.integralEq_7 d (floor.smMem2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)

end SubMatrixWordWordData
end APF
end
end

/- P.M14304 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem UltrafilterFilterAtTopExpNonnegData.atTopA (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0

namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arEqSum, reindexMat, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem submodSystemSubEq (d : ArakDeg A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.StepGen S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.ratDefect S' t' = d.ratDefect S t := by
  have h₁ : S' = reindexSp e S := SMS.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl κ) hS]

def NullH (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, APF.arAct A.M.W g x ∈ S.1 ∧ APF.arAct A.M.W t' x = APF.arAct A.M.W t (APF.arAct A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem nullCondIffSub {g : Matrix ι ι' ℚ} : NullH g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SMS.Sub.comap (t' - t * g) ⊥ := by
  rw [SMS.Sub.comapSmIff]
  simp only [NullH, SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem nullCondIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullH g (reindexSp e S') (t'.submatrix id e.symm) S t ↔ NullH (g.submatrix id e) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem nullCondIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullH g S' t' (reindexSp e S) (t.submatrix id e.symm) ↔ NullH (g.submatrix e id) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section BelowA
variable {ι ι' κ κ' : ℕ → Type}

def MatDer (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))

theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatDer σ g := by
  intro ε hε
  filter_upwards [σ.atTopA] with J hJA k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem selGt (f : ∀ J, ι J → ι' J) : MatDer σ fun J => selA ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selA; split_ifs <;> simp

theorem matrixGt_11 : MatDer σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp

theorem MatDer.exAlgClos {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) : MatDer σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJA k i => by simpa using hJA k i

theorem MatDer.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatDer σ g)
    (h' : MatDer σ g') : MatDer σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJA hJ' k i
  cases k with
  | inl k => exact hJA k i
  | inr k => exact hJ' k i

theorem MatDer.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatDer σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJA _ _ => hJA _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def BelowA (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatDer σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullH (g J) (S' J) (t' J) (S J) (t J)

theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t := by
  simp only [BelowA, nullCondIffSub]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowA σ (fun J => reindexSp (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullCondIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJA => (nullCondIff_2 (e J)).2 ?_⟩
    simpa using hJA

theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowA σ S' t' (fun J => reindexSp (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullCondIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJA => (nullCondIff_3 (e J)).2 ?_⟩
    simpa using hJA

theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : srMap S t w r n ≤ l ↔ BelowA σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)

theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ srMap S t w r n ↔ BelowA σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)

theorem belowIff_4 {w r n w' r' n'} : (srMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ srMap S t w r n ↔ BelowA σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)

theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPPoly2 (-φ) o ≤ l ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expAux_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem belowIff_2 {φ : ℝ} {w r n} : mvPPoly2 (-φ) o ≤ (srMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) S t :=
  belowIff.trans (belowIff_9 _)

theorem equivFinEquivEq (d : ArakDeg A) {w r n} (J : ℕ) :
    d.ratDefect ((srMap S t w r n : SubMatrixWordWordData A σ).S J) ((srMap S t w r n : SubMatrixWordWordData A σ).t J) = d.ratDefect (S J) (t J) :=
  d.submatId6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowA

section Window
variable {κ : Type} [Fintype κ]

theorem inlIff4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (sub87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [sub87, SMS.Sub.dirIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SMS.Sub.xMemSub _)]
  refine (SMS.Sub.infIff (M := A.M.toSMS)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SMS.Sub.sysActIff.trans ?_
  congr! 1
  funext a
  simp [APF.arAct]

variable {d : ArakDeg A} (R : (liEqInl d σ).Real)

theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SMS.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SMS.Sub.matEqS (R.U (l i)) ▸ congrArg (SMS.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submodSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordAux_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff4, SMS.Sub.dirIffInl, and_iff_left (SMS.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixAux_418, ht, Matrix.fromCols]

theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U (srMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => srMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

/-- 改写后证明极限的等式。 -/
theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (dirSp (dirSp (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => dirSp (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end SubMatrixWordWordData
end APF
end
end

/- P.M37816 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem filterLeMul_4 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem existsFilterMatrix_2 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopA] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem existsFilterMatrix_3 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def xGtCols (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (fun J => dirSp (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => smsSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')

def subAux_158 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  dirSp (l.S J) (l'.S J) ⊓ SMS.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem inlIff_5 {l l' : SubMatrixWordWordData A σ} {J : ℕ} {x} : x ∈ (subAux_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      APF.arAct A.M.W (l.t J) (x ∘ .inl) + APF.arAct A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subAux_158, SMS.Sub.iffIff, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6]
  rfl

theorem wordAux_5 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (subAux_158 l l' J) :=
  smsInf (smsSubmodules (l.word J) (l'.word J)) (comapSmSub _ sub21)

def cellLeExp (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (subAux_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordAux_5 l l') (filterLeMul_4 l l') (existsFilterMatrix_3 l l')

theorem lBound_4 (l l' : SubMatrixWordWordData A σ) : l ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, (selGt fun _ => id).matrixGt_20 matrixGt_11, .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem belowIffMatrixGtLe (l l' : SubMatrixWordWordData A σ) : l' ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, matrixGt_11.matrixGt_20 (selGt fun _ => id), .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem lBound_13 (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l :=
  belowIff_3.2 ⟨_, (selGt fun _ => .inl).exAlgClos, .of_forall fun J x hx => by
    rw [arAct11, arAct7, arAct6, arEqZero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (inlIff_5.1 hx).1.1, eq_neg_of_add_eq_zero_right (inlIff_5.1 hx).2⟩⟩

theorem belowIffSelGtLe (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l' :=
  belowIff_3.2 ⟨_, selGt fun _ => .inr, .of_forall fun J x hx => by
    rw [arAct7, arAct6, arEqZero, zero_add]
    exact ⟨(inlIff_5.1 hx).1.2, rfl⟩⟩

theorem WordCond.mono {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (le : l ≤ l') : l'.WordCond :=
  h.imp fun _ hφ => hφ.trans le

theorem negZeroLBound : (o : SubMatrixWordWordData A σ).WordCond := ⟨0, by rw [neg_zero]; exact lBd o⟩

theorem lBoundSubNonnegLe (l : SubMatrixWordWordData A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPPoly2 ϑ l ≤ mvPPoly2 sumSubtypeAddSumSubtype l :=
  (lBd2 (sumSubtypeAddSumSubtype - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (addBd27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1)

theorem WordCond.cellLeExp {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : (cellLeExp l l').WordCond := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2 ⟨_, hg.exAlgClos.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arEqElim, arAct11, inlIff_5, arAct6, arEqZero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

/-- 利用外延性证明矩阵的等式。 -/
theorem submodSystemEqMatrix_3 (d : ArakDeg A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) (hS' : A.StepGen S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.ratDefect S t + d.ratDefect S' t' - d.ratDefect (dirSp S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have arithmeticActionEq_36 : ∀ x, APF.arAct A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arAct6, arEqZero, arEqEval, zero_add]
  have wK : A.StepGen K := smsInf (smsSubmodules hS hS') (comapSmSub _ sub21)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have gEqInl : (K.map pr : A.M.Sub ι') = S' := by
    refine SMS.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, arithmeticActionEq_36]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -APF.arAct A.M.W t' y ∈ (S.map t).1 := ht ▸ SMS.Sub.xMemSub _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 ?_)⟩, arithmeticActionEq_36 _⟩
      rw [arAct6]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SMS.Sub.comap (t' * pr) ⊥ = dirSp (S ⊓ SMS.Sub.comap t ⊥) (S' ⊓ SMS.Sub.comap t' ⊥) := by
    refine SMS.Sub.ext fun x => ?_
    simp only [hK, SMS.Sub.iffIff, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6, arActE, arithmeticActionEq_36]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.StepGen X → A.StepGen X' → d.ratDefect (dirSp X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matEqSubmSys hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.valEqZero62 hX (by simp), d.valEqZero62 (smsSubmodules hX hX') (by simp),
      SMS.Sub.comapEqTop, inf_top_eq] at this
    linarith
  have h₁ := d.matEqSubmSys hS hS' t t' (ht ▸ le_top)
  have h₂ := d.smsEqSub2 wK t' pr
  rw [ker, zero (smsInf hS (comapSmSub _ sub21)) (smsInf hS' (comapSmSub _ sub21)), gEqInl, mul] at h₂
  linarith

variable {d : ArakDeg A} (R : (liEqInl d σ).Real)

theorem supLeMonoEq (l l' : SubMatrixWordWordData A σ) : R.U (xGtCols l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (xGtCols l l') := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (CSys.sBd (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.subA φ (R.U (xGtCols l l'))) ?_)
  have intE : _ = R.C.toLatSys.logIdx (R.C.subA φ (R.U (xGtCols l l'))) :=
    tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ)
  exact congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_scale_mem_L φ _ mem⟩) (b := ⟨_, R.C.sup_scale_mem_L φ _ (R.mem _)⟩) (sup_le_sup_right le _) intE.ge)

theorem leInfMonoEq {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  have le : R.U (cellLeExp l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hMonoLBound⟩ := (h.mono (lBound_4 l l')).U R
  obtain ⟨hWord_4, -, colEqInl⟩ := (h.cellLeExp h').U R
  have intE := tendsto_nhds_unique colEqInl (((lim.add lim').sub hMonoLBound).congr' ?_)
  · have cNePow := LatSys.add78 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [supLeMonoEq] at intE
    refine congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
      (a := ⟨_, hWord_4⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' cNePow).le.trans intE.ge
  · filter_upwards [h.subEqTop_9] with J hJA
    rw [cellLeExp, xGtCols, equivFinEquivEq, equivFinEquivEq, subAux_158, submodSystemEqMatrix_3 d (l.word J) (l'.word J) _ hJA, sub_div, add_div]

theorem monoActLe (g : ℕ → renamingGroup MAI) {l l' : SubMatrixWordWordData A σ} (h : l ≤ l') : valStrictBd g l ≤ valStrictBd g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJA => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJA.1)
  · refine ((A.act.hom (g J)).mono hJA.2).trans_eq ?_
    rw [SMS.Hom.app_comap, SMS.Hom.appEqBot]
    rfl

theorem actEq_7 (g : ℕ → renamingGroup MAI) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    (valStrictBd g (midFldGt S h) : SubMatrixWordWordData A σ) = midFldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valStrictBd, midFldGt, srMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _

theorem oEq (g : ℕ → renamingGroup MAI) : (valStrictBd g o : SubMatrixWordWordData A σ) = o := by
  rw [o, actEq_7]
  simp only [SMS.Hom.appEqTop]

end SubMatrixWordWordData
end APF
end
end

/- P.M06998 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expAux_19 u (-φ) ≤ 1 := by
  unfold expAux_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_6 (σ : UltrafilterFilterAtTopExpNonnegData) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoGtHyperfilter.const_div_atTop c

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_31 (σ : UltrafilterFilterAtTopExpNonnegData) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendstoGt_6 c))
  filter_upwards [h, σ.atTopA] with J hJA pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGtLog_10 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendstoGt_31 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.atTopA.mono fun J hJA => logBound_154 hJA.le ϑ)
  filter_upwards [σ.atTopA] with J hJA using (mul_div_cancel_right₀ _ hJA.ne').symm

namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem subMatrix_3 (d : ArakDeg A) {S : A.M.Sub Unit} (hS : A.StepGen S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FMS.rank S) * Real.log n| ≤ 3 * lamBinEnt 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have intE : ∀ {U : A.M.Sub Unit}, A.StepGen U → d.ratDefect U (n • (1 : Matrix Unit Unit ℚ)) = FMS.rank U * Real.log n :=
    fun hU => by rw [d.add31 hU _ h₀.ne', d.matEqZero11 hU, SMS.Sub.matEqS, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.ratDefect (dirSp (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    submodSystemSubEq d (Equiv.sumComm _ _) (smsSubmodules sub24 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.matLeCard2 (t := n • (1 : Matrix Unit Unit ℚ)) sub24
    (by rw [SMS.Sub.smulSmulEq unit, SMS.Sub.matEqS]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ArakDeg.suppGtLog, top_inf_eq, SMS.Sub.comapSm6 unit, SMS.Sub.comapIffVal4, intE hS, intE sub24,
    ← swap] at key
  have mass : FMS.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (le : ∀ J, S J ≤ S' J) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ midFldGt S' h' :=
  belowIff_4.2 ⟨fun _ => selA ℚ id, selGt _, .of_forall fun J x hx => by
    rw [arAct7]
    exact ⟨le J hx, rfl⟩⟩

theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ o :=
  selOfForallLe h _ fun _ => le_top

theorem tendstoGt9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FMS.rank (S J))) :=
  tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FMS.valNonneg5 _), ← A.mass]
    exact FMS.powSucc le_top)

variable {d : ArakDeg A} (R : (liEqInl d σ).Real)

theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.U (midFldGt S h) ≤ R.C.o.pow Unit := by
  rw [CSys.nId, ← R.unitA]
  exact R.mono (oBound h)

theorem mulEq_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (midFldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FMS.rank (S J) := by
  have lim := σ.tendstoGt_31 (a := (1 - ultralimit σ.𝒰 fun J => FMS.rank (S J)) * -φ) ?_
    (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 (σ.u J) (-φ)) (oneBound_193 _ hφ))
  · have intE := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (w := h) (r := filterLeMul2 σ) (n := existsFilterMatrix σ)) lim
    have hPrimrecSuccEqZero_10 := R.C.pow_mem Unit
    rw [CSys.normLeN, ← MSys.relE, CSys.relEqIntegralEq (R.C.sup_scale_mem_L φ _ (R.mem _))
      (CSys.hSTendstoMem φ hPrimrecSuccEqZero_10) le_sup_right, CSys.intE6 φ hPrimrecSuccEqZero_10, LatSys.intEqZero]
    refine (congrArg (· - _) intE).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendstoGt9 S)).mul (σ.tendstoGtLog_10 (-φ))

theorem mulEqZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    R.C.locRank (R.U (midFldGt S h)) = ultralimit σ.𝒰 fun J => FMS.rank (S J) :=
  (mulEq_497 R h zero_le_one).trans (one_mul _)

theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.C.IsPure (R.U (midFldGt S h)) :=
  (CSys.mul63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulEq_497 R h hφ, mulEqZeroLeOneGt]

theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (midFldGt (fun J => S J ⊓ S' J) fun J => smsInf (h J) (h' J)) = R.U (midFldGt S h) := by
  refine (closedMem_2 R _).sId3 (closedMem_2 R h) (R.mono (selOfForallLe _ _ fun _ => inf_le_left)) ?_
  rw [mulEqZeroLeOneGt, mulEqZeroLeOneGt]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt9 S).sub (tendstoGt9 fun J => S J ⊓ S' J)) e)).le

end SubMatrixWordWordData
end APF
end
end

/- P.M38286 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)

theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) :
    R.C.IsPure (R.U (midFldGt S h)) ∧ Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (R.C.locRank (R.U (midFldGt S h)))) :=
  ⟨closedMem_2 R h, mulEqZeroLeOneGt R h ▸ tendstoGt9 S⟩
theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (midFldGt S h) ≤ R.U (midFldGt S' h') :=
  (closedMemMonoGt R h h' e).ge.trans (R.mono (selOfForallLe _ _ fun _ => inf_le_right))
theorem lId3 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (l' : SubMatrixWordWordData A σ) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨xGtCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
theorem valEqS {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
theorem WordCond.mvPPoly2 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (ϑ : ℝ) : (mvPPoly2 ϑ l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (lBoundSubNonnegLe o (by linarith)).trans ((addBd27 (-φ) ϑ o).2.trans (monotone6 ϑ hφ))⟩
theorem WordCond.valStrictBd {l : SubMatrixWordWordData A σ} (h : l.WordCond) (g : ℕ → renamingGroup MAI) : (valStrictBd g l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, oEq (A := A) (σ := σ) g ▸ monoActLe g hφ⟩

def points : Set R.C.X := {x | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ x.pt.1 = R.U l}
private theorem midNumbers : R.C.DerMid {n | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (lId3 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (valEqS R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  rkEqSm := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvPPoly2 (-ϑ), (neg_neg ϑ ▸ R.hEq6 (-ϑ) l :).symm⟩
  ne := ⟨_, o, negZeroLBound, rfl⟩
theorem closurePoints : ClNonemp (closure (points R)) := (midNumbers R).closureMembership_2
theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (points R)) (h0 : R.C.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ points R | R.C.toLatSys.logIdx x'.pt.1 = 0} :=
  (midNumbers R).xMemClosure hx h0

variable {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem oneEq_196 : totalRank 𝔏 = 1 := by
  rw [totalRank, ← 𝔘.idealIncEqTop]
  exact tendsto_nhds_unique (𝔘.tendstoGtTop8 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word opTgt using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (RLat.aEqB5 (tendsto_nhds_unique (𝔘.tendstoGtStep2 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun J => (opTgt J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem sub26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧ (∀ S, R.C.locRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.StepGen (S J)), grpOver (𝔘.cls S) = R.U (midFldGt S h) := by
  choose rep word cls using subEqS 𝔘
  refine ⟨⟨fun S => R.U (midFldGt (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendstoGt_14 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendstoGt_14 R _ (word S)).2 (𝔘.tendstoGtTop8 (rep S))).trans (congrArg val (cls S))
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).le)
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).ge)
def placeAux_13 : GeoPlace 𝔏 := GeoPlace.placeAux_4 R.C (oneEq_196 𝔘) (sub26 R 𝔘).choose (sub26 R 𝔘).choose_spec.1
  (sub26 R 𝔘).choose_spec.2.1
private theorem placeEq_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeAux_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPPoly2 β (midFldGt S h), (congrArg (R.C.scale (-β)) ((sub26 R 𝔘).choose_spec.2.2 S h)).trans (R.hEq6 β _).symm⟩
/-- 逐步推得左端元素属于 closure (points R)。 -/
private theorem placeMemClosure_2 {y : L2F 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.LowS r) :
    (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have lub := (placeAux_13 R 𝔘).isLUB_realizeFilt y hy
  have low : R.U (mvPPoly2 (-r) o) ≤ ((placeAux_13 R 𝔘).realizeFiltration y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    have htop : ∀ v : GeoPlace 𝔏, v.realize ⊤ = v.T.o := fun v =>
      CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
    simp only [hr.low _ le_rfl, htop]
    exact (R.hEq6 (-r) o).trans (congrArg _ R.unitA)
  refine (midNumbers R).xIndep (φ := r) (lub.2 ?_) ⟨_, ⟨_, negZeroLBound.mvPPoly2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (placeAux_13 R 𝔘).pure (y.step β)
      exact ((CSys.monotoneA _ pure.1 CSys.lubMem).2 (pure.2.1.trans_eq (CSys.nId _))).trans
        (CSys.subNonnegLe (neg_le_neg h) CSys.lubMem)
    · simp only [hr.high _ h, GeoPlace.subEqBot, CSys.subEqBot4]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := placeEq_7 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := lId3 R (negZeroLBound.mvPPoly2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem placeMemClosure (y : L2F 𝔏) : (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have dense : y ∈ closure {y : L2F 𝔏 | (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, opTgt⟩ := y.rangeStrictBd hε
      ⟨y', placeMemClosure_2 R 𝔘 fin hr, opTgt⟩
  exact (isClosed_closure.preimage (placeAux_13 R 𝔘).continuous_realizeFiltration).closure_subset dense
def surjIffVal : GeoPlace 𝔏 :=
  { placeAux_13 R 𝔘 with
    B := closure (points R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
theorem grpOverEq_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : (surjIffVal R 𝔘).realize (𝔘.cls S) = R.U (midFldGt S h) :=
  (sub26 R 𝔘).choose_spec.2.2 S h

private theorem clsEqTop (g : ℕ → renamingGroup MAI) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have logAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.rank_act (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.injEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logAbs, logAbs, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.hClsEqTendstoGt, logAbs]
  · rw [← 𝔘.idealIncEqTop, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appE _ _)

/-- 利用外延性证明与γ₀有关的存在性结论。 -/
theorem clsEq_4 (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2F 𝔏 → L2F 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (surjIffVal R 𝔘).isUnitIffEval (γ y) = a.shiftBdSubty g ((surjIffVal R 𝔘).isUnitIffEval y) ∧
        (surjIffVal R 𝔘).b (γ y) (a.shiftBdSubty g n) = (surjIffVal R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hvAux, ht, hi⟩ := clsEqTop 𝔘 g
  have iso : Isometry (L2F.mapRank γ₀ hvAux ht) := .of_dist_eq (L2F.dist30 γ₀ hvAux ht hi)
  have grpOver : ∀ S, (surjIffVal R 𝔘).realize (γ₀ S) = a.app g ((surjIffVal R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [cls, grpOverEq_16 R 𝔘 S h, grpOverEq_16 R 𝔘 _ fun J => actApp _ (h J), ha, actEq_7]
  refine ⟨γ₀, L2F.mapRank γ₀ hvAux ht, cls, fun _ _ => rfl, iso, (surjIffVal R 𝔘).contPlaceEq _ (a.iso3 g) _
    iso.continuous (L2F.lipschitzOneEq γ₀ hvAux ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [L2F.negShift, L2F.negShift, L2F.msSndEq]
    rfl
  · have lub := (surjIffVal R 𝔘).isLUB_realizeFilt (L2F.mapRank γ₀ hvAux ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [L2F.stepE2, grpOver] at lub
    refine L2Pt.ext (Subtype.ext (a.app16 g (fun β => R.C.scaleC _ _ ((surjIffVal R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration _).pt.2) ((surjIffVal R 𝔘).isLUB_realizeFilt y hy) ?_))
    simp only [a.scale g _ _ ((surjIffVal R 𝔘).pure _).1]
    exact lub
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI)
    {x : R.C.X} (hx : x ∈ closure (points R)) : a.shiftBdSubty g x ∈ closure (points R) :=
  map_mem_closure (a.iso3 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨valStrictBd g l, h.valStrictBd g, (congrArg (a.app g) e).trans (ha g l)⟩

end SubMatrixWordWordData
end APF
end
end

/- P.M34001 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace UltrafilterFilterAtTopExpNonnegData
variable {σ : UltrafilterFilterAtTopExpNonnegData} {m m' : ℕ → ℕ}
def FilterCond_3 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem oneBound_229 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1

theorem FilterCond_3.mono (h : σ.FilterCond_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCond_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJA => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJA

theorem FilterCond_3.add (h : σ.FilterCond_3 m) (h' : σ.FilterCond_3 m') : σ.FilterCond_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem FilterCond_3.algMapA6 (h : σ.FilterCond_3 m) (k : ℕ) : σ.FilterCond_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJA => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA (by positivity)

theorem filterCondGtOne (σ : UltrafilterFilterAtTopExpNonnegData) : σ.FilterCond_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJA => by simpa using hJA⟩

theorem FilterCond_3.tendstoGt_6 (h : σ.FilterCond_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEnt (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (SubMatrixWordWordData.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJA hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem FilterCond_3.tendstoGtMul (h : σ.FilterCond_3 m) : Tendsto (fun J => lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valNonneg22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (Nat.one_le_cast.2 e)

end UltrafilterFilterAtTopExpNonnegData

namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {l : SubMatrixWordWordData A σ} {S : ℕ → A.M.Sub Unit}

theorem belowIff_8 {hS : ∀ J, A.StepGen (S J)} {ϑ : ℝ} :
    mvPPoly2 ϑ (midFldGt S hS) ≤ l ↔ BelowA σ S (fun J => expAux_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expAux_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem tendstoGtMatrix_13 (h : l.WordCond) (hS : ∀ J, A.StepGen (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratDefect (dirSp (l.S J) (S J)) (Matrix.fromCols (l.t J) (expAux_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.U l ⊔ R.C.scale (-φ) (R.U (midFldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPPoly2 φ (midFldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPPoly2 φ (midFldGt S hS)) = _ from R.hEq6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtCols, equivFinEquivEq]
  congr 1
  refine submodSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (smsSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl

end SubMatrixWordWordData
end APF
end
end

/- P.M60125 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def matrixAux_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLog2 (matrixAux_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixAux_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

/-- 分情况证明关于NullH的断言。 -/
theorem nullCondMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinFm.IntStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullH (matrixAux_626 x r a N) S (N • 1) (sub37 z r) (mat110 x r) := fun w hw => by
  have col : ∀ i, arAct A.M.W (matrixAux_626 x r a N) w i = matrixAux_626 x r a N i () • w () := fun i => by simp [arEqSum]
  constructor
  · refine AnalyticKronecker.iffEquiv.2 fun i => ?_
    rw [col, matrixAux_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actE, arEqEval, arEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixAux_626,
        Matrix.of_apply, ite_eq_left hj, mat110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixAux_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, smul_zero]
    · rw [AnalyticKronecker.subIff3.1 ((hz.exComputableCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem filterCondGtAdd (hl : σ.FilterCond_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCond_3 fun J => 2 * r J + 1 :=
  (((hl.algMapA6 c).mono hr).algMapA6 2).add σ.filterCondGtOne

theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (mat110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopA] with J hJA hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [mat110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJA
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA c.cast_nonneg

structure LamFilterCondFinOneLeData (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  ellipticAffinePoints : σ.FilterCond_3 lam
  fin : ∀ J, A.IsFinGenerated (z J)
  int : ∀ J, BinFm.IntStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LamFilterCondFinOneLeData
variable (h : LamFilterCondFinOneLeData σ lam c z r x ξ)
def sub69 : SubMatrixWordWordData A σ :=
  ⟨fun J => 2 * r J + 1, fun J => sub37 (z J) (r J), fun J => mat110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterCondGtAdd h.ellipticAffinePoints h.range, existsFilterExp_2 h.range h.one_le h.lim⟩

theorem mulBoundAux_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.StepGen (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPPoly2 (ξ * b) (midFldGt S hS) ≤ h.sub69 := by
  refine belowIff_8.2 ⟨fun J => matrixAux_626 (x J) (r J) (b * lam J) (expAux_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullCondMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopA] with J hJA hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJA

theorem mulBoundAux_185 : mvPPoly2 (ξ * -c) o ≤ h.sub69 :=
  h.mulBoundAux_81 (-c) _ fun J => ((h.int J).exComputableCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem mulNegMulBound : h.sub69.WordCond := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundAux_185⟩

theorem intLeEvalNe {d : ArakDeg A} (R : (liEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ := by
  obtain ⟨C, hC, sections2⟩ := d.oneLeLog4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.ellipticAffinePoints.algMapA6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEnt (r J)) by rw [lamBinEnt]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valNonneg22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopA] with J hu
  rw [← add_div]
  gcongr
  exact sections2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterCondFinOneLeData

end SubMatrixWordWordData
end APF
end
end

/- P.M31322 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem rangeLeAdd (A : AGG) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
def idlInc (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2F 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure SignVec (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem SignVec.lamNeZero (hl : SignVec σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0

private theorem matrixEq_209 (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z) = ultralimit σ.𝒰 (fun J => cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (APF.RMA.box ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J))) =
        (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) ∧
      ∀ a, (idlInc 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2F.LowS.lamE2 (hy.exComputableCase J), L2F.LowS.lamE2 (hz.exComputableCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem idealEqIio (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (idlInc 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixEq_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsE (hl.lamNeZero.mono fun J hJA => L2F.stepEq_33 hJA _ _)
theorem idealInclusionLeCls (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) {b β : ℝ} (h : b < β) :
    (idlInc 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (idealEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem clsLeIdealInclusion (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idlInc 𝔘 lam y).step β := by
  rw [idealEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem idealInclusionLam (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) : (idlInc 𝔘 lam y).LowS c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (𝔘.clsE ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsE ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).high b h₁, Pi.bot_apply]
theorem tendstoGtMatrix_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have bound : ∀ J, |cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matLeMul _ _).trans (mul_le_mul ((hy.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valNN _) c.cast_nonneg)
  rw [(matrixEq_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [mat9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem idealInclusionEqConst (hl : SignVec σ lam) : (idlInc 𝔘 lam fun J => (L2F.const (lam J) : A.M.F)) = L2F.const 1 := by
  have hy := SmSmH2.const A lam
  refine L2F.ext (funext fun β => ?_)
  rcases le_or_gt β 1 with h | h
  · rw [L2F.constEqTop2 h]
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2F.constEqTop2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2F.constEqBot3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
theorem tendstoGtLam_10 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) :
    Tendsto (fun J => (y J).mom1 / lam J) σ.𝒰 (𝓝 (idlInc 𝔘 lam y).mom1) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SmSmH2.const A lam).lam2 (Nat.le_add_left 1 c)) (hy.lam2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2F.matEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.matEqMul]
  field_simp
theorem idealInclusionEq_7 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    idlInc 𝔘 lam (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) := by
  have _ := hl
  rw [← (matrixEq_209 𝔘 hy hz).2.1, idlInc]
  simp only [boxE]
theorem tendstoGtDist_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CRL L] (a b : L2F L), dist (ξ • a) b ^ 2 = ξ ^ 2 * cPair a a + cPair b b - 2 * ξ * cPair a b :=
    fun a b => by rw [intIoi, val3, mat4, matEqPow, matEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem idealInclusionEq_18 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)).step β = γ₀ ((idlInc 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBd⟩ := 𝔘.injEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FMS.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealEqIio 𝔘 hl hy, idealEqIio 𝔘 hl (hy.valStrictBd g), iInf_subtype', iInf_subtype',
    CRL.directedSupEq γ.mono evalBd anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem lamAux_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SmSmH2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lam2 (hy J).2.2⟩
theorem tendstoGtLog_13 (hl : SignVec σ lam) (hz : A.SmSmH2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idlInc 𝔘 lam z).mom1) := by
  rw [L2F.mul2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJA => ?_)
  field_simp

/-- 选取 l 使 l.WordCond。 -/
theorem exWittTruncate (hl : SignVec σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFinGenerated (z J) ∧ BinFm.IntStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ R.U l = ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.StepGen U →
        d.suppGtLog (l.S J) (l.t J) U = d.suppGtLog (sub37 (z J) (r J)) (mat110 (x J) (r J)) U := by
  have T : LamFilterCondFinOneLeData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.sub69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subAux_140 := fun S => ((surjIffVal R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale (-(ξ * b')) ((surjIffVal R 𝔘).realize ((idlInc 𝔘 lam z).step b)) ≤ R.U T.sub69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((CSys.monotoneA _ (subAux_140 _) (subAux_140 _)).2 ((surjIffVal R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverEq_16 R 𝔘 _ word]
    exact (R.hEq6 _ _).ge.trans (R.mono (T.mulBoundAux_81 b' word fun _ => le_rfl))
  have le : ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ≤ R.U T.sub69 := by
    refine (surjIffVal R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.valEqZero3, L2F.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (CSys.subNonnegLe (by simpa using hβ) (subAux_140 _)).trans this
      · rw [GeoPlace.subEqBot, CSys.subEqBot4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine CSys.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2F.stepBd hξ, show -β = -ε + -(β - ε) by ring, CSys.singleEqMul _ _ (subAux_140 _)]
      exact (CSys.monotoneA _ (R.C.scaleC _ _ (subAux_140 _)) (R.mem _)).2 this
  refine (CSys.aEqB_25 ((surjIffVal R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.intLeEvalNe R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjIffVal R 𝔘).intE8 _).ge
/-- 利用单调性证明极限的等式。 -/
theorem tendstoGt_30 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.StepGen (U J)) :
    Tendsto (fun J => d.suppGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limTop2 (R.U (midFldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, intE⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (CSys.comapNeEqInt2 pure mem φ).2
  rw [← CSys.comapNeE pure mem (CSys.BddDegA.mono hφ₀ h₁).2, CSys.nId, mul_comm] at value
  have lim := (intE.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 l.rank 2).add σ.filterCondGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopA] with J hJA top hu
  have norm : StepLog2 (l.t J) (expAux_19 (σ.u J) φ) := fun k i => (hJA k i).trans <| by
    rw [expAux_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordEq := d.matLeCard2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordEq
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : GeoPlace 𝔏} {n : v.T.toLatSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limTop2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim

theorem stepBoundAux_54 (hy : ∀ J, A.IsFinGenerated (y J)) (hb : v.T.BddDegA n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, suppLeLog⟩ := h 0 0 le_rfl
    exact suppLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtTop8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtTop8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJA => matrixInr J hJA.le

/-- 清除分母后证明极限的比较关系。 -/
theorem tendstoGtLam8 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BddDegA n.pt.1 φ)
    (h0 : v.intE n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idlInc 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Pt.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeEq_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeEq_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeEq_26.ne'] at small
  have opTgt := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsA := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsA (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundAux_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBd
  have h₂ := (hy.exComputableCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBd (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2F.stepEq_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ opTgt
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, opTgt.1, opTgt.2]
end Sum

theorem tendstoGtIoc_3 (hl : SignVec σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJA
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CRL.leTopNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FMS.valNonneg5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

/-- 改写后证明极限的归属条件。 -/
theorem tendstoGtIoc_2 (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, intE⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.suppGtLog (l.S J) (l.t J) U - FMS.rank U * d.ratDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.suppGtLog_bot (l.word J), FMS.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topEq_25, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limTop2 ((surjIffVal R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverEq_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatSys.logIdx _), CSys.add30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul intE)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BddDegA n.pt.1 (|φ| + |R.C.toLatSys.logIdx (R.U l)|) :=
    hn ▸ (CSys.BddDegA.mono hφ (le_abs_self φ)).rkEqSm (R.mem l) _
  have h0 : (surjIffVal R 𝔘).intE n = 0 := by
    change R.C.toLatSys.logIdx n.pt.1 = 0
    rw [hn, CSys.intE6 _ mem]
    simp
  have main := tendstoGtLam8 𝔘 (v := surjIffVal R 𝔘) lim hl (lamAux_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using intE.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.stepEq_33 hJA]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendstoGtIoc (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * (R.C.toLatSys.logIdx (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopA.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end SubMatrixWordWordData
end APF
end
end

/- P.M33273 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendstoGtLam_13 (hl : SignVec σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (r' J) ∧ BinFm.IntStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBd16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) ((surjIffVal R 𝔘).isUnitIffEval (ξ • idlInc 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := exWittTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have intE : R.C.toLatSys.logIdx (R.U l) = (ξ • idlInc 𝔘 lam z).mom1 := hU ▸ (surjIffVal R 𝔘).intE8 _
  have hz : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [intE, hU]; exact (surjIffVal R 𝔘).negNegStepEq _) (intE ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakDeg.logBd16]

theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.StepGen S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y r) (hz : BinFm.IntStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEnt r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.suppGtLog S₀ t ((APF.RMA.box y z).step i) := by
  have merge := d.toRHEqRank one_pos (Nat.one_le_cast.2 hr) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
    (fun U => d.suppGtLog S₀ t U + d.deg U) (by rw [d.suppGtLog_bot h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundAux_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinFm.IntStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakDeg.D, hw.stepEqIoc _ d.degEqZero d.degEqZero2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakDeg.primesLog, D hy, D hz, D (hy.castBox hz), lamBinEnt, Nat.cast_add, ← two_mul]
  linarith

/-- 清除分母后证明和的比较关系。 -/
theorem idealInclusionBound_7 (hl : SignVec σ lam) (hc : 1 ≤ c) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points R) (h0 : R.C.toLatSys.logIdx n.pt.1 = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SmSmH2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.suppGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, CSys.sId (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.add l.rank (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJA
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEnt, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionEq_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopA] with J hκ hJA top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * lamBinEnt (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEnt, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem idealInclusionBound (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjIffVal R 𝔘).B) (h0 : (surjIffVal R 𝔘).intE n = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjIffVal R 𝔘).b w (a i)) atTop (𝓝 ((surjIffVal R 𝔘).b w n)) := fun w => by
    have opTgt := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at opTgt
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjIffVal R 𝔘).distH0 w (ha i).2 h0) opTgt)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lam2 (Nat.le_add_right c 1)) (hz.lam2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end SubMatrixWordWordData
end APF
end
end

/- P.M03955 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)

theorem tendstoGtLam20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJA h1
  have h1Impl : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

/-- 逐点验证 (d.UltrafilterLamPlaceClsData 𝒰 u lam) 的非空性。 -/
theorem lamAux_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam) := by
  let σ : UltrafilterFilterAtTopExpNonnegData := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam20 hlam hu⟩
  have hl : SubMatrixWordWordData.SignVec σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJA => by
    have := mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (SubMatrixWordWordData.liEqInl d σ).localNeZero2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CRL.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (SubMatrixWordWordData.rangeLeAdd A)
  obtain ⟨a, ha⟩ := SubMatrixWordWordData.subEqApp R
  obtain ⟨mv, algMap147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y → ∀ n,
      (SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) =
        a.shiftBdSubty g ((SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam y)) ∧
      (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) (a.shiftBdSubty g n) =
        (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := SubMatrixWordWordData.clsEq_4 R 𝔘 a ha g
    have : (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) = γ (SubMatrixWordWordData.idlInc 𝔘 lam y) :=
      L2F.ext (funext fun β => by rw [h₁, SubMatrixWordWordData.idealInclusionEq_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := SubMatrixWordWordData.surjIffVal R 𝔘, cls := SubMatrixWordWordData.idlInc 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algMap147 g n).symm ▸ SubMatrixWordWordData.closureMembership R a ha g hn
            hIntegralEqEq := fun g n => (algMap147 g n).symm ▸ a.intE g n.pt.2
            oEq := fun g => (algMap147 g _).trans (a.baseActEq g)
            tendstoGtMatrix_4 := fun c y z => SubMatrixWordWordData.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => SubMatrixWordWordData.tendstoGtLam_10 𝔘 hl
            idealInclusionEq_7 := fun c y z => SubMatrixWordWordData.idealInclusionEq_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => SubMatrixWordWordData.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Pt.o).1.trans (algMap147 g _).symm
            sumCongrEq := fun c y g n hy => (algMap147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalAux_18 := fun c y z r' r x ξ h hx => ?_
            lamAux_30 := fun c y z κ hy hz h => SubMatrixWordWordData.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine SubMatrixWordWordData.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end ArakDeg
end APF
end
end

/- P.M54562 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {k : ℕ}
end AGG

namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)

private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem atTopLogCond : ∀ᶠ C in atTop, d.Log6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121 hC E.H e]

private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121 hC E.H E.sumR]

theorem atTopAux_5 : ∀ᶠ C in atTop, d.LogDeg C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ => ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]

theorem atTopAux_10 : ∀ᶠ C in atTop, d.EvalPrimes C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp => RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end ArakDeg
end APF
end
end

/- P.M51952 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)

private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem atTopAux_16 : ∀ᶠ C in atTop, d.PrimesIsCoprime C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ => IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith

section CoprimeCardCondition
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}

private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩

private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

/-- 逐步推得与对数有关的存在性结论。 -/
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]

variable {d C} in
private theorem Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

/-- 用线性估计证明半径的比较关系。 -/
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
end CoprimeCardCondition

theorem atTopAux_9 : ∀ᶠ C in atTop, d.IsCoprimeLog C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]

private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]

/-- 在给定条件下推出 d.IsCoprimeSupp C。 -/
theorem atTopAux_14 : ∀ᶠ C in atTop, d.IsCoprimeSupp C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have dEqAdd : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := dEqAdd ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v)) (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMax3 : Fin k → ℝ, (∀ v, 0 ≤ hMax3 v) →
      (∀ v, ht p - hMax3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, hMax3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMax3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMax3 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMax3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMax3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p)) (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMax3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith

end ArakDeg
end APF
end
end

/- P.M02258 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)

/-- 在给定条件下推出 d.SuppMonomialH C。 -/
theorem atTopAux_7 : ∀ᶠ C in atTop, d.SuppMonomialH C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, gam, hC₂⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hValuePos_31, sections2⟩ := d.oneLeLog4
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  -- 用 n 代表上式，随后只需处理这个新变量。
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end ArakDeg
end APF
end
end

/- P.M62650 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)

theorem atTopAux_19 : ∀ᶠ C in atTop, d.PrimesLog3 C := by
  obtain ⟨C₀, hC₀⟩ := d.atTopAux_5.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩

end ArakDeg
end APF
end
end

/- P.M01621 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)

theorem atTopAux_15 : ∀ᶠ C in atTop, d.IsCoprimeMass C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.atTopAux_5).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp), ResTriv.errBd d E h₀ gam hC hp⟩

end ArakDeg
end APF
end
end
