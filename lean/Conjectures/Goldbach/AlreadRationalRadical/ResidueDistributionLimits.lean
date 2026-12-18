import Conjectures.Goldbach.AlreadRationalRadical.ResidueDigitEvents
import Conjectures.Goldbach.AlreadRationalRadical.WittSaturation

/-! 比较整数区间上的均匀分布取模后的像测度与剩余类上的均匀分布。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M88323 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P₀ J:Type} [Fintype B] [DecidableEq B] [Fintype J] {G:ℝ}
/-- 以Unit为首项构造supId -/
def supId (B J:Type) (R:LabTens P₀):FamInter (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, FamA.fam6 B R.T, Sum.inl ∘ R.y⟩
/-- 要求PosMatSubD含one及乘积 -/
structure PosMatSubD (F:TensVal P₀) (𝒲:Set (FamInter (P₀ ⊕ J) B × ℝ)):Prop where
  one: ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul: ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1*w'.1).Le w''.1 ∧ w''.2 ≤ w.2+w'.2
  bound: ∀ w ∈ 𝒲, ∀ R:LabTens P₀, R.T ≠ 0 → (supId B J R).Le w.1 → F.val R ≤ w.2
/-- 用条件集定义valBd9 -/
def valBd9 (F:TensVal P₀) (G:ℝ) (𝒲:Set (FamInter (P₀ ⊕ J) B × ℝ)) (U:FamInter (P₀ ⊕ J) B):Set ℝ :=
  {r | ∃ R:LabTens P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (supId B J R).Le (U*w.1) ∧
    r = Real.exp (F.val R/G)*Real.exp (-w.2/G)}
/-- 用上确界定义range5 -/
def range5 (F:TensVal P₀) (G:ℝ) (𝒲:Set (FamInter (P₀ ⊕ J) B × ℝ)) (U:FamInter (P₀ ⊕ J) B):ℝ := sSup (valBd9 F G 𝒲 U)
omit [Fintype B] [DecidableEq B] in
/-- 逐点，把T化为FamA.fam6 -/
theorem tEqFam {V:Type} {X:V → Type} (T:FamA B Unit Unit V X):T = FamA.fam6 B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl
omit [Fintype B] [DecidableEq B] in
/-- 逐点，将fam8展开为有限和 -/
theorem fam19 {Z W V Z' W' V' ι:Type} {X:V → Type} {X':V' → Type} (s:Finset ι)
    (T:ι → FamA B Z W V X) (U:FamA B Z' W' V' X'):fam8 (∑ i ∈ s, T i) U = ∑ i ∈ s, fam8 (T i) U := by
  funext z w x; simp only [fam8, single2, Finset.sum_apply, sum_mul]
omit [Fintype B] [DecidableEq B] in
/-- 逐点证fam8保持加法 -/
theorem fam11 {Z W V Z' W' V':Type} {X:V → Type} {X':V' → Type} (S T:FamA B Z W V X)
    (U:FamA B Z' W' V' X'):fam8 (S+T) U = fam8 S U+fam8 T U := by
  funext z w x; simp only [fam8, single2, Pi.add_apply, add_mul]
variable {F:TensVal P₀} {𝒲:Set (FamInter (P₀ ⊕ J) B × ℝ)} (p₀:P₀) (hG0Aux:0 < G)
  (hG: ∀ (V:Type) [Fintype V] [DecidableEq V] (y:V → P₀), F.g y ≤ G) (default2:PosMatSubD F 𝒲)
omit [Fintype J] in
/-- 推出0≤range5 F G 𝒲 U -/
theorem rangeIdNonneg (U:FamInter (P₀ ⊕ J) B):0 ≤ range5 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity
omit [Fintype J] in
/-- 推出range5 F G 𝒲 U≤a -/
theorem powBd61 {U:FamInter (P₀ ⊕ J) B} {a:ℝ} (ha:0 ≤ a) (h: ∀ R:LabTens P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (supId B J R).Le (U*w.1) → Real.exp (F.val R/G)*Real.exp (-w.2/G) ≤ a):range5 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha
include p₀ hG0Aux hG default2
omit [Fintype J] in
/-- 线性组合证valBd9上有界 -/
theorem bddBd (U:FamInter (P₀ ⊕ J) B):BddAbove (valBd9 F G 𝒲 U) := by
  have:Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H':ZXH (FamA.fam6 B R.T) (Sum.inl ∘ R.y) (fam8 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [tEqEval U.T, fam19] at H'
  obtain ⟨S, hS, H'⟩ := H'.mulEqSupp2
  have hR:R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.infLeHt (fun i => S i default default) R.y (s := w.2) (fun i hi => default2.bound w hw
    (labT (S i default default) R.y) hi (FamInter.Le.trans (T := U.exEncArr (evalE2 i _)*w.1) (by
      have := H' i
      rwa [tEqFam (S i)] at this) (((U.eval77 i _).zXH _).trans w.1.zX9))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hG0Aux]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e:F.val R ≤ w.2+F.g R.y*Real.log U.size := key
  linarith
omit [Fintype J] in
/-- 用range5控制指数 -/
theorem expLeRange2 {U:FamInter (P₀ ⊕ J) B} (R:LabTens P₀) {w} (hw:w ∈ 𝒲) (h0:R.T ≠ 0) (H:(supId B J R).Le (U*w.1)) :
    Real.exp (F.val R/G)*Real.exp (-w.2/G) ≤ range5 F G 𝒲 U :=
  le_csSup (bddBd p₀ hG0Aux hG default2 U) ⟨R, w, hw, h0, H, rfl⟩
omit [Fintype J] in
/-- 分类得MonoInter (range5 F G 𝒲) -/
theorem range146:MonoInter (range5 F G 𝒲) where
  nonneg := rangeIdNonneg
  mono S T h := powBd61 (rangeIdNonneg T) fun R w hw h0 H => expLeRange2 p₀ hG0Aux hG default2 R hw h0 (H.trans (h.zXH _))
  add S T T' := by
    refine powBd61 (add_nonneg (rangeIdNonneg _) (rangeIdNonneg _)) fun R w hw h0 H => ?_
    have H':ZXH (FamA.fam6 B R.T) (Sum.inl ∘ R.y) (fam8 (T+T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [fam11] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.sEqZX
    rw [tEqFam R₁] at H₁
    rw [tEqFam R₂] at H₂
    have hR':R.T = R₁ default default+R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => expLeRange2 p₀ hG0Aux hG default2 (U := S.exEncArr T) (labT (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => expLeRange2 p₀ hG0Aux hG default2 (U := S.exEncArr T') (labT (R₂ default default) R.y) hw h H₂
    have e:F.val R = F.val (labT (R₁ default default+R₂ default default) R.y) :=
      congrArg (fun T => F.val (labT T R.y)) hR'
    rw [e]
    by_cases h₁:R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (rangeIdNonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂:R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (rangeIdNonneg _)
    have := mul_le_mul_of_nonneg_right (F.expBd68 _ _ R.y (hG _ _) hG0Aux h₁ h₂) (Real.exp_pos (-w.2/G)).le
    linarith [b₁ h₁, b₂ h₂]
omit [Fintype J] in
/-- 双向比较得range5 F G 𝒲 1=1 -/
theorem rangeIdEqOne:range5 F G 𝒲 1 = 1 := by
  have:Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (powBd61 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [default2.bound w hw R h0 (H.trans w.1.zX9)]) hG0Aux.le
  · obtain ⟨w, hw, h0, hs⟩ := default2.one
    have H := (FamInter.logBd2 h0).trans w.1.zX7
    refine le_trans ?_ (expLeRange2 p₀ hG0Aux hG default2 (labT (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (ZXH.trans
        (ZXH.zXY (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.valNonneg3 _) hG0Aux.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hG0Aux.le))
/-- 用指数控制range5 -/
theorem rangeLeExp2 (A:LabTens P₀) (U:FamInter (P₀ ⊕ J) B) :
    range5 F G 𝒲 (supId B J A*U) ≤ Real.exp (F.val A/G)*range5 F G 𝒲 U := by
  refine powBd61 (mul_nonneg (Real.exp_pos _).le (rangeIdNonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', h0Aux, H', hle⟩ := zXNe F p₀ (H.trans (FamInter.equivAssoc ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expLeRange2 p₀ hG0Aux hG default2 (labT R' _) hw h0Aux H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A/G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hG0Aux.le)) (Real.exp_pos _).le
omit [Fintype J] in
/-- 分情形时用range5控制指数 -/
theorem expLeRangeE (A:LabTens P₀) (hA:A.T ≠ 0) (U:FamInter (P₀ ⊕ J) B) :
    Real.exp (F.val A/G)*range5 F G 𝒲 U ≤ range5 F G 𝒲 (supId B J A*U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine powBd61 (div_nonneg (rangeIdNonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H':(supId B J (labT (single2 A.T R.T) (Sum.elim A.y R.y))).Le (supId B J A*supId B J R) :=
    ZXH.zXY (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := expLeRange2 p₀ hG0Aux hG default2 _ hw (singleNeZero hA h0) (H'.trans ((H.pivotA _).trans (FamInter.zX10 ..)))
  rwa [poly29 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this
omit [Fintype J] in
/-- 用指数控制range5 -/
theorem rangeLeExp {w} (hw:w ∈ 𝒲) (U:FamInter (P₀ ⊕ J) B) :
    range5 F G 𝒲 (w.1*U) ≤ Real.exp (w.2/G)*range5 F G 𝒲 U := by
  refine powBd61 (mul_nonneg (Real.exp_pos _).le (rangeIdNonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := default2.mul w hw w' hw'
  have := expLeRange2 p₀ hG0Aux hG default2 R hw'' h0
    (H.trans ((FamInter.equivAssoc ..).trans ((FamInter.act10 ..).trans (H'.pivotA U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2/G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hG0Aux.le))
    (Real.exp_pos _).le
/-- 选取ψ控制ψ.val -/
theorem midEqMap: ∃ ψ:FamNode (P₀ ⊕ J) B G, ψ.StrictDer F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have:Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := range146 p₀ hG0Aux hG default2
  have h1: ∀ U, range5 F G 𝒲 (1*U) = range5 F G 𝒲 U := fun U => hm.congr U.zX9 U.zX7
  let R:Set (ℝ × FamInter (P₀ ⊕ J) B × ℝ × FamInter (P₀ ⊕ J) B) := {r |
    (∃ A:LabTens P₀, r = (1, supId B J A, Real.exp (F.val A/G), 1)) ∨
    (∃ A:LabTens P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A/G), 1, 1, supId B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2/G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, idealIdentity⟩ := (coneGtSz.evRange R).finInf (f := range5 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [rangeLeExp2 p₀ hG0Aux hG default2 A U, expLeRangeE p₀ hG0Aux hG default2 A hA U, rangeLeExp p₀ hG0Aux hG default2 hw U]⟩
    (rangeIdEqOne p₀ hG0Aux hG default2)
  obtain ⟨ψ, hψ⟩ := log36 hG0Aux hg g1 idealIdentity
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0:T = 0
    · rw [h0, valEqZero198, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨labT T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨labT T y, h0, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a b
    refine (hψ (supId B J (labT T y)) (famIff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hG0Aux.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a
    have hp:0 < g w.1 := zero_lt_one.trans_le (g1 ▸ MonoInter.mono hg _ _ (FamInter.logBd2 h0))
    rw [hψ _ h0, ← le_div_iff₀' hG0Aux, Real.log_le_iff_le_exp hp]
    exact a
end APF.FlatR.TensFamVal
end
end

/- P.M59913 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable [Fintype A] [DecidableEq A]
omit [Fintype W] in
/-- 按定义验证ZXH -/
theorem zFam8 (T:FamA B Z W V X) (y:V → P) (n m:ℕ) :
    ZXH (fam8 (T.rkEqSm n) (T.rkEqSm m)) (Sum.elim y y) (T.rkEqSm (n+m)) y :=
  (zFam3 ..).trans <| ZXH.zXY (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (ProdSort2.keyMvP (h := id) (fun _ => rfl) fun v (a:(Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [FamA.kronMapEqTr, tensKron, FamA.rkEqSm, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]
omit [Fintype W] in
/-- 化简得ZXH T y (T.rkEqSm 1) y -/
theorem zX12 (T:FamA B Z W V X) (y:V → P):ZXH T y (T.rkEqSm 1) y :=
  ZXH.zXY (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (ProdSort2.keyMvP (h := id) (fun _ => rfl) fun v (a:X v) (_:Fin 1) => a) fun z w x => by simp [FamA.rkEqSm]
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 素数泛函中T.rkEqSm n非零 -/
theorem valNeZero8 {T:FamA B Z W V X} (h0:T ≠ 0) (n:ℕ):T.rkEqSm n ≠ 0 :=
  valNeZero110 (T := fun _ => T) fun _ => h0
variable {P₀:Type} {F:TensVal P₀} (hG0Aux:0 < G)
  (hG: ∀ (V:Type) [Fintype V] [DecidableEq V] (y:V → P₀), F.g y ≤ G)
include hG0Aux hG
/-- 选取ψ控制ψ.val T y -/
theorem inlLeS {J:Type} [Fintype J] (p₀:P₀) {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P₀ ⊕ J) (s:ℝ)
    (h: ∀ (n:ℕ) u θ φ, 0 < n → InrH y φ → isLeft2 y φ ((T.rkEqSm n).fderivEqMul u θ) ≠ 0 →
      F.val (labT (isLeft2 y φ ((T.rkEqSm n).fderivEqMul u θ)) (toLexE p₀ y)) ≤ n*s) :
    ∃ ψ:FamNode (P₀ ⊕ J) B G, ψ.StrictDer F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o:ℕ → FamInter (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.rkEqSm n, y⟩, n*s)
  have b:PosMatSubD F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, valNeZero8 h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n+m), ⟨_, rfl⟩, zFam8 T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e:ZXH (T.rkEqSm 0) y (smMemSr B 1) (Empty.elim:Empty → P₀ ⊕ J) :=
          ZXH.zXY (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [FamA.rkEqSm, smMemSr, FamA.fam6]
        obtain ⟨u, θ, φ, -, -, hle⟩ := polyNe5 F p₀ (ZXH.trans H e) hR
        rw [F.const (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, hNeA, hle⟩ := polyNe5 F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ hNeA)
  obtain ⟨ψ, hψ, hb⟩ := midEqMap p₀ hG0Aux hG b
  exact ⟨ψ, hψ, (valNonnegLe ψ (zX12 T y)).trans ((hb _ ⟨1, rfl⟩ (valNeZero8 h0 1)).trans_eq (by simp [o]))⟩
omit hG0Aux hG in
/-- 逐点得isLeft2 (Sum.inl∘y) φ S=S -/
theorem inlEqS (y:V → P₀) (φ:Empty → (∀ v, X v) → ℚ) (S:(∀ v, X v) → ℚ) :
    isLeft2 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [isLeft2, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp
omit hG0Aux hG in
/-- 分情形验证ZXH -/
theorem zGtElim {M':Type} [Fintype M] [Fintype M'] (T:FamA B Z W V X) (y:V → P) (node:A → B)
    (pos:A → P) (n m:ℕ) (DenAct:B → Finset M) (finiteSet_9:B → Finset M') :
    ZXH (fam8 ((T.rkEqSm n).famSetoidMem node DenAct) ((T.rkEqSm m).famSetoidMem node finiteSet_9)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.rkEqSm (n+m)).famSetoidMem node fun b => DenAct b ×ˢ finiteSet_9 b) (Sum.elim y pos) := by
  refine ((nodeLab ..).zFam.trans (nodeLab ..).zFam2).trans (ZXH.trans ?_ (labNode ..))
  refine ZXH.trans ?_ ((zFam8 T y n m).zFam.trans
    ((zFam3 ..).trans (labGtPos node pos DenAct finiteSet_9).2).zFam2)
  refine ZXH.zXY (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => liE (liE (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (liE (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]
/-- 选取ψ满足ψ.StrictDer -/
theorem nodeBd [Nonempty V] {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P₀) (node:A → B) (pos:A → P₀)
    (s:ℝ) (r:B → ℝ) (h: ∀ n:ℕ, NodePoly F (T.rkEqSm n) y node pos (n*s) r) :
    ∃ ψ:FamNode P₀ B G, ψ.StrictDer F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a:{a // node a = b} => pos a) ≤ r b := by
  have p₀:P₀ := y (Classical.arbitrary V)
  let y':V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy:y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o: ∀ (n:ℕ) (M:Type) [Fintype M] (DenAct:B → Finset M), FamInter (P₀ ⊕ Empty) B × ℝ := fun n M _ DenAct =>
    (⟨_, _, _, _, (T.rkEqSm n).famSetoidMem node DenAct, y'⟩, n*s + ∑ b, r b*Real.log (DenAct b).card)
  have ne: ∀ (n:ℕ) {M:Type} [Fintype M] {DenAct:B → Finset M}, (∀ b, (DenAct b).Nonempty) →
      (T.rkEqSm n).famSetoidMem node DenAct ≠ 0 := fun n M _ DenAct hM =>
    (labNode _ node DenAct y').lamNeZero (famNeZero (valNeZero8 h0 n) (labNeZero node hM))
  have b:PosMatSubD F {w | ∃ (n:ℕ) (M:Type) (_:Fintype M) (DenAct:B → Finset M),
      (∀ b, (DenAct b).Nonempty) ∧ w = o n M DenAct} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, DenAct, hM, rfl⟩ _ ⟨m, M', _, finiteSet_9, hM', rfl⟩
      refine ⟨_, ⟨n+m, M × M', inferInstance, fun b => DenAct b ×ˢ finiteSet_9 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        zGtElim T _ node _ n m DenAct finiteSet_9, le_of_eq ?_⟩
      have e: ∀ b, Real.log (DenAct b ×ˢ finiteSet_9 b).card = Real.log (DenAct b).card+Real.log (finiteSet_9 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, DenAct, hM, rfl⟩ R hR H
      have H':ZXH (FamA.fam6 B R.T) (Sum.inl ∘ R.y) ((T.rkEqSm n).famSetoidMem node DenAct) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, hNeA, hle⟩ := polyNe5 F p₀ H' hR
      rw [inlEqS] at hNeA hle
      exact hle.trans (h n M DenAct u θ hNeA)
  obtain ⟨ψ, hψ, hb⟩ := midEqMap p₀ hG0Aux hG b
  have val: ∀ (n:ℕ) {M:Type} [Fintype M] {DenAct:B → Finset M}, (∀ b, (DenAct b).Nonempty) →
      n*ψ.val T (Sum.inl ∘ y)+ψ.val (lab node DenAct) (Sum.inl ∘ pos) ≤
        n*s + ∑ b, r b*Real.log (DenAct b).card := fun n M _ DenAct hM => by
    rw [← pow, ← famEqAdd ψ (valNeZero8 h0 n) (labNeZero node hM)]
    exact (valNonnegLe ψ (labNode ..)).trans (hb _ ⟨n, M, _, DenAct, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.comapSm Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (DenAct := fun _ => (univ:Finset Unit)) fun _ => univ_nonempty
    have h1 := valNonneg3 ψ (lab node fun _ => (univ:Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      (add_zero)] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (DenAct := univ9 b) fun b' => ⟨false, by unfold univ9; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [univ9, hb]) (by simp)] at this
    rw [FamNode.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (valNonnegLe ψ (famGtPos node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [univ9]))
end APF.FlatR.TensFamVal
end
end

/- P.M08878 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ:FamNode P B G)
/-- 逐分支定义algEqIsUnit -/
def algEqIsUnit {E:V ⊕ Unit → Type} (y: ∀ v, E (.inl v)) (c:E (.inr ())): ∀ p, E p
  | .inl v => y v
  | .inr () => c
/-- 由sum_of_injOn推得sumEqInl3 -/
theorem sumEqInl3 {R:Type} [CommSemiring R] {E:V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L: ∀ p, E p → R)
    (c:E (.inr ())) (h1:L (.inr ()) c = 1) (h0: ∀ b, b ≠ c → L (.inr ()) b = 0) (H:(∀ p, E p) → R) :
    ∑ y: ∀ p, E p, (∏ p, L p (y p))*H y = ∑ y: ∀ v, E (.inl v), (∏ v, L (.inl v) (y v))*H (algEqIsUnit y c) := by
  classical
  have inj:Function.Injective fun y: ∀ v, E (.inl v) => algEqIsUnit y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => algEqIsUnit y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have:y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (algEqIsUnit y c _) = 1 from h1,
      mul_one]
    rfl
/-- 通过T构造flat -/
def flat (T:FamA B Z W V X) (x: ∀ p, setoidMem X (fun _:Unit => (B → Z) × (B → W)) p):ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)
open Classical in
/-- 逐分支定义poly51 -/
def poly51 {Y:V → Type} (Λ:Type) (A: ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, setoidMem X (fun _:Unit => Λ) p → setoidMem Y (fun _:Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)
/-- 逐项得ψ.val S y≤ψ.val T y -/
theorem valPolyLe (hG:0 < G) [Nonempty V] {Y:V → Type} [∀ v, Fintype (Y v)] {A: ∀ v, X v → Y v → Polynomial ℚ}
    {e:ℕ} {S:FamA B Z W V X} {T:FamA B Z W V Y} (h: ∀ z w, PolyCoeff A e (S z w) (T z w)) (y:V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0:S = 0
  · rw [h0, ψ.zero]; exact valNonneg3 ..
  have hd:PolyCoeff (poly51 ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sumEqInl3 (fun p => poly51 _ A p (x p)) (x (.inr ())) (by simp [poly51])
      fun b hb => by simp [poly51, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := PolyCoeff.sum141 (poly51 ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine aLeB14 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have hidAux := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (hqEq Iff.rfl)
  have key:S.rkEqSm n = ∑ j, fun z w => applyMaps (fun v => L j (.inl v)) (T.rkEqSm n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (algEqIsUnit x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sumEqInl3 (fun p => L j p (algEqIsUnit (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [hidAux]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [hidAux]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1:S.rkEqSm n ≠ 0 := valNeZero110 (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (infLeHt ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]
variable {F:TensVal P}
/-- 按定义，将ψ.val化为和 -/
theorem famEqAdd2 (hF:ψ.StrictDer F id id) {Y:V → Type} [∀ v, Fintype (Y v)] {T:FamA B Z W V X} (hT:T ≠ 0)
    {U:(∀ v, Y v) → ℚ} (hU:U ≠ 0) (y:V → P) :
    ψ.val (fun z w => tensKron (T z w) U:FamA B Z W V _) y = ψ.val T y+F.val (labT U y) := by
  have e:ψ.val (FamA.fam6 B U) y = F.val (labT U y) := hF U y
  rw [← e, ← ψ.mul y hT (famIff.2 hU)]
  exact suppEqStep ψ (ZXH.zXY (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (ZXH.zXY (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
/-- 按条件分段定义univ29 -/
def univ29 (m:ℕ) [NeZero m] (b b':B):Finset (Fin m) := if b' = b then univ else {0}
omit [Fintype B] in
/-- 分类得(univ29 m b b').Nonempty -/
theorem univ21 (m:ℕ) [NeZero m] (b b':B):(univ29 m b b').Nonempty := by
  unfold univ29; split_ifs <;> simp
/-- 将ψ.val化为积 -/
theorem labEqPos (m:ℕ) [NeZero m] (b:B) (pos:A → P) :
    ψ.val (lab (fun _:A => b) (univ29 m b)) pos = ψ.I b pos*Real.log m := by
  rw [labEqNode ψ _ pos (univ21 m b), sum_eq_single b (fun b' _ h => by simp [univ29, h]) (by simp)]
  congr 1
  · exact posE ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [univ29]
omit [DecidableEq B] [DecidableEq A] [Fintype M] in
/-- 反证证明nodeE7 -/
theorem nodeE7 {node:A → B} {DenAct:B → Finset M} {z w x} (h:lab node DenAct z w x ≠ 0) :
    (∀ b, z b ∈ DenAct b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)
/-- 用基数控制对数 -/
theorem elimLePos2 (hG:0 < G) (hF:ψ.StrictDer F id id) [Nonempty A] (b:B) (pos:A → P) (q:P) (m:ℕ)
    [NeZero m]:ψ.I b (fun o:Option A => o.elim q pos)*Real.log m+F.g pos*Real.log m ≤
      ψ.I b pos*Real.log m +
        F.g (fun o:Option A => o.elim q pos)*Real.log (2*Fintype.card A*m+1:ℕ) := by
  classical
  let y:Option A → P := fun o => o.elim q pos
  let S:Finset (Option A) := univ.map Function.Embedding.some
  have hS: ∀ {p:Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T:FamA B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    lab (fun _:A => b) (univ29 m b) z w fun a => x (some a)
  have hT:ZXH T y (lab (fun _:A => b) (univ29 m b)) pos :=
    ZXH.zXY (.refl _) id (ProdSort2.keyMvP (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have hT0Aux:T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 (labNeZero (fun _:A => b) (univ21 m b))
    exact iffNeIffZeroApply.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := recGtE (X := fun _:Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := valPolyLe ψ hG (S := fun z w => recGt S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (nodeE7 hx).2
      exact (this u).trans (this v).symm) y
  rw [famEqAdd2 ψ hF hT0Aux (neIffArbitrary _), F.logCard2, Fintype.card_fin, card_map, card_univ,
    F.leLogEq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low:ZXH (fun z w => tensKron (lab (fun _:Option A => b) (univ29 m b) z w) (eqTens (A := Fin m) S)) y
      (fun z w => recGt S none (fun _ => id) (T z w)) y := by
    refine ZXH.zXY (.refl _) id (ProdSort2.keyMvP (h := id) (fun _ => rfl)
      fun o (a:Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensKron, recGt, T, lab, eqTens, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (mul268 ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have optionEquivLeftNeAeval := valNonnegLe ψ low
  rw [famEqAdd2 ψ hF (labNeZero _ (univ21 m b)) (neIffArbitrary _), labEqPos, F.logCard2,
    Fintype.card_fin, F.leLogEq (y' := pos) (by ext p; simp [S, y])] at optionEquivLeftNeAeval
  have up := valNonnegLe ψ hT
  rw [labEqPos] at up
  linarith
/-- 用和控制ψ.I -/
theorem elimLePos (hG:0 < G) (hF:ψ.StrictDer F id id) [Nonempty A] (b:B) (pos:A → P) (q:P) :
    ψ.I b (fun o:Option A => o.elim q pos) ≤
      ψ.I b pos+(F.g (fun o:Option A => o.elim q pos)-F.g pos) := by
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (aLeB15 (C := F.g (fun o:Option A => o.elim q pos) *
    Real.log (2*Fintype.card A+1)) fun n => ?_) l2A
  have h := elimLePos2 ψ hG hF b pos q (2^n)
  have h1:Real.log (2*Fintype.card A*2^n+1:ℕ) ≤ Real.log (2*Fintype.card A+1)+n*Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have:(1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.valNonneg17 fun o:Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith
/-- 分类时用基数控制ψ.val -/
theorem move (hF:ψ.StrictDer F id id) [Nonempty M] (T:FamA B Z W V fun _ => M) (y:V → P) (v:V) (q:P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y+F.d (y v) q*Real.log (Fintype.card M) := by
  classical
  by_cases h0:T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.valNonneg14 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y':Option V → P := fun o => o.elim q y
  let H:(B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := comap12 (X := fun _:Option V => M) (some v) none (Option.some_ne_none v) a₀
  have i1A:ZXH T (Function.update y v q) (fun z w => comap2 none (H z w)) y' := by
    refine ZXH.zXY (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [comap2, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu:u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have i2A:ZXH (fun z w => comap2 (some v) (H z w):FamA B Z W _ _) y' T y := by
    refine ZXH.zXY (.refl _) id (ProdSort2.keyMvP (h := some) (fun _ => rfl)
      fun u (a:M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu:u = v <;> simp [hu]
  have i3A:ZXH (fun z w => comap2 none (H z w):FamA B Z W _ _) y'
      (fun z w => tensKron (comap2 (some v) (H z w)) (eqTens (A := M) {some v, none})) y' :=
    ZXH.zX2 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1:(fun z w => comap2 (some v) (H z w):FamA B Z W _ _) ≠ 0 := fun h => (i1A.trans i3A).lamNeZero h0 (by
    funext z w x; simp only [tensKron, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := valNonnegLe ψ (i1A.trans i3A)
  rw [famEqAdd2 ψ hF h1 (neIffArbitrary _), F.logCard4] at this
  exact this.trans (add_le_add_left (valNonnegLe ψ i2A) _)
/-- 用基数控制ψ.val T y' -/
theorem logBd48 (hF:ψ.StrictDer F id id) [Nonempty M] (T:FamA B Z W V fun _ => M) (y y':V → P) :
    ψ.val T y' ≤ ψ.val T y+(∑ v, F.d (y v) (y' v))*Real.log (Fintype.card M) := by
  have key: ∀ s:Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y+(∑ v ∈ s, F.d (y v) (y' v))*Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvAux ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ hvAux] at this
      rw [piecewise_insert, sum_insert hvAux]
      linarith
  simpa using key univ
/-- 用和式控制ψ.I b pos' -/
theorem posBd2 (hF:ψ.StrictDer F id id) (b:B) (pos pos':A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  have := logBd48 ψ hF (FamA.fam18 b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [FamNode.I, FamNode.I, div_le_iff₀ l2A, add_mul, div_mul_cancel₀ _ l2A.ne']
  exact this
end APF.FlatR.TensFamVal
end
end

/- P.M66599 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.ArHeights6
section Pi
variable {α:Type} [MeasurableSpace α] {σ τ:Type} [Fintype σ] [Fintype τ]
  (μ:σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
/-- 逐点，把映射化为Measure.pi -/
theorem mes11 (e:τ ↪ σ) :
    (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq
/-- 把映射化为积 -/
theorem mes18 (a:σ) (e:τ → σ) (he: ∀ b, e b ≠ a) :
    (Measure.pi μ).map (fun x => (x a, fun b => x (e b))) =
      ((Measure.pi μ).map fun x => x a).prod ((Measure.pi μ).map fun x b => x (e b)) := by
  classical
  have hi:iIndepFun (fun (s:σ) (x:σ → α) => x s) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have hd:Disjoint ({a}:Finset σ) (Finset.univ.image e) := by simpa using he
  have h:IndepFun (fun x:σ → α => x a) (fun x b => x (e b)) (Measure.pi μ) :=
    (hi.indepFun_finset _ _ hd fun s => measurable_pi_apply s).comp
    (φ := fun y:({a}:Finset σ) → α => y ⟨a, Finset.mem_singleton_self a⟩)
    (ψ := fun (y:Finset.univ.image e → α) b => y ⟨e b, Finset.mem_image_of_mem e (Finset.mem_univ b)⟩)
    (by fun_prop) (by fun_prop)
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (Measurable.of_eval fun b => measurable_pi_apply (e b)).aemeasurable).1 h
/-- 按定义，把映射化为Measure.pi -/
theorem mesId15 (ν:τ → Measure α) [∀ b, IsProbabilityMeasure (ν b)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun c => Sum.elim c.1 c.2) = Measure.pi (Sum.elim μ ν) := by
  have: ∀ s, IsProbabilityMeasure (Sum.elim μ ν s) := by rintro (s | s) <;> simp only [Sum.elim] <;> infer_instance
  have h := (measurePreserving_sumPiEquivProdPi_symm (X := fun _:σ ⊕ τ => α) (Sum.elim μ ν)).map_eq
  refine Eq.trans ?_ h
  rfl
/-- 把映射化为Measure.pi -/
theorem prodEqMes (ν:Measure α) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun c (o:Option σ) => o.elim c.1 c.2) =
      Measure.pi fun o:Option σ => o.elim ν μ := by
  have: ∀ o:Option σ, IsProbabilityMeasure (o.elim ν μ) := by
    rintro (_ | s) <;> simp only [Option.elim] <;> infer_instance
  have hm:Measurable fun (c:α × (σ → α)) (o:Option σ) => o.elim c.1 c.2 := by
    refine Measurable.of_eval ?_
    rintro (_ | s) <;> simp only [Option.elim] <;> fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e:(fun (c:α × (σ → α)) (o:Option σ) => o.elim c.1 c.2) ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi fun a => s (some a) := by
    ext c
    simp [Option.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]
  rfl
end Pi
section Box
/-- 由Finset.Icc构造box -/
noncomputable def box (z:ℝ):Finset ℤ := Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋
/-- 化简得0∈box z -/
theorem zeroBox (z:ℝ):0 ∈ box z := by
  simp [box, Int.floor_nonneg, (Real.exp_pos z).le]
/-- 改写证属于box z的判据 -/
theorem piGtIcc {z:ℝ} {x:ℤ}:x ∈ box z ↔ |(x:ℝ)| ≤ Real.exp z := by
  rw [box, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]
/-- 把mes4 z化为uniformOn -/
theorem mesEqUnif (z:ℝ):mes4 z = uniformOn (box z:Set ℤ) := by
  rw [mes4, box, Finset.coe_Icc]
/-- 验证总测度等于一 -/
theorem isProbMeasMeas3 (z:ℝ):IsProbabilityMeasure (mes4 z) := by
  rw [mesEqUnif]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨0, zeroBox z⟩
/-- 分类求mes4的值 -/
theorem mesEqBox (z:ℝ) (x:ℤ) :
    mes4 z {x} = if x ∈ box z then ((box z).card:ℝ≥0∞)⁻¹ else 0 := by
  rw [mesEqUnif, ← Finset.coe_singleton, uniformOn_apply_finset]
  split_ifs with h
  · simp [Finset.inter_singleton_of_mem h]
  · simp [Finset.inter_singleton_of_notMem h]
/-- 用外延性证mes4为零 -/
theorem mesEqZero2 (z:ℝ):mes4 z {x | Real.exp z < |(x:ℝ)|} = 0 := by
  rw [mesEqUnif, uniformOn_eq_zero_iff (Finset.finite_toSet _)]
  ext x
  simp [piGtIcc]
end Box
end APF.Ultralimits.ArHeights6
end

/- P.M60024 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 按定义证f可测 -/
theorem msA {α:Type} [MeasurableSpace α] {f:MSS → α} (h:Loc f):Measurable f := by
  obtain ⟨I, hI⟩ := h
  have:Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)
/-- 构造Loc所需见证 -/
private theorem locGt9 (n:MAI):Loc fun ω:MSS => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
/-- 随机整数中g.1可测 -/
theorem msSm (g:sgEquiv):Measurable (g.1:MSS → MSS) :=
  Measurable.of_eval fun n => msA ((locGt9 n).locA g⁻¹)
/-- 改写得prodMes.map g.1=prodMes -/
theorem mesEqInfPiEq (g:sgEquiv):prodMes.map g.1 = prodMes := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl:Loc fun ω:MSS => ω ∈ (s:Set MAI).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm:MeasurableSet ((s:Set MAI).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h:prodMes.real (g.1 ⁻¹' (s:Set MAI).pi t) = prodMes.real ((s:Set MAI).pi t) := ResGeo.locE2 g⁻¹ hl
  rw [Measure.map_apply (msSm g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n
/-- 验证mes4 z总测度为一 -/
instance (z:ℝ):IsProbabilityMeasure (mes4 z) := ArHeights6.isProbMeasMeas3 z
section IsCMConditionUniformBoundsCondition
variable {α β:Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
omit [DiscreteMeasurableSpace α] in
/-- 推出0≤fderivEqAdd p q -/
theorem valNonneg27 (p q:Measure α):0 ≤ fderivEqAdd p q := Real.iSup_nonneg fun _ => abs_nonneg _
omit [DiscreteMeasurableSpace α] in
/-- 化简证fderivEqAdd的对称性 -/
theorem absMesEq (p q:Measure α):fderivEqAdd p q = fderivEqAdd q p := by simp only [fderivEqAdd, abs_sub_comm]
omit [DiscreteMeasurableSpace α] in
/-- 化简得fderivEqAdd p p=0 -/
@[simp] theorem valEqZero39 (p:Measure α):fderivEqAdd p p = 0 := by simp [fderivEqAdd]
variable (p q r:Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
omit [DiscreteMeasurableSpace α] in
/-- 用fderivEqAdd控制两项之差 -/
theorem realBd (A:Set α): |p.real A-q.real A| ≤ fderivEqAdd p q := by
  refine le_ciSup (f := fun A:Set α => |p.real A-q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁:p.real A ≤ 1 := measureReal_le_one
  have h₂:q.real A ≤ 1 := measureReal_le_one
  have h₃:0 ≤ p.real A := measureReal_nonneg
  have h₄:0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
omit [DiscreteMeasurableSpace α] in
/-- 用和控制fderivEqAdd -/
theorem addBd17:fderivEqAdd p r ≤ fderivEqAdd p q+fderivEqAdd q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (realBd p q A) (realBd q r A))
/-- 改写比较fderivEqAdd的取值 -/
theorem ciSupLeApplyLe (f:α → β):fderivEqAdd (p.map f) (q.map f) ≤ fderivEqAdd p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact realBd p q _
omit [DiscreteMeasurableSpace α] in
/-- 用和控制p A -/
private theorem eNNRealBd10 (A:Set α):p A ≤ q A+ENNReal.ofReal (fderivEqAdd p q) := by
  have h := (abs_sub_le_iff.1 (realBd p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (valNonneg27 p q), ofReal_measureReal, ofReal_measureReal] at h₂
omit [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] in
/-- 用和控制real -/
private theorem prodBd21 (p' q':Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A:Set (α × β)} (hA:MeasurableSet A):(p.prod p').real A ≤ (q.prod q').real A+(fderivEqAdd p q+fderivEqAdd p' q') := by
  have h₁:(p.prod p') A ≤ (q.prod p') A+ENNReal.ofReal (fderivEqAdd p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => eNNRealBd10 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂:(q.prod p') A ≤ (q.prod q') A+ENNReal.ofReal (fderivEqAdd p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => eNNRealBd10 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (valNonneg27 _ _), ENNReal.toReal_ofReal (valNonneg27 _ _)] at h₃
  simp only [measureReal_def]
  linarith
/-- 用和控制fderivEqAdd -/
theorem prodLeAdd [Countable β] (p' q':Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    fderivEqAdd (p.prod p') (q.prod q') ≤ fderivEqAdd p q+fderivEqAdd p' q' := by
  refine ciSup_le fun A => ?_
  have hA:MeasurableSet A := by
    have e:A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prodBd21 p q p' q' hA
  have h₂ := prodBd21 q p q' p' hA
  rw [absMesEq q p, absMesEq q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
/-- 用和式控制fderivEqAdd -/
theorem mesLeSum [Countable α] {σ:Type} [Fintype σ] (μ ν:σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)]:fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν:σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let:Fintype σ := Fintype.ofEquiv τ e.symm
    have h := ciSupLeApplyLe (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [ArHeights6.mes11, ArHeights6.mes11] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => fderivEqAdd (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e: ∀ ρ:Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := ciSupLeApplyLe ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o:Option σ) => o.elim c.1 c.2
    rw [ArHeights6.prodEqMes, ArHeights6.prodEqMes, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((prodLeAdd _ _ _ _).trans (add_le_add le_rfl (ih _ _)))
/-- 用prodMes.real控制fderivEqAdd -/
theorem realBd3 {f g:MSS → α} (hf:Loc f) (hg:Loc g) :
    fderivEqAdd (prodMes.map f) (prodMes.map g) ≤ prodMes.real {ω | f ω ≠ g ω} := by
  have key: ∀ (f g:MSS → α) (A:Set α), prodMes.real (f ⁻¹' A) ≤ prodMes.real (g ⁻¹' A)+prodMes.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h:f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (msA hf) MeasurableSet.of_discrete,
    map_measureReal_apply (msA hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end IsCMConditionUniformBoundsCondition
/-- 随机整数中函数可测 -/
theorem msGt2 {σ:Type} {Z:σ → MSS → ℤ} (h: ∀ α, Loc (Z α)):Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => msA (h α)
/-- 改写证明indepFunA -/
theorem indepFunA {α β:Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f:MSS → α} {g:MSS → β} (h:Indep f g) :
    ProbabilityTheory.IndepFun f g prodMes := by
  have hf := msA h.1
  have hg := msA h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2
/-- 选取g控制prodMes.real -/
theorem realBd2 {α:Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f':MSS → α} (h:Loc f)
    (h':Loc f'): ∃ g:sgEquiv, prodMes.real {ω | moveVar g f ω ≠ f' ω} ≤ fderivEqAdd (prodMes.map f) (prodMes.map f') := by
  obtain ⟨I, hI⟩ := h.evalEqZero h'
  have d:DependsOn f (I:Set MAI) := fun _ _ e => congrArg Prod.fst (hI e)
  have d':DependsOn f' (I:Set MAI) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := ResGeo.renamingBd d d' (ε := fderivEqAdd (prodMes.map f) (prodMes.map f')) fun A => by
    have := realBd (prodMes.map f) (prodMes.map f') A
    rw [map_measureReal_apply (msA h) MeasurableSet.of_discrete,
      map_measureReal_apply (msA h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace UFTopUnif
variable {R:UFTopUnif} {σ τ:Type} [Fintype σ] [Fintype τ]
end UFTopUnif
end APF.Ultralimits
end

/- P.M74467 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits
section General
variable {α β:Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
/-- 线性组合得fderivEqAdd p q≤ε -/
theorem ciSupLeAbsLeIffLe {p q:Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {ε:ℝ}
    (h: ∀ A, p.real A ≤ q.real A+ε):fderivEqAdd p q ≤ ε := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨by linarith [h A], ?_⟩
  have hc := h Aᶜ
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete),
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hc
  linarith
/-- 把real化为商 -/
theorem unifEqNcard {A:Set α} (hA:A.Finite) (S:Set α) :
    (uniformOn A).real S = ((A ∩ S).ncard:ℝ)/A.ncard := by
  have hS:(A ∩ S).Finite := hA.inter_of_left S
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply_finite _ hA,
    Measure.count_apply_finite _ hS, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hS]
  simp [div_eq_inv_mul]
/-- 用2*d/A.ncard控制fderivEqAdd -/
theorem unifLeNcard {A B:Set α} (hA:A.Finite) (hB:B.Finite) (hA':A.Nonempty) (hB':B.Nonempty)
    {d:ℝ} (h₁:((A \ B).ncard:ℝ) ≤ d) (h₂:((B \ A).ncard:ℝ) ≤ d) :
    fderivEqAdd (uniformOn A) (uniformOn B) ≤ 2*d/A.ncard := by
  have := isProbabilityMeasure_uniformOn hA hA'
  have := isProbabilityMeasure_uniformOn hB hB'
  have ha:(0:ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).2 hA'
  have hb:(0:ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos hB).2 hB'
  refine ciSupLeAbsLeIffLe fun S => ?_
  rw [unifEqNcard hA, unifEqNcard hB]
  have e₁:((A ∩ S).ncard:ℝ) ≤ (B ∩ S).ncard+d := by
    have:(A ∩ S).ncard ≤ (B ∩ S).ncard+(A \ B).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ B <;> simp_all)
        ((hB.inter_of_left S).union (hA.sdiff))).trans (Set.ncard_union_le _ _)
    have:((A ∩ S).ncard:ℝ) ≤ (B ∩ S).ncard+(A \ B).ncard := by exact_mod_cast this
    linarith
  have e₂:(B.ncard:ℝ) ≤ A.ncard+d := by
    have:B.ncard ≤ A.ncard+(B \ A).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ A <;> simp_all)
        (hA.union (hB.sdiff))).trans (Set.ncard_union_le _ _)
    have:(B.ncard:ℝ) ≤ A.ncard+(B \ A).ncard := by exact_mod_cast this
    linarith
  have e₃:((B ∩ S).ncard:ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hB
  have hd:0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  have e₄:((B ∩ S).ncard:ℝ)/A.ncard ≤ (B ∩ S).ncard/B.ncard+d/A.ncard := by
    rw [div_add_div _ _ hb.ne' ha.ne', div_le_div_iff₀ ha (mul_pos hb ha)]
    have h0:(0:ℝ) ≤ (B ∩ S).ncard := Nat.cast_nonneg _
    have:((B ∩ S).ncard:ℝ)*B.ncard ≤ (B ∩ S).ncard*A.ncard+B.ncard*d := by nlinarith
    nlinarith
  have e₅:((A ∩ S).ncard:ℝ)/A.ncard ≤ ((B ∩ S).ncard+d)/A.ncard := by gcongr
  rw [add_div] at e₅
  have:2*d/A.ncard = d/A.ncard+d/A.ncard := by ring
  linarith
/-- 把映射化为uniformOn -/
theorem unifOn2 {A:Set α} (hA:A.Finite) {f:α → β} (hf:Function.Injective f) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, unifEqNcard hA,
    unifEqNcard (hA.image f), ← Set.image_inter_preimage, Set.ncard_image_of_injective _ hf,
    Set.ncard_image_of_injective _ hf]
/-- 分类证核对real与分段式相等 -/
theorem unifEqNcard2 {A:Set α} (hA:A.Finite) (a:α) [Decidable (a ∈ A)] :
    (uniformOn A).real {a} = if a ∈ A then 1/(A.ncard:ℝ) else 0 := by
  rw [unifEqNcard hA]
  split_ifs with h
  · simp [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h)]
  · simp [Set.inter_singleton_eq_empty.2 h]
/-- 分类，将积写作uniformOn值 -/
theorem unifOn3 [Countable α] [Countable β] {A:Set α} {B:Set β} (hA:A.Finite) (hB:B.Finite) :
    (uniformOn A).prod (uniformOn B) = uniformOn (A ×ˢ B) := by
  classical
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, unifEqNcard2 (hA.prod hB), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, unifEqNcard2 hA, unifEqNcard2 hB, Set.ncard_prod]
  by_cases h:c.1 ∈ A <;> by_cases h':c.2 ∈ B <;> simp [h, h', mul_comm]
/-- 分类时用和控制fderivEqAdd -/
theorem prodLeReal [Countable α] [Countable β] (p p':Measure α) (q:Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f:β → α → α) (suppLeLog:Set β) {ε:ℝ} (hε:0 ≤ ε)
    (h: ∀ v ∉ suppLeLog, fderivEqAdd (p.map (f v)) p' ≤ ε) :
    fderivEqAdd ((p.prod q).map fun c => (f c.2 c.1, c.2)) (p'.prod q) ≤ ε+q.real suppLeLog := by
  refine ciSupLeAbsLeIffLe fun A => ?_
  have key:((p.prod q).map fun c => (f c.2 c.1, c.2)) A ≤ (p'.prod q) A+(ENNReal.ofReal ε+q suppLeLog) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete, Measure.prod_apply_symm MeasurableSet.of_discrete]
    have e:ENNReal.ofReal ε+q suppLeLog = ∫⁻ v, ENNReal.ofReal ε+suppLeLog.indicator 1 v ∂q := by
      rw [lintegral_add_left Measurable.of_discrete, lintegral_indicator_one MeasurableSet.of_discrete]
      simp
    rw [e, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_mono fun v => ?_
    by_cases hvAux:v ∈ suppLeLog
    · simp only [Set.indicator_of_mem hvAux, Pi.one_apply]
      exact prob_le_one.trans (le_add_left le_add_self)
    · have h1 := (abs_sub_le_iff.1 ((realBd (p.map (f v)) p' ((fun x => (x, v)) ⁻¹' A)).trans (h v hvAux))).1
      rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, sub_le_iff_le_add'] at h1
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_add measureReal_nonneg hε, ofReal_measureReal, ofReal_measureReal] at h2
      simp only [Set.indicator_of_notMem hvAux, add_zero]
      exact h2
  have h2 := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hε] at h2
omit [DiscreteMeasurableSpace α] in
/-- 逐点，把映射化为Measure.pi -/
theorem mes11 {σ τ:Type} [Fintype σ] [Fintype τ] (μ:σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    (e:τ ↪ σ):(Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq
end General
section Box
/-- 由uniformOn构造mesAux6 -/
noncomputable abbrev mesAux6 (u:ℤ):Measure ℤ := uniformOn (Set.Ico (0:ℤ) u)
/-- 验证总测度等于一 -/
theorem isProbMeasMeas {u:ℤ} (hu:1 ≤ u):IsProbabilityMeasure (mesAux6 u) :=
  isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) ⟨0, le_rfl, hu⟩
/-- 推出0≤⌊Real.exp z⌋ -/
private theorem expNonneg6 (z:ℝ):0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le
/-- 用基数控制Real.exp z -/
private theorem expLeIcc (z:ℝ):Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := expNonneg6 z
  have h1 := Int.lt_floor_add_one (Real.exp z)
  have h2:(((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard:ℤ):ℝ) = ((2 * ⌊Real.exp z⌋ + 1:ℤ):ℝ) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc_of_le _ _ (by omega)]
    congr 1
    ring
  have h3:(0:ℝ) ≤ ⌊Real.exp z⌋ := by exact_mod_cast h0
  push_cast at h2
  linarith
/-- 用d控制S.ncard -/
private theorem ncardLe {S:Set ℤ} {a d:ℤ} (hd:0 ≤ d) (h:S ⊆ Set.Ico a (a+d)) :
    (S.ncard:ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2:((Set.Ico a (a+d)).ncard:ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have:(S.ncard:ℤ) ≤ d := by omega
  exact_mod_cast this
/-- 用指数控制fderivEqAdd -/
private theorem mesLeExp10 {z:ℝ} {B:Set ℤ} (hB:B.Finite) (hB':B.Nonempty) {d:ℝ}
    (h₁:((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard:ℝ) ≤ d)
    (h₂:((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard:ℝ) ≤ d) :
    fderivEqAdd (mes4 z) (uniformOn B) ≤ 2*d/Real.exp z := by
  have h0 := expNonneg6 z
  have hd:0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (unifLeNcard (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact expLeIcc z
/-- 用指数控制fderivEqAdd -/
theorem mesLeExp2 (z:ℝ) (m:ℤ):fderivEqAdd ((mes4 z).map (· + m)) (mes4 z) ≤ 2 * |(m:ℝ)| / Real.exp z := by
  have h0 := expNonneg6 z
  rw [absMesEq, mes4, unifOn2 (Set.finite_Icc _ _) (add_left_injective m), Set.image_add_const_Icc,
    ← Int.cast_abs]
  refine mesLeExp10 (Set.finite_Icc _ _) ⟨m, by simp [h0]⟩ ?_ ?_
  · rcases le_total 0 m with hm | hm
    · refine ncardLe (a := -⌊Real.exp z⌋) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine ncardLe (a := ⌊Real.exp z⌋ + m+1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega
  · rcases le_total 0 m with hm | hm
    · refine ncardLe (a := ⌊Real.exp z⌋ + 1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine ncardLe (a := -⌊Real.exp z⌋ + m) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega
/-- 用积定义mesAux10 -/
noncomputable abbrev mesAux10 (z:ℝ) (u:ℕ):Measure (ℤ × ℤ) := (mes4 (z-Real.log u)).prod (mesAux6 u)
/-- 选取ρ满足ρ.map -/
private theorem isProbMeasEqMeas (z:ℝ) {u:ℕ} (hu:1 ≤ u): ∃ ρ:Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x/(u:ℤ), x % (u:ℤ))) = mesAux10 z u ∧ fderivEqAdd (mes4 z) ρ ≤ 2*u/Real.exp z := by
  have h0 := expNonneg6 z
  have hu':(0:ℤ) < u := by exact_mod_cast hu
  have hM: ⌊Real.exp (z-Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with hMdefA
  have hq:0 ≤ M/u := Int.ediv_nonneg h0 hu'.le
  have hdivAux := Int.mul_ediv_add_emod M u
  have hr0 := Int.emod_nonneg M hu'.ne'
  have hr1 := Int.emod_lt_of_pos M hu'
  have hNeA:(Set.Ico (-(u*(M/u))) (u*(M/u)+u):Set ℤ).Nonempty :=
    ⟨0, by constructor <;> nlinarith [mul_nonneg hu'.le hq]⟩
  refine ⟨uniformOn (Set.Ico (-(u*(M/u))) (u*(M/u)+u)),
    isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) hNeA, ?_, ?_⟩
  · have hinj:Function.Injective fun x:ℤ => (x/(u:ℤ), x % (u:ℤ)) := fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, h1, h2]
    rw [unifOn2 (Set.finite_Ico _ _) hinj, mesAux10, mes4, hM,
      unifOn3 (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      · rw [Int.le_ediv_iff_mul_le hu']
        linarith
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hu']
        linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨b+u*a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
  · rw [← Int.cast_natCast u]
    refine mesLeExp10 (Set.finite_Ico _ _) hNeA ?_ ?_
    · refine ncardLe (a := -M) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
    · refine ncardLe (a := M+1) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
/-- 用指数控制fderivEqAdd -/
theorem mesLeExp4 (z:ℝ) {u:ℕ} (hu:1 ≤ u) :
    fderivEqAdd ((mes4 z).map fun x => (x/(u:ℤ), x % (u:ℤ))) (mesAux10 z u) ≤ 2*u/Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := isProbMeasEqMeas z hu
  rw [← h₁]
  exact (ciSupLeApplyLe _ _ _).trans h₂
/-- 用指数控制fderivEqAdd -/
theorem mesLeExp (z:ℝ) {u:ℕ} (hu:1 ≤ u) :
    fderivEqAdd ((mes4 z).map fun x => x % (u:ℤ)) (mesAux6 u) ≤ 2*u/Real.exp z := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  have h := (ciSupLeApplyLe _ _ Prod.snd).trans (mesLeExp4 z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_snd_prod, measure_univ,
    one_smul] at h
/-- 将map值化为mesAux6 1 -/
theorem mes14 (p:Measure ℤ) [IsProbabilityMeasure p]:p.map (fun x => x % (1:ℤ)) = mesAux6 1 := by
  have h:Set.Ico (0:ℤ) 1 = {0} := by ext x; simp only [Set.mem_Ico, Set.mem_singleton_iff]; omega
  simp only [Int.emod_one, Measure.map_const, measure_univ, one_smul, mesAux6, h]
  ext S hS
  classical
  rw [uniformOn_singleton, Measure.dirac_apply, Set.indicator_apply]
  rfl
/-- 用和式控制fderivEqAdd -/
theorem measBd {σ:Type} [Fintype σ] (z:σ → ℝ) (Q:σ → ℕ) (hQ: ∀ α, 1 ≤ Q α) :
    fderivEqAdd ((Measure.pi fun α => mes4 (z α)).map fun x α => x α % (Q α:ℤ)) (Measure.pi fun α => mesAux6 (Q α)) ≤
      ∑ α, fderivEqAdd ((mes4 (z α)).map fun x => x % (Q α:ℤ)) (mesAux6 (Q α)) := by
  have := fun α => isProbMeasMeas (u := Q α) (by exact_mod_cast hQ α)
  rw [Measure.pi_map_pi (f := fun α (x:ℤ) => x % (Q α:ℤ)) fun _ => Measurable.of_discrete.aemeasurable]
  exact mesLeSum _ _
end Box
end APF.Ultralimits
end

/- P.M19073 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
variable {R:UFTopUnif} {σ τ:Type} [Fintype σ] [Fintype τ]
/-- 将映射写作prodMes.map值 -/
theorem mesMapGt {α β:Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z:MSS → α}
    (l:Loc Z) (f:α → β):(prodMes.map Z).map f = prodMes.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (msA l)
/-- 改写比较fderivEqAdd的取值 -/
theorem discreteSpaceLe {α β:Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z:MSS → α} (l:Loc Z) (f:α → β) (p:Measure α) [IsProbabilityMeasure p] :
    fderivEqAdd (prodMes.map fun ω => f (Z ω)) (p.map f) ≤ fderivEqAdd (prodMes.map Z) p := by
  rw [← mesMapGt l]
  exact ciSupLeApplyLe _ _ _
/-- 改写核对fderivEqAdd的等式 -/
theorem mes26 {Z:MSS → ℤ} (l:Loc Z) (p:Measure ℤ) [IsProbabilityMeasure p] :
    fderivEqAdd (prodMes.map fun ω (_:Unit) => Z ω) (Measure.pi fun _ => p) = fderivEqAdd (prodMes.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := discreteSpaceLe l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := discreteSpaceLe (l.comp fun x (_:Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h
section Index
variable {β:Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]
end Index
end APF.Ultralimits.IdxDiscrete
end

/- P.M43777 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
section Index
variable {σ:Type} [Fintype σ]
/-- 比较eventProb在A和B处 -/
theorem mesSmLe {A B:MSS → Prop} (h: ∀ ω, A ω → B ω):eventProb A ≤ eventProb B := measureReal_mono fun ω => h ω
/-- 用和控制fderivEqAdd -/
theorem mesBd2 {Z:σ → MSS → ℤ} (l: ∀ α, Loc (Z α)) (Q:σ → ℤ) (hQ: ∀ α, 1 ≤ Q α) (p:Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    fderivEqAdd (prodMes.map fun ω α => Z α ω % Q α) (Measure.pi fun α => mesAux6 (Q α)) ≤
      fderivEqAdd (prodMes.map fun ω α => Z α ω) p+fderivEqAdd (p.map fun x α => x α % Q α) (Measure.pi fun α => mesAux6 (Q α)) := by
  have := fun α => isProbMeasMeas (hQ α)
  exact (addBd17 _ _ _).trans (add_le_add (discreteSpaceLe (ResGeo.Loc.prodSubms l) (fun x α => x α % Q α) p) le_rfl)
variable [DecidableEq σ] {q:ℕ} [NeZero q]
/-- 分类，把映射化为Measure.pi -/
theorem mes16 {E:MSS → σ → ZMod q} (h:LocU E) :
    prodMes.map (fun ω α => ((E ω α).val:ℤ)) = Measure.pi fun _ => mesAux6 q := by
  have hq:1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbMeasMeas (u := q) (by exact_mod_cast hq)
  have l:Loc fun ω α => ((E ω α).val:ℤ) := h.1.comp fun x α => ((x α).val:ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (msA l) MeasurableSet.of_discrete]
  have hc:(Set.Ico (0:ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, unifEqNcard2 (Set.finite_Ico _ _), hc]
  by_cases hinAux: ∀ α, c α ∈ Set.Ico (0:ℤ) q
  · have e:(fun ω α => ((E ω α).val:ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α:ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hinAux α).1 (hinAux α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hinAux]
  · obtain ⟨α, hα⟩ := not_forall.1 hinAux
    have e:(fun ω α => ((E ω α).val:ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]
/-- 选取函数E控制eventProb -/
theorem zLeMes {Z:σ → MSS → ℤ} (l: ∀ α, Loc (Z α)): ∃ E:σ → MSS → ZMod q,
    (LocU fun ω α => E α ω) ∧ (eventProb fun ω => ∃ α, E α ω ≠ (Z α ω:ZMod q)) ≤
      fderivEqAdd (prodMes.map fun ω α => Z α ω % (q:ℤ)) (Measure.pi fun _ => mesAux6 q) := by
  obtain ⟨E₀, -, -, dist12, -⟩ := ResGeo.finsuppE (σ → ZMod q) ∅
  have loc68:Loc fun ω α => (Z α ω:ZMod q) := (ResGeo.Loc.prodSubms l).comp fun x α => (x α:ZMod q)
  have mulMemToSubmodule:Loc fun ω α => Z α ω % (q:ℤ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (q:ℤ)
  have lv:Loc fun ω α => ((E₀ ω α).val:ℤ) := dist12.1.comp fun x α => ((x α).val:ℤ)
  obtain ⟨I, hI⟩ := dist12.1
  obtain ⟨I', hI'⟩ := loc68
  obtain ⟨g, -, hg⟩ := ResGeo.renamingBd (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q:ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val:ℤ))
        (prodMes.map fun ω α => Z α ω % (q:ℤ)) {c | (fun α => (c α:ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  exact ⟨fun α ω => moveVar g E₀ ω α, dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index
section Hom
variable {σ τ K:Type} [CommRing K]
/-- 通过mk'构造poly8 -/
def poly8 [DecidableEq σ] (α γ:σ) (b c:K):(σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b*x α+c*x γ)) fun x y => by
    funext δ
    by_cases hδ:δ = α <;> simp [hδ]
    ring
/-- 逐点证poly8为满射 -/
theorem surjPoly [DecidableEq σ] {α γ:σ} (hNeA:α ≠ γ) {b:K} (hb:IsUnit b) (c:K) :
    Function.Surjective (poly8 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b'*(y α-c*y γ)), funext fun δ => ?_⟩
  by_cases hδ:δ = α
  · simp [poly8, hδ, hNeA.symm, ← mul_assoc, hb']
  · simp [poly8, hδ]
end Hom
variable {R:UFTopUnif} {σ τ:Type} [Fintype σ] [Fintype τ]
end APF.Ultralimits.IdxDiscrete
end

/- P.M63113 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 取sm63为MSS→ℤ -/
abbrev sm63 := MSS → ℤ
variable {σ τ:Type} [Fintype σ] [Fintype τ]
/-- 用映射定义mes12 -/
def mes12 (Z:σ → sm63):Measure (σ → ℤ) := prodMes.map fun ω α => Z α ω
/-- 定义LocMes4 -/
def LocMes4 (Z:σ → sm63) (z:σ → ℝ) (π:ℝ):Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (mes12 Z) (Measure.pi fun α => mes4 (z α)) ≤ π
/-- 验证随机整数的Loc -/
def PosLeVec (X:sm63) (x π:ℝ):Prop := Loc X ∧ fderivEqAdd (prodMes.map X) (mes4 x) ≤ π
/-- 用π控制eventProb -/
def ExpBdH (Z Z':σ → sm63) (π:ℝ):Prop :=
  eventProb (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
/-- 用π控制fderivEqAdd -/
def MesMes (Z:σ → sm63) (Q:σ → ℕ) (π:ℝ):Prop :=
  fderivEqAdd (prodMes.map fun ω α => Z α ω % (Q α:ℤ)) (Measure.pi fun α => mesAux6 (Q α:ℤ)) ≤ π
/-- 取sm91为moveVar g (Z α) -/
def sm91 (g:sgEquiv) (Z:σ → sm63):σ → sm63 := fun α => moveVar g (Z α)
/-- 用和定义sm131 -/
def sm131 [DecidableEq σ] (Z:σ → sm63) (α γ:σ) (β χ:ℤ):σ → sm63 :=
  Function.update Z α fun ω => β*Z α ω+χ*Z γ ω
/-- 定义DependsMes2 -/
def DependsMes2 (V:τ → sm63) (w:τ → ℝ) (I':Finset MAI):Prop :=
  (∀ β, DependsOn (V β) (I':Set MAI)) ∧ mes12 V = Measure.pi fun β => mes4 (w β)
/-- 验证随机整数的LocU -/
def ZMod2 [DecidableEq σ] (q:ℕ) [NeZero q] (Z:σ → sm63) (E:σ → MSS → ZMod q) (p:ℝ) :
    Prop :=
  LocU (fun ω α => E α ω) ∧ eventProb (fun ω => ∃ α, E α ω ≠ (Z α ω:ZMod q)) ≤ p
end ExpBd
end
end

/- P.M81879 -/
section
open MeasureTheory
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 要求LocMes4 (Z∘e) (z∘e) π -/
def Sm67:Prop := ∀ {σ τ:Type} [Fintype σ] [Fintype τ] (Z:σ → sm63)
  (z:σ → ℝ) (π:ℝ), LocMes4 Z z π → ∀ e:τ ↪ σ, LocMes4 (Z ∘ e) (z ∘ e) π
/-- 要求PosLeVec (Z α) (z α) π -/
def Sm65:Prop := ∀ {σ:Type} [Fintype σ] (Z:σ → sm63)
  (z:σ → ℝ) (π:ℝ), LocMes4 Z z π → ∀ α, PosLeVec (Z α) (z α) π
/-- 要求LocMes4 (sm91 g Z) z π -/
def SmEquiv13:Prop := ∀ {σ:Type} [Fintype σ] (Z:σ → sm63)
  (z:σ → ℝ) (π:ℝ), LocMes4 Z z π → ∀ g:sgEquiv, LocMes4 (sm91 g Z) z π
/-- 要求LocMes4 Z' z (π+π') -/
def SmLoc9:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63)
  (z:σ → ℝ) (π π':ℝ), LocMes4 Z z π → (∀ α, Loc (Z' α)) → ExpBdH Z Z' π' →
  LocMes4 Z' z (π+π')
/-- 随机整数中传递ExpBdH条件 -/
def Sm66:Prop := ∀ {σ τ:Type} [Fintype σ] (Z Z':σ → sm63) (π:ℝ),
  ExpBdH Z Z' π → ∀ f:τ → (σ → ℤ) → ℤ,
  ExpBdH (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π
/-- 用π控制eventProb -/
def SmExp11:Prop := ∀ (X:sm63) (x π:ℝ), PosLeVec X x π →
  eventProb (fun ω => Real.exp x < |(X ω:ℝ)|) ≤ π
/-- 要求ExpBdH Z' Z π -/
def Sm70:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63) (π:ℝ),
  ExpBdH Z Z' π → ExpBdH Z' Z π
/-- 要求ExpBdH Z Z'' (π+π') -/
def ZSm2:Prop := ∀ {σ:Type} [Fintype σ] (Z Z' Z'':σ → sm63) (π π':ℝ),
  ExpBdH Z Z' π → ExpBdH Z' Z'' π' → ExpBdH Z Z'' (π+π')
/-- 要求ZMod2 q Z E p' -/
def NeZeroSm2:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (E:σ → MSS → ZMod q) (p p':ℝ), ZMod2 q Z E p → p ≤ p' → ZMod2 q Z E p'
/-- 随机整数中传递ExpBdH条件 -/
def SmEquiv14:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63) (π:ℝ)
  (g:sgEquiv), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → ExpBdH Z Z' π →
  ExpBdH (sm91 g Z) (sm91 g Z') π
/-- 核对sm91 (g*g') Z与sm91相等 -/
def SgSm3:Prop := ∀ {σ:Type} (g g':sgEquiv) (Z:σ → sm63),
  sm91 (g*g') Z = sm91 g (sm91 g' Z)
/-- 要求LocMes4 Z z π' -/
def Sm74:Prop := ∀ {σ:Type} [Fintype σ] (Z:σ → sm63) (z:σ → ℝ)
  (π π':ℝ), LocMes4 Z z π → π ≤ π' → LocMes4 Z z π'
/-- 验证总测度等于一 -/
private theorem instIsProbabilityMeasureInProofP2106 {σ:Type} [Finite σ] {Z:σ → sm63}
    (l: ∀ α, Loc (Z α)):IsProbabilityMeasure (mes12 Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (msGt2 l).aemeasurable).2 inferInstance
/-- 由toEquiv构造sm313 -/
private def sm313 (g:sgEquiv):MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g
/-- 改写得LocMes4 (Z∘e) (z∘e) π -/
theorem smCond16:Sm67 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := instIsProbabilityMeasureInProofP2106 h.1
  have h1:mes12 (Z ∘ e) = (mes12 Z).map fun x b => x (e b) := by
    rw [mes12, mes12, Measure.map_map Measurable.of_discrete (msGt2 h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => mes4 ((z ∘ e) b)) = _ from
    (mes11 (fun α => mes4 (z α)) e).symm]
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写得PosLeVec (Z α) (z α) π -/
theorem smCond25:Sm65 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := instIsProbabilityMeasureInProofP2106 h.1
  have h1:prodMes.map (Z α) = (mes12 Z).map fun x => x α := by
    rw [mes12, Measure.map_map Measurable.of_discrete (msGt2 h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => mes4 (z α)) α).map_eq]
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写得LocMes4 (sm91 g Z) z π -/
theorem locMes:SmEquiv13 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e:mes12 (sm91 g Z) = mes12 Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2
/-- 反证得LocMes4 Z' z (π+π') -/
theorem mesRealBd:SmLoc9 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := instIsProbabilityMeasureInProofP2106 h.1
  have := instIsProbabilityMeasureInProofP2106 l'
  have h1:fderivEqAdd (mes12 Z') (mes12 Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, addBd17 (mes12 Z') (mes12 Z) (Measure.pi fun α => mes4 (z α))]
/-- 用hβ推出ExpBdH -/
theorem sm11:Sm66 := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))
/-- 用π控制指数 -/
theorem keyBd:SmExp11 := by
  intro X x π ⟨hl, ht⟩
  have key := realBd (prodMes.map X) (mes4 x) {y:ℤ | Real.exp x < |(y:ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete,
    measureReal_def (mes4 _), ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht
/-- 随机整数中有ExpBdH Z' Z π -/
theorem sm13:Sm70 := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩
/-- 分类得ExpBdH Z Z'' (π+π') -/
theorem zSmH:ZSm2 := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω: ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1:Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩
/-- 随机整数中有ZMod2 q Z E p' -/
theorem expBd70:NeZeroSm2 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩
/-- 改写传递ExpBdH条件 -/
theorem smLeEqLe:SmEquiv14 := by
  intro σ _ Z Z' π g _ _ h
  have hP:prodMes.map (sm313 g) = prodMes := mesEqInfPiEq g⁻¹
  refine le_of_eq_of_le ?_ h
  change prodMes.real (sm313 g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (sm313 g).map_apply, hP]
  rfl
/-- 按定义核对sm91的等式 -/
theorem expBd63:SgSm3 := fun _ _ _ => rfl
/-- 随机整数中有LocMes4 Z z π' -/
theorem sm30:Sm74 :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩
end ExpBd
end
end

/- P.M68437 -/
section
open MeasureTheory
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 随机整数中传递LocMes4条件 -/
def SmDepends5:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63)
  (z:σ → ℝ) (π:ℝ), LocMes4 Z z π →
  ∀ (α:σ) (f:(σ → ℤ) → ℤ), DependsOn f ({α}ᶜ:Set σ) → ∀ N:ℝ,
    (∀ v:σ → ℤ, (∀ β, |(v β:ℝ)| ≤ Real.exp (z β)) → |(f v:ℝ)| ≤ N) →
    LocMes4 (Function.update Z α fun ω => Z α ω+f fun β => Z β ω) z
      (π+2*N/Real.exp (z α))
/-- 验证sm131满足LocMes4 -/
def SmExp13:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63)
  (z:σ → ℝ) (π:ℝ), LocMes4 Z z π → ∀ (α γ:σ), α ≠ γ → ∀ χ:ℤ,
  LocMes4 (sm131 Z α γ 1 χ) z (π+2 * |(χ:ℝ)| * Real.exp (z γ-z α))
/-- 化简比较fderivEqAdd的取值 -/
private theorem mesMapLe {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν:Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e:A ≃ B) :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    ciSupLeApplyLe (μ.map e) (ν.map e) e.symm
/-- 把映射化为积 -/
private theorem mes54 {σ:Type} [Fintype σ] [DecidableEq σ] (z:σ → ℝ)
    (α:σ):(Measure.pi fun β => mes4 (z β)).map (Equiv.funSplitAt α ℤ) =
      (mes4 (z α)).prod (Measure.pi fun b:{b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α (Subtype.val:{b // b ≠ α} → σ)
    fun b => b.2
  have h':(Measure.pi fun β => mes4 (z β)).map (fun x (b:{b // b ≠ α}) => x b) =
      Measure.pi fun b:{b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => mes4 (z β)) α).map_eq, h'] at h
  exact h
/-- 用外延性证real为零 -/
private theorem mesEqZero5 {τ:Type} [Fintype τ] (w:τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b:ℝ)|} = 0 := by
  have e:{v:τ → ℤ | ∃ b, Real.exp (w b) < |(v b:ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x:ℤ | Real.exp (w b) < |(x:ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp
/-- 逐点传递LocMes4条件 -/
theorem inlInrAbsNonneg2:SmDepends5 := by
  intro σ _ _ Z z π h α f hf N hN
  have inlInr:0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => mes4 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g:(σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α+f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v:σ → ℤ => v β+f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := msGt2 h.1
  have hPowEqMat:mes12 (Function.update Z α fun ω => Z α ω+f fun β => Z β ω) =
      (mes12 Z).map g := by
    rw [mes12, mes12, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift:fderivEqAdd (P.map g) P ≤ 2*N/Real.exp (z α) := by
    have hsg:(P.map g).map s = (P.map s).map fun c => (c.1+f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (mesMapLe _ _ s).trans ?_
    rw [hsg, mes54]
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α))
      (Measure.pi fun b:{b // b ≠ α} => mes4 (z b)) (fun w x => x+f (s.symm (0, w)))
      {w | ∃ b:{b // b ≠ α}, Real.exp (z b) < |(w b:ℝ)|}
      (ε := 2*N/Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (mesLeExp2 (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [mesEqZero5, add_zero] at hs
  have:IsProbabilityMeasure (mes12 Z) := by unfold mes12; infer_instance
  rw [hPowEqMat]
  exact (addBd17 _ _ _).trans (add_le_add ((ciSupLeApplyLe _ _ _).trans h.2) hshift)
/-- 转换数域传递LocMes4条件 -/
theorem keySingletonIff:SmExp13 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := inlInrAbsNonneg2 Z z π h α (fun v => χ*v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ:ℝ)| * Real.exp (z γ)) fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [sm131] using key
end ExpBd
end
end

/- P.M67877 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
open ResGeo (coordIdx coordVar)
/-- 构造LocU所需见证 -/
theorem coordGt3 {π:Type} [Fintype π] [DecidableEq π] (q:π → ℕ) [∀ p, NeZero (q p)] (hq: ∀ p, 2 ≤ q p)
    (idx:π ↪ ℕ):LocU fun ω p => coordVar (q p) (idx p) ω := by
  have h₁: ∀ p, LocU (coordVar (q p) (idx p)) := fun p =>
    (ResGeo.iffIndep.1 (ResGeo.coordGt (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine ResGeo.iffIndep.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj:Function.Injective fun p => coordIdx (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind:iIndepFun (fun (n:MAI) (ω:MSS) => ω n) prodMes :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a:ℕ):ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [eventProb, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg prodMes ?_) h)
  ext ω
  simp [coordVar]
variable {κ σ ι:Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (detCol:σ → ι) (c:κ → ι) {Q:κ → ℕ}
end APF.Ultralimits.OfDiscreteIco
end

/- P.M66921 -/
section
open MeasureTheory
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 验证剩余界的MesMes -/
def SmExp10:Prop := ∀ {σ:Type} [Fintype σ] (Z:σ → sm63) (z:σ → ℝ)
  (π:ℝ), LocMes4 Z z π → ∀ Q:σ → ℕ, (∀ α, 1 ≤ Q α) →
  MesMes Z Q (π + ∑ α, if Q α = 1 then 0 else 2*(Q α:ℝ)/Real.exp (z α))
/-- 要求存在E使ZMod2 q Z E π -/
def NeZeroSm18:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (π:ℝ), (∀ α, Loc (Z α)) → MesMes Z (fun _ => q) π →
  ∃ E, ZMod2 q Z E π
/-- 要求存在E满足各项条件 -/
def NeZeroSm15:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (I K:Finset MAI) (π:ℝ), (∀ α, DependsOn (Z α) (I:Set MAI)) →
  MesMes Z (fun _ => q) π →
  ∃ (E:σ → MSS → ZMod q) (I':Finset MAI), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I:Set MAI) ∪ I')) ∧ ZMod2 q Z E π
/-- 要求ZMod2 q Z' E (p+π) -/
def NeZeroSm21:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z Z':σ → sm63) (E:σ → MSS → ZMod q) (p π:ℝ), ZMod2 q Z E p → ExpBdH Z Z' π →
  ZMod2 q Z' E (p+π)
/-- 要求剩余界中传递ZMod2条件 -/
def NeZeroSm14:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (E:σ → MSS → ZMod q) (p:ℝ), ZMod2 q Z E p → (∀ α, Loc (Z α)) →
  ∀ g:sgEquiv, ZMod2 q (sm91 g Z) (fun α => moveVar g (E α)) p
/-- 要求剩余界中传递ZMod2条件 -/
def NeZeroSm16:Prop := ∀ {σ τ:Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q:ℕ) [NeZero q] (Z:σ → sm63) (E:σ → MSS → ZMod q) (p:ℝ)
  (Y:τ → sm63) (Φ:(σ → ZMod q) →+ (τ → ZMod q)),
  ZMod2 q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω:ZMod q)) = fun β => (Y β ω:ZMod q)) →
  ZMod2 q Y (fun β ω => Φ (fun α => E α ω) β) p
/-- 要求剩余界中传递ZMod2条件 -/
def NeZeroSm22:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (E:σ → MSS → ZMod q) (p:ℝ) (α γ:σ) (β χ:ℤ),
  ZMod2 q Z E p → α ≠ γ → IsUnit (β:ZMod q) →
  ZMod2 q (sm131 Z α γ β χ)
    (Function.update E α fun ω => (β:ZMod q)*E α ω+(χ:ZMod q)*E γ ω) p
/-- 剩余界中α对和的封闭性 -/
def NeZeroSm19:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (E':σ → MSS → ZMod q) (p:ℝ) (α γ:σ) (β χ:ℤ), α ≠ γ →
  IsUnit (β:ZMod q) → ZMod2 q (sm131 Z α γ β χ) E' p →
  ∃ E, ZMod2 q Z E p ∧
    E' = Function.update E α fun ω => (β:ZMod q)*E α ω+(χ:ZMod q)*E γ ω
/-- 要求ZMod2 q (Z∘e) (E∘e) p -/
def NeZeroSm17:Prop := ∀ {σ τ:Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q:ℕ) [NeZero q] (Z:σ → sm63) (E:σ → MSS → ZMod q) (p:ℝ), ZMod2 q Z E p →
  ∀ e:τ ↪ σ, ZMod2 q (Z ∘ e) (E ∘ e) p
/-- 用和控制ResGeo.H -/
def NeZeroSm20:Prop := ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q]
  (Z:σ → sm63) (E E':σ → MSS → ZMod q) (p p':ℝ), ZMod2 q Z E p → ZMod2 q Z E' p' →
  p+p' ≤ 1/2 → ∀ α,
  ResGeo.H (fun ω => E α ω-E' α ω) ≤ Real.binEntropy (p+p')+(p+p')*Real.log q
/-- 用mesLeExp推出MesMes -/
theorem mesMes:SmExp10 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α:ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => mes4 (z α))).trans (add_le_add ht ?_)
  refine (measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)
/-- 选取E使ZMod2 q Z E π -/
theorem expBd74:NeZeroSm18 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩
/-- 选取函数E满足Disjoint -/
theorem finsuppMod:NeZeroSm15 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOn3:DependsOn E₀ ((I ∪ J:Finset MAI):Set MAI) :=
    (ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc:DependsOn (fun ω α => (Z α ω:ZMod q)) ((I ∪ J:Finset MAI):Set MAI) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z:ℤ => (z:ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have mulMemToSubmodule:Loc fun ω α => Z α ω % (q:ℤ) :=
    (ResGeo.Loc.prodSubms fun α => ⟨I, hZImpl α⟩).comp fun x α => x α % (q:ℤ)
  have lv:Loc fun ω α => ((E₀ ω α).val:ℤ) := dist12.1.comp fun x α => ((x α).val:ℤ)
  obtain ⟨g, hg, hgp⟩ := ResGeo.renamingBd hDependsOn3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q:ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← IdxDiscrete.mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val:ℤ))
        (prodMes.map fun ω α => Z α ω % (q:ℤ)) {c | (fun α => (c α:ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := ResGeo.ExpDep.dependsOn5 hg hDependsOn3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α,
    dist12.locA g, (IdxDiscrete.mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩
/-- 用和控制eventProb -/
private theorem addBd33 (A B:MSS → Prop):eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A+eventProb B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})
/-- 分类得ZMod2 q Z' E (p+π) -/
theorem addLeAdd:NeZeroSm21 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, (IdxDiscrete.mesSmLe fun ω ⟨α, hα⟩ => ?_).trans
    ((addBd33 _ _).trans (add_le_add h.2 hZImpl))⟩
  by_cases hz:Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩
/-- 构造ZMod2所需见证 -/
theorem locZMod:NeZeroSm14 := by
  intro σ _ _ q _ Z E p h hl g
  have hA:Loc fun ω => ∃ α, E α ω ≠ (Z α ω:ZMod q) :=
    (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      fun x:(σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α:ZMod q)
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩
/-- 用hβ推出ZMod2 -/
theorem pushNot5:NeZeroSm16 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs),
    (IdxDiscrete.mesSmLe fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (hZImpl ω)) β)
/-- 用pushNot5推出ZMod2 -/
theorem polyZMod:NeZeroSm22 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl: ∀ ω, IdxDiscrete.poly8 α γ (β:ZMod q) (χ:ZMod q)
      (fun δ => (Z δ ω:ZMod q)) = fun δ => (sm131 Z α γ β χ δ ω:ZMod q) := fun ω => by
    funext δ
    by_cases hδ:δ = α
    · subst hδ; simp [IdxDiscrete.poly8, sm131]
    · simp [IdxDiscrete.poly8, sm131, hδ]
  have hE:(Function.update E α fun ω => (β:ZMod q)*E α ω+(χ:ZMod q)*E γ ω) =
      fun δ ω => IdxDiscrete.poly8 α γ (β:ZMod q) (χ:ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ:δ = α
    · subst hδ; simp [IdxDiscrete.poly8]
    · simp [IdxDiscrete.poly8, hδ]
  rw [hE]
  exact pushNot5 q Z E p _ _ h (IdxDiscrete.surjPoly hNeA hu _) hZImpl
/-- 逐点证α对和的封闭性 -/
theorem hbRightInv:NeZeroSm19 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsEqIsIffInv:IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have hZImpl: ∀ ω, IdxDiscrete.poly8 α γ b' (-(b'*(χ:ZMod q)))
      (fun δ => (sm131 Z α γ β χ δ ω:ZMod q)) = fun δ => (Z δ ω:ZMod q) := fun ω => by
    funext δ
    by_cases hδ:δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm131, Function.update_apply, hNeA.symm]
      linear_combination (Z δ ω:ZMod q)*hb'
    · simp [IdxDiscrete.poly8, sm131, hδ]
  refine ⟨fun δ ω => IdxDiscrete.poly8 α γ b' (-(b'*(χ:ZMod q))) (fun δ' => E' δ' ω) δ,
    pushNot5 q _ E' p Z _ h (IdxDiscrete.surjPoly hNeA hIsEqIsIffInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ:δ = α
  · subst hδ
    simp [IdxDiscrete.poly8, Function.update_apply, hNeA.symm]
    linear_combination ((χ:ZMod q)*E' γ ω-E' δ ω)*hb'
  · simp [IdxDiscrete.poly8, hδ]
/-- 逐点得ZMod2 q (Z∘e) (E∘e) p -/
theorem zHom2:NeZeroSm17 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ:(σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs:Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact pushNot5 q Z E p (Z ∘ e) Φ h hs fun ω => rfl
/-- 反证时用对数控制ResGeo.H -/
theorem hELoc2:NeZeroSm20 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have hloc:Loc fun ω => E α ω-E' α ω :=
    ((hE.1.1.comp fun v => v α).evalEqZero (hEImpl.1.1.comp fun v => v α)).comp fun x => x.1-x.2
  have binBd := ResGeo.binBd2 hloc 0
  rw [ZMod.card] at binBd
  set r := eventProb fun ω => E α ω-E' α ω ≠ 0
  have hr0:0 ≤ r := measureReal_nonneg
  have hr:r ≤ p+p' := by
    refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans
      ((addBd33 _ _).trans (add_le_add hE.2 hEImpl.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have submoduleDep_17:Real.binEntropy r ≤ Real.binEntropy (p+p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have diffExp:0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr diffExp]
end ExpBd
end
end

/- P.M78957 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val] {ι κ:Type} {D j l s s':ℕ}
/-- 验证幂满足smPoly -/
def GateH (D j s:ℕ) (f:(ι → sm6 l) → sm3):Prop :=
  smPoly s f ∧ ∀ a, CoeffSupp j (j+1) (f a) ∧ idealEqLog D (f a) ≤ 2^(2*s)
/-- 要求存在r使g x=r.elim 0 x -/
def Elim6 (g:(ι → sm6 l) → sm6 l):Prop := ∃ r:Option ι, ∀ x, g x = r.elim 0 x
omit [Val] in
/-- 构造Elim6所需见证 -/
lemma Elim6.exHt (i:ι):Elim6 fun x:ι → sm6 l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
/-- 构造Elim6所需见证 -/
lemma Elim6.opt (o:Option κ) (r:κ → ι):Elim6 fun x:ι → sm6 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩
/-- 反证证求和保持sm14 -/
lemma smGtSum5 {J:Type} [Fintype J] {Φ:J → (ι → F) → sm3} (h: ∀ c, sm14 s (Φ c)) :
    sm14 (card J+(8*2^card J+card J*(10*s))) fun x => ∑ c, Φ c x := by
  have hSmGtCard := smGt5 (smCard4 J fun b => adjTop (∃ c, b = Pi.single c 1)) (Sum.inr:J → ι ⊕ J)
  have gate := smGtProd fun c => actOutMat _ _ _ _ (CompH.exHt (Sum.inr c:ι ⊕ J)) (smGt5 (h c) Sum.inl)
  refine sm40 (smCard (hSmGtCard.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1:F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra hNeA
    simpa [hNeA] using congrFun e c
  · exact mul_eq_zero_of_left (valEqZero9 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [one2 ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp
namespace GateH
variable {f g:(ι → sm6 l) → sm3}
/-- 整数运算得GateH D j s' f -/
lemma mono (h:GateH D j s f) (hs:s ≤ s'):GateH D j s' f :=
  ⟨sm27 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩
/-- 逐点得GateH D j s g -/
lemma congr (h:GateH D j s f) (e: ∀ a, g a = f a):GateH D j s g := by rwa [funext e]
/-- 用const推出GateH -/
lemma comp [Nonempty κ] (h:GateH D j s f) {t:(κ → sm6 l) → ι → sm6 l} (ht: ∀ i, Elim6 (t · i)) :
    GateH D j s fun x => f (t x) := by
  refine ⟨sm14.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact CompH.const 0
  | some k => exact CompH.exHt (k, q.2)
/-- 环化简证连乘保持GateH -/
lemma inlMemInr {J:Type} [Fintype J] {f:J → (ι → sm6 l) → sm3} (h: ∀ c, GateH D j s (f c)) :
    GateH D j (card J*s) fun x => ∏ c, f c x := by
  refine ⟨smGtProd fun c => (h c).1, fun a => ⟨CoeffSupp.inlMemInr fun c _ => ((h c).2 a).1, (prodBd ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => valNN ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring
omit [Val] in
/-- 用2^(2*s')控制和式 -/
private lemma sumLePow20 {J:Type} [Fintype J] {w:J → sm3} {n:ℕ} (hJA:card J ≤ 2^n)
    (h: ∀ c, idealEqLog D (w c) ≤ 2^(2*s)) (hs:n+2*s ≤ 2*s'):idealEqLog D (∑ c, w c) ≤ 2^(2*s') := by
  refine (sumBd2 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ':(card J:ℝ) ≤ 2^n := by exact_mod_cast hJA
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2:ℝ)^n*2^(2*s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs
/-- 用外延性证求和保持GateH -/
lemma mprA {B:Type} [Fintype B] {f:(ι ⊕ B → sm6 l) → sm3} (h:GateH D j s f) :
    GateH D j (card B*2^l+s) fun x => ∑ b:B → sm6 l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨CoeffSupp.mprA fun b _ => (h.2 _).1,
    sumLePow20 (n := card B*2^l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine sm40 (sm27 (smCard (B := B × zMod l) (smGt5 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (zMod l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl
/-- 整数运算证求和保持GateH -/
lemma add {J:Type} [Fintype J] {f:J → (ι → sm6 l) → sm3} (h: ∀ c, GateH D j s (f c)) :
    GateH D j (card J+(8*2^card J+card J*(10*s))) fun x => ∑ c, f c x := by
  refine ⟨smGtSum5 fun c => (h c).1, fun a => ⟨CoeffSupp.mprA fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10*s) (Fintype.card_pos (α := J))
  exact sumLePow20 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)
/-- 构造GateH所需见证 -/
lemma eq {J:Type} [Fintype J] (a b:J → ι) :
    GateH D j (card J*2^l) fun x:ι → sm6 l => adjTop (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(SignExacts.adjTop _).epA, (oneBd3 _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine sm40 (sm27 (smGt fun c => smGt fun p:zMod l => smGt2 (CompH.exHt (a c, p)) (CompH.exHt (b c, p))
    (CompH.exHt (a c, p)) fun u v _ => u = v) (by simp)) fun x => propextExactsEq ?_
  simp only [funext_iff]
end GateH
end
end APF.DCB.LevelRed
end

/- P.M93163 -/
section
namespace APF.DCB.NormSpace2
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι:Type} {T s s':ℕ}
/-- 二进循环中传递sa7条件 -/
lemma cardGt7 {B:Type} [Fintype B] {p:(zMod T → ι ⊕ B → F) → Prop} {q:(zMod T → ι → F) → Prop}
    (h:sa7 s fun x => adjTop (p x)) (f:(zMod T → ι → F) → zMod T → B → F)
    (e: ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x):sa7 (card B+s) fun x => adjTop (q x) :=
  smArg (elimGt2 h) le_rfl fun x => (DCB.smSmGt5.sumEqP _ (e x)).symm
/-- 二进循环中传递sa7条件 -/
lemma addGt40 {p q:(zMod T → ι → F) → Prop} (h:sa7 s fun x => adjTop (p x)) (h':sa7 s' fun x => adjTop (q x)) :
    sa7 (s+s') fun x => adjTop (p x ∧ q x) :=
  smArg (mat25 h h') le_rfl fun _ => smEqMul _ _
/-- 对S归纳证连乘保持sa7 -/
lemma saGtProd {J:Type} [Fintype J] {Θ:J → (zMod T → ι → F) → sm3} (h: ∀ j, sa7 s (Θ j)) :
    sa7 (card J*s) fun x => ∏ j, Θ j x := by
  have key: ∀ S:Finset J, sa7 (#S*s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact smArg (mat12.loc (oneGt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact smArg (mat25 (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ
/-- 二进循环中传递sa7条件 -/
lemma cardGt8 {J:Type} [Fintype J] {p:J → (zMod T → ι → F) → Prop} (h: ∀ j, sa7 s fun x => adjTop (p j x)) :
    sa7 (card J*s) fun x => adjTop (∀ j, p j x) :=
  smArg (saGtProd h) le_rfl fun _ => smEqProd _
/-- 验证二进循环的sa7 -/
lemma sa81 {p:(ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)) :
    sa7 s fun x:zMod T → ι → F => adjTop (∀ g, p (x g)) :=
  smArg (mat12.loc h) le_rfl fun _ => smEqProd _
/-- 验证二进循环的sa7 -/
lemma addGt33 {p:(zMod T × ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)) :
    sa7 s fun x:zMod T → ι → F => adjTop (∀ g, p fun q => x (g+q.1) q.2) :=
  smArg (prodGt3 h) le_rfl fun _ => smEqProd _
/-- 用二重和定义powsetSingle -/
def powsetSingle (f:zMod T → ℕ) (S:Finset (Fin T)) (g:zMod T):ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)
omit [Val] in
/-- 化简得powsetSingle f ∅ g=f g -/
lemma powsetSingleId2 (f:zMod T → ℕ) (g:zMod T):powsetSingle f ∅ g = f g := by simp [powsetSingle]
omit [Val] in
/-- 逐项，将powsetSingle化为和 -/
lemma powsetSingleId (f:zMod T → ℕ) {S:Finset (Fin T)} {i:Fin T} (hi:i ∉ S) (g:zMod T) :
    powsetSingle f (insert i S) g = powsetSingle f S g+powsetSingle f S (g+Pi.single i 1) := by
  rw [powsetSingle, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]
omit [Val] in
/-- 将powsetSingle展开为求和 -/
lemma powersetEqSum (f:zMod T → ℕ) (g:zMod T):powsetSingle f univ g = ∑ g', f g' := by
  have val: ∀ (U:Finset (Fin T)) (k:Fin T), (∑ i ∈ U, Pi.single i 1:zMod T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj:Function.Injective fun U:Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1:k ∈ U <;> by_cases h2:k ∈ U' <;> simp_all
  rw [powsetSingle, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f
/-- 由smArg推得powsetSingleGt -/
lemma powsetSingleGt {w:ℕ} (S:Finset (Fin T)): ∀ {ι:Type} [Nonempty ι] {a o:(ι → F) → Fin w → F},
    (∀ i, CompH (a · i)) → (∀ i, CompH (o · i)) → sa7 (#S*(7*w+1)+w) fun x:zMod T → ι → F =>
      adjTop (∀ g, fldNorm (o (x g)) = powsetSingle (fun g => fldNorm (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine smArg (sa81 (smGt8 ho ha)) (by simp) fun x => propextExactsEq ?_
    simp only [powsetSingleId2, injA.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := smGtAdd w (ι := zMod T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => CompH.exHt _) (fun _ => CompH.exHt _) (fun k => (ho k).suppAlg fun j => ((0:zMod T), Sum.inl j)) (CompH.const 0)
    refine smArg (cardGt7 (addGt40 (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).suppAlg Sum.inl) fun _ => CompH.exHt _) (addGt33 add))
      (fun x g => valLeOne w (powsetSingle (fun g => fldNorm (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, powsetSingleId _ hi]
      refine ⟨fun h => ⟨funext fun g => aId2 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb: ∀ g, fldNorm (b g) = powsetSingle (fun g => fldNorm (a (x g))) S g := fun g => by
        have := powLt (o (x g))
        rw [h.1]; exact kId (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith
/-- 化简验证sa7 -/
lemma sumGt26 [Nonempty ι] {w:ℕ} {a o:(ι → F) → Fin w → F} (ha: ∀ i, CompH (a · i)) (ho: ∀ i, CompH (o · i)) :
    sa7 (T*(7*w+1)+w) fun x:zMod T → ι → F => adjTop (∀ g, fldNorm (o (x g)) = ∑ g', fldNorm (a (x g'))) :=
  smArg (powsetSingleGt univ ha ho) (by simp) fun x => by simp only [powersetEqSum]
variable {C:Type} [Fintype C] {r v w:ℕ}
omit [Val] in
/-- 逐项，把二重和化为求和 -/
lemma sum296 (vr:C → Fin r) (n:C → ℕ) (j:Fin r) :
    ∑ k:{k // k ≤ j}, ∑ c:{c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩
/-- 用card_congr推出sm14 -/
lemma smGtSum4 [Nonempty ι] (vr:C → Fin r) {y:(ι → F) → C → Fin v → F} {o:(ι → F) → Fin r → Fin w → F}
    (hy: ∀ c i, CompH (y · c i)) (ho: ∀ k i, CompH (o · k i)):sm14 (1000*(card C*(v+1)+r*(w+1))) fun x =>
      adjTop (∀ k, fldNorm (o x k) = ∑ c:{c // vr c = k}, fldNorm (y x c)) := by
  refine (sm14.prodCard fun k => smGtSum2 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prodId _
  have: ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]
/-- 用single_le_sum推出sm14 -/
lemma smGtSum6 [Nonempty ι] (vr:C → Fin r) {y:(ι → F) → C → Fin v → F} {o:(ι → F) → Fin r → Fin w → F}
    (hy: ∀ c i, CompH (y · c i)) (ho: ∀ k i, CompH (o · k i)) :
    sm14 (1000*(card C*(v+1)+r*(r+3)*(w+1))) fun x =>
      adjTop (∀ j, fldNorm (o x j) = ∑ c with vr c ≤ j, fldNorm (y x c)) := by
  have tree := fun j:Fin r => sm27 (s' := 1000*(r*(w+1)+w+1))
    (smGtSum2 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => CompH.exHt _) fun i => (ho j i).suppAlg Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine sm27 (smGt6 (smGt3 (smGtSum4 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).suppAlg Sum.inl) fun _ _ => CompH.exHt _) (smGt tree))
    (fun x p => valLeOne w (∑ c:{c // vr c = p.1}, fldNorm (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum296]
    refine ⟨fun h => ⟨funext fun p => congrFun (aId2 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb: ∀ k, fldNorm (fun i => b (k, i)) = ∑ c:{c // vr c = k}, fldNorm (y x c) := fun k => by
      rw [h.1]
      refine kId (k := ∑ c:{c // vr c = k}, fldNorm (y x c)) (lt_of_le_of_lt ?_ (powLt (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k':{k' // k' ≤ k} => ∑ c:{c // vr c = k'.1}, fldNorm (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r*w)]
/-- 用single_le_sum推出sa7 -/
lemma sumGt14 [Nonempty ι] (vr:C → Fin r) {y:(ι → F) → C → Fin v → F} {o:(ι → F) → Fin r → Fin w → F}
    (hy: ∀ c i, CompH (y · c i)) (ho: ∀ k i, CompH (o · k i)) :
    sa7 (1000*(card C*(v+1)+r*(T+r+4)*(w+1))) fun x:zMod T → ι → F =>
      adjTop (∀ j g, fldNorm (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, fldNorm (y (x g') c)) := by
  refine smArg (cardGt7 (addGt40
    (sa81 (smGtSum6 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).suppAlg Sum.inl) fun _ _ => CompH.exHt _))
    (cardGt8 fun j:Fin r => sumGt26 (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => CompH.exHt _) fun i => (ho j i).suppAlg Sum.inl))
    (fun x g p => valLeOne w (∑ c with vr c ≤ p.1, fldNorm (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (aId2 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb: ∀ g j, fldNorm (fun i => b g (j, i)) = ∑ c with vr c ≤ j, fldNorm (y (x g) c) := fun g j => by
      rw [h.1]
      refine kId (k := ∑ c with vr c ≤ j, fldNorm (y (x g) c)) (lt_of_le_of_lt ?_ (powLt (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, fldNorm (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r*w), Nat.zero_le (r*T), Nat.zero_le (r*T*w)]
end
end APF.DCB.NormSpace2
end

/- P.M70154 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {ι:Type} {s b T:ℕ}
/-- 取值为24000*(s+2^b)*(b+1)^3 -/
def encAux (s b:ℕ):ℕ := 24000*(s+2^b)*(b+1)^3
/-- 选取n控制乘n的积 -/
lemma mulLeCard2 (J:Type) [Fintype J] {m:ℕ} (hm:0 < m) :
    ∃ (n:ℕ) (grp:J → Fin n), n*m ≤ card J+m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn:card J ≤ (card J/m+1)*m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J/m+1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj:Function.Injective fun j:{j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj
/-- 构造sm14所需见证 -/
lemma smGt56 [Val] [Nonempty ι] {J K1 K2:Type} [Fintype J] [Fintype K1] [Fintype K2] (hJA:card J ≤ s)
    (h1:card K1 = b) (h2:card K2 = b+2) {a:(ι → F) → J → K1 → F} {o:(ι → F) → J → K2 → F}
    (G:(K1 → F) → K2 → F) (ha: ∀ j k, CompH (a · j k)) (ho: ∀ j k, CompH (o · j k)) :
    sm14 (encAux s b) fun x => adjTop (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := mulLeCard2 J (m := 2^b) (by positivity)
  have one: ∀ i:Fin n, sm14 (24000*2^b*(b+1)^3) fun x =>
      adjTop (∀ j:{j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine sm27 (smGt19 (J := {j // grp j = i}) (σ := b+1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => CompH.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000*(2*2^b)*(3*(b+1))*(2*(b+1))^2 := by gcongr <;> omega
      _ = _ := by ring
  refine (smGt one).mono ?_ fun x => propextExactsEq ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, encAux]
  calc _ = 24000*(n*2^b)*(b+1)^3 := by ring
    _ ≤ _ := by gcongr; omega
/-- 要求ProdSort2含hasAux及encodeEqL -/
structure Val.ProdSort2 (W V:Val) {K:Type} (dec:(K → F) → SignType × ℤ) (enc:SignType × ℤ → K → F):Prop where
  hasAux: ∀ t, W.SrcIffTgt (V.var t) dec
  encodeEqL: ∀ t v, dec (enc (V.φ t v)) = V.φ t v
section
variable {V W:Val} {K N:Type} {dec:(K → F) → SignType × ℤ} {enc:SignType × ℤ → K → F}
/-- 由f.elim构造elimInr57 -/
def elimInr57 (nm:V.mat55 → N → F) (f: @MatOver V) (v: @NumRk4 V → F):N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))
/-- 由enc构造encInvFun -/
def encInvFun [Nonempty V.mat55] (nm:V.mat55 → N → F) (enc:SignType × ℤ → K → F) (tag:N ⊕ Fin V.a → F):K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))
/-- 由f.elim构造sm515 -/
def sm515 (dec:(K → F) → SignType × ℤ) (f: @MatOver V) (v: @NumRk4 V → F) (o:K → F):sm3 :=
  f.elim (fun s => (s fun t => v (.inl t):SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1
/-- 分情形求sm515的值 -/
lemma sm157 [Nonempty V.mat55] (h:W.ProdSort2 V dec enc) {nm:V.mat55 → N → F} (hn:nm.Injective)
    (f: @MatOver V) (v: @NumRk4 V → F):sm515 dec f v (encInvFun nm enc (elimInr57 nm f v)) = @MatOver.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [sm515, encInvFun, elimInr57, MatOver.ev, Sum.elim_inr, Sum.elim_inl, h.encodeEqL]
    rw [Function.leftInverse_invFun hn c.1]
/-- 用const推出CompH -/
lemma elimInrGt2 [Nonempty ι] (nm:V.mat55 → N → F) (f: @MatOver V) (arg: @NumRk4 V → ι) (k) :
    CompH fun x:ι → F => elimInr57 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact CompH.const _
  · rcases k with k | k
    exacts [CompH.const _, (CompH.exHt _).map (c.2.2 k)]
/-- 由actOutMat推得smGt78 -/
lemma smGt78 (h:W.ProdSort2 V dec enc) (f: @MatOver V) (arg: @NumRk4 V → ι) (o:K → ι) :
    @sm14 W ι 10 fun x => sm515 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have:Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (sm14.val (CompH.exHt (arg (.inl 0))) (CompH.exHt (arg (.inl 1))) (CompH.exHt (arg (.inl 2)))
      fun p q r => (s ![p, q, r]:SignType)).mono (by omega) fun x => ?_
    simp only [sm515, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact actOutMat _ 1 _ _ ((CompH.exHt (arg (.inl 0))).map c.2.1) (sm14.matEqEval (h.hasAux c.1) fun k => CompH.exHt (o k))
/-- 由sm40推得smGtRel -/
lemma smGtRel [Fintype K] [Fintype N] [Nonempty V.mat55] (h:W.ProdSort2 V dec enc) {nm:V.mat55 → N → F}
    (hn:nm.Injective) (h1:card N+V.a = b) (h2:card K = b+2) {C:Type} [Fintype C] (hC:card C ≤ s)
    (arg:C → @NumRk4 V → ι) (rel:C → @MatOver V) :
    @sm14 W ι (s*(b+12)+encAux s b) fun x => ∏ c, @MatOver.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact sm40 oneGt fun x => by simp
  have:Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have smFrame4 := @smGt56 (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => elimInr57 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (encInvFun nm enc)
    (fun c => elimInrGt2 (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => CompH.exHt _
  have read := smGtProd fun c => smGt78 (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (smCard (smFrame4.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C*(b+12)+encAux s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code:C × K → F := fun p => encInvFun nm enc (elimInr57 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have hEnc: ∀ u:C × K → F, (∀ c, (fun k => u (c, k)) =
        encInvFun nm enc (elimInr57 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [hEnc]
    rw [sum4 code fun u => ∏ c, sm515 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => sm157 h hn _ _
/-- 由smArg推得argRel2 -/
lemma argRel2 [Fintype K] [Fintype N] [Nonempty V.mat55] (h:W.ProdSort2 V dec enc) {nm:V.mat55 → N → F}
    (hn:nm.Injective) (h1:card N+V.a = b) (h2:card K = b+2) {Θ:(zMod T → ι → F) → sm3}
    (H: @sa7 V _ _ s Θ): @sa7 W _ _ (s*(b+13)+encAux s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine smArg (elimGt2 (prodGt3 (smGtRel h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s*(b+13) = s+s*(b+12) by ring]; omega
/-- 用幂律得F,nm.Injective -/
lemma pairwiseGtDisjoint [Nonempty V.mat55] (h:card V.mat55*2^V.a ≤ 2^b) :
    V.a ≤ b ∧ ∃ nm:V.mat55 → Fin (b-V.a) → F, nm.Injective := by
  have hp:0 < card V.mat55 := Fintype.card_pos
  have ha:V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc:card V.mat55 ≤ 2^(b-V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity:0 < 2^V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.mat55) (β := Fin (b-V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩
/-- 由encAux推得szLeSelfPow -/
theorem StarCastGtH.szLeSelfPow [Fintype K] (h:W.ProdSort2 V dec enc) (h1:card V.mat55*2^V.a ≤ 2^b)
    (h2:card K = b+2) {α:ℕ} {I:Type} {Φ:I → (zMod T → ι → F) → sm3} (H: @StarCastGtH V _ _ _ s α Φ) :
    @StarCastGtH W _ _ _ (10^5*(s+2^b)*(b+1)^3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size:s*(b+13)+encAux s b ≤ 10^5*(s+2^b)*(b+1)^3 := by
    have hb:b+1 ≤ (b+1)^3 := Nat.le_self_pow (by omega) _
    have:s*(b+13) ≤ (s+2^b)*(13*(b+1)^3) := Nat.mul_le_mul (by omega) (by omega)
    rw [encAux]; nlinarith [Nat.zero_le ((s+2^b)*(b+1)^3)]
  rcases isEmpty_or_nonempty V.mat55 with hE | _
  · refine smArg (sa7.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (encAux s b), Nat.zero_le (s*b)]
  · obtain ⟨ha, nm, hn⟩ := pairwiseGtDisjoint h1
    exact smArg (argRel2 h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end
/-- 由Fin.cons构造consNat -/
def consNat (b D:ℕ) (p:SignType × ℤ):Fin (b+2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (valLeOne b (p.2+D).toNat))
/-- 用外延性，将差写作p值 -/
lemma signEqP {D:ℕ} (hD:2*D < 2^b) {p:SignType × ℤ} (hp: |p.2| ≤ D) :
    ((if consNat b D p 0 = 0 then 0 else if consNat b D p 1 = 0 then 1 else -1:SignType),
      (fldNorm (fun k:Fin b => consNat b D p k.succ.succ):ℤ)-D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1:consNat b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [consNat]
  · simp only [consNat, Fin.cons_succ]
    rw [kId (by simp only at hh; omega)]
    simp only at hh; omega
end
end APF.DCB
end

/- P.M83006 -/
section
namespace APF.DCB.NormSpace2
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R:Type} [Fintype C] {T r v w m D h₀:ℕ} {H:ℕ → ℕ}
/-- 选取函数Θ满足sa7 -/
lemma expBdE5 (hH:H r = H 0) (h0:H 0 = h₀*2^T+1) (hw:0 < w) (hm:2^T*(card C*m) < 2^w)
    (hD:D ≤ m) (vr:C → Fin (r+1)) {y:(ι → F) → C → Fin v → F} {ad:(ι → F) → Fin T → F}
    (hy: ∀ c i, CompH (y · c i)) (hd: ∀ i, CompH (ad · i)) :
    ∃ Θ:(zMod T → ι → F) → sm3, sa7 (3000*(card C*(v+1)+(r+1)*(T+r+5)*(w+1)+h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, fldNorm (y (x g) c) ≤ m) →
        Θ x = expBd H D vr fun g c => fldNorm (y (x g) c) := by
  let B := Fin (r+1) × Fin w
  have:Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small: ∀ n:zMod T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, primrecGtRange vr n j < 2^w := fun n hn j =>
    (cardBd72 vr hn j).trans_lt (by simpa using hm)
  let off := primrecGtRange vr fun (_:zMod T) _ => D
  have sumsA := sumGt14 (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).suppAlg Sum.inl) fun _ _ => CompH.exHt _
  have sm132 := sa81 (T := T) (smGt fun j:Fin (r+1) =>
    smGtOff (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => CompH.exHt _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := offE (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => CompH.exHt _)
    (fun i => (hd i).suppAlg Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, mat12.mono (elimGt2 (mat25 sumsA (mat25 sm132 hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r*w), Nat.zero_le (r*T), Nat.zero_le (r*T*w), Nat.zero_le (T*w),
      Nat.zero_le (r*r), Nat.zero_le (r*r*w), Nat.zero_le (card C*(v+1))]
  let n := fun g c => fldNorm (y (x g) c)
  let b₀:zMod T → B → F := fun _ p => valLeOne w (primrecGtRange vr n p.1) p.2
  have hb: ∀ g j, fldNorm (fun i => b₀ g (j, i)) = primrecGtRange vr n j := fun g j => kId (small n hy j)
  have hEnc: ∀ b:zMod T → B → F, (∀ j g, fldNorm (fun i => b g (j, i)) = primrecGtRange vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (aId2 (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq (hEnc b))).trans ((sum4 _ _).trans ?_)
  simp only [hb, forall_const]
  change adjTop (AMAlg H D vr n)*_ = ((expBd H D vr n:ℤ):sm3)
  rw [expBd]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [one2 hw, one_mul, e _ (primrecGtRange vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [valEqZero9 hw]
/-- SmMono含var及sg -/
structure SmMono (C R:Type) (r v m:ℕ) where
  var:C → Fin r
  sg:C → (R → F) → SignType
  nb:C → (R → F) → Fin v → F
  hSmGt2: ∀ c, SmVal 1 fun x => (sg c x:sm3)
  hInrGt: ∀ c k, SmVal 1 fun x:R ⊕ Unit → F => adjTop (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  depLePow: ∀ c x, fldNorm (nb c x) ≤ m
/-- 选取函数Θ满足sa7 -/
lemma smEqArg (hH:H r = H 0) (h0:H 0 = h₀*2^T+1) (hw:0 < w) (hm:2^T*(card C*m) < 2^w)
    (hD:D ≤ m) (K:SmMono C R (r+1) v m) (arg:C → R → zMod T × ι) (ad:Fin T → ι) :
    ∃ Θ:(zMod T → ι → F) → sm3, sa7 (3002*(card C*(v+1)+(r+1)*(T+r+5)*(w+1)+h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g+(arg c t).1) (arg c t).2:ℤ)) *
          expBd H D K.var fun g c => fldNorm (K.nb c fun t => x (g+(arg c t).1) (arg c t).2):ℤ):sm3) := by
  have pow45 := prodGt3 (smGtProd fun c => smGt5 (K.hSmGt2 c).lift (arg c))
  have exMatDiagonal := addGt33 (smGt fun p:C × Fin v => smGt5 (κ := zMod T × (ι ⊕ C × Fin v))
    (K.hInrGt p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := expBdE5 (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => CompH.exHt _) fun _ => CompH.exHt _
  refine ⟨_, mat12.mono (mat25 pow45 (elimGt2 (mat25 exMatDiagonal hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r+1)*(T+r+5)*(w+1))]
  let b₀:zMod T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g+(arg p.1 t).1) (arg p.1 t).2) p.2
  have hEnc: ∀ b:zMod T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq (hEnc b))).trans ((sum4 _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.depLePow c fun t => x (g+(arg c t).1) (arg c t).2
omit [Val] [Fintype C] in
/-- 组合SmMono数据得到comapSm -/
def SmMono.comapSm {C':Type} (K:SmMono C R r v m) (f:C' → C):SmMono C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.hSmGt2 _, fun _ => K.hInrGt _,
    fun _ => K.depLePow _⟩
omit [Val] in
/-- 使Ψ i x:ℚ与乘2^H 0的积相等 -/
theorem valEqFinsupp2 {V:Val} {s α:ℕ} {I:Type} {Φ:I → (zMod T → ι → F) → sm3} (hH:H r = H 0)
    (h0:H 0 = h₀*2^T+1) (hw:0 < w) (hm:2^T*(s*m) < 2^w) (hD:D ≤ m)
    (K:SmMono (@MatOver V) (@NumRk4 V) (r+1) v m) (hK: ∀ f x, @MatOver.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f:ℕ) ((fldNorm (K.nb f x):ℤ)-D)) (K.sg f x:ℤ))
    (h: @StarCastGtH V _ _ _ s α Φ): ∃ Ψ:I → (zMod T → ι → F) → ℤ,
      @StarCastGtH Val.aevalEqZero_2 _ _ _ (3003*(s*(v+1)+(r+1)*(T+r+5)*(w+1)+h₀)) (α+T)
        (fun i x => (Ψ i x:sm3)) ∧
      ∀ i x, (Ψ i x:ℚ) = 2^H 0*comapBd H (r+1) (normEqCastGt (Finsupp.single 0 (H 0))*Φ i x) := by
  let _ := Val.aevalEqZero_2
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em:(E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨carrierA, hCarrierBd, e⟩ := smEqArg hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.comapSm rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z:I → (zMod T → ι → F) → (zMod T → A → F) → zMod T → C → @NumRk4 V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g+(arg c t).1)) (x (g+(arg c t).1))) (u (g+(arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c):ℤ)) *
    expBd H D (fun c => K.var (rel c)) fun g c => fldNorm (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      mat12.mono (elimGt2 hCarrierBd) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v+1) hC
    have:s ≤ s*(v+1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have statement_eq_proof_type: ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g+(arg c t).1)) (g+(arg c t).1))
        (x (g+(arg c t).1))) (u (g+(arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [statement_eq_proof_type, SmMono.comapSm]
  · rw [← hΦ, hΘ, mul_sum, comapBd, coeffSumE, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (finsuppEqBd hH _ _ _).symm
end
end APF.DCB.NormSpace2
end

/- P.M63356 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 推出subMemL a l=a l+subMemL a (l+1) -/
theorem subMemE3 {n:ℕ} (a:Fin n → ℝ≥0) (l:Fin n):subMemL a l = a l+subMemL a (l+1) := by
  rw [subMemL, subMemL, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
/-- 证明subMemL保持加法 -/
theorem subMemE {n:ℕ} (a a':Fin n → ℝ≥0) (l:ℕ):subMemL (a+a') l = subMemL a l+subMemL a' l := by
  rw [subMemL, subMemL, subMemL, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end APF.Ultralimits
end

/- P.M69931 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 按条件分段定义elim7 -/
def elim7 {n:ℕ} (o:Fin n) (t:ℝ≥0) (j:Fin n):ℝ≥0 := if j = o then t else 0
/-- 按条件分段定义infA -/
def infA {n:ℕ} (o:Fin n) (i:ℕ) (j:Fin n):ℝ≥0 := if j = o then i else if j < o then 1 else 0
namespace UFTopUnif
variable (R:UFTopUnif)
end UFTopUnif
end APF.Ultralimits
end

/- P.M80738 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
variable {n:ℕ} (o:Fin n)
/-- 化简求subMemL的值 -/
theorem subMem16 (t:ℝ≥0) (l:ℕ):subMemL (elim7 o t) l = if l ≤ (o:ℕ) then t else 0 := by
  rw [subMemL, Finset.sum_eq_single o (fun j _ hj => by simp [elim7, hj]) (by simp)]
  simp [elim7]
/-- 推出infA o (i+1)=infA o i+elim7 o 1 -/
theorem addEqElim (i:ℕ):infA o (i+1) = infA o i+elim7 o 1 := by
  funext j
  simp only [infA, elim7, Pi.add_apply]
  split_ifs <;> simp
/-- 分类得subMemL (infA o i) l=0 -/
theorem subMemEqZero3 (i:ℕ) {l:ℕ} (h:(o:ℕ) < l):subMemL (infA o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [infA, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl
end APF.Ultralimits.OptionMap
end

/- P.M01207 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open OptionMap
/-- 用le_self_add推出SubMem -/
theorem leLtOrGe {n:ℕ} (o:Fin n) (i:ℕ):SubMem (infA o (i+1)) (infA o i) := by
  have up: ∀ l, subMemL (infA o (i+1)) l ≤ subMemL (infA o i) l+1 := fun l => by
    rw [addEqElim, subMemE, subMem16]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [addEqElim, subMemE]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := subMemE3 (infA o i) ⟨l, by omega⟩
      rw [infA, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l+1)).trans this.ge
    · rw [subMemEqZero3 o _ (by omega)]
      exact zero_le
end APF.Ultralimits
end
