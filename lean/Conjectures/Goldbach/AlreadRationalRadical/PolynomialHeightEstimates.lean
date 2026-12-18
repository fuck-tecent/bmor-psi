import Conjectures.Goldbach.AlreadRationalRadical.FiniteCoordinateEncoding
import Conjectures.Goldbach.AlreadRationalRadical.PlanarTensorEstimates
import Conjectures.Goldbach.AlreadRationalRadical.ResidueDistributionLimits

/-! 通过多项式子空间的乘积和标量限制控制次数，并研究张量幂下的指数界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M72781 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 取dualNum为Fin 3 ⊕ Bool -/
abbrev dualNum := Fin 3 ⊕ Bool
/-- 取fail为.inl (.inr true) -/
abbrev fail {mat2:Type}:dualNum ⊕ mat2 := .inl (.inr true)
variable {J z κ:ℕ} {Bl mat2:Type} [Fintype Bl] [Fintype mat2]
/-- 验证二进循环的f.elim -/
def maxIdealMem (st:BsA J z) (f:dualNum):Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
/-- 按左右分支定义encardLeB -/
def encardLeB (nm:BsA J z ↪ (mat2 → F)) (st:BsA J z):dualNum ⊕ mat2 → F := Sum.elim (fun f => adjTop (maxIdealMem st f)) (nm st)
omit [Fintype mat2] in
/-- 逐点得(encardLeB nm).Injective -/
lemma encardBd (nm:BsA J z ↪ (mat2 → F)):(encardLeB nm).Injective := fun _a _b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
omit [Fintype mat2] in
/-- 用maxIdealMem刻画encardLeB -/
lemma inlIff3 (nm:BsA J z ↪ (mat2 → F)) (st:BsA J z) (f:dualNum):encardLeB nm st (.inl f) = 1 ↔ maxIdealMem st f :=
  pIff
/-- 用基数定义distBd5 -/
def distBd5 (c:Bl → dualNum ⊕ mat2 → F) (f:dualNum):ℕ := #{b | c b (.inl f) = 1}
/-- 由s.elim构造elimCond5 -/
def elimCond5 (κ m:ℕ) (s:amAlg) (f:dualNum):ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ+1, 0] 0) (f.elim ![κ+1, 0, 0] fun b => cond b m 0)
/-- 由s.elim构造elimCond2 -/
def elimCond2 (κ m:ℕ) (s:amAlg) (f:dualNum):ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2*κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
/-- 要求distBd5 c f的上下界 -/
def ElimCardH (κ:ℕ) (s:amAlg) (c:Bl → dualNum ⊕ mat2 → F):Prop :=
  ∀ f, elimCond5 κ (card Bl) s f ≤ distBd5 c f ∧ distBd5 c f ≤ elimCond2 κ (card Bl) s f
omit [Fintype mat2] in
/-- 用2*κ控制基数 -/
lemma ElimCardH.failLeMul {c:Bl → dualNum ⊕ mat2 → F} (h:ElimCardH κ none c): #{b | c b fail = 1} ≤ 2*κ := (h (.inr true)).2
omit [Fintype mat2] in
/-- 推出distBd5 c f≤card Bl -/
lemma distLeCard (c:Bl → dualNum ⊕ mat2 → F) (f:dualNum):distBd5 c f ≤ card Bl := card_le_univ _
omit [Fintype mat2] in
/-- 用CharZero4刻画ElimCardH -/
lemma iffDistInl (nm:BsA J z ↪ (mat2 → F)) (s:amAlg) (st:Bl → BsA J z) :
    ElimCardH κ s (fun b => encardLeB nm (st b)) ↔ CharZero4 κ s st := by
  have e1: ∀ c, distBd5 (fun b => encardLeB nm (st b)) (.inl c) = mulEqZero st c := fun c => by
    simp only [distBd5, mulEqZero, inlIff3]; convert rfl; rfl
  have e2:distBd5 (fun b => encardLeB nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [distBd5, inlIff3, maxIdealMem]
  have e3A:card Bl ≤ distBd5 (fun b => encardLeB nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(distLeCard _ _).ge_iff_eq, distBd5, ← card_univ, card_filter_eq_iff]
    simp [inlIff3, maxIdealMem]
  have e4:(∀ b, st b ≠ .inr none) → mulEqZero st 2 = 0 →
      distBd5 (fun b => encardLeB nm (st b)) (.inr true) ≤ mulEqZero st 0+mulEqZero st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [mulEqZero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [inlIff3, mem_filter, mem_univ, true_and, maxIdealMem, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e:st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := distLeCard fun b => encardLeB nm (st b)
  have analyticAtA := l (.inl 0); have l1 := l (.inl 1); have l2A := l (.inl 2)
  have expLeNorm := l (.inr true); have logLeMul := l (.inr false)
  rw [e1] at analyticAtA l1 l2A
  rcases s with _ | _ | _ <;>
    simp only [ElimCardH, CharZero4, elimCond5, elimCond2, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, e3A, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := e4 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, logLeMul, h.1, expLeNorm⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, expLeNorm⟩⟩
/-- 反证证BsA对积的封闭性 -/
lemma mat349 (nm:BsA J z ↪ (mat2 → F)) (s:amAlg) (T:Bl → (dualNum ⊕ mat2 → F) → sm3)
    (hT: ∀ b c, (¬ ∃ st, encardLeB nm st = c) → T b c = 0) :
    ∑ c:Bl → dualNum ⊕ mat2 → F, adjTop (ElimCardH κ s c) * ∏ b, T b (c b) =
      ∑ st:Bl → BsA J z, adjTop (CharZero4 κ s st) * ∏ b, T b (encardLeB nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st:Bl → BsA J z) b => encardLeB nm (st b))
    (fun a b h => funext fun i => encardBd nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra hNeA
    have: ∀ b, ∃ st, encardLeB nm st = c b := fun b => by
      by_contra h
      exact hNeA (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [propextExactsEq (iffDistInl nm s st)]
variable [Val] {ι:Type} [Nonempty ι]
/-- 用hlo推出sm14 -/
lemma smGtAct5 {w:ℕ} {act:(ι → F) → Bl → F} (ha: ∀ j, CompH (act · j)) (hw:card Bl < 2^(w+1))
    (lo hi:ℕ):sm14 (40*(card Bl+1)*(w+1)) fun x =>
      adjTop (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo:lo ≤ card Bl
  · refine (smGt3 (smGtBd2 (n := card Bl-lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (smGtBd2 (n := min hi (card Bl)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => propextExactsEq ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2: #{b | act x b+1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases aId3 (act x b) with h | h <;> simp [h]
    have h3: ∀ a:Bl → F, addBd2 (a · = 1) (card Bl) = #{b | a b = 1} := fun a => by rw [addBdE]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (smGt2 (CompH.const 0) (CompH.const 0) (CompH.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => propextExactsEq ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))
omit [Fintype mat2] in
/-- 化简证环化简验证sm14 -/
lemma smGt43 {w:ℕ} {c:(ι → F) → Bl → dualNum ⊕ mat2 → F} (hc: ∀ j k, CompH (c · j k)) (hw:card Bl < 2^(w+1))
    (s:amAlg):sm14 (200*(card Bl+1)*(w+1)) fun x => adjTop (ElimCardH κ s (c x)) :=
  sm27 (smGt fun f:dualNum => smGtAct5 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))
omit [Val] [Nonempty ι] in
/-- 选取函数φ满足V.SrcIffTgt -/
lemma smGtMono {T A:Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ:T → (A → F) → SignType × ℤ) {a:ℕ}
    (ha:card T+card A ≤ a): ∃ φ:(Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V:Val) (j:ℕ), V.SrcIffTgt j φ → ∀ t, sm14 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩:Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let selA:T → T → F := fun t => Pi.single t 1
  have hs:selA.Injective := fun t t' h => by
    by_contra hNeA
    simpa [selA, hNeA] using congrFun h t
  let ψ':(T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun selA fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV:V.SrcIffTgt j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine sm40 (sm14.matEqEval hV (g := fun u => Sum.elim (selA t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [CompH.const _, CompH.exHt _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]
end
end APF.DCB.FailComp
end

/- P.M64718 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {H G Bl mat2 L Y P:Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype L] [Fintype Y]
  [Fintype P] {κ:ℕ}
/-- 由cond构造evalEqZero2 -/
def evalEqZero2 (fl:G → Equiv.Perm H) (v:H) (p:Bool × G):H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)
/-- MatFail含TotalSr2及good -/
structure MatFail (H G mat2 L Y:Type) where
  TotalSr2:((dualNum ⊕ mat2) ⊕ H × L → F) → sm3
  artinLSeriesFilter:H → ((dualNum ⊕ mat2) ⊕ L ⊕ (Bool × G) × Y → F) → sm3
  good: ∀ c y, c fail ≠ 1 → TotalSr2 (Sum.elim c y) = 1
variable (T:MatFail H G mat2 L Y) (fl:G → Equiv.Perm H)
/-- 用积定义detCol -/
def MatFail.detCol (c:dualNum ⊕ mat2 → F) (x:H × L → F) (u:(H × G) × Y → F):sm3 :=
  T.TotalSr2 (Sum.elim c x) * ∏ v, T.artinLSeriesFilter v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (evalEqZero2 fl v p.1, p.2)))
/-- 用二重和定义inlGt -/
def MatFail.inlGt (κ:ℕ) (s:amAlg) (X:Bl → H × L → F):sm3 :=
  ∑ c:Bl → dualNum ⊕ mat2 → F, adjTop (ElimCardH κ s c) * ∏ b, ∑ u, T.detCol fl (c b) (X b) u
/-- 用有限和定义zMod3 -/
def MatFail.zMod3 (c:Bl → dualNum ⊕ mat2 → F) (sl:Fin (2*κ) → H × L → F):sm3 :=
  ∑ y:Bl × H × L → F, adjTop ((∀ q:Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i:Fin (2*κ), sl i = smGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.TotalSr2 (Sum.elim (c b) fun p => y (b, p))
omit [Fintype G] [Fintype Y] in
omit [Fintype mat2] in
/-- 逐项，将T.zMod3展开为连乘 -/
lemma MatFail.zMod_171 {c:Bl → dualNum ⊕ mat2 → F} (h:ElimCardH κ none c) (X:Bl → H × L → F) :
    T.zMod3 (κ := κ) c (fun i => smGtAct (fun b => c b fail = 1) X i) = ∏ b, T.TotalSr2 (Sum.elim (c b) (X b)) := by
  let y₀:Bl × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key: ∀ y:Bl × H × L → F, ((∀ q:Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i:Fin (2*κ),
      smGtAct (fun b => c b fail = 1) X i = smGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq:c q.1 fail = 1
      · have hlt:rkLeMinpoly (fun b => c b fail = 1) q.1 < 2*κ :=
          (cardLtFinLt (S := fun b => c b fail = 1) hq).trans_le (by convert h.failLeMul)
        have := h2 ⟨_, hlt⟩
        rw [difPosNegEq (S := fun b => c b fail = 1) hq, difPosNegEq (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold smGtAct
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [MatFail.zMod3, key, sum4]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb:c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]
/-- 由Bl构造MatSrc -/
abbrev MatSrc (κ:ℕ) (H Bl mat2 L P:Type) := Bl × (dualNum ⊕ mat2) ⊕ Fin (2*κ) × H × L ↪ P
variable (e:MatSrc κ H Bl mat2 L P)
/-- 用积定义pNeDeg -/
def MatFail.pNeDeg (Θ:P → F):sm3 :=
  adjTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0)*(adjTop (ElimCardH κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zMod3 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
/-- 用积定义exMvIdeal -/
def MatFail.exMvIdeal (v:H) (Θ:P → F) (x:Bl → L → F) (w:Bl → (Bool × G) × Y → F):sm3 :=
  adjTop (∀ i:Fin (2*κ), (fun l => Θ (e (.inr (i, v, l)))) = smGtAct (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.artinLSeriesFilter v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))
/-- 逐项，将积写作T.inlGt值 -/
lemma MatFail.ring (X:Bl → H × L → F) :
    ∑ u:Bl → (H × G) × Y → F, ∑ Θ:P → F, T.pNeDeg e Θ *
      ∏ v, T.exMvIdeal e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero2 fl v p.1, p.2)) = T.inlGt fl κ none X := by
  rw [sum_comm]
  let Φ:(Bl × (dualNum ⊕ mat2) ⊕ Fin (2*κ) × H × L → F) → sm3 := fun a =>
    adjTop (∀ i:Fin (2*κ), (fun p => a (.inr (i, p))) = smGtAct (fun b => a (.inl (b, fail)) = 1) X i) *
      (adjTop (ElimCardH κ none fun b k => a (.inl (b, k)))*T.zMod3 (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u:Bl → (H × G) × Y → F, ∏ b, ∏ v, T.artinLSeriesFilter v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (evalEqZero2 fl v p.1, p.2))))
  have h1: ∀ Θ:P → F, ∑ u:Bl → (H × G) × Y → F, T.pNeDeg e Θ *
      ∏ v, T.exMvIdeal e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero2 fl v p.1, p.2)) =
      adjTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0)*Φ fun a => Θ (e a) := fun Θ => by
    simp only [MatFail.pNeDeg, MatFail.exMvIdeal, Φ, prod_mul_distrib, prodId, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, propextExactsEq (p := ∀ (v:H) (i:Fin (2*κ)), _) (q := ∀ i:Fin (2*κ),
      (fun p => Θ (e (.inr (i, p)))) = smGtAct (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa: ∀ (S:Bl → Prop) i v l, smGtAct S (fun b l => X b (v, l)) i l = smGtAct S X i (v, l) := fun S i v l => by
        unfold smGtAct; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [range6 0 e e.injective Φ, inlEqSum, MatFail.inlGt, ← sum10]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum10 fun sl:Fin (2*κ) → H × L → F => adjTop (∀ i:Fin (2*κ), sl i =
    smGtAct (fun b => c (b, fail) = 1) X i)*(adjTop (ElimCardH κ none fun b k => c (b, k))*T.zMod3 (fun b k => c (b, k)) sl*_)]
  simp only [← funext_iff (g := fun i:Fin (2*κ) => smGtAct (fun b => c (b, fail) = 1) X i), sum4]
  by_cases hc:ElimCardH κ none fun b k => c (b, k)
  · rw [T.zMod_171 hc, mul_assoc, sum8 fun b (u:(H × G) × Y → F) => ∏ v, T.artinLSeriesFilter v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (evalEqZero2 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [MatFail.detCol, mul_sum]
  · simp only [valEqZero9 hc, zero_mul]
/-- 要求Q v' -/
def sMonMat (fl:G → Equiv.Perm H):Prop := ∀ Q:H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'
/-- 反证，将Z展开为求和 -/
lemma prodEqSum5 {Z:Type} [Fintype Z] [Nonempty H] {fl:G → Equiv.Perm H} (h:sMonMat fl) (i₀:G) (f:H → Z → sm3) :
    ∑ θ:H × G → Z, ∏ v, (adjTop (∀ p, θ (evalEqZero2 fl v p) = θ (evalEqZero2 fl v (false, i₀)))*f v (θ (evalEqZero2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y:Z) (_:H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra hNeA
  have h1: ∀ v p, θ (evalEqZero2 fl v p) = θ (v, i₀) := fun v =>
    prodIndep (left_ne_zero_of_mul fun h0 => hNeA (prod_eq_zero (mem_univ v) h0))
  have h2: ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [evalEqZero2, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩
end
end APF.DCB.FailComp
end

/- P.M16048 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val] {H G Bl mat2 L Y P ι:Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R:ℕ}
/-- 要求MatPosBits含pos及slots -/
structure MatPosBits (H G Bl mat2 L Y:Type) [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype L] [Fintype Y]
    (κ σ R:ℕ):Prop where
  pos:0 < card Bl
  slots:2*κ ≤ card Bl
  log:2*card Bl ≤ 2^σ
  bits:card (dualNum ⊕ mat2)+card (H × L)+card L+card ((H × G) × Y)+card H+1 ≤ R
/-- 取mvPE为m*(R+σ+1)*(σ+1)^2 -/
def mvPE (m R σ:ℕ):ℕ := m*(R+σ+1)*(σ+1)^2
omit [Val] in
/-- 改写得m*R+m*(σ+1)≤mvPE m R σ -/
lemma addBd567 (m R σ:ℕ):m*R+m*(σ+1) ≤ mvPE m R σ := by
  rw [mvPE, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)
variable {T:MatFail H G mat2 L Y} (hd:sm14 1 T.TotalSr2) (hvAux: ∀ v, sm14 1 (T.artinLSeriesFilter v)) (hF:MatPosBits H G Bl mat2 L Y κ σ R)
include hF
/-- 多项式估算验证sm14 -/
lemma smGt112 {c:(ι → F) → Bl → dualNum ⊕ mat2 → F} (hc: ∀ j k, CompH (c · j k)) (s:amAlg) :
    sm14 (400*mvPE (card Bl) R σ) fun x => adjTop (ElimCardH κ s (c x)) := by
  refine sm27 (smGt43 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := addBd567 (card Bl) R σ
  have := Nat.mul_le_mul_right (σ+1) (show card Bl+1 ≤ 2*card Bl by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card Bl*R)]
omit [Nonempty ι] in
/-- 由单调性验证sm14 -/
lemma smGtOut2 {K:Type} [Fintype K] (hK:card K ≤ R) {act:(ι → F) → Bl → F} {val:(ι → F) → Bl → K → F}
    {out:(ι → F) → Fin (2*κ) → K → F} (ha: ∀ j, CompH (act · j)) (h1: ∀ j k, CompH (val · j k))
    (h2: ∀ j k, CompH (out · j k)):sm14 (200000*mvPE (card Bl) R σ) fun x =>
      adjTop (∀ i:Fin (2*κ), out x i = smGtAct (act x · = 1) (val x) i) := by
  have := hF.slots
  refine sm27 (actMat2 ι Bl K σ (2*κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10^5*(2*card Bl)*(R+σ+1)*(σ+1)^2 := by gcongr; omega
    _ = _ := by rw [mvPE]; ring
include hd in
set_option maxHeartbeats 900000 in
omit [Nonempty ι] in
/-- 由单调性验证sm14 -/
lemma smGtZMod {c:(ι → F) → Bl → dualNum ⊕ mat2 → F} {sl:(ι → F) → Fin (2*κ) → H × L → F} (hc: ∀ j k, CompH (c · j k))
    (hs: ∀ j k, CompH (sl · j k)):sm14 (200003*mvPE (card Bl) R σ) fun x => T.zMod3 (c x) (sl x) := by
  have hb := hF.bits
  have w: ∀ t, CompH fun x:ι ⊕ Bl × H × L → F => x (.inr t) := fun t => CompH.exHt _
  refine (smCard (ι := ι) (B := Bl × H × L) ((smGt3
    (smGt fun q:Bl × H × L => smGt2 ((hc q.1 fail).suppAlg Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (smGtOut2 hF (K := H × L) (by omega) (fun j => (hc j fail).suppAlg Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).suppAlg Sum.inl)).mul (smGtProd fun b:Bl => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))).mono ?_ ?_
  · rintro (k | k); exacts [(hc b k).suppAlg Sum.inl, w _]
  · have := addBd567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega
  · intro a
    unfold MatFail.zMod3
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Sum.elim_inl,Sum.elim_inr]
include hd in
/-- 整数运算验证sm14 -/
lemma smGt39 (e:MatSrc κ H Bl mat2 L P) {Θ:(ι → F) → P → F} (hΘ: ∀ p, CompH (Θ · p)) :
    sm14 (card P+200403*mvPE (card Bl) R σ) fun x => T.pNeDeg e (Θ x) :=
  sm27 ((smGt fun p:P => smGt2 (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((smGt112 hF (fun _ _ => hΘ _) none).mul (smGtZMod hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)
include hvAux in
omit [Fintype P] in
omit [Nonempty ι] in
/-- 整数运算验证sm14 -/
lemma smCard5 (e:MatSrc κ H Bl mat2 L P) (v:H) {Θ:(ι → F) → P → F} {x:(ι → F) → Bl → L → F}
    {w:(ι → F) → Bl → (Bool × G) × Y → F} (hΘ: ∀ p, CompH (Θ · p)) (hx: ∀ b l, CompH (x · b l))
    (hw: ∀ b l, CompH (w · b l)):sm14 (200001*mvPE (card Bl) R σ) fun a => T.exMvIdeal e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine sm27 ((smGtOut2 hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (smGtProd fun b:Bl => (hvAux v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := addBd567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    omega
set_option maxHeartbeats 900000 in
omit hF in
include hd hvAux in
omit [Fintype mat2] [Fintype L] [Nonempty ι] in
/-- 由单调性验证sm14 -/
lemma smGtSum9 (fl:G → Equiv.Perm H) {c:(ι → F) → dualNum ⊕ mat2 → F} {x:(ι → F) → H × L → F} (hc: ∀ k, CompH (c · k))
    (hx: ∀ k, CompH (x · k)):sm14 (card ((H × G) × Y)+(1+card H*1)) fun a => ∑ u, T.detCol fl (c a) (x a) u := by
  refine (smCard (ι := ι) (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (smGtProd fun v:H => (hvAux v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (evalEqZero2 fl v p.1, p.2)))) ?_))).mono le_rfl ?_
  · rintro (k | k); exacts [(hc k).suppAlg Sum.inl, (hx k).suppAlg Sum.inl]
  · rintro (k | k | k); exacts [(hc k).suppAlg Sum.inl, (hx _).suppAlg Sum.inl, CompH.exHt _]
  · intro a
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [MatFail.detCol,Sum.elim_inl,Sum.elim_inr]
include hd hvAux in
/-- 由单调性验证sm14 -/
lemma smGtInlGt (fl:G → Equiv.Perm H) (s:amAlg) {X:(ι → F) → Bl → H × L → F} (hX: ∀ b k, CompH (X · b k)) :
    sm14 (402*mvPE (card Bl) R σ) fun a => T.inlGt fl κ s (X a) := by
  have hb := hF.bits
  have w: ∀ t, CompH fun x:ι ⊕ Bl × (dualNum ⊕ mat2) → F => x (.inr t) := fun t => CompH.exHt _
  refine (smCard (B := Bl × (dualNum ⊕ mat2)) ((smGt112 hF (fun j k => w (j, k)) s).mul
    (smGtProd fun b:Bl => smGtSum9 hd hvAux fl (fun k => w (b, k)) fun k => (hX b k).suppAlg Sum.inl))).mono ?_ fun a => ?_
  · have := addBd567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (dualNum ⊕ mat2) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show card ((H × G) × Y)+(1+card H*1) ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega
  · rw [MatFail.inlGt, ← sum10]; rfl
end
end APF.DCB.FailComp
end

/- P.M47381 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {H G Bl mat2 L Y X:Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype L] [Fintype Y]
  {J z lo hi κ:ℕ}
/-- 要求存在A满足所列等式 -/
def LogH (Y:Type) [Fintype Y] (fl:G → Equiv.Perm H) (toX:(H × L → F) → X) (t:X → ℤ):Prop :=
  ∃ A:H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u:(H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (evalEqZero2 fl v p.1, p.2)):ℤ)
omit [Fintype L] in
/-- 用absurd推出LogH -/
lemma mvPEqGt {Λ:Type} {M:ℕ} {i2A:DecidableEq H} {i3A:Fintype (H × G)}
    {i4A:DecidableEq (H × G)} {fl:G → Equiv.Perm H} {t:(H → Λ) → ℤ}
    (h: @SignTypeH H (H × G) _ i2A i3A i4A (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM:card Y = M) (hasAt:(L → F) → Λ):LogH Y fl (fun y v => hasAt fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let mvP12:(Y → F) ≃ Fin (2^M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (hasAt x) fun p => mvP12 fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => mvP12)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg mvP12 (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha:a = v
  · simp [evalEqZero2, ha]
  · cases b
    · exact absurd hb ha
    · have:fl i a = v := hb
      subst this
      simp [evalEqZero2, ha]
/-- 由单调性，将mono化为积 -/
lemma mono6 (j:ℕ) (s:SignType) (a:ℤ):mono j (s, a) = ((s:ℤ):sm3)*mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
/-- 将mono值化为(s:ℤ):sm3 -/
lemma monoEqSm3 (j:ℕ) (s:SignType):mono j (s, 0) = ((s:ℤ):sm3) := by
  rw [mono6]; simp [mono, ← AddMonoidAlgebra.one_def]
/-- 按条件分段定义mulEqSMon -/
def mulEqSMon (p:Prop):SignType := if p then 1 else 0
/-- 推出mono j (mulEqSMon p,0)=adjTop p -/
lemma mono10 (j:ℕ) (p:Prop):mono j (mulEqSMon p, 0) = adjTop p := by
  by_cases h:p <;> simp [monoEqSm3, mulEqSMon, h]
/-- 分类得Q (Function.extend f g e b) -/
lemma extendA {α β γ:Type} (Q:γ → Prop) {f:α → β} {g:α → γ} {e:β → γ} (hg: ∀ a, Q (g a))
    (he: ∀ b, Q (e b)) (b:β):Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]
variable (B:InrD X J z) (lo hi) (I:X → Prop) (toX:(H × L → F) → X) (nm:BsA J z ↪ (mat2 → F)) (v₀:H)
  (A:Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)
/-- 按条件分段定义signType5 -/
def signType5 (u:(dualNum ⊕ mat2) ⊕ H × L → F):SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encardLeB nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (mulEqSMon (I (toX fun p => u (.inr p))), 0) fun d => B.signType lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
/-- 通过extend构造signType7 -/
def signType7 (v:H) (u:(dualNum ⊕ mat2) ⊕ L ⊕ (Bool × G) × Y → F):SignType × ℤ :=
  Function.extend (encardLeB nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (mulEqSMon (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)
omit [Fintype H] [Fintype mat2] [Fintype L] in
/-- 分类时用D控制绝对值 -/
lemma signTypeLe2 {D:ℕ} (h1:lo ≤ D) (h2:hi+z ≤ D) (u): |(signType5 lo hi B I toX nm u).2| ≤ D := by
  rw [signType5]
  split_ifs
  · refine extendA (fun p:SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [InrD.signType, abs_le] <;> omega
  · simp
omit [Fintype H] [Fintype G] [Fintype mat2] [Fintype L] [Fintype Y] in
/-- 分类时用D控制绝对值 -/
lemma signTypeLe {D:ℕ} (h: ∀ j, |B.h j| ≤ D) (v u): |(signType7 B nm v₀ A v u).2| ≤ D := by
  refine extendA (fun p:SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp
/-- 由u和u构造valA6 -/
def valA6 (j:ℕ):MatFail H G mat2 L Y where
  TotalSr2 u := mono j (signType5 lo hi B I toX nm u)
  artinLSeriesFilter v u := mono j (signType7 B nm v₀ A v u)
  good c y h := by simp [signType5, h, monoEqSm3]
variable (fl:G → Equiv.Perm H) (hA: ∀ j y, B.t j (toX y) =
    ∑ u:(H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (evalEqZero2 fl v p.1, p.2)):ℤ))
include hA in
omit [Fintype L] in
omit [Fintype mat2] in
/-- 逐项，把基数和化为B.term -/
lemma toXEqTerm (j:ℕ) (st:BsA J z) (y:H × L → F) :
    ∑ u, (valA6 lo hi B I toX nm v₀ A j).detCol fl (encardLeB nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [MatFail.detCol, valA6, signType5, signType7, Sum.elim_inl, Sum.elim_inr, (encardBd nm).extend_apply, inlIff3, ← mul_sum]
  rcases st with a | o
  · have: ¬ maxIdealMem (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, monoEqSm3, Sum.elim_inl, InrD.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono6 _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ hvAux => by simp [hvAux, monoEqSm3]) (by simp)]
    simp
  · have:maxIdealMem (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono10, prodId]
    have key: ∀ u:(H × G) × Y → F, (∀ v (p:(Bool × G) × Y), u (evalEqZero2 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum19 (p := True) (by simp) (by simp), one4, mul_one]
    rcases o with _ | d
    exacts [mono10 _ _, rfl]
omit [Fintype mat2] [Fintype L] in
/-- 由单调性证求和为零 -/
lemma toXEqZero (j:ℕ) {c:dualNum ⊕ mat2 → F} (hc: ¬ ∃ st, encardLeB nm st = c) (y:H × L → F) :
    ∑ u, (valA6 lo hi B I toX nm v₀ A j).detCol fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [valA6, signType7, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]
include hA in
omit [Fintype L] in
/-- 把inlGt化为B.matNeAbs -/
lemma toXE (j:ℕ) (s:amAlg) (x:Bl → H × L → F) :
    (valA6 lo hi B I toX nm v₀ A j).inlGt fl κ s x = B.matNeAbs lo hi j κ I (fun b => toX (x b)) s := by
  rw [MatFail.inlGt, mat349 nm s (fun b c => ∑ u, (valA6 lo hi B I toX nm v₀ A j).detCol fl c (x b) u)
    fun b c hc => toXEqZero lo hi B I toX nm v₀ A fl j hc _]
  simp only [toXEqTerm lo hi B I toX nm v₀ A fl hA, InrD.matNeAbs]
end
end APF.DCB.FailComp
end

/- P.M10703 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo
end APF.ResGeo
open APF
open APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
section Exact
variable {L:Type*} [CRL L]
omit [Arithmetic.Reg.srA] in
/-- 用Real.exp (-t)控制幂 -/
private theorem APF.ResGeo.powLeExp6 {t σ a:ℝ} (ht:2 ≤ t) (ha:0 < a) (hσ:0 ≤ σ) (h:10 * √t*σ ≤ a) :
    (2 * ⌈t⌉₊ * σ^2/a^2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk:(⌈t⌉₊ : ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq:100*t*σ^2 ≤ a^2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10:ℝ)^2 = 100 by norm_num] at this
  have ratio:2 * ⌈t⌉₊ * σ^2/a^2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1:ℝ)/25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ^2/a^2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
/-- 双向比较证最终满足积条件 -/
theorem Arithmetic.Reg.distBd23 (c:ℕ)
    (hAddLeAr:4*c+1 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {L:Type} [CRL L] (x:L2F L) (a:ℝ≥0), IntgFac x →
    (a:ℝ) ≤ s.lam^c → 10 * √(Arithmetic.Reg.sumEv s)*radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.logLeAr,
    Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.lamBd 1 (4*c) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.antitoneBd] with s hLog9 ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  clear hAddLeAr
  have hAlgNeZero:0 < s.lam := by linarith
  have hJ0Aux:0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root:0 < 10 * √(Arithmetic.Reg.sumEv s) := by positivity
    have zero:x = 0 := iffEqZeroDist.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range:StepH x (0:ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a)^2 ≤ a^2*(2 * ⌈(Arithmetic.Reg.sumEv s)⌉₊ * radius x^2/a^2) ^ ⌈(Arithmetic.Reg.sumEv s)⌉₊ :=
        hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam^c)^2*Real.exp (-(Arithmetic.Reg.sumEv s)) := by
        gcongr
        exact powLeExp6 ht pos (valNN x) hσ
    _ ≤ (s.lam^c)^2*s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJ0Aux ((Real.log_le_iff_le_exp hJ0Aux).1 hLog9)) (sq_nonneg _)
    _ ≤ (s.lam^c)^2*(s.lam^(4*c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c^2 := by rw [Sc.tiA, inv_pow]; field
end Exact
end
end
end
end

/- P.M49599 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section onePoint_38
open APF.ResGeo RMA
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 用RMA.cPair控制和式 -/
theorem distLeMat3 (_hM:M.mass = 1) (N N':Finset (OnePoint K)) (hd:Disjoint N N') (h3:3 ≤ N'.card)
    (a r q:OnePoint K → OneFil M) (_h0: ∀ v, (a v).mom1 = 0 ∧ (r v).mom1 = 0 ∧ (q v).mom1 = 0) (ξ:ℝ≥0)
    (hξ:(N'.card:ℝ)-2 ≤ ξ) (s:OnePoint K) :
    ∑ v ∈ N, (RMA.radius (frobLim p N' q s)^2/ξ-dist (a v) (ξ⁻¹ • frobLim p N' q v)*RMA.radius (frobLim p N' q s) +
        ∑ t ∈ N', RMA.cPair (q t) (r v)) -
      RMA.radius (frobLim p N' q s)*(∑ t ∈ N', RMA.radius (q t)-RMA.radius (frobLim p N' q s)) ≤
    RMA.cPair (frobLim p N (fun v => (APF.RMA.box (a v) (r v))) s) (frobLim p N' q s) := by
  have hg := sm52 p N' q
  have hh := sm52 p N fun v => (APF.RMA.box (a v) (r v))
  have h3Aux:(3:ℝ) ≤ N'.card := by exact_mod_cast h3
  have hValueNeZero_17:ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := BinFm.monEnd.matBd5 (sm34 p N' q) (sm34 p N fun v => (APF.RMA.box (a v) (r v))) s
  rw [smId2, smId2] at h₂
  have comm: ∀ {X:Type} [MetricSpace X] [RMA X] (x y:X), RMA.cPair x y = RMA.cPair y x := fun x y => by
    unfold RMA.cPair; rw [dist_comm]; ring
  have self: ∀ x:MonotoneZero p M, RMA.cPair x x = RMA.radius x^2 := fun x => by unfold RMA.cPair; simp
  rw [← smId7]
  have torsionPoints:(sm34 p N' q).rHEqSupp ≤ RMA.radius (sm34 p N' q)*(∑ t ∈ N', RMA.radius (q t)-RMA.radius (sm34 p N' q)) := by
    have e := hg.eq
    have: ∑ t ∈ N', BinFm.monEnd.intSubr t (q t) (sm34 p N' q) ≤ ∑ t ∈ N', RMA.radius (sm34 p N' q)*RMA.radius (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := BinFm.monEnd.subLeDist (sm34 p N' q) t (q t) 0
        rw [BinFm.monEnd.valEqZero29] at this
        unfold RMA.radius at *
        linarith
    unfold BinFm.monEnd.TotalTop at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have hvAux: ∀ v ∈ N, RMA.radius (sm34 p N' q)^2/ξ-dist (a v) (ξ⁻¹ • frobLim p N' q v)*RMA.radius (sm34 p N' q) +
      ∑ t ∈ N', RMA.cPair (q t) (r v) ≤ BinFm.monEnd.intSubr v (APF.RMA.box (a v) (r v)) (sm34 p N' q) := fun v hvAux => by
    have c₁ := matBd19 p N' q (by omega) (Finset.disjoint_left.1 hd hvAux) ξ hξ hValueNeZero_17 (sm34 p N' q)
    have c₂ := BinFm.monEnd.subLeDist (sm34 p N' q) v (ξ⁻¹ • frobLim p N' q v) (a v)
    have c₃ := BinFm.monEnd.addBd8 (sm34 p N' q) v (a v) (r v)
    have c₄ := hg.le (BinFm.monEnd.coeffEqSupp _ (r v)) (by unfold BinFm.monEnd.MatEnd; rw [BinFm.monEnd.matEqZero9]; simp)
    rw [BinFm.monEnd.mat49] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum hvAux
  unfold BinFm.monEnd.TotalTop at h₁
  rw [comm (frobLim p N _ s)]
  linarith
end onePoint_38
end APF.Ultralimits
end

/- P.M79590 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Weight
variable {φ S:Type} [CommRing S] (u:φ → ℕ)
/-- 推出ExpCard u (p+q) y -/
private theorem memUnionMvP {p q:MvPolynomial φ S} {y:ℕ} (hp:ExpCard u p y) (hq:ExpCard u q y) :
    ExpCard u (p+q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]
/-- 改写得ExpCard u (p*q) (y+y') -/
private theorem memAddMvPolynomialP78 {p q:MvPolynomial φ S} {y y':ℕ} (hp:ExpCard u p y) (hq:ExpCard u q y') :
    ExpCard u (p*q) (y+y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)
/-- 导数理想中有ExpCard u p y' -/
private theorem ar204 {p:MvPolynomial φ S} {y y':ℕ} (hp:ExpCard u p y) (h:y ≤ y') :
    ExpCard u p y' :=
  fun b hb => (hp b hb).trans h
/-- 化简验证ExpCard -/
private theorem mvP384 (c:S):ExpCard u (C c:MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp
/-- 对n归纳得ExpCard u (p^n) (n*y) -/
private theorem mvPolynomialSuccP78 {p:MvPolynomial φ S} {y:ℕ} (hp:ExpCard u p y) (n:ℕ) :
    ExpCard u (p^n) (n*y) := by
  induction n with
  | zero => simpa using mvP384 u (1:S)
  | succ n ih => simpa [pow_succ, add_mul] using memAddMvPolynomialP78 u ih hp
/-- 按定义验证ExpCard -/
private theorem mvP389 (v:φ):ExpCard u (X v:MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX:(X v:MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 对s归纳证求和保持ExpCard -/
private theorem sumApply {ι:Type} (s:Finset ι) (p:ι → MvPolynomial φ S) {y:ℕ}
    (hp: ∀ i ∈ s, ExpCard u (p i) y):ExpCard u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionMvP u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))
/-- 推出ExpCard u (q^a-X v^a) (a*u v-1) -/
private theorem hwHq (v:φ) (hvAux:0 < u v) {q:MvPolynomial φ S}
    (hq:ExpCard u (q-X v) (u v-1)) (a:ℕ):ExpCard u (q^a-X v^a) (a*u v-1) := by
  obtain ⟨w', hw'⟩: ∃ w', u v = w'+1 := ⟨u v-1, by omega⟩
  have hq':q = (q-X v)+X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine sumApply u _ _ fun m hm => ?_
  have hm:m+1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩: ∃ k, a = m+1+k := ⟨a-(m+1), by omega⟩
  have h1 := memAddMvPolynomialP78 u (memAddMvPolynomialP78 u (mvPolynomialSuccP78 u hq (m+1)) (mvPolynomialSuccP78 u (mvP389 u v) (m+1+k-(m+1))))
    (by simpa using mvP384 u ((m+1+k).choose (m+1):S))
  refine ar204 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith
end Weight
section Abstract
variable {R A:Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
/-- 归纳时用并控制幂 -/
private theorem powBoundInProof_291P78 (T:Submodule R A) (F:ℕ → Submodule R A) (g:ℕ) (hg:0 < g)
    (hmul: ∀ y y', F y*F y' ≤ F (y+y')) (hmono: ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT: ∀ n, T^n ≤ F (n*g)) (n:ℕ) :
    (T ⊔ F (g-1))^(n+1) ≤ T^(n+1) ⊔ F ((n+1)*g-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn:(n+1+1)*g = (n+1)*g+g := by rw [add_mul, one_mul]
    have hExp3:T ≤ F g := by simpa using hT 1
    have hgn:g ≤ (n+1)*g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1:p*t ∈ T^(n+1+1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2:p*c ∈ F ((n+1+1)*g-1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have e3A:q*t ∈ F ((n+1+1)*g-1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hExp3 ht)))
    have e4:q*c ∈ F ((n+1+1)*g-1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p+q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right e3A))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right e4))
end Abstract
section Ring
variable {K L φ:Type} [Field K] [Field L] [Algebra K L]
/-- 以映射复合构造mvPPoly17 -/
private def mvPPoly17 (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp mvP1027
/-- 通过eval₂AlgHom构造polyMvP40 -/
private def polyMvP40 (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (mvPPoly17 mvP1027) (C Polynomial.X) fun _ => Commute.all _ _
/-- 以映射复合构造mvPPoly15 -/
private def mvPPoly15 (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((mvPPoly17 mvP1027).restrictScalars K).toLinearMap
/-- 取所给向量张成的子模 -/
private def smMvP15 (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U:Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (mvPPoly15 mvP1027):Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
variable (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
/-- 按定义，把mvPPoly17化为映射 -/
private theorem mvP239 (q:MvPolynomial φ L):mvPPoly17 mvP1027 q = MvPolynomial.map Polynomial.C (mvP1027 q) := rfl
/-- 把polyMvP40化为mvPPoly17 -/
private theorem poly78 (q:MvPolynomial φ L):polyMvP40 mvP1027 (Polynomial.C q) = mvPPoly17 mvP1027 q := by
  simp [polyMvP40]
/-- 将polyMvP40化为积 -/
private theorem poly56 (q:MvPolynomial φ L) :
    polyMvP40 mvP1027 (Polynomial.monomial 1 q) = C Polynomial.X*mvPPoly17 mvP1027 q := by
  simp [polyMvP40, mul_comm]
/-- 积属于smMvP15 mvP1027 U -/
private theorem polyMem9 {U:Submodule K (MvPolynomial φ L)} {q:MvPolynomial φ L} (hq:q ∈ U) :
    C Polynomial.X*mvPPoly17 mvP1027 q ∈ smMvP15 mvP1027 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩
/-- 改写得(smMvP15 mvP1027 U).FG -/
private theorem smTower {U:Submodule K (MvPolynomial φ L)} (hU:U.FG):(smMvP15 mvP1027 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (mvPPoly15 mvP1027)
  refine ⟨S, ?_⟩
  rw [smMvP15, ← hS, Submodule.span_span_of_tower K]
variable (w:φ → ℕ) (g:ℕ)
/-- 选取y满足归属条件 -/
private theorem polyMem3 {U:Submodule K (MvPolynomial φ L)}
    (hU:Ideal.span (U:Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X:MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ smMvP9 w g (smMvP15 mvP1027 U) y := by
  classical
  have hbound: ∀ q:MvPolynomial φ (MvPolynomial φ L), ∃ y, ExpCard w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J:Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X*mvPPoly17 mvP1027 q ∈ smMvP9 w g (smMvP15 mvP1027 U) y}, add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y+y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (mBdLe _ _ _ (Nat.le_add_right _ _) hy)
          (mBdLe _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (mvP1027 c)
        refine ⟨y'+y, ?_⟩
        have e:C Polynomial.X*mvPPoly17 mvP1027 (c • q) = mvPPoly17 mvP1027 c*(C Polynomial.X*mvPPoly17 mvP1027 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact mulLeAdd15 _ _ _ _ _ (Submodule.mul_mem_mul (mvPMem18 _ _ _ hy') hy) }
  have hLe_75:Ideal.span (U:Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, zBd3 _ _ _ (polyMem9 mvP1027 hq)⟩
  obtain ⟨y, hy⟩:(1:MvPolynomial φ L) ∈ J := hLe_75 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩
end Ring
section Relation
variable {K L φ:Type} [Field K] [Field L] [Algebra K L]
  (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w:φ → ℕ) (g:ℕ)
  {U:Submodule K (MvPolynomial φ L)} (a:φ → ℕ)
/-- 环化简，将polyMvP40化为和 -/
private theorem polyEqMvP5 (v:φ):polyMvP40 mvP1027 (Polynomial.C (X v^a v)) =
    X v^a v+MvPolynomial.map Polynomial.C (mvP1027 (X v)^a v-X v^a v) := by
  rw [poly78, mvP239]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring
/-- 用逆像控制submPoly -/
private theorem smLeRestrict (prodMulDistribHprod: ∀ v, a v*w v = g) (hlead: ∀ v, ExpCard w (mvP1027 (X v)-X v) (w v-1)) :
    submPoly U a ≤ ((smMvP9 w g (smMvP15 mvP1027 U) g).restrictScalars K).comap ((polyMvP40 mvP1027).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [poly78, mvP239, map_pow]
    refine mvPMem18 _ _ _ ?_
    have hw:ExpCard w (mvP1027 (X v)) (w v) := by
      have := memUnionMvP w (ar204 _ (hlead v) (Nat.sub_le _ _)) (mvP389 w v)
      simpa using this
    have := mvPolynomialSuccP78 w hw (a v)
    rwa [prodMulDistribHprod v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [poly56]
    exact zBd3 _ _ _ (polyMem9 mvP1027 hx)
/-- 归纳时用逆像控制幂 -/
private theorem smLeScalars (prodMulDistribHprod: ∀ v, a v*w v = g) (hlead: ∀ v, ExpCard w (mvP1027 (X v)-X v) (w v-1))
    (n:ℕ):Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^n ≤
      ((smMvP9 w g (smMvP15 mvP1027 U) (n*g)).restrictScalars L).comap (polyMvP40 mvP1027).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using mvPMem18 w g (smMvP15 mvP1027 U) (mvP384 w (1:MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy':polyMvP40 mvP1027 y ∈ smMvP9 w g (smMvP15 mvP1027 U) g :=
      (Submodule.span_le (p := ((smMvP9 w g (smMvP15 mvP1027 U) g).restrictScalars L).comap (polyMvP40 mvP1027).toLinearMap)).2
        (fun z hz => by
          have := smLeRestrict mvP1027 w g a prodMulDistribHprod hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact mulLeAdd15 _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')
end Relation
section Power
variable {K L φ:Type} [Field K] [Field L] [Algebra K L]
  (mvP1027:MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w:φ → ℕ) (g:ℕ)
  {U:Submodule K (MvPolynomial φ L)} (a:φ → ℕ)
/-- 整数运算传递ExpCard条件 -/
private theorem posNeZeroZero (hg:0 < g) (prodMulDistribHprod: ∀ v, a v*w v = g)
    (hlead: ∀ v, ExpCard w (mvP1027 (X v)-X v) (w v-1)) (v:φ) :
    ExpCard w (mvP1027 (X v)^a v-X v^a v) (g-1) := by
  have hw:0 < w v := Nat.pos_of_ne_zero fun h => by have := prodMulDistribHprod v; rw [h, mul_zero] at this; omega
  have := hwHq w v hw (hlead v) (a v)
  rwa [prodMulDistribHprod v] at this
/-- 用逆像控制幂 -/
private theorem smLeScalars2 (hg:0 < g) (prodMulDistribHprod: ∀ v, a v*w v = g)
    (hlead: ∀ v, ExpCard w (mvP1027 (X v)-X v) (w v-1)) (f₀:MvPolynomial φ L) (h:φ → MvPolynomial φ L) (s:ℕ)
    (hs:Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^(s+1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v))) *
        Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^s ⊔
      ⨆ j ≤ s, Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^j)
    (I:Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0:C Polynomial.X*mvPPoly17 mvP1027 f₀ ∈ I)
    (poly118: ∀ v, X v^a v+C Polynomial.X*mvPPoly17 mvP1027 (h v) ∈ I) :
    Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^(s+1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ smMvP9 w g (smMvP15 mvP1027 U) ((s+1)*g-1)).restrictScalars L).comap
        (polyMvP40 mvP1027).toLinearMap := by
  have hV:Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ smMvP9 w g (smMvP15 mvP1027 U) (g-1)).restrictScalars L).comap (polyMvP40 mvP1027).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [poly56]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, polyEqMvP5, poly56]
      rw [show X v^a v+MvPolynomial.map Polynomial.C (mvP1027 (X v)^a v-X v^a v) +
          C Polynomial.X*mvPPoly17 mvP1027 (h v) = (X v^a v+C Polynomial.X*mvPPoly17 mvP1027 (h v)) +
          MvPolynomial.map Polynomial.C (mvP1027 (X v)^a v-X v^a v) by ring]
      exact Submodule.add_mem_sup (poly118 v)
        (mvPMem18 _ _ _ (posNeZeroZero mvP1027 w g a hg prodMulDistribHprod hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := smLeScalars mvP1027 w g a prodMulDistribHprod hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hie⟩ := Submodule.mem_sup.1 hx'
    rw [← hie, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine mBdLe _ _ _ ?_ (mulLeAdd15 _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := smLeScalars mvP1027 w g a prodMulDistribHprod hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (mBdLe _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega
/-- 用并控制幂 -/
private theorem smLeScalars3 (hg:0 < g) (prodMulDistribHprod: ∀ v, a v*w v = g)
    (hlead: ∀ v, ExpCard w (mvP1027 (X v)-X v) (w v-1)) (f₀:MvPolynomial φ L) (h:φ → MvPolynomial φ L) (s:ℕ)
    (hs:Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^(s+1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v))) *
        Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^s ⊔
      ⨆ j ≤ s, Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^j)
    (I:Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0:C Polynomial.X*mvPPoly17 mvP1027 f₀ ∈ I)
    (poly118: ∀ v, X v^a v+C Polynomial.X*mvPPoly17 mvP1027 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ smMvP15 mvP1027 U)^(s+1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ smMvP9 w g (smMvP15 mvP1027 U) ((s+1)*g-1) := by
  let T:Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))).map (polyMvP40 mvP1027).toLinearMap:Set _)
  have hIsDedekindDomainIff: ∀ y ∈ Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L))), polyMvP40 mvP1027 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hMax: ∀ n, T^n ≤ smMvP9 w g (smMvP15 mvP1027 U) (n*g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact smLeScalars mvP1027 w g a prodMulDistribHprod hlead n hy
  have cofNorm:Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ smMvP15 mvP1027 U ≤
      T ⊔ smMvP9 w g (smMvP15 mvP1027 U) (g-1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY:(X v^a v:MvPolynomial φ (Polynomial (MvPolynomial φ L))) = polyMvP40 mvP1027 (Polynomial.C (X v^a v)) -
          MvPolynomial.map Polynomial.C (mvP1027 (X v)^a v-X v^a v) := by
        rw [polyEqMvP5]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hIsDedekindDomainIff _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (mvPMem18 _ _ _ (posNeZeroZero mvP1027 w g a hg prodMulDistribHprod hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e:mvPPoly15 (K := K) mvP1027 q = polyMvP40 mvP1027 (Polynomial.monomial 1 q) := by
        rw [poly56]; rfl
      rw [e]
      exact hIsDedekindDomainIff _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have coefficientNormMvPolynomial:T^(s+1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ smMvP9 w g (smMvP15 mvP1027 U) ((s+1)*g-1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact smLeScalars2 mvP1027 w g a hg prodMulDistribHprod hlead f₀ h s hs I hI0 poly118 hy
  calc _ ≤ (T ⊔ smMvP9 w g (smMvP15 mvP1027 U) (g-1))^(s+1) := pow_le_pow_left' cofNorm _
    _ ≤ T^(s+1) ⊔ smMvP9 w g (smMvP15 mvP1027 U) ((s+1)*g-1) :=
      powBoundInProof_291P78 T _ g hg (mulLeAdd15 _ _ _) (mBdLe _ _ _) hMax s
    _ ≤ _ := sup_le coefficientNormMvPolynomial le_sup_right
end Power
/-- 构造InfMvP7所需见证 -/
theorem hnormHcomapEq:Ar50 := by
  intro hDepPos_3 hnorm σ φ K _ _ _ _ w f τ U a γ g hcomapEq
  classical
  have hg:0 < g := lt_of_le_of_lt (Nat.zero_le _) hcomapEq.lt
  have ha: ∀ v, a v ≠ 0 := fun v h => by have := hcomapEq.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := mvPLeSm (K := K) (L := FractionCarrier f K) hDepPos_3 hnorm
    (U.map (mvP215 f).toLinearMap) (hcomapEq.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hHLeExp using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hHLeExp
  have hlift: ∀ Q, mvPPoly9 f (mvPPoly4 τ Q) = C Polynomial.X*mvPPoly17 (mvP316 f τ) (mvP215 f Q) := by
    intro Q
    rw [mvP239, mvP90 f τ hcomapEq.shift.base]
    simp only [mvPPoly9, mvPPoly4, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (mvP215 f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (mvP215 f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead: ∀ v, ExpCard (w ∘ f) (mvP316 f τ (X v)-X v) ((w ∘ f) v-1) := by
    intro v β hβ
    have h1:mvP316 f τ (X v)-X v = MvPolynomial.map (mvP215 f (K := K)).toRingHom (τ (X (f v))-X v) := by
      simp [mvP316, map_sub]
    rw [h1] at hβ
    have := hcomapEq.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hspanA:Ideal.span ((U.map (mvP215 f).toLinearMap:Submodule K (MvPolynomial φ (FractionCarrier f K))) :
      Set (MvPolynomial φ (FractionCarrier f K))) = ⊤ := by
    obtain ⟨R, hR, hR0Aux, hRs⟩ := hcomapEq.relBd6
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnitMvP f hR0Aux hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G:Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (mvPPoly4 τ f₀) (Set.range fun v => X v^a v+mvPPoly4 τ (h v))
  have hI0:C Polynomial.X*mvPPoly17 (mvP316 f τ) (mvP215 f f₀) ∈ Ideal.span (mvPPoly9 f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have poly118: ∀ v, X v^a v+C Polynomial.X*mvPPoly17 (mvP316 f τ) (h₁ v) ∈ Ideal.span (mvPPoly9 f '' G) := by
    intro v
    rw [← hHLeExp v, ← hlift]
    have e:mvPPoly9 f (X v^a v+mvPPoly4 τ (h v)) = X v^a v+mvPPoly9 f (mvPPoly4 τ (h v)) := by
      simp [mvPPoly9]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := monicI (w ∘ f) g _ a s _ hg hcomapEq.box
    (smTower (mvP316 f τ) (hcomapEq.fg.map _))
    (smLeScalars3 (mvP316 f τ) (w ∘ f) g a hg hcomapEq.box hlead _ h₁ s hs _ hI0 poly118)
    (polyMem3 (mvP316 f τ) (w ∘ f) g hspanA)
  obtain ⟨M, hM0Aux, hMs, hMI⟩ := leadingCoeffNe f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hM0Aux, hMs, hMI⟩
end Arithmetic.WittVan
end
end

/- P.M85688 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 以b+2为首项构造saGt -/
abbrev Val.saGt (r b D:ℕ):Val := ⟨b+2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (fldNorm (fun k:Fin b => v k.succ.succ):ℤ)-D)⟩
/-- 由szLeSelfPow推得valSubalgGt -/
theorem valSubalgGt {V:Val} {T s α r b D:ℕ} {ι I:Type} {Φ:I → (zMod T → ι → F) → sm3} (hV:V.SrLam D 0 r)
    (h1:card V.mat55*2^V.a ≤ 2^b) (h2:2*D < 2^b) (h: @StarCastGtH V _ _ _ s α Φ) :
    @StarCastGtH (Val.saGt r b D) _ _ _ (10^5*(s+2^b)*(b+1)^3) α Φ := by
  have zXY:(Val.saGt r b D).ProdSort2 V ((Val.saGt.{0} (r+1) b D).φ (0:Fin (r+1))) (consNat b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩:Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => signEqP h2 ((hV t).2.2 v)⟩
  exact StarCastGtH.szLeSelfPow zXY h1 (Fintype.card_fin _) h
/-- 选取j满足SmVal -/
private lemma inrEqAlg {r b D:ℕ} (h4:D ≤ 2^b) (f: @MatOver (Val.saGt (r+1) b D)) :
    ∃ (j:Fin (r+1)) (sg:(Fin 3 ⊕ Fin (b+2) → F) → SignType) (nb:(Fin 3 ⊕ Fin (b+2) → F) → Fin (b+1) → F),
      SmVal 1 (fun x => (sg x:sm3)) ∧
      (∀ k, SmVal 1 fun x:(Fin 3 ⊕ Fin (b+2)) ⊕ Unit → F => adjTop (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, fldNorm (nb x) ≤ 2^b) ∧ ∀ x, @MatOver.ev (Val.saGt (r+1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j:ℕ) ((fldNorm (nb x):ℤ)-D)) (sg x:ℤ) := by
  let _ := Val.aevalEqZero_2
  let R := Fin 3 ⊕ Fin (b+2)
  have hD:fldNorm (valLeOne (b+1) D) = D := kId (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => valLeOne (b+1) D, ?_,
      fun k => smGt2 (ι := R ⊕ Unit) (CompH.exHt (.inr ())) (CompH.const 0) (CompH.const 0)
        fun o _ _ => o = valLeOne (b+1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine sm40 (sm14.val (CompH.exHt (.inl 0)) (CompH.exHt (.inl 1)) (CompH.exHt (.inl 2))
        fun p q o => (s ![p, q, o]:sm3)) fun x => ?_
      exact congrArg (fun v => (s v:sm3)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [MatOver.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg:F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num:(R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then mvPId6 (b+1) (num x) k else valLeOne (b+1) D k,
      sm14.val (CompH.exHt _) (CompH.exHt _) (CompH.exHt _) fun g p q => (sg g p q:sm3),
      fun k => smGt2 (ι := R ⊕ Unit) (CompH.exHt (.inr ())) (CompH.exHt (.inl (.inl 0)))
        (constGt (a := fun x => num fun t => x (.inl t)) (fun i => (CompH.exHt _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else valLeOne (b+1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg:γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(sumEqSubsetEq b.le_succ _).trans_le (powLt _).le, hD.trans_le h4]
    · by_cases hg:γ (x (.inl 0)) = 1 <;> simp only [MatOver.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => mvPId6 (b+1) (num x) k) = mvPId6 (b+1) (num x) from rfl, sumEqSubsetEq b.le_succ]; rfl
      · rw [show (fun k => valLeOne (b+1) D k) = valLeOne (b+1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl
/-- 使Ψ i x:ℚ与乘2^H 0的积相等 -/
theorem valEqFinsupp {T s α r b D w h₀:ℕ} {H:ℕ → ℕ} {ι I:Type} {Φ:I → (zMod T → ι → F) → sm3} (hr:1 ≤ r)
    (h0:H 0 = h₀*2^T+1) (h1:H (r-1) = H 0) (h2: ∀ j, H j < 2^w) (h3:(s+1)*2^(b+T)+D < 2^w)
    (h4:D ≤ 2^b) (h: @StarCastGtH (Val.saGt r b D) _ _ _ s α Φ) :
    ∃ Ψ:I → (zMod T → ι → F) → ℤ, @StarCastGtH Val.aevalEqZero_2 _ _ _
      (10^5*(s*(b+1)+r*(T+r+1)*(w+r+1)+h₀)) (α+T) (fun i x => (Ψ i x:sm3)) ∧
      ∀ i x, (Ψ i x:ℚ) = 2^H 0*comapBd H r (normEqCastGt (Finsupp.single 0 (H 0))*Φ i x) := by
  let _ := Val.aevalEqZero_2
  obtain ⟨r, rfl⟩: ∃ r', r = r'+1 := ⟨r-1, by omega⟩
  choose j sg nb c1 c2 c3A ofNatH using inrEqAlg (r := r) h4
  have hw:0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm:2^T*(s*2^b) < 2^w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2^b*2^T)]
  obtain ⟨Ψ, k1A, k2A⟩ := NormSpace2.valEqFinsupp2 (r := r) (V := Val.saGt (r+1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, c3A⟩ ofNatH h
  refine ⟨Ψ, k1A.mono ?_ le_rfl fun _ _ => rfl, k2A⟩
  have a1:s*(b+1+1) ≤ 3*(s*(b+1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2:(r+1)*(T+r+5)*(w+1) ≤ 3*((r+1)*(T+(r+1)+1)*(w+(r+1)+1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega
end
end APF.DCB
end

/- P.M83770 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
namespace IntPushTh
variable {Q:Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ:ℕ} {ε e b:ℝ} {L:Fin 3 → (curveSubm → Q) → ℚ}
  {Y₁ Y₂:TendstoSum m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁:(∀ v, Y₁ v) → ℚ} {T₂:(∀ v, Y₂ v) → ℚ}
/-- 用和定义hkjA -/
noncomputable def hkjA (ε:ℝ) (m q ϱ:ℕ):ℝ := 8*m*(ϱ-1)+10*ε*m*ϱ+8 * √2*ϱ*q
/-- 转换数域得0≤hkjA ε m q ϱ -/
theorem valNonneg106 (hε:0 ≤ ε) (hLamBd3:1 ≤ ϱ):0 ≤ hkjA ε m q ϱ := by
  have:(0:ℝ) ≤ ϱ-1 := sub_nonneg.2 (by exact_mod_cast hLamBd3)
  unfold hkjA
  positivity
/-- 用和控制F.val -/
def BelowA (ε:ℝ) (q:ℕ) (L:Fin 3 → (curveSubm → Q) → ℚ) (T₁:(∀ v, Y₁ v) → ℚ) (T₂:(∀ v, Y₂ v) → ℚ):Prop :=
  ∀ h k:ℕ, 0 < h → ∀ (p:generatorsH (2*m*h) k) (F:TensVal (TendstoSum m)),
    F.val (labT (pushTop q (elimEqMat L p.1.1)) id) ≤
      rangeIffComap p/(2*m*h:ℕ)*F.val (labT T₁ id)+hgaugeA ε q p*F.val (labT T₂ id)
/-- 将求和化为2*m*(h*k*j:ℕ) -/
theorem sumEqMul2 (hm:0 < m) (hh:0 < h) {ω:Fin j → generatorsH (2*m*h) (k*ϱ)}
    (hω: ∑ i, rangeIffComap (ω i) = j*k*(2*m*h)^2) :
    ∑ i, (rangeIffComap (ω i):ℝ)/(2*m*h:ℕ) = 2*m*(h*k*j:ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp
/-- 清分母，把求和化为积 -/
theorem sumEqMul7 (hh:0 < h) {ω:Fin j → generatorsH (2*m*h) (k*ϱ)}
    (hω: ∑ i, rangeIffComap (ω i) = j*k*(2*m*h)^2) :
    ∑ i, hgaugeA ε q (ω i) = hkjA ε m q ϱ*(h*k*j:ℕ) := by
  simp only [hgaugeA, hkjA, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring
/-- 用2/2^M控制和 -/
theorem numNonneg (hL:ArH L e b) (hErrBd:3^(ρ+2)*e^ρ*b^2 ≤ 1/2) {M N:ℕ} (hN:N = (ρ+2)*M) :
    1/2^M+3^N*e^(ρ*M)*b^(N-ρ*M) ≤ 2/2^M := by
  have he:0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2:N-ρ*M = 2*M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) hErrBd M
  rw [div_pow, one_pow] at this
  have h3:(2:ℝ)/2^M = 1/2^M+1/2^M := by ring
  linarith
/-- 选取r满足CardAcc -/
theorem exAtTopExp (hL:ArH L e b) (hErrBd:3^(ρ+2)*e^ρ*b^2 ≤ 1/2) (hB:BelowA ε q L T₁ T₂)
    (h₁:Integral T₁ ∧ T₁ ≠ 0) (h₂:Integral T₂ ∧ T₂ ≠ 0) (hε:0 ≤ ε) (hm:0 < m) (hh:0 < h) (k:ℕ) :
    ∃ r:ℝ, ∀ᶠ j:ℕ in atTop, ∀ α β:ℕ, (2*m*(h*k*j:ℕ)+j:ℝ) ≤ α →
      hkjA ε m q (ρ+2)*(h*k*j:ℕ)+j ≤ β → ∀ θ:ℝ,
        CardAcc θ (2/2^(j*k*(2*m*h)^2))
          (Real.exp ((3*(2*m*h:ℕ)^2*Real.log (k*(ρ+2:ℕ)+1)+1)*j))
          (Real.exp (r*(j+α+β))) (tensPow j (pushTop q (eval9 (2*m*h) (Fin (k*(ρ+2)) → Q))))
          (tensKron (tensPow α T₁) (tensPow β T₂)) := by
  obtain ⟨r, hr⟩ := sumLeExp (fun p:generatorsH (2*m*h) (k*(ρ+2)) => pushTop q (elimEqMat L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => rangeIffComap p/(2*m*h:ℕ)) (hgaugeA ε q) (fun _ => by positivity) (valNonneg125 hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j*k*(2*m*h)^2 with hM
  obtain ⟨θ₁, Z, hZImpl⟩ := exEvalInt (m := m) (h := h) (k := k*(ρ+2)) (q := q) (j := j) hL M (ρ*M) θ
  have hN:j*(k*(ρ+2))*(2*m*h)^2 = (ρ+2)*M := by rw [hM]; ring
  refine (acc3 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z hZImpl).mono (numNonneg hL hErrBd hN) ?_ le_rfl
  · obtain ⟨ω, hEq55, hω⟩ := sumEqM (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [hEq55] using hj ω α β (by rwa [sumEqMul2 hm hh hω]) (by rwa [sumEqMul7 hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (expBd56 ..) (Real.exp_pos _).le
/-- 用Real.exp (-x)控制(2:ℝ)/2^M -/
theorem powLeExp27 {x:ℝ} {M:ℕ} (hx:1 ≤ x) (hM:8*x ≤ M):(2:ℝ)/2^M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]
/-- 整数运算证n对和的封闭性 -/
theorem nLeAdd4 {w:ℕ} (hw:2 ≤ w) (n:ℕ) :
    n ≤ w*(n/w+1) ∧ w*(n/w+1) ≤ n+w ∧ 2*(n/w+1) ≤ n+2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega:0 < w)
  have h3 := Nat.mul_le_mul_right (n/w) hw
  rw [mul_add, mul_add]
  omega
/-- 用powLeExp27推出MemExp -/
theorem memUniv2 [Nonempty Q] (hL:ArH L e b) (hErrBd:3^(ρ+2)*e^ρ*b^2 ≤ 1/2)
    (hB:BelowA ε q L T₁ T₂) (h₁:Integral T₁ ∧ T₁ ≠ 0) (h₂:Integral T₂ ∧ T₂ ≠ 0) (hε:0 ≤ ε) (hm:0 < m)
    {β:ℕ} (hβ:hkjA ε m q (ρ+2)+1 ≤ β) :
    MemExp MemMaxMax.memUniv (srcStrictBd m (Fin (ρ+2) → Q) (Fin ((ρ+2)*q) → Q)) (tensKron (tensPow (2*m+1) T₁) (tensPow β T₂)) := by
  refine memUniv3 ((h₁.1.rkEqSm _).kronMapEqTr (h₂.1.rkEqSm _)) fun η hη C hC => ?_
  obtain ⟨h, hh, pderiv11⟩: ∃ h:ℕ, 0 < h ∧ 2*C ≤ h := ⟨⌈2*C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := logStrictBd (3*(2*m*h:ℕ)^2) (ρ+2) (half_pos hη)
  obtain ⟨r, hr⟩ := exAtTopExp hL hErrBd hB h₁ h₂ hε hm hh k
  have hw:2 ≤ h*k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR:0 ≤ hkjA ε m q (ρ+2) := valNonneg106 hε (by omega)
  have hj:Tendsto (fun n:ℕ => n/(h*k)+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, mulLeExp6 (|r| * (1+(2*m+1)+β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*((2*m+hkjA ε m q (ρ+2))*(h*k:ℕ)+1)),
    eventually_ge_atTop (h*k)] with n hn carrier15 exp151 hknAux θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := nLeAdd4 hw n
  generalize n/(h*k)+1 = j at hn hn₁ hn₂ hn₃
  have hn₂':((h*k*j:ℕ):ℝ) ≤ n+(h*k:ℕ) := by exact_mod_cast hn₂
  have hAdd253:(2*j:ℝ) ≤ n+2 := by exact_mod_cast hn₃
  have hm0:(0:ℝ) ≤ m := m.cast_nonneg
  have hw0:(0:ℝ) ≤ (h*k:ℕ) := Nat.cast_nonneg _
  have hn0Aux:(0:ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := exEval2 (Q := Q) (m := m) (q := q) (ϱ := ρ+2) hn₁
  have happ := hn (n*(2*m+1)) (n*β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres:MaxH (tensKron (tensPow (n*(2*m+1)) T₁) (tensPow (n*β) T₂)) (tensPow n (tensKron (tensPow (2*m+1) T₁) (tensPow β T₂))) :=
    ((ofIsomorphicEquiv T₁ n _).1.kronMapEqTr (ofIsomorphicEquiv T₂ n β).1).trans (ofIsomorphicEquiv2 _ _ n).2
  refine ((acc4 happ (fun _ => s) hs).right (hres.onePos le_rfl)).mono ?_ ?_ ?_
  ·
    have hM:4*h*n ≤ j*k*(2*m*h)^2 :=
      calc 4*h*n ≤ 4*h*(h*k*j)*m^2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM':(4*h*n:ℝ) ≤ (j*k*(2*m*h)^2:ℕ) := by exact_mod_cast hM
    have hn1:(1:ℝ) ≤ n := by exact_mod_cast (by omega:1 ≤ n)
    rw [neg_mul]
    exact powLeExp27 (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right pderiv11 hn0Aux])
  ·
    have hkj:k*j ≤ 2*n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj':(k*j:ℝ) ≤ 2*n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn:(j:ℝ) ≤ n := by exact_mod_cast (by omega:j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans carrier15)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith
end IntPushTh
end APF
end

/- P.M20778 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks IntPushTh
/-- 用和控制F.val -/
private theorem polyBd31 {Λ:Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂:Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S:(∀ v, X v) → ℚ} {T₁:(∀ v, Y₁ v) → ℚ}
    {T₂:(∀ v, Y₂ v) → ℚ} {F:TensVal Λ} (hF:F.MemUniv) (h₁:Integral T₁ ∧ T₁ ≠ 0) (h₂:Integral T₂ ∧ T₂ ≠ 0)
    {a β:ℕ} (h:MemExp MemMaxMax.memUniv S (tensKron (tensPow a T₁) (tensPow β T₂))) :
    F.val (labT S id) ≤ a*F.val (labT T₁ id)+β*F.val (labT T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (TensVal.distLeAdd.le' hF ((h₁.1.rkEqSm _).kronMapEqTr (h₂.1.rkEqSm _)) (valNeZero9 (valNeZero8 h₁.2 _) (valNeZero8 h₂.2 _)) h id).trans
    (F.mulLeMax ..)
/-- 用和控制积 -/
private theorem logLePoly4 {Q:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β:ℕ} {ε e b c:ℝ}
    {L:Fin 3 → (curveSubm → Q) → ℚ} (hL:ArH L e b) (hErrBd:3^(ρ+2)*e^ρ*b^2 ≤ 1/2)
    (hb:PolyTarget ε m q) (hm:0 < m) (hε:0 ≤ ε) (hu:Real.log 2 ≤ ε*Real.log (Fintype.card Q))
    (hβ:hkjA ε m q (ρ+2)+1 ≤ β) (F:Flat) (hF:F.MemUniv)
    (hc₁: ∀ D:(curveSubm → Q) → ℚ, (F.comapSm withLp).val (labT (framePre m D) id) ≤ F.val (labT D euclideanSingle2)+c)
    (hc₂: ∀ u:ℝ, 0 ≤ u → (F.comapSm withLp).val (labT (expLen (liouville71 m) distA3 u) id) ≤ u+c) :
    (8*m+8 * √2*q)*(ρ+2:ℕ)*Real.log (Fintype.card Q) ≤
      (2*m+1)*(F.val (labT (L 0) euclideanSingle2)+c)+β*(Real.log (Fintype.card Q)+c) := by
  obtain ⟨D, hint, hD0, hD⟩ := coeffEqMvP (L 0)
  have h₁:Integral (framePre m D) ∧ framePre m D ≠ 0 := ⟨intPre hint, framePreNeZero hm hD0⟩
  have h₂ := And.intro (intLen (E := liouville71 m) (len := distA3) (ρ := Real.log (Fintype.card Q)))
    (expNeZero (len := distA3) (ρ := Real.log (Fintype.card Q)) (injPos hm))
  have hle := memUniv2 hL hErrBd (fun h k hh => logBd92 hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have hvalAux := polyBd31 (F := F.comapSm withLp) (TensVal.distLeAdd.comapSm hF withLp) h₁ h₂ hle
  have hlowAux := logLeSm (A := Fin (ρ+2) → Q) (B := Fin ((ρ+2)*q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2*m+1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hlowAux
  push_cast at *
  linarith
/-- 选取q₀控制基数 -/
theorem cutCoordLe (K ε:ℝ) (hε:0 < ε): ∃ q₀:ℕ, ∀ (Q:Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F:Flat, F.MemUniv → ∀ (D:(curveSubm → Q) → ℚ) (Z:(curveSubm → Q) → ℤ),
      (∀ z, |(cutCoord Q z:ℝ)/2-D z-Z z| ≤ 1/(Fintype.card Q:ℝ)^6) →
      (∀ z, |(D z:ℝ)| ≤ (Fintype.card Q:ℝ)^K) →
      (4-ε)*Real.log (Fintype.card Q) ≤ F.val (labT D euclideanSingle2) := by
  set ρ := 2*(⌈K⌉₊ + 7)+1 with hρ
  set ε' := ε/(10*(ρ+2:ℕ)) with hε'
  have hε0:0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAndEventuallyGtAtTop⟩ := ((tgtLeLog hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7/ε)))).exists
  obtain ⟨c, hc⟩ := val23 hm
  set β := ⌈hkjA ε' m q (ρ+2)+1⌉₊
  have diffExp:Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2*3^(ρ+2))).and
    ((diffExp.eventually_ge_atTop (Real.log 2/ε')).and (diffExp.eventually_ge_atTop ((2*m+1+β)*c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, submoduleZMod_127, hconst⟩ := hq₀ _ hQ
  have hQ2Aux:2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have:Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD': ∀ z, |(D z:ℝ)| ≤ (Fintype.card Q:ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans hQ2Aux) (Nat.le_ceil K)
  have key := logLePoly4 (encodeCard hQ2Aux hE hD') (finsuppBd (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 submoduleZMod_127) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have hD2Aux:F.val (labT (encodeBd D Z 0) euclideanSingle2) = F.val (labT D euclideanSingle2) := F.smul two_ne_zero D euclideanSingle2
  have hTendstoGtLog:hkjA ε' m q (ρ+2) = (8*m+8 * √2*q)*(ρ+2:ℕ)-8*m+ε*m := by
    rw [hkjA, hε']
    field_simp
    ring
  have hβ:(β:ℝ) ≤ hkjA ε' m q (ρ+2)+2 :=
    (Nat.ceil_lt_add_one (add_nonneg (valNonneg106 hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu:0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [hD2Aux, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hAndEventuallyGtAtTop) hu
  rw [hTendstoGtLog] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity:(0:ℝ) < 2*m+1)
  linarith [mul_nonneg hε.le hu]
end APF
end

/- P.M66062 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
namespace Liouville
/-- 选取Λ满足dist -/
theorem distLePos {κ:ℝ} (hκ:0 < κ) :
    ∃ (Λ:Type) (_:Fintype Λ) (_:DecidableEq Λ) (pos:Λ → EuPl) (e:curveSubm → Λ) (π:EuPl → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = euclideanSingle l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, htsAux, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:EuPl) 1) hκ
  set S:Finset EuPl := ht.toFinset ∪ univ.image euclideanSingle
  let e:curveSubm → S := fun l => ⟨euclideanSingle l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have valuationAlgebraMap_5: ∀ p:EuPl, ∃ q:S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q:EuPl)‖ ≤ 1 := fun p => by
    by_cases hp: ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (htsAux hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using valuationAlgebraMap_5
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩
/-- 分类证euclideanSingle为单射 -/
theorem inj36:Function.Injective euclideanSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p:EuPl => p 0) h
  have h1 := congrArg (fun p:EuPl => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanSingle]
/-- 分情形证核对幂与128相等 -/
theorem dist130 (b c:Bool):dist (euclideanSingle (0, b)) (euclideanSingle (1, c))^2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [euclideanSingle, Real.dist_eq] <;> norm_num
variable {Λ:Type} {pos:Λ → EuPl} {e:curveSubm → Λ}
/-- 要求(p,q)≠(e (i,b),e (i,!b)) -/
def LiouvilleH (e:curveSubm → Λ) (p q:Λ):Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))
/-- 用zero_ne_one推出LiouvilleH -/
theorem injZeroNeOne (he: ∀ l, pos (e l) = euclideanSingle l) (b c:Bool):LiouvilleH e (e (0, b)) (e (1, c)) := by
  have hinj: ∀ l l', e l = e l' → l = l' := fun l l' h => inj36 (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)
/-- 用32*s控制和式 -/
theorem sumLeMul6 (he: ∀ l, pos (e l) = euclideanSingle l) (f:TensVal Λ) {s:ℝ} (hs:0 ≤ s)
    (h: ∀ p q, LiouvilleH e p q → f.d p q ≤ s*dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32*s := by
  have side: ∀ b c, f.d (e (0, b)) (e (1, c))^2 ≤ 128*s^2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.valNonneg14 ..) (h _ _ (injZeroNeOne he b c)) 2
    rwa [mul_pow, he, he, dist130, mul_comm] at h1
  have hq := f.distBd4 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.orCommEq (e (1, true)) (e (0, false)), f.orCommEq (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false))-f.d (e (1, true)) (e (1, false)))]
/-- 用基数控制f.val -/
theorem polyLeLog2 (f:TensVal Λ) (e:curveSubm → Λ) (Q:Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (labT (cutCoord Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false)))*Real.log (Fintype.card Q) := by
  have h:RatTens (cutCoord Q) (logE (fun (i:Fin 2) b => ((i, !b):curveSubm)) fun _ => Q) :=
    RatTens.sub' (fun _ x _ => x) fun _ => by simp [cutCoord, logE]
  refine (f.rkBd h e).trans_eq ?_
  rw [f.logE, sum_mul]
  rfl
/-- 选取γ满足有界条件 -/
theorem distBd133 (F:Flat) {ι:Type} (l:ι → LabTens EuPl) (hl: ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ:ℝ}
    (hκ:0 < κ) (side6: ∀ i, 4*(κ*(l i).logCard3) ≤ δ): ∃ γ > 0, ∀ (Λ:Type) (pos:Λ → EuPl) (e:curveSubm → Λ)
      (π:EuPl → Λ), (∀ l, pos (e l) = euclideanSingle l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x:LabTens EuPl) (N v:ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logCard3 ≤ N →
        (∀ G:Flat, G.MemUniv → G.IsPoslyHomog → (∀ i, G.val (l i) ≤ F.val (l i)+δ) → v ≤ G.val x) →
        ∀ f:TensVal Λ, f.MemUniv → (∀ p q, LiouvilleH e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32-γ ∨
          (∃ i, F.val (labT (l i).T (pos ∘ π ∘ (l i).y))+δ/4 ≤ f.val (labT (l i).T (π ∘ (l i).y))) ∨
          v-2*κ*N ≤ f.val (labT x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hretAux⟩ := posBd κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hvAux f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := hretAux Λ pos e he _ f hf hd h1.le
  have below: ∀ (z:LabTens EuPl) (M:ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.logCard3 ≤ M →
      G.val z ≤ f.val (labT z.T (π ∘ z.y))+2*κ*M := fun z M hz hM => by
    have hn := z.univUniv.mono hM
    have a := hle (labT z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.logBdLeAdd (x := labT z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.d_eq_dist, dist_comm]; exact (hπ _ (hz u)).1
    have c:G.val z ≤ f.val (labT z.T (π ∘ z.y))+κ*M+κ*M := b.trans (add_le_add_left a _)
    linarith
  have sg125: ∀ i, G.val (l i) ≤ F.val (l i)+δ := fun i => by
    have a:F.val (labT (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i)+κ*(l i).logCard3 :=
      F.logBdLeAdd (l i).univUniv (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.d_eq_dist]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, side6 i]
  linarith [hvAux G hG hG' sg125, below x N hx hN]
end Liouville
end APF
end

/- P.M56687 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
namespace Liouville
section
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ] {pos:Λ → EuPl} {e:curveSubm → Λ}
open Classical in
/-- 用条件集定义liouville71 -/
noncomputable def liouville71 (e:curveSubm → Λ):Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ LiouvilleH e z.1 z.2}
/-- 化简证属于liouville71的判据 -/
theorem liouvilleIff {p q:Λ}:(p, q) ∈ liouville71 e ↔ p ≠ q ∧ LiouvilleH e p q := by simp [liouville71]
/-- 化简得(liouville71 e).Nonempty -/
theorem injPos (he: ∀ l, pos (e l) = euclideanSingle l):(liouville71 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), liouvilleIff.2 ⟨fun h => ?_, injZeroNeOne he _ _⟩⟩
  simpa using inj36 ((he _).symm.trans ((congrArg pos h).trans (he _)))
/-- 用hd推出MemExp -/
theorem pushCoord (he: ∀ l, pos (e l) = euclideanSingle l) (Q:Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y:Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x:(∀ p, X p) → ℚ} {b:(∀ p, Y p) → ℚ}
    (hx:Integral x ∧ x ≠ 0) (hb:Integral b ∧ b ≠ 0) {ι:Type} {A:ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ: ∀ i, (∀ p, A i p) → ℚ) (a:ℝ) (ρ:ι → ℝ)
    (evalEqNatDegree: ∀ f:TensVal Λ, ∃ s:ℝ, 0 ≤ s ∧ (∀ z ∈ liouville71 e, f.d z.1 z.2 ≤ s*dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a*f.val (labT (ℓ i) id)+ρ i*s ≤ f.val (labT b id))
    (h: ∀ f:TensVal Λ, f.MemUniv → (∀ p q, LiouvilleH e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a*f.val (labT (ℓ i) id)+ρ i ≤ f.val (labT b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false)))*Real.log (Fintype.card Q) ≤ f.val (labT x id)+f.val (labT b id)) :
    MemExp MemMaxMax.memUniv (push e (cutCoord Q)) (tensKron x b) := by
  have:Nonempty Λ := ⟨e (0, true)⟩
  refine MemExp.expBd12 (hx.1.kronMapEqTr hb.1) (valNeZero9 hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (polyLeLog2 f e Q).trans ?_
  obtain ⟨s, hs, hd, hvalAux⟩ := evalEqNatDegree f
  have hd': ∀ p q, LiouvilleH e p q → f.d p q ≤ s*dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp:p = q
    · rw [hp, f.valEqZero35, dist_self, mul_zero]
    · exact hd (p, q) (liouvilleIff.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sumLeMul6 he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.valNonneg3 (labT x id), f.valNonneg3 (labT b id)]
  have h1 := h (f.evalIff s⁻¹ (inv_nonneg.2 hs.le)) (TensVal.distLeAdd.evalIff hf _ _)
    (fun p q hpq => by rw [TensVal.evalIffEqMul, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [TensVal.evalIffEqMul2, TensVal.evalIffEqMul2, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (hvalAux i hi)
      field_simp
  simp only [TensVal.evalIffEqMul2, TensVal.evalIffEqMul, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)
end
/-- 选取w控制2 -/
theorem logBd397 {y:ℝ} (hy:0 < y): ∃ w:ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y+1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]
/-- 选取κ控制乘4的积 -/
theorem expBd14 {ι:Type} [Fintype ι] (l:ι → LabTens EuPl) {δ κ:ℝ} (hδ:0 < δ) (hκ:0 < κ) :
    ∃ κ' > 0, 4*κ' ≤ κ ∧ ∀ i, 4*(κ'*(l i).logCard3) ≤ δ := by
  have h0: ∀ i, 0 ≤ (l i).logCard3 := fun i => (l i).univUniv.valNonneg3
  have hS:0 ≤ ∑ i, (l i).logCard3 := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ/4) (δ/(4*(∑ i, (l i).logCard3+1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ/4) (δ/(4*(∑ i, (l i).logCard3+1))))
  have h2:0 ≤ min (κ/4) (δ/(4*(∑ i, (l i).logCard3+1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith
/-- 选取Λ满足有界条件 -/
theorem intgBd5 (F:Flat) (hF:F.MemUniv) (hF':F.IsPoslyHomog) {ι:Type} [Fintype ι] [DecidableEq ι]
    (l:ι → LabTens EuPl) (hl: ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀:ι} (h₀:(l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ:ℝ} (hδ:0 < δ) (hκ:0 < κ) :
    ∃ (Λ:Type) (_:Fintype Λ) (_:DecidableEq Λ) (pos:Λ → EuPl) (e:curveSubm → Λ) (π:EuPl → Λ) (ϱ:ℕ) (B:ℝ),
      (∀ l, pos (e l) = euclideanSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ*Fintype.card Λ:ℝ) ≤ B ∧
      ∀ (x:LabTens EuPl) (N v:ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCard3 ≤ N →
        (∀ G:Flat, G.MemUniv → G.IsPoslyHomog → (∀ i, G.val (l i) ≤ F.val (l i)+δ) → v ≤ G.val x) →
        ∃ (w:ℕ) (Y:Λ → Type) (_: ∀ p, Fintype (Y p)) (b:(∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          MemExp MemMaxMax.memUniv (push e (cutCoord (Fin w))) (tensKron (tensPow ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B*N ∧ (∀ z, |(b z:ℝ)| ≤ Real.exp (B*N)) ∧
          Real.log w ≤ B*N ∧ F.val (labT b pos) ≤ 32*Real.log w-ϱ*(v-κ*N) := by
  obtain ⟨κ', hκ', hInfEqLeMaxLeft, side6⟩ := expBd14 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := distBd133 F l hl hκ' side6
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := distLePos hκ'
  have:Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => cNeAbs (l i).T
  have hq': ∀ i, (q i:ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ: ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i:ℚ) • (l i).T)
  have hℓ: ∀ (f:TensVal Λ) i, f.val (labT (ℓ i) id) = f.val (labT (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have hPow40:ℓ i₀ ≠ 0 := pushNeZero (smul_ne_zero (hq' i₀) h₀) _
  have hPoly23: ∀ f:TensVal Λ, f.val (labT (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.const _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, hcat⟩ := polyBd16 (A := fun i _ => ∀ v, (l i).X v) (E := liouville71 e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.comapSm pos) (injPos he)
    (fun z hz => dist_pos.2 (hpos.ne (liouvilleIff.1 hz).1)) (fun z _ => by rw [TensVal.comapSm4, F.d_eq_dist])
    (fun i => (hint i).push _) hPow40
  obtain ⟨ϱ, hLamBd3⟩ := exists_nat_gt (2*c/κ)
  have hValueNonneg_43:(0:ℝ) < ϱ := lt_of_le_of_lt (by positivity) hLamBd3
  rw [div_lt_iff₀ hκ] at hLamBd3
  set M := ∑ i, (F.comapSm pos).val (labT (ℓ i) id)
  have hM: ∀ i, (F.comapSm pos).val (labT (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.comapSm pos).val (labT (ℓ i) id)) (fun i _ => TensVal.valNonneg3 _ _) (mem_univ i)
  have hM0Aux:0 ≤ M := (TensVal.valNonneg3 _ _).trans (hM i₀)
  set α := 4*ϱ/δ+1 with hα
  have hα0:0 < α := by positivity
  set t := ϱ/γ+ϱ+α*M with ht
  have ht0Aux:0 < t := by positivity
  have hB₁:(0:ℝ) ≤ ϱ*Fintype.card Λ := by positivity
  have hB₂:0 ≤ c*(32*(t+1)+α+1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ*Fintype.card Λ+(t+1)+c*(32*(t+1)+α+1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 hValueNonneg_43, by linarith,
    fun x N v hx hx0 hy hN hxNAux hvAux => ?_⟩
  have inlInr:0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := logBd397 (mul_pos ht0Aux inlInr)
  have hMulEqMulLeMulOfNonnegLeft_4:0 ≤ 2*κ'*N := by positivity
  have hNMem:v ≤ N := by
    have := F.mulBd29 (x.univUniv.mono hxNAux) 0 zero_le_one fun u => by simpa [F.d_eq_dist] using hy u
    linarith [hvAux F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, isUnitSF, hu⟩: ∃ u, 0 ≤ u ∧ v-2*κ'*N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v-2*κ'*N ≤ r → u ≤ r :=
    ⟨max 0 (v-2*κ'*N), le_max_left .., le_max_right .., max_le inlInr.le (by linarith), fun _ => max_le⟩
  have hMulEqGcongr:ϱ*u ≤ ϱ*N := by gcongr
  have hMul368:0 ≤ ϱ*u := by positivity
  set a := ⌈4*ϱ/δ*N⌉₊
  have ha₁:ϱ*N ≤ a*(δ/4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4*ϱ/δ*N)) (by positivity:0 ≤ δ/4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂:a ≤ α*N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have hLogEqBy_36:ϱ*N ≤ γ*Real.log w := by
    have h1:ϱ/γ*N ≤ t*N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le hM0Aux]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ: ∀ i, a*(F.comapSm pos).val (labT (ℓ i) id) ≤ 32*Real.log w-ϱ*u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (TensVal.valNonneg3 _ _) (by positivity)
    have h2:0 ≤ ϱ/γ*N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, hb0Aux, hY, hbz, model49, evalEqNatDegree⟩ := hcat a _ hΓ
  have hsize:c*(32*Real.log w-ϱ*u+a+1) ≤
      (ϱ*Fintype.card Λ+(t+1)+c*(32*(t+1)+α+1))*N := by
    have h1:c*(32*Real.log w-ϱ*u+a+1) ≤ c*((32*(t+1)+α+1)*N) := by
      gcongr
      linarith
    have h2:0 ≤ (ϱ*Fintype.card Λ+(t+1))*N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have:Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine pushCoord he _ ⟨(hx.push _).rkEqSm _, valNeZero8 (pushNeZero hx0 _) _⟩ ⟨hb, hb0Aux⟩ ℓ a _ evalEqNatDegree
      fun f hf hd hfb => ?_
    have hx':0 ≤ f.val (labT x.T (π ∘ x.y)) := f.valNonneg3 _
    have hPoly61:0 ≤ ϱ*f.val (labT x.T (π ∘ x.y)) := by positivity
    have diffExp := Real.log_natCast_nonneg w
    have hMulLeNonnegRight42 := mul_le_mul_of_nonneg_right (sumLeMul6 (s := 1) he f zero_le_one (by simpa using hd)) diffExp
    have hgauge := hfb i₀ hPow40
    rw [hPoly23, hPoly23] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy hxNAux hvAux f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h diffExp]
    ·
      have h':(F.comapSm pos).val (labT (ℓ i) id)+δ/4 ≤ f.val (labT (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi:ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, TensVal.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) hValueNonneg_43.le]
  · have:0 ≤ (ϱ*Fintype.card Λ+c*(32*(t+1)+α+1))*N := by positivity
    linarith
  · have h1:ϱ*κ ≤ ϱ*κ*N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv hValueNonneg_43.le
    have h3 := mul_le_mul_of_nonneg_left hInfEqLeMaxLeft (by positivity:0 ≤ ϱ*N)
    have h4:F.val (labT b pos) ≤ 32*Real.log w-ϱ*u+c := model49
    linarith
end Liouville
end APF
end

/- P.M59938 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ] {X Y:Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
/-- 要求频繁满足积条件 -/
def TensVal.AtTopExp {P:Type} (F:TensVal P) (x:(∀ v, X v) → ℚ) (y:Λ → P) (s H c:ℝ):Prop :=
  ∃ᶠ l:ℕ in atTop, ∀ θ:ℝ, ∃ (D:(∀ v, Fin l → X v) → ℚ) (Z:(∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ*tensPow l x z-D z-Z z| ≤ Real.exp (-c*l)) ∧ (∀ z, |(D z:ℝ)| ≤ Real.exp (H*l)) ∧
      F.val (labT D y) ≤ s*l
/-- 逐点，把tensPow化为cutCoord -/
private theorem cutCoord4 (Q:Type) [DecidableEq Q] (l:ℕ):tensPow l (cutCoord Q) = cutCoord (Fin l → Q) := by
  funext z
  simp only [tensPow, cutCoord, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl
/-- 选取q₀控制基数 -/
private theorem cutLeS (K ε:ℝ) (hε:0 < ε): ∃ q₀:ℕ, ∀ (Q:Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F:Flat, F.MemUniv → ∀ s:ℝ,
      F.SuccH (cutCoord Q) euclideanSingle (1/2) (1/(Fintype.card Q:ℝ)^6) ((Fintype.card Q:ℝ)^K) s →
      8*((4-ε)*Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := cutCoordLe K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, hmodAux⟩ := F.exFlatSm (fun p => !₂[0, -3]+(8:ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos:(fun p:EuPl => !₂[0, -3]+(8:ℝ) • p) ∘ euclideanSingle2 = euclideanSingle := funext fun l => by
    ext i
    by_cases hi:i = l.1 <;> cases hl:l.2 <;> simp [euclideanSingle2, euclideanSingle, hi, hl]
  have hvalAux := hG (labT D euclideanSingle2)
  rw [TensVal.comapSm14, hpos] at hvalAux
  have := hq₀ Q hQ G (hmodAux _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith
/-- 由单调性传递F.SuccH条件 -/
private theorem cutPos (F:Flat) (pos:Λ → EuPl) (e:curveSubm → Λ) {Q:Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x:(∀ v, X v) → ℚ} {b:(∀ v, Y v) → ℚ} (hb:Integral b) {B s H c η acc:ℝ} {l J:ℕ}
    (hX: ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY: ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb': ∀ z, |(b z:ℝ)| ≤ Real.exp B) (hη:0 ≤ η) (hJA:(J:ℝ) ≤ Real.exp (η*l))
    (h:SignCard (1/2) acc J (tensPow l (push e (cutCoord Q))) (tensPow l (tensKron x b)))
    (ha: ∀ θ, F.SuccH (tensPow l x) pos θ (Real.exp (-c*l)) (Real.exp (H*l)) (s*l)) :
    F.SuccH (cutCoord (Fin l → Q)) (pos ∘ e) (1/2) (acc+Real.exp ((η+3*B-c)*l))
      (Real.exp ((η+3*B+H)*l)) ((s+F.val (labT b pos)+F.g pos*η)*l) := by
  have hcard := IntAcc.expBd50 hX hY l
  have diffExp:Real.log J ≤ η*l := by
    rcases J.eq_zero_or_pos with rfl | hJ0Aux
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 hJ0Aux)).2 hJA
  have hValueNonneg_35: ∀ a:ℝ, J*(Fintype.card (∀ v, Fin l → X v × Y v)*(Real.exp (a*l)*Real.exp B^l)) ≤
      Real.exp ((η+3*B+a)*l) := fun a => by
    calc _ ≤ Real.exp (η*l)*(Real.exp (2*B*l)*(Real.exp (a*l)*Real.exp B^l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := TensVal.SuccH.accCard2 h fun θ => (ha θ).ofIsomorphicEquiv2 hb hb'
  have h2 := h1.midFldGt (S := push e (cutCoord (Fin l → Q))) (fun _ w i setoidA => w setoidA i) fun z => by
    rw [← cutCoord4]
    rfl
  refine (h2.fillPush e fun _ _ => Classical.arbitrary Q).mono ?_ (hValueNonneg_35 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (hValueNonneg_35 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left diffExp (F.valNonneg17 pos)]
/-- 用和控制基数 -/
theorem Flat.subst (F:Flat) (hF:F.MemUniv) (pos:Λ → EuPl) (e:curveSubm → Λ) (he: ∀ l, pos (e l) = euclideanSingle l)
    {Q:Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x:(∀ v, X v) → ℚ} {b:(∀ v, Y v) → ℚ}
    (hb:Integral b) (h:MemExp MemMaxMax.memUniv (push e (cutCoord Q)) (tensKron x b)) {B s H c:ℝ}
    (hX: ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY: ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb': ∀ z, |(b z:ℝ)| ≤ Real.exp B) (hQ:Real.log (Fintype.card Q) ≤ B) (hc:10*B ≤ c)
    (ha:F.AtTopExp x pos s H c):32*Real.log (Fintype.card Q) ≤ s+F.val (labT b pos) := by
  have hQ2Aux:(2:ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have hLog3:0 < Real.log 2 := Real.log_pos one_lt_two
  have hu:Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos hQ2Aux
  have hg := F.valNonneg17 pos
  have key: ∀ η, 0 < η → η ≤ Real.log 2/2 →
      8*((4-η)*Real.log (Fintype.card Q)) ≤ s+F.val (labT b pos)+F.g pos*η := fun η hη existsCongr => by
    obtain ⟨q₀, hq₀⟩ := cutLeS (|η+3*B+H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, hl2Aux, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7*B+1)))))).exists
    obtain ⟨J, hJA, hrel⟩ := hn₀ (7*B+1) (by linarith) l hln (1/2)
    have hLogEqLogNonneg:(2:ℝ) ≤ l := by exact_mod_cast hl2Aux
    have hcard:(Fintype.card (Fin l → Q):ℝ) = Real.exp (Real.log (Fintype.card Q)*l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have valuationAlgebraMap_5 := cutPos F pos e hb hX hY hb' hη.le hJA hrel hl
    rw [show pos ∘ e = euclideanSingle from funext he] at valuationAlgebraMap_5
    have hmainA := hq₀ (Fin l → Q) ?_ F hF _ (valuationAlgebraMap_5.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at hmainA
      refine le_of_mul_le_mul_right ?_ (by positivity:(0:ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have hExpBd9: ∀ a:ℝ, a ≤ η-7*B → Real.exp (a*l) ≤ 1/(Fintype.card (Fin l → Q):ℝ)^6/2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1:(a+6*Real.log (Fintype.card Q))*l ≤ -(Real.log 2/2)*l := by gcongr; linarith
        nlinarith
      linarith [hExpBd9 (-(7*B+1)) (by linarith), hExpBd9 (η+3*B-c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hLog3, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA:0 < 8*Real.log (Fintype.card Q)+F.g pos := by linarith
  have h1 := key (min (Real.log 2/2) (ε/(8*Real.log (Fintype.card Q)+F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2/2) (ε/(8*Real.log (Fintype.card Q)+F.g pos)))
  linarith
/-- 最终有A≤ε*m -/
private theorem aLeMul (A:ℝ) {ε:ℝ} (hε:0 < ε): ∀ᶠ m:ℕ in atTop, A ≤ ε*m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A
/-- 构造F.AtTopExp所需见证 -/
theorem Flat.HasSAdicApproxs.max46 {F:Flat} {x:LabTens EuPl} {S:Finset ℕ} {s H c:ℝ}
    (h:F.HasSAdicApproxs x S s H c) (hx:Integral x.T) (hS: ∀ p ∈ S, p.Prime) {ε:ℝ} (hε:0 < ε) :
    F.AtTopExp x.T x.y (max s 0+ε) (H+ε) c := by
  refine (Frequently.and_eventually h ((aLeMul (Real.log #S) hε).and
    (aLeMul (F.g x.y*Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, hprodA⟩, hS1, hS2⟩ θ
  have hs0:0 ≤ max s 0*m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := TensVal.SuccH.log74 (F := F.toTensVal) (y := x.y) (δ := Real.exp (-c*m)) S (q := fun p => p^b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' hNeA => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hNeA) (hx.rkEqSm m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0:w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using hprodA z
/-- 由单调性传递F.AtTopExp条件 -/
theorem TensVal.AtTopExp.restrictA {P:Type} {F:TensVal P} {x:(∀ v, X v) → ℚ} {y:Λ → P} {s H c:ℝ}
    (h:F.AtTopExp x y s H c) (A: ∀ v, Finset (X v)) :
    F.AtTopExp (fun z: ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => TensVal.SuccH.midFldGt (hl θ) (fun _ w i => w i) fun _ => rfl
/-- 推出F.AtTopExp x y' (s+r*N) H c -/
theorem TensVal.AtTopExp.move {P:Type} {F:TensVal P} {x:(∀ v, X v) → ℚ} {y:Λ → P} {s H c N r:ℝ}
    (h:F.AtTopExp x y s H c) (hN: ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y':Λ → P) (hr:0 ≤ r)
    (hy: ∀ v, F.d (y v) (y' v) ≤ r):F.AtTopExp x y' (s+r*N) H c :=
  Frequently.mono h fun l hl θ =>
    (TensVal.SuccH.move (hl θ) (IntAcc.mulBd100 hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))
/-- 由单调性传递F.AtTopExp条件 -/
theorem TensVal.AtTopExp.push {P Λ':Type} [Fintype Λ'] [DecidableEq Λ'] {F:TensVal P} {x:(∀ v, X v) → ℚ}
    (f:Λ → Λ') {y:Λ' → P} {s H c:ℝ} (h:F.AtTopExp x (y ∘ f) s H c) :
    F.AtTopExp (APF.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => TensVal.SuccH.zXY f (hl θ) (fun v w i => w i v) fun _ => rfl
/-- 由单调性传递F.AtTopExp条件 -/
theorem TensVal.AtTopExp.rkEqSm {P:Type} {F:TensVal P} {x:(∀ v, X v) → ℚ} (hx:Integral x) {y:Λ → P} {s H c:ℝ}
    (h:F.AtTopExp x y s H c) {ϱ:ℕ} (hLamBd3:0 < ϱ) {ε:ℝ} (hε:0 < ε) :
    F.AtTopExp (APF.tensPow ϱ x) y (ϱ*s+ε) (ϱ*H+ε) (ϱ*c-ε) := by
  obtain ⟨A, hA, hxA⟩ := IntAcc.expNonneg3 x
  set K := ϱ*(|s| + |H| + |c| + A+F.val (labT x y)) with hK
  obtain ⟨L₀, hnGe⟩ := eventually_atTop.1 (aLeMul K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, valuationAlgebraMap_5⟩ := frequently_atTop.1 h (max L L₀*ϱ)
  obtain ⟨l, r, hr, hMLeR_2⟩: ∃ l r, r ≤ ϱ ∧ m+r = l*ϱ :=
    ⟨m/ϱ+1, ϱ-m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m hLamBd3
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl:max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro hMLeR_2)) hLamBd3
  have hKLeL := hnGe l (le_of_max_le_right hl)
  have hm':(m:ℝ) = l*ϱ-r := eq_sub_of_add_eq (by exact_mod_cast hMLeR_2)
  have hF := F.valNonneg3 (labT x y)
  have hNormLeK:r*(|s| + |H| + |c| + A+F.val (labT x y)) ≤ K := by
    rw [hK]
    gcongr
  have hpad: ∀ a:ℝ, a ≤ |s| + |H| + |c| + A+F.val (labT x y) → r*a ≤ ε*l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (hNormLeK.trans hKLeL)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (TensVal.SuccH.mvPId6 (valuationAlgebraMap_5 θ) hx hxA hMLeR_2).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (c+A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (-H+A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [hpad (-s+F.val (labT x y)) (by linarith [neg_le_abs s])]
end APF
end

/- P.M59042 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
/-- 用条件集定义flat8 -/
def flat8:Set Flat := {G | G.MemUniv ∧ G.IsPoslyHomog}
/-- 选取Λ满足有界条件 -/
theorem intgBd3 (F:Flat) (hF:F ∈ flat8) (L:List (LabTens EuPl)) (δ κ:ℝ) (hL: ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ:0 < δ) (hκ:0 < κ) :
    ∃ (Λ:Type) (_:Fintype Λ) (_:DecidableEq Λ) (pos:Λ → EuPl) (e:curveSubm → Λ) (π:EuPl → Λ) (ϱ:ℕ) (B:ℝ),
      (∀ l, pos (e l) = euclideanSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ*Fintype.card Λ:ℝ) ≤ B ∧
      ∀ (x:LabTens EuPl) (N v:ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCard3 ≤ N →
        (∀ G ∈ flat8, (∀ l ∈ L, G.val l ≤ F.val l+δ) → v ≤ G.val x) →
        ∃ (w:ℕ) (Y:Λ → Type) (_: ∀ p, Fintype (Y p)) (b:(∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          MemExp MemMaxMax.memUniv (push e (cutCoord (Fin w))) (tensKron (tensPow ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B*N ∧ (∀ z, |(b z:ℝ)| ≤ Real.exp (B*N)) ∧
          Real.log w ≤ B*N ∧ F.val (labT b pos) ≤ 32*Real.log w-ϱ*(v-κ*N) := by
  let one:LabTens EuPl := labT (fun _:Unit → Unit => (1:ℚ)) fun _ => 0
  have honeA:one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem: ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball: ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have:Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hLamBd3, hB, h⟩ := Liouville.intgBd5 F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) honeA hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, hLamBd3, hB, fun x N v hx h0 hy hN hn hvAux =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => hvAux G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i
/-- 选取C控制v-κ*N -/
theorem mulLeS (F:Flat) (hF:F ∈ flat8) (L:List (LabTens EuPl)) (δ κ:ℝ)
    (hL: ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ:0 < δ) (hκ:0 < κ): ∃ C:ℝ, ∀ (x:LabTens EuPl) (N v s H:ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCard3 ≤ N →
      (∀ G ∈ flat8, (∀ l ∈ L, G.val l ≤ F.val l+δ) → v ≤ G.val x) →
      F.AtTopExp x.T x.y s H (C*N) → v-κ*N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hLamBd3, hB, H1⟩ := intgBd3 F hF L δ (κ/3) hL hδ (by positivity)
  refine ⟨10*B+1, fun x N v s H hx h0 hy hN hn hvAux ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', hvalAux⟩ := H1 x N v hx h0 hy hN hn hvAux
  have hValueNonneg_57:(1:ℝ) ≤ ϱ := by exact_mod_cast hLamBd3
  have hB0:0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ/3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.d_eq_dist]; exact hπ _ (hy u)
  have hε:0 < min (κ/3) 1 := by positivity
  have a2 := (TensVal.AtTopExp.push (π ∘ x.y) (y := pos) a1).rkEqSm (hx.push _) hLamBd3 hε
  have : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX: ∑ _p:Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B*N := by
    have hNeA: ∀ u, (Fintype.card (x.X u):ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1:Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ*x.logCard3 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => hNeA u, LabTens.logCard3]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ:ℝ)]
    exact mul_le_mul hB hn x.univUniv.valNonneg3 hB0
  have hc:10*(B*N) ≤ ϱ*((10*B+1)*N)-min (κ/3) 1 := by
    have h1:0 ≤ (10*B+1)*N := by positivity
    nlinarith [min_le_right (κ/3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2:min (κ/3) 1 ≤ ϱ*(κ/3*N) := by
    have h3:κ/3*1 ≤ κ/3*N := by gcongr
    nlinarith [min_le_left (κ/3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hValueNonneg_57)
  linarith
/-- 由logCard3推得flatH -/
theorem Flat2.flatH (h:FlatUniv):Nonempty LiouvilleCertificate := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.idealE6
  have hK:IsClosed flat8 := (clFlat _).inter clFlat2
  obtain ⟨F, hF, hminAux⟩ := gEqF hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨flat8, hK, fun _ hG => hG.2, F, hF, hminAux, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := mulLeS F hF L δ (κ/2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS hvAux ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := LabTens.SuppLE.algClosLePow (T := x.T) (y := x.y) hn
  have := hC (labT (fun z: ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.rkBd.lamNeZero h0) hy hN
    (by simpa [LabTens.logCard3] using hA) (fun G hG hl => (hvAux G hG hl).trans_eq (G.congr hE x.y))
    ((ha.max46 hx hS (half_pos hκ)).restrictA A)
  nlinarith
end APF
end

/- P.M54835 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 要求Disjoint2要求存在见证 -/
def Disjoint2:Prop := ∀ {τ:Type} [Fintype τ] (I:Finset MAI) (w:τ → ℝ),
  ∃ (V:τ → sm63) (I':Finset MAI), Disjoint I I' ∧ DependsMes2 V w I'
/-- 要求求和保持LocMes4 -/
def DisjointDepends:Prop := ∀ {σ τ:Type} [Fintype σ] [Fintype τ] (Z:σ → sm63)
  (z:σ → ℝ) (π π':ℝ) (V Y:τ → sm63) (w N:τ → ℝ) (I I':Finset MAI),
  DependsMes2 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I:Set MAI)) →
  (∀ α, DependsOn (Z α) (I:Set MAI)) → LocMes4 Z z π → (∀ β, 0 ≤ N β) →
  eventProb (fun ω => ∃ β, N β < |(Y β ω:ℝ)|) ≤ π' →
  LocMes4 (Sum.elim Z fun β ω => V β ω+Y β ω) (Sum.elim z w)
    (π+π' + ∑ β, 2*N β/Real.exp (w β))
open Classical in
/-- 分类，把映射化为Measure.pi -/
private theorem mes28 {τ:Type} [Fintype τ] {w:τ → ℝ}
    {E:MSS → ∀ β, ArHeights6.box (w β)} (hE:ResGeo.LocU E) :
    prodMes.map (fun ω β => (E ω β:ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm:Measurable fun ω β => (E ω β:ℤ) := msA (hE.1.comp fun x β => (x β:ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx: ∀ β, x β ∈ ArHeights6.box (w β)
  · have e:(fun ω β => (E ω β:ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h:prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e:(fun ω β => (E ω β:ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
open Classical in
/-- 选取函数V满足DependsMes2 -/
theorem disjointH:Disjoint2 := by
  intro τ _ I w
  have:Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  exact ⟨fun β ω => (E ω β:ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β:ArHeights6.box (w β)):ℤ)) (hDepPos_3 h),
    mes28 hE⟩
/-- 用指数控制fderivEqAdd -/
private theorem mesLeExp8 {α τ:Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ:Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N:τ → ℝ)
    (hN: ∀ β, 0 ≤ N β) :
    fderivEqAdd (((Measure.pi fun β => mes4 (w β)).prod μ).map fun c => (c.1+c.2.2, c.2))
             ((Measure.pi fun β => mes4 (w β)).prod μ) ≤
      (∑ β, 2*N β/Real.exp (w β))+μ.real {v | ∃ β, N β < |(v.2 β:ℝ)|} := by
  refine prodLeReal (Measure.pi fun β => mes4 (w β)) (Measure.pi fun β => mes4 (w β)) μ
    (fun v x => x+v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvAux => ?_
  have e:(Measure.pi fun β => mes4 (w β)).map (fun x => x+v.2) =
      Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x:ℤ) => x+v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans
    (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => hvAux ⟨β, h⟩
/-- 逐点证求和保持LocMes4 -/
theorem smRkH:DisjointDepends := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  set IsIntegralSubgroupCondition:MSS → σ → ℤ := fun ω α => Z α ω
  set PosDefCondition:MSS → τ → ℤ := fun ω β => Y β ω
  set FinrankCondition:MSS → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => mes4 (w β)
  set μ := prodMes.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)
  have der3:DependsOn IsIntegralSubgroupCondition (I:Set MAI) := fun _ _ h => funext fun α => hZImpl α h
  have detLaw:DependsOn PosDefCondition (I:Set MAI) := fun _ _ h => funext fun β => hY β h
  have mvP44:DependsOn FinrankCondition (I':Set MAI) := fun _ _ h => funext fun β => hV.1 β h
  have dA:DependsOn (fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)) (I:Set MAI) := fun _ _ h =>
    Prod.ext (der3 h) (detLaw h)
  have submoduleSubfield_3:Loc fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω) := ⟨I, dA⟩
  have hind:prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))) = P.prod μ := by
    rw [(indepFunA (ResGeo.indepA mvP44 dA hd.symm)).map_prod_eq_prod_map_map
      (msA ⟨I', mvP44⟩).aemeasurable (msA submoduleSubfield_3).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResGeo.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1+c.2
  set g:(τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h:(σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have hMs11:Measurable fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)) :=
    msA (ResGeo.Loc.evalEqZero ⟨I', mvP44⟩ submoduleSubfield_3)
  have e1:mes12 (Sum.elim Z fun β ω => V β ω+Y β ω) =
      ((P.prod μ).map fun c => (c.1+c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete hMs11,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp hMs11)]
    unfold mes12
    congr 1
    funext ω i
    cases i <;> rfl
  have e2:(P.prod μ).map g = ((prodMes.map IsIntegralSubgroupCondition).prod P).map h := by
    have hMem_26:prodMes.map IsIntegralSubgroupCondition = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (msA submoduleSubfield_3)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [hMem_26, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e3A:Measure.pi (fun i => mes4 (Sum.elim z w i)) =
      ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCondition) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  have hRkLtLog:μ.real {v | ∃ β, N β < |(v.2 β:ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (msA submoduleSubfield_3) MeasurableSet.of_discrete]
    exact hUnivGtGood
  rw [e1, e3A]
  calc _ ≤ _ := addBd17 _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2*N β/Real.exp (w β)+μ.real {v | ∃ β, N β < |(v.2 β:ℝ)|})+π := by
      refine add_le_add ((ciSupLeApplyLe _ _ g).trans (mesLeExp8 μ w N hN)) ?_
      rw [e2]
      exact (ciSupLeApplyLe _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith
end ExpBd
end
end

/- P.M19771 -/
section
open Finset Filter Topology
namespace APF
/-- 核验张量赋值中的Nonempty -/
theorem DyadicBd.nonempCertificate (h:DyadicBd):Nonempty LiouvilleCertificate :=
  Flat2.flatH h.maxUniv.finsuppEqAdd
end APF
end

/- P.M37296 -/
section
open Finset Filter Topology
namespace APF
namespace ForTranscendental
open DCB GridNetworks
/-- 用F.val控制基数 -/
private theorem logLePoly {P:Type} (F:TensVal P) {κ:ℕ} {Q:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y:mvMat κ → P) {l:ℝ} (hy: ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2*κ*(l*Real.log (Fintype.card Q)) ≤ F.val (labT (eval9 κ Q) y) := by
  have h:MaxH (logE (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2):mvMat κ)) fun _ => Q) (eval9 κ Q) :=
    MaxH.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [logE, eval9]
  refine le_trans (le_of_eq ?_) (F.rkBd h.rkBd y)
  simp [F.logE, hy]
/-- 多项式估算验证False -/
private theorem notPosArithmetic (u c : ℝ) (hu : 300 ≤ u) (hc : 10*c ≤ u)
    (h : 2*100*(100*(u*Real.log 2)) ≤ 12000*(u+c)) : False := by
  nlinarith only [hu, hc, h, Real.log_two_gt_d9]
/-- 以乘β的积约束G.val -/
private theorem notPosUpper {Λ V : Type} [Fintype Λ] [DecidableEq Λ] [Fintype V] [DecidableEq V]
    {X : V → Type} {Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {β : ℕ} (hm : V → Λ) (G : TensVal Λ) (hG : G.distLeAdd memConst)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (hT : Integral T) (hne : T ≠ 0)
    (hle : MemExp memConst (push hm S) (tensPow β T)) :
    G.val (labT S hm) ≤ β*G.val (labT T id) := by
  have hv := TensVal.distLeAdd.le' hG (hT.rkEqSm β) (valNeZero8 hne β) hle id
  exact (G.push' hm S id).symm.le.trans (hv.trans (G.pow T id β).le)
set_option maxHeartbeats 750000 in
/-- 线性组合得¬ Flat2 memConst -/
private theorem notPosHdiamAux (h: ¬ DyadicBd) (κ β : ℕ) (hκ : κ = 100) (hβ : β = 12000) : ¬ Flat2 memConst := by
  rintro ⟨F, hF⟩
  have hκ':(κ:ℝ) = 100 := by exact_mod_cast hκ
  have hβ':(β:ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, hcoAux⟩ := loadBd κ
  have hnt:Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toTensVal.comapSm pos
  have hG: ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [TensVal.comapSm4, F.d_eq_dist]
  set c:ℝ := 4*κ+8+G.g (id:Λ → Λ)*Real.log #(univ:Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, hJ0Aux, hJA, hEq42, hL⟩, hu, huc⟩ := ((subLeRexp h (δ := 1/100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10*c⌉₊))).exists
  replace huc:10*c ≤ u := Nat.ceil_le.1 huc
  have hu':(300:ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, exp149, hH⟩ := logIdL hJ0Aux L hEq42
  have l2A := Real.log_two_gt_d9
  have hOutE := Real.log_two_lt_d9
  have hle := OffOneLtTwo.pushEval (β := β) hpos (by omega) hcoAux hu hJ0Aux hJA exp149 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have hvalAux := notPosUpper (β := β) hm G (TensVal.distLeAdd.comapSm hF pos)
    (eval9 κ (Fin (2^u))) (OffOneLtTwo.expUniv pos u) intLen
    (expNeZero ⟨(p, q), by simp [hpq]⟩) hle
  have hS := logLePoly G (Q := Fin (2^u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.polyExpLen (E := (univ:Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4*κ+8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [add_assoc, ← hc] at hT
  have hcard:Real.log (Fintype.card (Fin (2^u))) = u*Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at hvalAux
  have bound := hS.trans (hvalAux.trans (mul_le_mul_of_nonneg_left hT (by norm_num)))
  exact notPosArithmetic u c hu' huc bound
/-- 按定义得¬ Flat2 memConst -/
theorem notPosHdiam (h: ¬ DyadicBd): ¬ Flat2 memConst :=
  notPosHdiamAux h 100 12000 rfl rfl
/-- 推出¬ Max2 memConst -/
theorem notMaxConst (h: ¬ DyadicBd): ¬ Max2 memConst := fun h' => notPosHdiam h h'.finsuppEqAdd
/-- 选取n₀满足MvPHouse -/
theorem permH (h: ¬ DyadicBd):Perm2 := logLogPos5 (notMaxConst h)
/-- 选取K控制0 -/
theorem hspan2 (h: ¬ DyadicBd):SmSpan8 := hspanH (notMaxConst h)
end ForTranscendental
end APF
end

/- P.M61714 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdVars
variable {V P:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {Y E:(∀ v, X v) → ℚ}
/-- 用绝对值和定义unifEqRoot -/
def unifEqRoot (Y E:(∀ v, X v) → ℚ) (ν k:ℕ):(∀ v, Fin ν → X v) → ℚ :=
  ∑ σ:Fin ν → Bool, if #{i | σ i = true} = k then intA (X := fun _ => X) fun i => cond (σ i) Y E else 0
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 逐点，将tensPow展开为有限和 -/
theorem addEqSum7 (ν:ℕ):tensPow ν (Y+E) = ∑ k:Fin (ν+1), unifEqRoot Y E ν k := by
  have once (σ:Fin ν → Bool) (S:(∀ v, Fin ν → X v) → ℚ) :
      (∑ k:Fin (ν+1), if #{i | σ i = true} = k then S else 0) = S := by
    have hσ: #{i | σ i = true} < ν+1 := Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin ν))
    rw [Fintype.sum_eq_single ⟨_, hσ⟩ fun k hk => ite_eq_right fun e => hk (Fin.ext e.symm), ite_eq_left rfl]
  simp only [unifEqRoot]
  rw [sum_comm]
  funext w
  simp only [once, Finset.sum_apply, intA]
  rw [← Fintype.prod_sum fun i b => cond b Y E fun v => w v i]
  simp [tensPow]
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 选取n实现unifEqRoot等式 -/
theorem pow133 (hY:Integral Y) {N:ℕ} (hE: ∀ x, ∃ n:ℤ, E x = N*n) (ν k:ℕ) (w: ∀ v, Fin ν → X v) :
    ∃ n:ℤ, unifEqRoot Y E ν k w = N^(ν-k)*n := by
  choose a ha using hY
  choose b hb using hE
  refine ⟨∑ σ:Fin ν → Bool, if #{i | σ i = true} = k then ∏ i, cond (σ i) a b fun v => w v i else 0, ?_⟩
  rw [unifEqRoot, Finset.sum_apply, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · have hcard: #{i | ¬σ i = true} = ν-k := by
      have := card_filter_add_card_filter_not (s := univ) fun i => σ i = true
      rw [card_univ, Fintype.card_fin] at this
      omega
    rw [← hcard, ← prod_const, prod_filter, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hi:σ i <;> simp [hi, ha, hb]
  · simp
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 分类时用M^ν控制绝对值 -/
theorem sumApplySum {M:ℝ} (hM: ∀ x, |(Y x:ℝ)| + |(E x:ℝ)| ≤ M) (ν k:ℕ) (w: ∀ v, Fin ν → X v) :
    |(unifEqRoot Y E ν k w:ℝ)| ≤ M^ν := by
  rw [unifEqRoot, Finset.sum_apply, Rat.cast_sum]
  calc _ ≤ ∑ σ:Fin ν → Bool, ∏ i, |((cond (σ i) Y E fun v => w v i:ℚ):ℝ)| := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun σ _ => ?_)
        split_ifs
        · rw [intA, Rat.cast_prod, abs_prod]
        · simpa using prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ i, (|(Y fun v => w v i:ℝ)| + |(E fun v => w v i:ℝ)|) := by
        rw [← Fintype.prod_sum fun i b => |((cond b Y E fun v => w v i:ℚ):ℝ)|]
        simp
    _ ≤ M^ν := by
        rw [← Fin.prod_const]
        exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => hM _
/-- 反证时用对数控制F.val -/
theorem polyLeLog5 (F:TensVal P) (y:V → P) {β η:ℝ} (hY:Y ≠ 0 → F.val (labT Y y) ≤ β-η)
    (hE:E ≠ 0 → F.val (labT E y) ≤ β) {ν k:ℕ} (h:unifEqRoot Y E ν k ≠ 0) :
    F.val (labT (unifEqRoot Y E ν k) y) ≤ ν*(β+F.g y*Real.log 2)-k*η := by
  refine (F.infLeHt _ y (s := ν*β-k*η) (fun σ hσ => ?_) h).trans_eq ?_
  · split_ifs at hσ ⊢ with hk
    · have hNeA (i):cond (σ i) Y E ≠ 0 := fun e => hσ <| funext fun w => prod_eq_zero (mem_univ i) (congrFun e _)
      have szZMod (i):F.val (labT (cond (σ i) Y E) y) ≤ β-if σ i = true then η else 0 := by
        have := hNeA i
        cases hi:σ i <;> rw [hi] at this
        exacts [by simpa using hE this, hY this]
      rw [F.intA _ hNeA]
      refine (sum_le_sum fun i _ => szZMod i).trans_eq ?_
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, hk]
      simp
    · exact absurd rfl hσ
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    ring
/-- 分情形时用对数控制F.val -/
theorem polyBd15 (F:TensVal P) (y:V → P) {T:(∀ v, X v) → ℚ} (hY:Y ≠ 0 → F.val (labT Y y) ≤ F.val (labT T y))
    (h:T-Y ≠ 0):F.val (labT (T-Y) y) ≤ F.val (labT T y)+F.g y*Real.log 2 := by
  have e:T-Y = ∑ b:Bool, cond b T ((-1:ℚ) • Y) := by simp [sub_eq_add_neg]
  rw [e] at h ⊢
  refine (F.infLeHt _ y (s := F.val (labT T y)) (fun b hb => ?_) h).trans_eq (by simp)
  cases b
  · exact (F.smul (by norm_num) Y y).trans_le (hY fun e => hb (by simp [e]))
  · exact le_rfl
end APF.FlatR.ProdVars
end
end

/- P.M33708 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X:Type} [Fintype V] [DecidableEq V] [Fintype X]
/-- 按条件分段定义sMul -/
def sMul {I:Type} [DecidableEq I] (T:(V → X) → ℚ) (u:V) (c:X → I) (z:Option V → X × I):ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0
variable {I J P:Type} [DecidableEq I] [DecidableEq J]
/-- 要求存在r满足各项条件 -/
def MatAlg (G:Type) [SMul G I] (T:(V → X) → ℚ) (u:V) (c:X → I):Prop :=
  ∀ g:G, ∃ r:V → X → X, (∀ x:V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a
/-- 按条件分段定义mvPIffMat -/
def mvPIffMat (A:Finset I) (T:(V → X) → ℚ) (u:V) (c:X → I) (x:V → X):ℚ := if c (x u) ∈ A then T x else 0
/-- 取elim20为o.elim p y -/
abbrev elim20 (p:P) (y:V → P):Option V → P := fun o => o.elim p y
/-- 取值为elim20 q (elim20 p y) -/
abbrev elim27 (q p:P) (y:V → P):Option (Option V) → P := elim20 q (elim20 p y)
/-- 按条件分段定义starE -/
def starE (T:(V → X) → ℚ) (u:V) (c:X → I) (z:Option (Option V) → X × I):ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0
/-- 按条件分段定义residualPow -/
def residualPow {G:Type} [SMul G I] (w:J → G) (T:(V → X) → ℚ) (u:V) (c:X → I)
    (z:Option (Option V) → (X × I) × J):ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧ c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0
end APF.FlatR.IsPretransitiveSegment
end
end
