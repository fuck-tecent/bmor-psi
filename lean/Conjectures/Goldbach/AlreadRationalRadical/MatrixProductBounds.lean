import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients
import Conjectures.Goldbach.AlreadRationalRadical.LabelledMatrixHulls

/-! 对分组后的矩阵乘积建立乘法上界，并比较对称化前后的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M72975 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable {l:ℕ} {Λ Λ':Type}
/-- 用连乘定义sm381 -/
def sm381 (V:Val) (φ: @MatOver V) (u: @NumRk4 V → sm6 l):sm3 := ∏ p, @MatOver.ev V φ fun r => u r p
/-- 验证二进循环的𝓜.RelativeAt -/
def RelativeSm (𝓜:MidSum l) (V:Val):Prop := ∀ φ: @MatOver V, 𝓜.RelativeAt (@NumRk4 V) (sm381 V φ)
/-- 逐点传递𝓜.RelativeAt条件 -/
lemma relativeGtElim {𝓜:MidSum l} {f:(Λ → sm6 l) → sm3} (h:𝓜.RelativeAt Λ f) (r:Λ → Option Λ') (t:Λ → zMod l) :
    𝓜.RelativeAt Λ' fun a => f fun i p => (r i).elim 0 a (p+t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i+(arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]
/-- 构造𝓜.RelativeAt所需见证 -/
lemma relativeBase (𝓜:MidSum l) (k:𝓜.mid6):𝓜.RelativeAt (𝓜.NumRk4 k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩
/-- 由sm381推得sm353 -/
lemma sm353 (V:Val) (φ: @MatOver V): @smPoly V _ l (2^l) (sm381 V φ) := by
  refine ⟨Empty, zMod l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [sm381]
/-- 按定义验证𝓜.RelativeAt -/
lemma RelativeSm.starE {𝓜:MidSum l} {V:Val} (h:RelativeSm 𝓜 V) (q:F → F → Prop) (i j:Option Λ) :
    𝓜.RelativeAt Λ fun a => adjTop (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := relativeGtElim (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [sm381, MatOver.ev, ← prodId, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e:q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]
/-- 定义RelativeAt3 -/
def RelativeAt3 (𝓜:MidSum l) (D finsuppAntidiagIffDegree i:ℕ) (Λ:Type) (f:(Λ → sm6 l) → sm3):Prop :=
  (f = 1 ∨ 𝓜.RelativeAt Λ f) ∧ (∀ a, CoeffSupp 0 i (f a)) ∧ ∀ a, idealEqLog D (f a) ≤ 2^finsuppAntidiagIffDegree
section
variable {𝓜:MidSum l} {D finsuppAntidiagIffDegree i:ℕ} {V:Val}
/-- 化简传递RelativeAt3条件 -/
lemma RelativeAt3.suppAlg {f:(Λ → sm6 l) → sm3} (h:RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ f) (r:Λ → Option Λ') :
    RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using relativeGtElim h r 0
/-- 构造RelativeAt3所需见证 -/
lemma RelativeAt3.iccBd {f:(Λ → sm6 l) → sm3} (h:f = 1 ∨ 𝓜.RelativeAt Λ f) (hs: ∀ a, SignExacts (f a)):RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ f :=
  ⟨h, fun a => (hs a).epA, fun a => (hs a).filterLeB.trans (one_le_pow₀ one_le_two)⟩
/-- 按定义验证RelativeAt3 -/
lemma RelativeAt3.ackMem:RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ 1 := .iccBd (.inl rfl) fun _ => .ackMem
/-- 化简验证RelativeAt3 -/
lemma RelativeAt3.eq (h:RelativeSm 𝓜 V) (j k:Λ):RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => adjTop (a j = a k) :=
  .iccBd (.inr (by simpa [funext_iff] using h.starE Eq (some j) (some k))) fun _ => .adjTop _
/-- 用iccBd推出RelativeAt3 -/
lemma RelativeAt3.coeffEqSupp (h:RelativeSm 𝓜 V) (c:sm3) (hc:c = 0 ∨ c = 1):RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .iccBd (.inr (by simpa using h.starE (fun _ _ => False) none none)) fun _ => .aevalIff
  · exact .ackMem
/-- 由单调性传递RelativeAt3条件 -/
lemma RelativeAt3.mono {i'} {f:(Λ → sm6 l) → sm3} (e:i ≤ i') (h:RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ f):RelativeAt3 𝓜 D finsuppAntidiagIffDegree i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
/-- 构造RelativeAt3所需见证 -/
lemma RelativeAt3.cardEqMap (h:RelativeSm 𝓜 V) (hV:V.SrLam D 0 i) (hm:2*2^l ≤ finsuppAntidiagIffDegree) (φ: @MatOver V) (r: @NumRk4 V → Λ)
    (t: @NumRk4 V → zMod l):RelativeAt3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => sm381 V φ fun j p => a (r j) (p+t j) :=
  ⟨.inr (relativeGtElim (h φ) (fun j => some (r j)) t),
    fun a => sm14.epA (sm353 V φ) hV fun q => a (r q.1) (q.2+t q.1),
    fun a => (sm14.filterLeB (sm353 V φ) hV fun q => a (r q.1) (q.2+t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
/-- 化简得card (sm6 l)≤2^2^l -/
lemma cardLePow51:card (sm6 l) ≤ 2^2^l := by simp
end
/-- 用幂定义relativeMono -/
abbrev relativeMono {𝓜:MidSum l} {V:Val} (h:RelativeSm 𝓜 V) (D finsuppAntidiagIffDegree:ℕ):ZeroSm2 where
  W := sm6 l
  RelativeAt := RelativeAt3 𝓜 D finsuppAntidiagIffDegree
  suppAlg := RelativeAt3.suppAlg
  eq := RelativeAt3.eq h
  coeffEqSupp := RelativeAt3.coeffEqSupp h
  mono := RelativeAt3.mono
  D := D
  finsuppAntidiagIffDegree := finsuppAntidiagIffDegree
  lw := 2^l
  epA h := h.2.1
  idealEqLog h := h.2.2
  card := cardLePow51
section
variable {H G:Type} [Fintype H] [Fintype G] {β ld:ℕ}
/-- 按两类分支定义sgInl -/
abbrev sgInl (H:Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × amAlg × H
/-- 逐分支定义sgZMod -/
def sgZMod (H G:Type) [Fintype H] (β ld:ℕ):sgInl H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (elimRow k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (elimCard5 (card H) β ld k.2.1)
/-- 给出二进循环条件 -/
instance: ∀ k, Fintype (sgZMod H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
/-- 逐分支定义sgSm3 -/
def sgSm3 (A:IsCptIsOpenCond (sm6 l)) (B:H → LogHt (sm6 l) H G β ld): ∀ k, (sgZMod H G β ld k → sm6 l) → sm3
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
/-- 分情形时用和控制基数 -/
lemma cardBd192 (k:sgInl H):card (sgZMod H G β ld k) ≤ 16+(2*β+2*card G*(ld+1+2*β*card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (elimRow x y)) ≤ _
    have:elimRow x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (elimCard5 (card H) β ld s)) ≤ _
    have:elimCard5 (card H) β ld s ≤ ld+1+2*β*card H := by cases s <;> simp [elimCard5]
    have := Nat.mul_le_mul_left (2*card G) this
    simp; omega
/-- 由mid6和NumRk4构造aeval0 -/
def aeval0 (V:Val) {J:Type} [Fintype J] (A:J → IsCptIsOpenCond (sm6 l)) (B:J → H → LogHt (sm6 l) H G β ld):MidSum l where
  mid6 := @MatOver V ⊕ J × sgInl H
  NumRk4 := Sum.elim (fun _ => @NumRk4 V) fun k => sgZMod H G β ld k.2
  i2A := fun | .inl _ => inferInstanceAs (Fintype (@NumRk4 V)) | .inr k => inferInstanceAs (Fintype (sgZMod H G β ld k.2))
  base := fun | .inl φ => sm381 V φ | .inr k => sgSm3 (A k.1) (B k.1) k.2
end
/-- 选取𝓜控制基数 -/
theorem exCardMid {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl:G → Equiv.Perm H) (β ld:ℕ)
    {vanIdl V:Val} {D i₀ s m:ℕ} {p:AMAlgD} (hD:0 < D) (hle:vanIdl.Le V) (hs:2^l ≤ s)
    (hg: ∀ j, i₀ ≤ j → j < i₀+m → @RowSide V D j p l s ∧ @Sm16 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜:MidSum l) (h:RelativeSm 𝓜 vanIdl), card 𝓜.mid6 ≤ card (@MatOver vanIdl)+m*(16+3*card H^2) ∧
      (∀ k, card (𝓜.NumRk4 k) ≤ vanIdl.a+(16+(2*β+2*card G*(ld+1+2*β*card H)))) ∧
      (∀ k, @smPoly V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀+m → smZMod (relativeMono h D' (2*s)) p j ∧ RelativeEquiv (relativeMono h D' (2*s)) p j fl β ld := by
  have hg' := fun j:Fin m => hg (i₀+j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1A b2A using fun j => (hg' j).2
  refine ⟨aeval0 vanIdl A B, fun φ => relativeBase (aeval0 vanIdl A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [amAlg, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vanIdl.a) ≤ _
      simp; omega
    · exact (cardBd192 k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@sm27 V _ _ _ _ (sm14.lift' hle (sm353 vanIdl φ)) hs, (a2 j ..).1, (b2A j ..).1]
  · obtain ⟨j, rfl⟩: ∃ j':Fin m, j = i₀+j' := ⟨⟨j-i₀, by omega⟩, by simp; omega⟩
    have key: ∀ k:sgInl H, (∀ a, CoeffSupp (i₀+j) (i₀+j+1) (sgSm3 (A j) (B j) k a) ∧
        idealEqLog D (sgSm3 (A j) (B j) k a) ≤ 2^(2*s)) → RelativeAt3 (aeval0 vanIdl A B) D' (2*s) (i₀+j+1) _ (sgSm3 (A j) (B j) k) :=
      fun k h => ⟨.inr (relativeBase (aeval0 vanIdl A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (unfoldFinsuppLe hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).normLeSingle hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1A j q x).normLeSingle hD hD', fun st v => key (.inr (q, st, v)) (b2A j q st v).2⟩⟩
end
end APF.DCB.LevelRed
end

/- P.M02548 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 对n归纳证使f a与f b相等 -/
lemma exEquivPerm (α:Type) [Fintype α]: ∃ c:Equiv.Perm α, ∀ (β:Type) (f:α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ:Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]
/-- 按定义证使v (σ p)与v p相等 -/
lemma exEquivPerm3 {Y Z:Type} [Fintype Y] (v:Y → Z): ∃ σ:Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β:Type) (w:Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => exEquivPerm {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q
/-- 按两类分支定义argA2 -/
abbrev argA2 (C A Pl U:Type) := C × A ⊕ Option (Pl ⊕ U)
namespace argA2
variable {C A Pl U:Type} {T T' l:ℕ} (ε:zMod T' × zMod l ≃+ zMod T) (arg:C → A → zMod T × (Pl ⊕ U))
/-- 按左右分支定义inrGt3 -/
def inrGt3:argA2 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
/-- 按左右分支定义exMvPEval -/
def exMvPEval:argA2 C A Pl U → zMod T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
/-- 用sumCongr定义eval12 -/
def eval12 (ρ:Equiv.Perm A):Equiv.Perm (argA2 C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
/-- 逐分支定义mulDiag -/
def mulDiag:argA2 C A Pl U × zMod T' → Option A → Option (Option (Pl × zMod T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none
/-- 化简证使mulDiag与some相等 -/
lemma exInrInl2 (o:Pl × zMod T') :
    ∃! p:(argA2 C A Pl U × zMod T') × Option A, mulDiag p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [mulDiag]
  rintro rfl
  simp
variable (x:Pl × zMod T' → sm6 l)
/-- 逐分支定义derivW -/
def derivW (u:zMod T → U → F):Option (Pl ⊕ U) → zMod T' → sm6 l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
/-- 由derivW构造adjEqMvP -/
def adjEqMvP (u:zMod T → U → F) (p:argA2 C A Pl U) (g:zMod T'):sm6 l := derivW ε x u (inrGt3 arg p) (g+exMvPEval ε arg p)
/-- 逐分支定义argInl -/
def argInl (u:zMod T → U → F):argA2 C A Pl U × zMod T' → Option A → sm6 l
  | (p, g), none => adjEqMvP ε arg x u p g
  | (.inl c, g), some r => adjEqMvP ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0
/-- 要求DeductionA含sat及own -/
structure DeductionA (σ:Equiv.Perm (argA2 C A Pl U)) (ρ:Equiv.Perm A) (a:argA2 C A Pl U × zMod T' → Option A → sm6 l) :
    Prop where
  sat: ∀ v i, IsSaturatedA x (mulDiag v i) (a v i)
  own: ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var: ∀ p g, a (p, g) none = a (σ p, g+(exMvPEval ε arg p-exMvPEval ε arg (σ p))) none
  fac: ∀ p g r, a (p, g) (some r) = a (eval12 ρ p, g) (some r)
variable {σ:Equiv.Perm (argA2 C A Pl U)} {ρ:Equiv.Perm A}
/-- 化简得(argInl ε arg x).Injective -/
lemma argInlArg:(argInl ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [argInl, adjEqMvP, derivW, inrGt3, exMvPEval] using congrFun₃ e (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
/-- 构造DeductionA所需见证 -/
lemma deductionArg (s1: ∀ p, inrGt3 arg (σ p) = inrGt3 arg p) (u:zMod T → U → F):DeductionA ε arg x σ ρ (argInl ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [mulDiag, IsSaturatedA, argInl, adjEqMvP, derivW, inrGt3, exMvPEval]
  own c t g := rfl
  var p g := by simp only [argInl, adjEqMvP, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl
variable {ε arg x} in
/-- 用外延性，把a化为argInl -/
lemma DeductionA.aEqArgInl {a} (h:DeductionA ε arg x σ ρ a)
    (s2: ∀ (β:Type) (w:argA2 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, inrGt3 arg q = inrGt3 arg p → w p = w q)
    (r2: ∀ (β:Type) (w:A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = argInl ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu:(fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k: ∀ p g, a (p, g) none = argA2.adjEqMvP ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g+exMvPEval ε arg p-exMvPEval ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (inrGt3 arg p)) rfl
    simp only [add_sub_cancel_right, show exMvPEval ε arg (.inr (inrGt3 arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (inrGt3 arg p), g+exMvPEval ε arg p) none
    rw [e1, argA2.adjEqMvP]
    generalize inrGt3 arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [derivW, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this
variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
/-- 改写核对argInl条件 -/
lemma argInlEqDeduction (s1: ∀ p, inrGt3 arg (σ p) = inrGt3 arg p)
    (s2: ∀ (β:Type) (w:argA2 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, inrGt3 arg q = inrGt3 arg p → w p = w q)
    (r2: ∀ (β:Type) (w:A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ:(argA2 C A Pl U × zMod T' → Option A → sm6 l) → sm3) :
    ∑ u, Φ (argInl ε arg x u) = ∑ a, adjTop (DeductionA ε arg x σ ρ a)*Φ a :=
  Fintype.sum_of_injective _ (argInlArg ε arg x) _ _
    (fun a ha => by rw [valEqZero9 fun h => ha ⟨_, (h.aEqArgInl s2 r2).symm⟩, zero_mul])
    fun u => by rw [one2 (deductionArg ε arg x s1 u), one_mul]
omit [Fintype A] [Fintype Pl] [Fintype U] in
/-- 换指标证交换两重连乘次序 -/
lemma argInlEqElim (φ:C → (A → F) → sm3) (t₀:A) (u:zMod T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => argInl ε arg x u (.inl (c, t₀), g) (some r) (q+(ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G+(arg c r).1)).1) (ε.symm (G+(arg c r).1)).2)
        (u (G+(arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have:ε (g+(ε.symm (arg c r).1).1, q+(ε.symm (arg c r).1).2) = ε (g, q)+(arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e:(arg c r).2 with o | o <;> simp [argInl, adjEqMvP, derivW, inrGt3, exMvPEval, e, this]
end argA2
end
end APF.DCB.LevelRed
end

/- P.M94262 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdAbove
open Flat (Vleft)
variable (F:Flat) {A:Type} [Fintype A]
/-- 化简得a.ZXH b -/
theorem keyZero {a b:kronT} (ψ:(∀ v, a.X v) → ∀ v, b.X v)
    (hψ: ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT: ∀ x, a.T x = b.T (ψ x))
    (hw: ∀ x, a.T x ≠ 0 → a.suppLeUniv x ≤ b.suppLeUniv (ψ x)):a.ZXH b := by
  refine (kronT.iffSMon (K := fun x x' => eval3 (x' = ψ x)) (evalSMon b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).evalNe
  · rw [evalE8, hT]
  · obtain rfl:x' = ψ x := evalIffP.1 h'
    exact hw x (hT x ▸ h)
/-- 用基数控制zMod7 -/
theorem zModBd17 (a:kronT) (h0:a.T ≠ 0) (v:a.V) (y:a.V → EuPl) (hy: ∀ u, u ≠ v → y u = a.y u) :
    (a.leftInvSourceEq y a.wt a.finsuppStrictBd).zMod7 F ≤ a.zMod7 F+dist (a.y v) (y v)*Real.log (Fintype.card (a.X v)) := by
  have h := updateLeSup F.toTensVal h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.d_eq_dist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (polyNonneg F.toTensVal y).sSup2 a.T a.wt+a.finsuppStrictBd ≤ (polyNonneg F.toTensVal a.y).sSup2 a.T a.wt+a.finsuppStrictBd+_
  linarith
/-- 化简得a.zMod7 F≤b.zMod7 F+s -/
private theorem zModBd36 {a b:kronT} (ha:a.T ≠ 0) (hb:b.T ≠ 0) {s:ℝ}
    (h:a.ex F 1 ≤ b.ex F 1*Real.exp (s/1)):a.zMod7 F ≤ b.zMod7 F+s := by
  rw [kronT.exp20 F 1 ha, kronT.exp20 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h
/-- 用基数控制zMod7 -/
theorem recGtLeMod {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a:kronT) (h0:a.T ≠ 0) (v₀:a.V)
    (c:a.X v₀ → M) (q:Q → EuPl) {R:ℝ} (hR:0 ≤ R) (hq: ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.recGt v₀ c q).zMod7 F ≤ a.zMod7 F+Real.pi*R*Real.log (Fintype.card M) :=
  zModBd36 F ((kronT.evalDistinct_6 a v₀ c q).lamNeZero h0) h0 (kronT.recGtLeExp F a v₀ c q hR hq one_pos)
/-- 用和控制zMod7 -/
theorem zModBd12 (a:kronT) (h0:a.T ≠ 0) (y y':a.V → EuPl) (w w': ∀ v, a.X v → ℝ) (c c':ℝ) {s t:ℝ}
    (hs:0 ≤ s) (ht:0 ≤ t) (hst:s+t = 1) :
    (a.leftInvSourceEq (s • y+t • y') (s • w+t • w') (s*c+t*c')).zMod7 F ≤
      s*(a.leftInvSourceEq y w c).zMod7 F+t*(a.leftInvSourceEq y' w' c').zMod7 F := by
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (polyNonneg F.toTensVal (s • y+t • y')).sSup2 a.T (s • w+t • w') ≤
    s*(polyNonneg F.toTensVal y).sSup2 a.T w+t*(polyNonneg F.toTensVal y').sSup2 a.T w' at h
  change (polyNonneg F.toTensVal (s • y+t • y')).sSup2 a.T (s • w+t • w')+(s*c+t*c') ≤
    s*((polyNonneg F.toTensVal y).sSup2 a.T w+c)+t*((polyNonneg F.toTensVal y').sSup2 a.T w'+c')
  linarith
/-- 改写核对leftInvSourceEq的等式 -/
theorem eqIffEq (a:kronT) {y y' w w' c c'} (hy:y = y') (hw:w = w') (hc:c = c') :
    a.leftInvSourceEq y w c = a.leftInvSourceEq y' w' c' := by rw [hy, hw, hc]
/-- 用外延性证明add172 -/
theorem add172 (s t:ℝ):(!₂[0, s]:EuPl) + !₂[0, t] = !₂[0, s+t] := by
  ext i
  fin_cases i <;> simp
/-- 用外延性证明mul333 -/
theorem mul333 (s t:ℝ):s • (!₂[0, t]:EuPl) = !₂[0, s*t] := by
  ext i
  fin_cases i <;> simp
/-- 用外延性证EuPl为零 -/
theorem mulEqZero9:(!₂[0, 0]:EuPl) = 0 := by
  ext i
  fin_cases i <;> simp
/-- 把范数化为s -/
theorem normEqS {s:ℝ} (hs:0 ≤ s): ‖(!₂[0, s]:EuPl)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
/-- 由intE2构造smMatSm -/
def smMatSm (s:ℝ) (t u:mvMat A):kronT := intE2 s t u fun β α => eval3 (β = α)
/-- 把和化为zMod7 -/
theorem zMod69 (s:ℝ) (t u:mvMat A) :
    (evalEqZero s t u).zMod7 F+s*Real.log (Fintype.card A) = (smMatSm s t u).zMod7 F :=
  (congrArg (· + _) (kronT.zMod21 F (smMatSm s t u) _)).trans (neg_add_cancel_right ..)
/-- 逐项，将T展开为求和 -/
theorem inl32 (s:ℝ) (t u:mvMat A) (z) :
    (smMatSm s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l))*u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (eval7 β _)
/-- 把T化为eval3 -/
theorem evalE24 (ω:A) (z):(mvMat.sub9 A).T ω z = eval3 (z () = ω) := (eval5 1).trans (mul_one _)
/-- 推出(mvMat.sub9 A).suppLeUniv z=0 -/
theorem valEqZero217 (z):(mvMat.sub9 A).suppLeUniv z = 0 := (add_zero _).trans sum_const_zero
/-- 推出∃ω,(mvMat.sub9 A).T ω≠0 -/
theorem valNeZero43 [Nonempty A]: ∃ ω, (mvMat.sub9 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (evalE24 ..).trans_ne (evalIffP.2 rfl)⟩⟩
/-- 由Sum.rec构造cutWtGt -/
def cutWtGt (s:ℝ) (u:mvMat A) (ω:A) (x: ∀ v, u.X v): ∀ v, (smMatSm s (mvMat.sub9 A) u).X v := Sum.rec (fun _ => ω) x
/-- 逐项，把T化为u.T ω x -/
theorem inlCongrEq (s:ℝ) (u:mvMat A) (ω x):(smMatSm s (mvMat.sub9 A) u).T (cutWtGt s u ω x) = u.T ω x :=
  (inl32 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (evalE24 ..)).trans (eval7 _ _))
/-- 将suppLeUniv写作u.suppLeUniv值 -/
theorem inlZeroAddEq (s:ℝ) (u:mvMat A) (ω x):(smMatSm s (mvMat.sub9 A) u).suppLeUniv (cutWtGt s u ω x) = u.suppLeUniv x :=
  (inl5 ..).trans ((congrArg (· + _) (valEqZero217 _)).trans (zero_add _))
/-- 高斯模型中T非零 -/
theorem valNeZero56 (s:ℝ) {u:mvMat A} (hu: ∃ ω, u.T ω ≠ 0):(smMatSm s (mvMat.sub9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨cutWtGt s u ω x, (inlCongrEq ..).trans_ne hx⟩
section cutCoord
variable (s:ℝ) (u:mvMat A) (m:ℕ)
/-- 通过prodSubms构造cutCoord -/
def cutCoord:kronT := IteNeRightIffFlat.prodSubms fun _:Fin m => smMatSm s (mvMat.sub9 A) u
variable {m} in
/-- 由cutWtGt构造cutCoord2 -/
def cutCoord2 (ω:Fin m → A) (x:Fin m → ∀ v, u.X v): ∀ v, (cutCoord s u m).X v :=
  fun p => cutWtGt s u (ω p.1) (x p.1) p.2
/-- 逐项，将T展开为连乘 -/
theorem cutEqProd (ω x):(cutCoord s u m).T (cutCoord2 s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (smMatSm s (mvMat.sub9 A) u).T (cutWtGt s u (ω p) (x p))) _ fun p => inlCongrEq s u (ω p) (x p)
/-- 逐项，将suppLeUniv展开为求和 -/
theorem cutEqSum (ω x):(cutCoord s u m).suppLeUniv (cutCoord2 s u ω x) = ∑ p, u.suppLeUniv (x p) :=
  (IteNeRightIffFlat.prodEqSum ..).trans (sum_congr rfl fun p _ => inlZeroAddEq s u (ω p) (x p))
variable {u}
/-- 推出(cutCoord s u m).T≠0 -/
theorem cutNeZero (hu: ∃ ω, u.T ω ≠ 0):(cutCoord s u m).T ≠ 0 := IteNeRightIffFlat.prodSubmsNeZero fun _ => valNeZero56 s hu
/-- 把zMod7化为积 -/
theorem cutEqMod (hu: ∃ ω, u.T ω ≠ 0):(cutCoord s u m).zMod7 F = m*(smMatSm s (mvMat.sub9 A) u).zMod7 F := by
  rw [cutCoord, IteNeRightIffFlat.prodEqSum2 F _ fun _ => valNeZero56 s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end cutCoord
/-- 把zMod7化为积 -/
theorem zEqLog [Nonempty A] {s:ℝ} (hs:0 ≤ s) :
    (smMatSm s (mvMat.sub9 A) (mvMat.sub9 A)).zMod7 F = s*Real.log (Fintype.card A) := by
  have h := one13 (A := A) F hs 1
  rw [kronT.exp20 F 1 (a := evalEqZero s _ _) (valNeZero56 s valNeZero43), div_one, Real.exp_eq_one_iff] at h
  rw [← zMod69, h, zero_add]
end APF.FlatR.ProdAbove
end
end

/- P.M98834 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdAbove
open Flat (Vleft)
variable (F:Flat) {A:Type} [Fintype A] (c u:mvMat A) (n:ℕ) (l:ℝ) (q:EuPl)
/-- 定义sym -/
def sym:kronT :=
  { smMatSm 0 (recInl3 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }
/-- 取symA2为.inl (.inl false) -/
abbrev symA2:(sym c u n l q).V := .inl (.inl false)
section encodeBd
variable {c u n l q} (z: ∀ v, (sym c u n l q).X v)
/-- 取值为z (.inl (.inl false)) -/
def comapNe:Fin (n+1) := z (.inl (.inl false))
/-- 取值为z (.inl (.inl true)) -/
def top:Fin (n+1) → A := z (.inl (.inl true))
/-- 通过z构造mulEqSr -/
def mulEqSr (p:Fin n) (v:c.L):c.X v := z (.inl (.inr (p, v)))
/-- 取numSpan为z (.inr v) -/
def numSpan (v:u.L):u.X v := z (.inr v)
/-- 逐项，把T化为积 -/
theorem symEqTop:(sym c u n l q).T z =
    u.T (top z (comapNe z)) (numSpan z) * ∏ p, c.T (top z ((comapNe z).succAbove p)) (mulEqSr z p) := by
  refine (inl32 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((eval7 (top z (comapNe z)) fun ω =>
    (∏ p, c.T (top z ((comapNe z).succAbove p)) (mulEqSr z p))*u.T ω (numSpan z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (eval5 _)).trans (mul_assoc ..)
/-- 把suppLeUniv化为和 -/
theorem symEqSum:(sym c u n l q).suppLeUniv z = u.suppLeUniv (numSpan z) + ∑ p, c.suppLeUniv (mulEqSr z p) := by
  refine (inl5 0 (recInl3 c n 0 0) u (fun β α => eval3 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n*c.finsuppStrictBd) (Fintype.sum_sum_type
    fun v => (recInl3 c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁: ∑ b:Bool, (recInl3 c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂: ∑ p:Fin n × c.L, (recInl3 c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (mulEqSr z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [mvMat.suppLeUniv, sum_add_distrib]
end encodeBd
variable {c u} in
/-- 推出(sym c u n l q).T≠0 -/
theorem symNeZero (hc: ∃ ω, c.T ω ≠ 0) (hu: ∃ ω, u.T ω ≠ 0):(sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', hSc4⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hSc4
  let z: ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0:Fin (n+1)) (Fin.cons ω' fun _ => ω:Fin (n+1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (symEqTop z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩
/-- 逐点，把smMatSm化为sym -/
theorem recInlEqSym2 (δ h:ℝ):smMatSm δ (recInl3 c n δ h) u = sym c u n (δ+h) !₂[0, δ] := by
  refine eqIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (add172 h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl
/-- 逐点，把平移化为sym -/
theorem recInlEqSym (δ h:ℝ) :
    (smMatSm 0 (recInl3 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ+h) !₂[0, δ] := by
  have h0 (p:EuPl):p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [mulEqZero9, add_zero]
  refine eqIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((add172 h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl
variable {c u} in
/-- 反证时用对数控制zMod7 -/
theorem symBd (hc: ∃ ω, c.T ω ≠ 0) (hu: ∃ ω, u.T ω ≠ 0) (q':EuPl) :
    (sym c u n l q').zMod7 F ≤ (sym c u n l q).zMod7 F+dist q q'*Real.log (n+1) := by
  have h := zModBd17 F (sym c u n l q) (symNeZero n l q hc hu) (symA2 c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) hvAux
    exacts [absurd rfl hvAux, rfl, rfl, rfl])
  have e:Fintype.card ((sym c u n l q).X (symA2 c u n l q)) = n+1 := Fintype.card_fin (n+1)
  rw [e, Nat.cast_succ] at h
  exact h
/-- 由keyZero推得symZX -/
theorem symZX:(sym c u n l !₂[0, l]).ZXH ((smMatSm l (mvMat.sub9 A) u).mul (cutCoord l c n)) := by
  refine keyZero (fun z => Sum.rec (cutWtGt l u (top z (comapNe z)) (numSpan z))
    (cutCoord2 l c (fun p => top z ((comapNe z).succAbove p)) (mulEqSr z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂: ∀ v, (sym c u n l !₂[0, l]).X v)
        (h: ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v):top x₁ = top x₂ ∧ comapNe x₁ = comapNe x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr (hloc x₁ x₂ h).1 (hloc x₁ x₂ h).2
    · exact h (.inr v) rfl
    · exact congr (hloc x₁ x₂ h).1 (congrArg (fun y => Fin.succAbove y p) (hloc x₁ x₂ h).2)
    · exact h (.inl (.inr (p, v))) rfl
  · exact (symEqTop z).trans (congrArg₂ (· * ·) (inlCongrEq l u ..) (cutEqProd l c n ..)).symm
  · exact ((symEqSum z).trans
      ((IteNeRightIffFlat.inl4 ..).trans (congrArg₂ (· + ·) (inlZeroAddEq l u ..) (cutEqSum l c n ..))).symm).le
variable {c u} in
/-- 用和控制zMod7 -/
theorem symLeMod (hc: ∃ ω, c.T ω ≠ 0) (hu: ∃ ω, u.T ω ≠ 0):(sym c u n l !₂[0, l]).zMod7 F ≤
    (smMatSm l (mvMat.sub9 A) u).zMod7 F+n*(smMatSm l (mvMat.sub9 A) c).zMod7 F := by
  have h := (symZX c u n l).zModBd F (symNeZero n l _ hc hu)
  rwa [kronT.submatId7 F (valNeZero56 l hu) (cutNeZero l n hc), cutEqMod F l n hc] at h
/-- 用recGt定义symRecGt2 -/
abbrev symRecGt2:kronT := (sym c c n l 0).recGt (M := Fin (n+1)) (symA2 c c n l 0) (fun i => i) c.d
/-- 由kronT.mvPE构造cardLeMul -/
abbrev cardLeMul:kronT := kronT.mvPE (Fin (n+1)) fun o:Option c.L => o.elim 0 c.d
/-- 由congrFun推得zInterior -/
theorem zInterior:(symRecGt2 c n l).ZXH ((cardLeMul c n).mul (cutCoord l c (n+1))) := by
  let s (z: ∀ v, (symRecGt2 c n l).X v): ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z: ∀ v, (symRecGt2 c n l).X v) (v:c.L):Fin (n+1) := z (.inr v)
  let w (z: ∀ v, (symRecGt2 c n l).X v) (j:Fin (n+1)) (v:c.L):c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (numSpan (s z) v) (fun p => mulEqSr (s z) p v) j
  have hw (z) (h: ∀ v, i z v = comapNe (s z)) :
      w z (comapNe (s z)) = numSpan (s z) ∧ ∀ p, w z ((comapNe (s z)).succAbove p) = mulEqSr (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z):(symRecGt2 c n l).T z = eval3 (∀ v, i z v = comapNe (s z))*(sym c c n l 0).T (s z) := eval5 _
  refine keyZero (fun z => Sum.rec (Option.rec (comapNe (s z)) (i z)) (cutCoord2 l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁:i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂:numSpan (s x₁) v = numSpan (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p):mulEqSr (s x₁) p v = mulEqSr (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU:(cardLeMul c n).T (Option.rec (comapNe (s z)) (i z)) = eval3 (∀ v, i z v = comapNe (s z)) := by
      refine (eval5 1).trans ((mul_one _).trans (congrArg eval3 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (cutEqProd l c (n+1) ..)).trans ?_))
    by_cases h: ∀ v, i z v = comapNe (s z)
    · rw [symEqTop, Fin.prod_univ_succAbove _ (comapNe (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [evalIdEqZero3 h, zero_mul, zero_mul]
  · have h: ∀ v, i z v = comapNe (s z) := evalIffP.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x):(cardLeMul c n).suppLeUniv x = 0 := (add_zero _).trans sum_const_zero
    refine (kronT.inl6 _ _ _ _ z).trans_le (ge_of_eq
      ((IteNeRightIffFlat.inl4 ..).trans ((congrArg₂ (· + ·) (hU _) (cutEqSum l c (n+1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (comapNe (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (symEqSum (s z)).symm
variable {c} in
/-- 用对数控制zMod7 -/
theorem symLeMod2 (hc: ∃ ω, c.T ω ≠ 0) {R:ℝ} (hR:c.idealMem ≤ R):(sym c c n l 0).zMod7 F ≤
    (n+1)*(smMatSm l (mvMat.sub9 A) c).zMod7 F+Real.pi*R*Real.log (n+1) := by
  have h := ((kronT.evalDistinct_6 ..).trans (zInterior c n l)).zModBd F (symNeZero n l 0 hc hc)
  have h0:0 ≤ R := c.valNonneg30.trans hR
  have hU:(cardLeMul c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0:Fin (n+1)),
    ((eval5 1).trans (mul_one _)).trans_ne (evalIffP.2 fun _ _ => rfl)⟩
  have hV:Vleft (fun o:Option c.L => o.elim 0 c.d) ≤ Real.pi*R := by
    refine (vleftBd2 _ (fun _ => 0) h0 ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.normBd6 v).trans hR)]
  rw [kronT.submatId7 F hU (cutNeZero l _ hc), cutEqMod F l _ hc, kronT.zEqVleft, Fintype.card_fin, Nat.cast_succ] at h
  have hl:0 ≤ Real.log (n+1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]
variable {c} in
/-- 用和控制zMod7 -/
theorem symBd2 (hc: ∃ ω, c.T ω ≠ 0) {s t:ℝ} (hs:0 ≤ s) (ht:0 ≤ t) (hst:s+t = 1) :
    (sym c (c.evalIff s) n l !₂[0, t*l]).zMod7 F ≤
      s*(sym c c n l 0).zMod7 F+t*(sym c (c.evalIff 0) n l !₂[0, l]).zMod7 F := by
  let b := sym c (c.evalIff 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (kronT.zMod7 F) (eqIffEq (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (zModBd12 F (sym c c n l 0) (symNeZero n l 0 hc hc) _ b.y _ b.wt _ b.finsuppStrictBd hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t*l] = s • (0:EuPl)+t • !₂[0, l]
      rw [smul_zero, zero_add, mul333]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v+t • (0:ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s*c.wt v x = s*c.wt v x+t*(0*c.wt v x)
      ring
  · change n*c.finsuppStrictBd+s*c.finsuppStrictBd = s*(n*c.finsuppStrictBd+c.finsuppStrictBd)+t*(n*c.finsuppStrictBd+0*c.finsuppStrictBd)
    linear_combination -(n*c.finsuppStrictBd)*hst
end APF.FlatR.ProdAbove
end
end

/- P.M57247 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdAbove
variable (F:Flat) {A B ι:Type}
open Classical in
/-- 由loc5推得locGt13 -/
theorem locGt13 [Fintype ι] (E:mvMat B) :
    (mvMat.detCol fun _:ι => E).Loc (E.lab Prod.snd Prod.fst fun o:Option E.L => o.elim 0 E.d) := by
  let n (i:ι) (y: ∀ v, E.X v): ∀ v, (E.lab (Prod.snd:ι × B → B) Prod.fst
      fun o:Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x: ∀ v, (E.lab (Prod.snd:ι × B → B) Prod.fst fun o:Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (mvMat.detCol fun _:ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y):φ (n i y) = mvMat.supId (fun _ => E) i y := (mvMat.iffSup _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine mvMat.Loc.loc5 (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (evalSMon (mvMat.detCol fun _:ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, mvMat.supE2]) fun ω x y _ h => ?_
  · refine (congrArg _ (eval7 _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((evalE4 _ _).symm.trans (congrArg eval3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e:φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i:ι) (a:E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (evalIffP.1 h).trans (hφ _ _)
    exact ((mvMat.supE3 (a := fun _ => E) y).trans (mvMat.labEqInl E Prod.snd Prod.fst _ (n ω.1 y)).symm).le
/-- 通过ω构造split -/
def split {n:ℕ} (i:Fin (n+1)) (ω:Fin (n+1) → A):A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))
/-- 由ge_of_eq推得prodGtAbove -/
theorem prodGtAbove {n:ℕ} (e:Fin (n+1) → mvMat A) (i:Fin (n+1)) :
    (mvMat.prodSubms e).ZXH (((e i).mul (mvMat.prodSubms fun p => e (i.succAbove p))).comapSm (split i)) := by
  refine (mvMat.Loc.loc10 (e := mvMat.prodSubms e) (e' := ((e i).mul (mvMat.prodSubms fun p => e (i.succAbove p))).comapSm (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (sMonMem 1)
    (fun ω z => ?_) fun _ z _ => ?_).evalNe ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((mvMat.inl4 (e i) (mvMat.prodSubms fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (mvMat.prodEqSum ..)).trans ((mvMat.prodEqSum e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩
variable [Fintype A] (c:mvMat A) (n:ℕ) (l:ℝ)
open Classical in
/-- 通过prodSubms构造scalarIm -/
abbrev scalarIm (i:Fin (n+1)):mvMat (Fin (n+1) → A) := mvMat.prodSubms fun p => if p = i then mvMat.sub9 A else c
/-- 用乘积定义prodSubms3 -/
abbrev prodSubms3:mvMat (A × (Fin n → A)) := (mvMat.sub9 A).mul (mvMat.prodSubms fun _:Fin n => c)
/-- 由ite_true推得scalarZX -/
theorem scalarZX (i:Fin (n+1)):(scalarIm c n i).ZXH ((prodSubms3 c n).comapSm (split i)) := by
  classical
  have h := prodGtAbove (fun p => if p = i then mvMat.sub9 A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h
/-- 推出∃ω,(scalarIm c n i).T ω≠0 -/
theorem inlNeZero [Nonempty A] (hc: ∃ ω, c.T ω ≠ 0) (i:Fin (n+1)): ∃ ω, (scalarIm c n i).T ω ≠ 0 := by
  classical
  have h (p:Fin (n+1)): ∃ ω x, (if p = i then mvMat.sub9 A else c).T ω x ≠ 0 := by
    by_cases hp:p = i
    · rw [ite_eq_left hp]
      exact valNeZero43.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩
/-- 由adjE构造row -/
abbrev row:kronT :=
  adjE l (fun _:Unit => mvMat.prodSubms fun _:Fin (n+1) => mvMat.sub9 A) (scalarIm c n) fun _ _ => 1
/-- 高斯模型中T非零 -/
theorem rowNeZero [Nonempty A] (hc: ∃ ω, c.T ω ≠ 0):(row c n l).T ≠ 0 := by
  have h₁:(evalEqZero l (mvMat.sub9 _) (scalarIm c n 0)).T ≠ 0 := valNeZero56 l (inlNeZero c n hc 0)
  have h₂ := ((mat132 (mvMat.prodSubmsGt2 fun _:Fin (n+1) => A).2 (mvMat.ZXH.reflA _)).trans
    (zAdj (fun _:Unit => mvMat.prodSubms fun _:Fin (n+1) => mvMat.sub9 A) (scalarIm c n) () 0)).lamNeZero h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((adjEqInl2 _ _ _ _ z).symm.trans_ne hz)⟩
/-- 用comapSm定义prodLab -/
abbrev prodLab:mvMat (Fin (n+1) × (Fin (n+1) → A)) :=
  ((prodSubms3 c n).lab Prod.snd Prod.fst fun o:Option (prodSubms3 c n).L => o.elim 0 (prodSubms3 c n).d).comapSm
    fun ω => (ω.1, split ω.1 ω.2)
/-- 由intE2构造eval329 -/
abbrev eval329:kronT := intE2 l (mvMat.sub9 _) (prodLab c n) fun β α => eval3 (β = α.2)
open Classical in
/-- 由comapSm10推得zXE -/
theorem zXE [Fintype ι] [Fintype B] (t:mvMat B) (U:mvMat (ι × B)) :
    (intE2 l (mvMat.detCol fun _:Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).ZXH
      (intE2 l t U fun β α => eval3 (β = α.2)) := by
  rw [← comapSm10 l (mvMat.detCol fun _:Unit => t) U (Prod.mk ()) id (k' := fun β α => eval3 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (shiftUncurry (mvMat.comapLoc (fun _:Unit => t) ()) (mvMat.Loc.reflA U) _).evalNe
/-- 核验高斯模型中的row -/
theorem rowZX:(row c n l).ZXH
    ((eval329 c n l).up (-(l*Real.log (Fintype.card (Fin (n+1) → A))))) := by
  have h:(mvMat.detCol fun i:Fin (n+1) => (prodSubms3 c n).comapSm (split i)).Loc (prodLab c n) :=
    (locGt13 (prodSubms3 c n)).comapSm fun ω:Fin (n+1) × (Fin (n+1) → A) => (ω.1, split ω.1 ω.2)
  exact (matComapSm (fun _ => (mvMat.prodSubmsGt2 fun _:Fin (n+1) => A).1) (scalarZX c n) _).trans
    (kronT.ZXH.up ((shiftUncurry (mvMat.Loc.reflA _) h _).evalNe.trans (zXE l _ _)) _)
/-- 用recGt定义symRecGt -/
abbrev symRecGt:kronT := (sym c (mvMat.sub9 A) n l 0).recGt (M := Fin (n+1)) (symA2 c (mvMat.sub9 A) n l 0)
  (fun i => i) (prodSubms3 c n).d
/-- 由sum_comm推得evalZX -/
theorem evalZX:(eval329 c n l).ZXH (symRecGt c n l) := by
  let ψ (z: ∀ v, (eval329 c n l).X v): ∀ v, (sym c (mvMat.sub9 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine keyZero (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o:Option (prodSubms3 c n).L):Fin (n+1) := z (.inr (.inr o))
    let g (α:Fin (n+1) × (Fin (n+1) → A)):ℚ := (prodLab c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, eval3 (β = α.2)*eval3 (top (ψ z) = β)*g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (evalE24 ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, evalE8, eval7]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (evalIdEqZero3 fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((eval5 _).trans (congrArg₂ (· * ·) (congrArg eval3 (propext ?_)) (symEqTop _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((inl5 ..).trans ((congrArg₂ (· + ·) (valEqZero217 _) (mvMat.labEqInl ..)).trans ((zero_add _).trans
      ((mvMat.inl4 ..).trans ((congrArg _ (mvMat.prodEqSum ..)).trans (Eq.symm ?_)))))).le
    exact (kronT.inl6 ..).trans (symEqSum _)
variable {c} in
/-- 用对数控制基数 -/
theorem rowLeSym [Nonempty A] (hc: ∃ ω, c.T ω ≠ 0) {R:ℝ} (hR:c.idealMem ≤ R) :
    (row c n l).zMod7 F+l*(n+1)*Real.log (Fintype.card A) ≤
      (sym c (mvMat.sub9 A) n l 0).zMod7 F+Real.pi*R*Real.log (n+1) := by
  have h0:0 ≤ R := c.valNonneg30.trans hR
  have h₁ := ((rowZX c n l).trans ((evalZX c n l).up _)).zModBd F (rowNeZero c n l hc)
  have h₂ := recGtLeMod F (M := Fin (n+1)) (sym c (mvMat.sub9 A) n l 0) (symNeZero n l 0 hc valNeZero43)
    (symA2 c (mvMat.sub9 A) n l 0) (fun i => i) (prodSubms3 c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.normBd6 v).trans hR)])
  rw [kronT.zMod21, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith
end APF.FlatR.ProdAbove
end
end

/- P.M29215 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
open RMA CAT0
section
namespace DegDeg
end DegDeg
open ExpBd.EffIneq.FilHtBd.DegDeg
open APF.ArakDeg
variable {A:AGG} (d:ArakDeg A)
/-- 推出d.IsCoprimeMass C -/
theorem massFin {C₀ C:ℝ} (h₀:0 ≤ C₀) (gam :
    d.LogDeg C₀)
    (hC:16*C₀+416 ≤ C):d.IsCoprimeMass C := by
  intro k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp),
      ResTriv.errBd d E h₀ gam hC hp⟩
/-- 推出d.IsCoprimeMass C -/
theorem arFin {C:ℝ} (hC:16*90+416 ≤
    C):d.IsCoprimeMass C :=
  ExpBd.EffIneq.FilHtBd.massFin d (h₀ := by norm_num)
      (gam := ExpBd.EffIneq.FilHtBd.eNNRealToRealNonneg d
      (le_refl (90:ℝ))) hC
/-- 加权度数中有d.PrimesLog3 C -/
theorem finA7 {C₀ C:ℝ} (hC₀ :
    d.LogDeg C₀)
    (hC:C₀+96 ≤ C):d.PrimesLog3 C := by
  intro k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
/-- 加权度数中有d.PrimesLog3 C -/
theorem arithFin {C:ℝ} (hC:90+96 ≤
    C):d.PrimesLog3 C :=
  ExpBd.EffIneq.FilHtBd.finA7 d (hC₀ :=
      ExpBd.EffIneq.FilHtBd.eNNRealToRealNonneg d
      (le_refl (90:ℝ))) hC
/-- 由单调性得d.SuppMonomialH C -/
theorem finRangeA {C₁ C₂ C₃ C:ℝ} (star :
    d.PrimesIsCoprime C₁)
    (hC₁:0 ≤ C₁) (gam:d.Log6 C₂) (hC₂:0 ≤ C₂) (hValuePos_31:0 ≤ C₃)
    (sections2: ∀ (z:A.M.F) (R:ℕ) (x:ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
      d.ratDefect (AGG.sub37 z R) (mat110 x R) ≤ z.mom1*Real.log |(x:ℝ)| + C₃*R^2 *
          Real.log (2*R)) (hC:C₁+8*C₂+2*C₃+329 ≤ C):d.SuppMonomialH C := by
  intro a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h:FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx:(1:ℚ) ≤ c/a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c/a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2*E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2*E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2*E.sumR+2*R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4*R₀+3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2*R₀+2)*(2*R₁)+(2*E.sumR+2*R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀:(R₀:ℝ) ≤ E.sumR := by exact_mod_cast (by omega:R₀ ≤ E.sumR)
  have n₁:(R₁:ℝ) ≤ E.sumR := by exact_mod_cast (by omega:R₁ ≤ E.sumR)
  have r₀:(1:ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁:(0:ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR:ℝ) = n at *
  have hn:1 ≤ n := r₀.trans n₀
  have two:0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀:Real.log 2 ≤ Real.log (2*n) := Real.log_le_log two_pos (by linarith)
  have l₁:Real.log (2*R₀) ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by linarith)
  have l₂:Real.log (2*(2*n)) ≤ 2*Real.log (2*n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃:0 ≤ Real.log (2*R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2*n) = L at *
  have hL:0 ≤ L := two.trans l₀
  have expE:n^2*L ≤ n^3*L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁:Real.log 2*(R₁*n) ≤ L*(n*n) := by gcongr
  have e₂:Real.log 2*(4*R₁*(n+R₀)) ≤ L*(4*n*(n+n)) := by gcongr
  have e₃:2*R₁*(C₃*R₀^2*Real.log (2*R₀)+3*lamBinEnt (4*R₀+3)) ≤
      2*n*(C₃*n^2*L+3*(32*n^2*L)) := by
    have := valNonneg22 (4*R₀+3)
    gcongr
  have e₄:C₂*(2*n)^2*Real.log (2*(2*n)) ≤ C₂*(2*n)^2*(2*L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity:0 ≤ n^3*L)
  have e₈:0 ≤ (R₁:ℝ)^2*Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
/-- 推出d.SuppMonomialH C -/
theorem arRange {C:ℝ} (hC:200+8*90
    + 2*160+329 ≤ C) :
    d.SuppMonomialH C :=
  ExpBd.EffIneq.FilHtBd.finRangeA d (star :=
      ExpBd.EffIneq.FilHtBd.mulLeNonnegRightNonneg d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (gam := ExpBd.EffIneq.FilHtBd.logBd58 d
                                        (le_refl (90:ℝ)))
      (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sections2 := fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx) hC
end
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M92681 -/
section
section
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
/-- 线性组合得d.NumMap C -/
theorem degLog4 {A:AGG} (d:ArakDeg A) {C:ℝ} (hP:(3+4 * √gsRealA)*Real.pi ≤ C)
    (hC:16*90+416 ≤ C):d.NumMap C :=
  ⟨by linarith, finInlBd d hP, degLog3 d (by linarith), arBox d (by linarith),
    arGam d (by linarith), arShare d (by linarith), hpLeSum d
                              (by linarith),
    arFin d hC, arithFin d (by linarith), arRange d (by linarith)⟩
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M61322 -/
section
section
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
/-- 化简得gsRealA=3 -/
theorem gsReal8:gsRealA = 3 := by
  have h := APF.gsEqFac 2
  norm_num [Nat.doubleFactorial] at h
  simpa [APF.gsRealA] using h
/-- 推出(3+4*√gsRealA)*Real.pi≤2000 -/
theorem gsRealBd:(3+4 * √gsRealA)*Real.pi ≤ 2000 := by
  rw [gsReal8]
  have s0:0 ≤ √(3:ℝ) := Real.sqrt_nonneg 3
  have s2: √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have s: √(3:ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith:3+4 * √(3:ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith
/-- 滤过积分中有d.NumMap 2000 -/
theorem degLog2 {A:AGG} (d:ArakDeg A):d.NumMap 2000 :=
  degLog4 d gsRealBd (by norm_num)
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M99404 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {A B ι κ ι' κ':Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F:Flat)
/-- 由单调性估计积的上界 -/
private theorem expBd244 {x R c G:ℝ} (hx:0 ≤ x) (hR:0 ≤ R) (hc:0 ≤ c) (hG:0 < G) :
    x*Real.exp (Real.pi*R*c/G) ≤ x*Real.exp (7*R*c/G) := by
  have:Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr
/-- 构造adjMat的见证 -/
theorem adjMat {s R G:ℝ} (hG:0 < G) (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ) (b':κ' → mvMat B)
    (a':ι' → mvMat B) (m':Matrix κ' ι' ℚ) (hR:0 ≤ R) (hb: ∀ k, (b k).idealMem ≤ R) (ha: ∀ i, (a i).idealMem ≤ R)
    (hb': ∀ k, (b' k).idealMem ≤ R) (ha': ∀ i, (a' i).idealMem ≤ R) [Nonempty A] [Nonempty B] :
    let P := (adjE s (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (adjE s b a m).ex F G*(adjE s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q*Real.exp (7*R *
      (Real.log (Fintype.card (ι × ι'))+Real.log (Fintype.card (κ × κ')))/G) :=
  ⟨ProdOnePropext.adjIdBd F b a m b' a' m' hG, (ProdOnePropext.adjBd4 F b a m b' a' m' hG hR
    (fun k l => ((b k).normBd6 l).trans (hb k)) (fun i l => ((a i).normBd6 l).trans (ha i))
    (fun k l => ((b' k).normBd6 l).trans (hb' k)) fun i l => ((a' i).normBd6 l).trans (ha' i)).trans
    (expBd244 (mul_nonneg (kronT.valNonneg16 ..) (kronT.valNonneg16 ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩
/-- 把ex化为积 -/
theorem mul69 (s G:ℝ) (t u:mvMat A) (t' u':mvMat B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G*(evalEqZero s t' u').ex F G :=
  ProdOnePropext.mul69 F s G t u t' u'
/-- 把ex化为积 -/
theorem adjEqExp4 (s G c d:ℝ) (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ) :
    (adjE s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c+d)/G)*(adjE s b a m).ex F G := add_comm d c ▸ adjEqExp F b a m d c
/-- 将ex展开为连乘 -/
theorem prodEqProd {P:Type} [Fintype P] [DecidableEq P] {A:P → Type} [∀ p, Fintype (A p)] (s G:ℝ)
    (t u: ∀ p, mvMat (A p)) :
    (evalEqZero s (mvMat.prodSubms t) (mvMat.prodSubms u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := ProdOnePropext.prodEqProd F s G t u
/-- 用ex控制基数 -/
theorem prodSubmsGt {P:Type} [Fintype P] [DecidableEq P] (s:ℝ) {G:ℝ} (hG:0 < G) (t:mvMat A)
    (a:ι → mvMat A):(adjE s (fun _:Unit => t) a fun _ _ => 1).ex F G^Fintype.card P ≤
      (adjE s (fun _:Unit => mvMat.prodSubms fun _:P => t) (fun f:P → ι => mvMat.prodSubms fun p => a (f p))
        fun _ _ => 1).ex F G := ProdOnePropext.prodSubmsGt F hG t a
/-- 核验高斯模型中的evalEqZero -/
theorem zShift (s s':ℝ) (t u:mvMat A) :
    (evalEqZero (s+s') t u).ZXH ((evalEqZero s (mvMat.sub9 A) u).mul ((evalEqZero s' t (mvMat.sub9 A)).shift !₂[0, s])) :=
  ProdOnePropext.zShift s s' t u
/-- 由add_zero推得zShift2 -/
theorem zShift2 (s:ℝ) (τ u:mvMat A):(evalEqZero s τ u).ZXH ((evalEqZero s (mvMat.sub9 A) u).mul
    ((evalEqZero 0 τ (mvMat.sub9 A)).shift !₂[0, s])) := by
  simpa only [add_zero] using zShift s 0 τ u
variable {S C R C' R':Type} {𝒜 ℬ:S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰:Filter S} [𝒰.NeBot]
  {s:ℝ} {u:C → ∀ σ, mvMat (𝒜 σ)} {t:R → ∀ σ, mvMat (𝒜 σ)} {u':C' → ∀ σ, mvMat (ℬ σ)} {t':R' → ∀ σ, mvMat (ℬ σ)}
/-- 双向比较，将r₂.N化为积 -/
theorem TagMat3.mul (hs:0 < s) {r:CardMono C R} {r':CardMono C' R'} {r₂:CardMono (C × C') (R × R')} (h:TagMat3 F 𝒰 s u t r)
    (h':TagMat3 F 𝒰 s u' t' r')
    (h₂:TagMat3 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu:TendstoIdealMemH 𝒰 u) (ht:TendstoIdealMemH 𝒰 t) (hu':TendstoIdealMemH 𝒰 u') (ht':TendstoIdealMemH 𝒰 t')
    (hA: ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) (b':κ' → Tag R') (a':ι' → Tag C') (m':Matrix κ' ι' ℚ) :
    r₂.N (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m*r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := RpowBool.tendstoBd14 hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', hLamBd4, h0Aux, ha', hb'⟩ := RpowBool.tendstoBd14 hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TagTranspose.add230] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (RpowBool.tendstoGtExp (s := s) hQ (by simpa using hρ.add hLamBd4)
      (Real.log (Fintype.card (ι × ι'))+Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdOnePropext.adjBd4 F (fun k => (t (b k).c σ).up (-(s*(b k).h)))
      (fun i => (u (a i).c σ).up (s*(a i).h)) m (fun k => (t' (b' k).c σ).up (-(s*(b' k).h)))
      (fun i => (u' (a' i).c σ).up (s*(a' i).h)) m' hs (add_nonneg (h0 σ) (h0Aux σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h0Aux σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h0Aux σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdOnePropext.adjIdBd F _ _ m _ _ m' hs
/-- 逐点得r.TagMat2 τ t₀ -/
private theorem TagMat3.elimNNReal (hs:0 < s) {r:CardMono C R} (h:TagMat3 F 𝒰 s u t r) {τ t₀:R} {ρ:S → ℝ}
    (hρ:Tendsto ρ 𝒰 (𝓝 0)) (h0: ∀ σ, 0 ≤ ρ σ) (hY: ∀ᶠ σ in 𝒰, ∃ Y:kronT, Y.T ≠ 0 ∧ Y.zMod7 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).ZXH (ProdOnePropext.comapSm3 (t t₀ σ) Y)):r.TagMat2 τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k:R) (σ):(fun o:Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s*(o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s*c))) fun k => (t (b k).c σ).up (-(s*(b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (RpowBool.tendstoGtExp (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, hvAux, hq, hi⟩
  rw [e, e]
  refine (ProdOnePropext.adjBd5 F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((matComapSm ?_ (fun _ => mvMat.ZXH.reflA _) m).sumLeCard F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(mvMat.ZXH.reflA _).up (add_le_of_nonpos_right hvAux), mvMat.ZXH.reflA _]
omit [𝒰.NeBot] in
/-- 构造zModNe4的见证 -/
private theorem zModNe4 {τ t₀:R} (h₀: ∀ᶠ σ in 𝒰, (mvMat.sub9 _).ZXH (t t₀ σ))
    (hg: ∀ᶠ σ in 𝒰, (t τ σ).mvP4 F ≤ 0): ∀ᶠ σ in 𝒰, ∃ Y:kronT, Y.T ≠ 0 ∧ Y.zMod7 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).idealMem) ∧ (t τ σ).ZXH (ProdOnePropext.comapSm3 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, hvAux, hq, h⟩ := ProdOnePropext.pderivEqAeval F (t τ σ) (t τ σ).valNonneg30 (t τ σ).normBd6
  exact ⟨Y, hY, hvAux.trans_le hg, hq, h.trans (ProdOnePropext.comapZX2 h₀ Y)⟩
/-- 推出r.TagMat2 τ t₀ -/
theorem TagMat3.inrExtend (hs:0 < s) {r:CardMono C R} (h:TagMat3 F 𝒰 s u t r) (ht:TendstoIdealMemH 𝒰 t) {τ t₀:R}
    (h₀: ∀ᶠ σ in 𝒰, (mvMat.sub9 _).ZXH (t t₀ σ)) (hg: ∀ᶠ σ in 𝒰, (t τ σ).mvP4 F ≤ 0):r.TagMat2 τ t₀ :=
  h.elimNNReal F hs (ht τ) (fun σ => (t τ σ).valNonneg30) (zModNe4 F h₀ hg)
/-- 推出r₂.TagMat2 (τ,k) (t₀,k) -/
theorem TagMat3.extendEvalIff2 (hs:0 < s) {lamSm:C → ∀ σ, mvMat (𝒜 σ × ℬ σ)} {r₂:CardMono C (R × R')}
    (h:TagMat3 F 𝒰 s lamSm (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht:TendstoIdealMemH 𝒰 t) {τ t₀:R}
    (h₀: ∀ᶠ σ in 𝒰, (mvMat.sub9 _).ZXH (t t₀ σ)) (hg: ∀ᶠ σ in 𝒰, (t τ σ).mvP4 F ≤ 0) (k:R') :
    r₂.TagMat2 (τ, k) (t₀, k) :=
  h.elimNNReal F hs (ht τ) (fun σ => (t τ σ).valNonneg30) ((zModNe4 F h₀ hg).mono
    fun _ ⟨Y, hY, hvAux, hq, hi⟩ => ⟨Y, hY, hvAux, hq, (hi.mul (mvMat.ZXH.reflA _)).trans (ProdOnePropext.comapZX ..)⟩)
/-- 推出r₂.TagMat2 (k,τ) (k,t₀) -/
theorem TagMat3.extendEvalIff3 (hs:0 < s) {lamSm:C → ∀ σ, mvMat (𝒜 σ × ℬ σ)} {r₂:CardMono C (R × R')}
    (h:TagMat3 F 𝒰 s lamSm (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht:TendstoIdealMemH 𝒰 t') {τ t₀:R'}
    (h₀: ∀ᶠ σ in 𝒰, (mvMat.sub9 _).ZXH (t' t₀ σ)) (hg: ∀ᶠ σ in 𝒰, (t' τ σ).mvP4 F ≤ 0) (k:R) :
    r₂.TagMat2 (k, τ) (k, t₀) :=
  h.elimNNReal F hs (ht τ) (fun σ => (t' τ σ).valNonneg30) ((zModNe4 F h₀ hg).mono
    fun _ ⟨Y, hY, hvAux, hq, hi⟩ => ⟨Y, hY, hvAux, hq, ((mvMat.ZXH.reflA _).mul hi).trans (ProdOnePropext.comapZX3 ..)⟩)
/-- 化简得r.TagMat u u₀ -/
theorem PreTag.TagMat2.tagTranspose {r:CardMono C R} {u u₀:C} (h:r.matGroup.TagMat2 u u₀):r.TagMat u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TagTranspose.matTransposeEq] using TagTranspose.tagTranspose2 h b a m c
end APF.FlatR
end
end

/- P.M40823 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open ProdAbove
variable (F:Flat) {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] (c:mvMat A) (n:ℕ) {δ h R:ℝ}
omit [DecidableEq A] [Nonempty A] in
/-- 用和控制idealMem -/
theorem idealMemBd2 (hδ:0 ≤ δ) (hh:0 ≤ h):(recInl3 c n δ h).idealMem ≤ δ+h+c.idealMem := by
  have h0 := c.valNonneg30
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (normEqS hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.normBd6 p.2, normEqS hδ]
omit [DecidableEq A] [Nonempty A] in
/-- 高斯模型中T非零 -/
theorem recInlNeZero (hc: ∃ ω, c.T ω ≠ 0) {u:mvMat A} (hu: ∃ ω, u.T ω ≠ 0) (s:ℝ) :
    (evalEqZero s (recInl3 c n δ h) u).T ≠ 0 := symNeZero n 0 0 hc hu
omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- 用7*R*Real.log (n+1)控制积 -/
private theorem logBd378 (hR:c.idealMem ≤ R):Real.pi*R*Real.log (n+1) ≤ 7*R*Real.log (n+1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.valNonneg30.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))
omit [DecidableEq A] in
/-- 用基数控制mvP4 -/
theorem mvPLeLog (hδ:0 ≤ δ) (hh:0 ≤ h) (hc: ∃ ω, c.T ω ≠ 0) :
    (recInl3 c n δ h).mvP4 F ≤ h*Real.log (n+1)+h*Real.log (Fintype.card A) +
      n*((evalEqZero (δ+h) (mvMat.sub9 A) c).zMod7 F+(δ+h)*Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu: ∃ ω, ((mvMat.sub9 A).shift !₂[0, δ]).T ω ≠ 0 := valNeZero43
  have hd:dist (!₂[0, δ+h]:EuPl) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← add172, add_sub_cancel_left, normEqS hh]
  have hShift2:smMatSm (δ+h) (mvMat.sub9 A) ((mvMat.sub9 A).shift !₂[0, δ]) =
      (smMatSm h (mvMat.sub9 A) (mvMat.sub9 A)).shift !₂[0, δ] := by
    refine eqIffEq (smMatSm h (mvMat.sub9 A) (mvMat.sub9 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0:EuPl) + !₂[0, δ+h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, add172, add_comm h]
    · rfl
  have h₀ := zMod69 F 0 (recInl3 c n δ h) (mvMat.sub9 A)
  have h₁ := symBd F n (δ+h) !₂[0, δ+h] hc hu !₂[0, δ]
  have h₂ := symLeMod F n (δ+h) hc hu
  have hNeA:(smMatSm 0 (recInl3 c n δ h) (mvMat.sub9 A)).T ≠ 0 := symNeZero n 0 0 hc valNeZero43
  rw [← recInlEqSym, kronT.shiftEqMod F _ hNeA, hd] at h₁
  rw [hShift2, kronT.shiftEqMod F _ (valNeZero56 h valNeZero43), zEqLog F hh] at h₂
  rw [zMod69, mvMat.mvP4]
  linarith
open Classical in
omit [DecidableEq A] in
/-- 线性组合估计和的上界 -/
theorem adjLeMod (hδ:0 ≤ δ) (hh:0 ≤ h) (hc: ∃ ω, c.T ω ≠ 0) (hR:c.idealMem ≤ R) :
    (adjE (δ+h) (fun _:Unit => mvMat.prodSubms fun _:Fin (n+1) => mvMat.sub9 A)
        (fun i:Fin (n+1) => mvMat.prodSubms fun p => if p = i then mvMat.sub9 A else c) fun _ _ => 1).zMod7 F +
      (δ+h)*(n+1)*Real.log (Fintype.card A) ≤
    (evalEqZero δ (recInl3 c n δ h) (mvMat.sub9 A)).zMod7 F+δ*Real.log (Fintype.card A) +
      (δ+7*R)*Real.log (n+1) := by
  have _ := hh
  have h₁ := rowLeSym F n (δ+h) hc hR
  have h₂ := symBd F n (δ+h) !₂[0, δ] hc valNeZero43 0
  rw [dist_zero_right, normEqS hδ] at h₂
  rw [zMod69, recInlEqSym2]
  refine h₁.trans ?_
  linarith [logBd378 c n hR]
omit [DecidableEq A] [Nonempty A] in
/-- 改写估计和的上界 -/
theorem evalIffLeMod (hδ:0 < δ) (hh:0 ≤ h) (hc: ∃ ω, c.T ω ≠ 0) (hR:c.idealMem ≤ R) :
    (evalEqZero δ (recInl3 c n δ h) (c.evalIff (h/(δ+h)))).zMod7 F+δ*Real.log (Fintype.card A) ≤
      h/(δ+h)*((n+1)*((evalEqZero (δ+h) (mvMat.sub9 A) c).zMod7 F+(δ+h)*Real.log (Fintype.card A)) +
        7*R*Real.log (n+1)) +
      δ/(δ+h)*(n*((evalEqZero (δ+h) (mvMat.sub9 A) c).zMod7 F+(δ+h)*Real.log (Fintype.card A)) +
        ((evalEqZero (δ+h) (mvMat.sub9 A) (c.evalIff 0)).zMod7 F+(δ+h)*Real.log (Fintype.card A))) := by
  have hl:0 < δ+h := add_pos_of_pos_of_nonneg hδ hh
  have hs:0 ≤ h/(δ+h) := div_nonneg hh hl.le
  have ht:0 ≤ δ/(δ+h) := div_nonneg hδ.le hl.le
  have h₁ := symBd2 F n (δ+h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (symLeMod2 F n (δ+h) hc hR).trans (add_le_add_right (logBd378 c n hR) _)
  have hB := (symLeMod F n (δ+h) (u := c.evalIff 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [zMod69, zMod69, zMod69, recInlEqSym2]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))
end APF.FlatR
end
end

/- P.M84477 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatLeTop
variable {A:Type} [Fintype A] (F:Flat)
omit [Fintype A] in
/-- 将evalIff写作e.evalIff值 -/
theorem evalIffE (e:mvMat A) (a b:ℝ):(e.evalIff a).evalIff b = e.evalIff (b*a) := by
  simp only [mvMat.evalIff, smul_smul, mul_assoc]
omit [Fintype A] in
/-- 化简得e.up 0=e -/
theorem onePtE2 (e:mvMat A):e.up 0 = e := by
  simp only [mvMat.up, add_zero]
omit [Fintype A] in
/-- 按定义，把evalIff化为up -/
theorem evalIffId14 (e:mvMat A) (c t:ℝ):(e.up c).evalIff t = (e.evalIff t).up (t*c) := by
  simp only [mvMat.up, mvMat.evalIff, mul_add]
  rfl
/-- 把evalIff化为mvMat.sub9 -/
theorem evalIffId6 (t:ℝ):(mvMat.sub9 A).evalIff t = mvMat.sub9 A := by
  simp only [mvMat.sub9, mvMat.evalIff, smul_zero, mul_zero]
/-- 化简得(mvMat.sub9 A).idealMem=0 -/
theorem idealEqZero:(mvMat.sub9 A).idealMem = 0 := by
  simp [mvMat.sub9, mvMat.idealMem]
/-- 将mvMat.prodSubms化为up -/
theorem prodSubmsId {P:Type} [Fintype P] {B:P → Type} (e: ∀ p, mvMat (B p)) (c:P → ℝ) :
    (mvMat.prodSubms fun p => (e p).up (c p)) = (mvMat.prodSubms e).up (∑ p, c p) := by
  simp only [mvMat.prodSubms, mvMat.up, sum_add_distrib]
  rfl
/-- 推出∃ω,(mvMat.sub9 A).T ω≠0 -/
theorem valNeZero43 [Nonempty A]: ∃ ω, (mvMat.sub9 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1:(mvMat.sub9 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [mvMat.sub9] at h1
/-- 化简证T非零 -/
theorem valNeZero156 (s:ℝ) {u:mvMat A} (hu: ∃ ω, u.T ω ≠ 0):(evalEqZero s (mvMat.sub9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1:(evalEqZero s (mvMat.sub9 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [evalEqZero, intE2, kronT.up, mvMat.sub9, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1
/-- 逐点，把evalEqZero化为evalIff -/
theorem evalIff11 (s t:ℝ) (τ u:mvMat A):evalEqZero (t*s) (τ.evalIff t) (u.evalIff t) = (evalEqZero s τ u).evalIff t := by
  simp only [evalEqZero, intE2, kronT.up, kronT.evalIff, kronT.leftInvSourceEq, mvMat.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring
/-- 把zMod7化为积 -/
theorem evalIffEqMod (hF:F.IsPoslyHomog) (s:ℝ) {t:ℝ} (ht:0 ≤ t) (τ u:mvMat A) :
    (evalEqZero (t*s) (τ.evalIff t) (u.evalIff t)).zMod7 F = t*(evalEqZero s τ u).zMod7 F := by
  rw [evalIff11, kronT.evalIffEqMod2 F hF _ ht]
/-- 环化简，把zMod7化为和 -/
theorem zMod86 (s c:ℝ) (τ u:mvMat A):(evalEqZero s (τ.up c) u).zMod7 F = (evalEqZero s τ u).zMod7 F+c := by
  rw [← kronT.zMod21]
  congr 1
  simp only [evalEqZero, intE2, kronT.up, mvMat.up]
  congr 1
  ring
/-- 把mvP4化为积 -/
theorem evalIffEqMvP (hF:F.IsPoslyHomog) {t:ℝ} (ht:0 ≤ t) (τ:mvMat A):(τ.evalIff t).mvP4 F = t*τ.mvP4 F := by
  have h := evalIffEqMod F hF 0 ht τ (mvMat.sub9 A)
  rwa [mul_zero, evalIffId6] at h
/-- 推出(τ.up c).mvP4 F=τ.mvP4 F+c -/
theorem mvP114 (c:ℝ) (τ:mvMat A):(τ.up c).mvP4 F = τ.mvP4 F+c := zMod86 F 0 c τ _
/-- 推出a.ex F G=Real.exp (a.zMod7 F/G) -/
theorem exp7 {a:kronT} (h:a.T ≠ 0) (G:ℝ):a.ex F G = Real.exp (a.zMod7 F/G) := by simp [kronT.ex, h]
/-- 改写证zMod7为零 -/
theorem zEqZero6 [Nonempty A] {s:ℝ} (hs:0 ≤ s):(evalEqZero s (mvMat.sub9 A) (mvMat.sub9 A)).zMod7 F = 0 := by
  have h := one13 (A := A) F hs 1
  rwa [exp7 F (valNeZero156 s valNeZero43), div_one, Real.exp_eq_one_iff] at h
/-- 用和控制zMod7 -/
theorem zModBd11 (s:ℝ) {τ u:mvMat A} (h:(evalEqZero s τ u).T ≠ 0) (hu: ∃ ω, u.T ω ≠ 0)
    (hτ:(evalEqZero 0 τ (mvMat.sub9 A)).T ≠ 0) :
    (evalEqZero s τ u).zMod7 F ≤ (evalEqZero s (mvMat.sub9 A) u).zMod7 F+τ.mvP4 F := by
  have cut := kronT.ZXH.zModBd F (zShift2 s τ u) h
  rwa [kronT.submatId7 F (valNeZero156 s hu) (by exact hτ), kronT.shiftEqMod F _ hτ] at cut
/-- 用和控制zMod7 -/
theorem zModBd12 (a:kronT) (h:a.T ≠ 0) (y y':a.V → EuPl) (w w': ∀ v, a.X v → ℝ) (c c':ℝ) {θ:ℝ}
    (hθ:θ ∈ Set.Icc (0:ℝ) 1) :
    (a.leftInvSourceEq ((1-θ) • y+θ • y') ((1-θ) • w+θ • w') ((1-θ)*c+θ*c')).zMod7 F ≤
      (1-θ)*(a.leftInvSourceEq y w c).zMod7 F+θ*(a.leftInvSourceEq y' w' c').zMod7 F := by
  have key := kronT.addLePow11 F a y y' w w' c c' hθ one_pos
  rw [exp7 F (by exact h), exp7 F (by exact h), exp7 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key
/-- 用和控制zMod7 -/
theorem evalIffBd3 {τ u:mvMat A} (h:(evalEqZero 0 τ u).T ≠ 0) (s s' a a':ℝ) {θ:ℝ}
    (hθ:θ ∈ Set.Icc (0:ℝ) 1) :
    (evalEqZero ((1-θ)*s+θ*s') τ (u.evalIff ((1-θ)*a+θ*a'))).zMod7 F ≤
      (1-θ)*(evalEqZero s τ (u.evalIff a)).zMod7 F+θ*(evalEqZero s' τ (u.evalIff a')).zMod7 F := by
  refine le_of_eq_of_le ?_ (zModBd12 F (evalEqZero 0 τ u) h (evalEqZero s τ (u.evalIff a)).y (evalEqZero s' τ (u.evalIff a')).y
    (evalEqZero s τ (u.evalIff a)).wt (evalEqZero s' τ (u.evalIff a')).wt (evalEqZero s τ (u.evalIff a)).finsuppStrictBd (evalEqZero s' τ (u.evalIff a')).finsuppStrictBd hθ)
  congr 1
  simp only [evalEqZero, intE2, kronT.up, kronT.leftInvSourceEq, mvMat.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1-θ) • (τ.d l + !₂[0, s])+θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1-θ) • a • u.d l+θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1-θ)*τ.wt l x+θ*τ.wt l x
      ring
    | inr l =>
      change _*u.wt l x = (1-θ)*(a*u.wt l x)+θ*(a'*u.wt l x)
      ring
  · ring
end APF.FlatR.FlatLeTop
end
end

/- P.M30559 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatLeTop
section rank
variable {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R) {ι μ:Type} [Fintype ι] [Fintype μ]
/-- 用和控制r.mat112 -/
theorem matBd139 (b:R) (a:μ ⊕ ι → C) :
    r.mat112 (fun _:Unit => b) a ≤ r.mat112 (fun _:Unit => b) (a ∘ .inl)+r.mat112 (fun _:Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _:Unit => b) (fun _:Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _:Unit => b) fun _:Unit => b) (fun _:Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod:(Matrix.of fun (_:Unit) (_:Unit ⊕ Unit) => (1:ℚ)) *
      Matrix.fromBlocks (fun (_:Unit) (_:μ) => (1:ℚ)) 0 0 (fun (_:Unit) (_:ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row
/-- 验证和满足r.mat112 -/
theorem matBd197 (b:R) (a:ι → C) {e:μ → ι} (he:Function.Injective e) :
    r.mat112 (fun _:Unit => b) a + ∑ m, r.ackMem b (a (e m)) ≤
      r.mat112 (fun _:Unit => b) (a ∘ e) + ∑ i, r.ackMem b (a i) := by
  classical
  let E:μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1:r.mat112 (fun _:Unit => b) (a ∘ E) = r.mat112 (fun _:Unit => b) a :=
    congrArg NNReal.toReal (r.reindexA (fun _:Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := matBd139 r b (a ∘ E)
  have h3 := r.ackMemBd (fun _:Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4: ∑ i, r.ackMem b (a i) = ∑ m, r.ackMem b (a (e m)) + ∑ i, r.ackMem b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5:(a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold PreTag.mat112 at h2 ⊢
  linarith
end rank
/-- 将r.ackMem化为积 -/
theorem ackEqExp4 {C R:Type} {r:CardMono C R} (hr:r.LocSm2) (b:Tag R) (c:C) (h:ℝ) :
    r.ackMem b ⟨c, h⟩ = Real.exp h*r.ackMem b ⟨c, 0⟩ := by
  have key := hr.col (fun _:Unit => b) (fun _:Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, PreTag.ackMem] using key
/-- 由adjE构造adjSubmodules -/
def adjSubmodules {A:Type} [Fintype A] (l:ℝ) (c:mvMat A) (n:ℕ):kronT :=
  adjE l (fun _:Unit => mvMat.prodSubms fun _:Fin (n+1) => mvMat.sub9 A)
    (fun i:Fin (n+1) => mvMat.prodSubms fun p => if p = i then mvMat.sub9 A else c) fun _ _ => 1
/-- 由adjE构造adj5 -/
def adj5 {A:Type} [Fintype A] (l:ℝ) (c:mvMat A) (β:ℝ):kronT :=
  adjE l (fun _:Unit => mvMat.sub9 A) (fun o:Bool => if o then c.up β else mvMat.sub9 A) fun _ _ => 1
/-- 通过prodSubms构造cardLeN -/
def cardLeN {A P:Type} [Fintype A] [Fintype P] (c:mvMat A) (f:P → Bool):mvMat (P → A) :=
  mvMat.prodSubms fun p => if f p then c else mvMat.sub9 A
/-- 将up写作mvMat.prodSubms值 -/
theorem sumEqProdSubms {A P:Type} [Fintype A] [Fintype P] (c:mvMat A) (f:P → Bool) (l β:ℝ) :
    (cardLeN c f).up (l * ∑ p, if f p then β else 0) =
      mvMat.prodSubms fun p => if f p then c.up (l*β) else mvMat.sub9 A := by
  rw [cardLeN, mul_sum, ← prodSubmsId]
  congr 1
  funext p
  cases f p <;> simp [onePtE2]
/-- 分情形时用基数控制idealMem -/
theorem idealLeCard {A P:Type} [Fintype A] [Fintype P] (c:mvMat A) (f:P → Bool) :
    (cardLeN c f).idealMem ≤ Fintype.card P*c.idealMem := by
  refine (mvMat.prodLeSum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [idealEqZero] using c.valNonneg30
  · simp
variable (F:Flat) {S:Type} (𝒰:Ultrafilter S) {𝒜:S → Type} [∀ σ, Fintype (𝒜 σ)] {l P:ℝ}
  {c: ∀ σ, mvMat (𝒜 σ)}
/-- 由单调性核对Tendsto条件 -/
theorem tendstoGtProdSubms {ι:Type} [Fintype ι] [DecidableEq ι] (hA: ∀ᶠ σ in (𝒰:Filter S), Nonempty (𝒜 σ))
    (hl:0 < l) (hP:Tendsto (fun σ => (evalEqZero l (mvMat.sub9 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f:ι → Bool) :
    Tendsto (fun σ => (evalEqZero l (mvMat.prodSubms fun _:ι => mvMat.sub9 (𝒜 σ)) (cardLeN (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [cardLeN, prodEqProd]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (one13 F hl.le l).symm)
  · exact hP
/-- 选取N控制指数 -/
theorem tendstoLeExp (hA: ∀ᶠ σ in (𝒰:Filter S), Nonempty (𝒜 σ)) (hl:0 < l)
    (hc:Tendsto (fun σ => (c σ).idealMem) 𝒰 (𝓝 0))
    (hP:Tendsto (fun σ => (evalEqZero l (mvMat.sub9 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T:ℝ}
    (hT:Tendsto (fun σ => (adj5 l (c σ) (l*β)).ex F l) 𝒰 (𝓝 T)) (n:ℕ) :
    ∃ N, Tendsto (fun σ => (adjSubmodules l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T^(n+1)+(n+1)*(Real.exp β*P)^n ≤ Real.exp β^n*N+(Real.exp β*P+1)^(n+1) := by
  have inf4 := tendstoGtProdSubms F 𝒰 (ι := Fin (n+1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := exDataAtToNNReal F 𝒰 hl (fun (f:Fin (n+1) → Bool) σ => cardLeN (c σ) f)
    (fun (_:Unit) σ => mvMat.prodSubms fun _:Fin (n+1) => mvMat.sub9 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => mvMat.valNonneg30 _) (fun σ => idealLeCard _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => mvMat.valNonneg30 _) (fun σ => mvMat.prodLeSum _) (by simp [idealEqZero]))
    fun f _ => ⟨_, (inf4 f).eventually_le_const (lt_add_one _)⟩
  let a:(Fin (n+1) → Bool) → Tag (Fin (n+1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e:Fin (n+1) → Fin (n+1) → Bool := fun i p => !decide (p = i)
  have he:Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have honeA (f):r.ackMem ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β*P else 1 := by
    rw [ackEqExp4 hshift, tendsto_nhds_unique (hr.ackMem F f ()) (inf4 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have hallAux: ∑ f, r.ackMem ⟨(), 0⟩ (a f) = (Real.exp β*P+1)^(n+1) := by
    simp only [honeA]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o:Bool) => if o then Real.exp β*P else 1]
    simp
  have hsome: ∑ i, r.ackMem ⟨(), 0⟩ (a (e i)) = (n+1)*(Real.exp β*P)^n := by
    have h (i):r.ackMem ⟨(), 0⟩ (a (e i)) = (Real.exp β*P)^n := by
      rw [honeA, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have hbig:T^(n+1) ≤ r.mat112 (fun _:Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _:Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := prodSubmsGt F (P := Fin (n+1)) l hl (mvMat.sub9 (𝒜 σ))
      fun o:Bool => if o then (c σ).up (l*β) else mvMat.sub9 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, onePtE2, a, sumEqProdSubms, adj5] using h
  refine ⟨r.mat112 (fun _:Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _:Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [onePtE2, adjSubmodules, cardLeN, e]
  · have hupAux:a ∘ e = Tag.up (n*β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _:Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n*β)
    have split := matBd197 r ⟨(), 0⟩ a he
    rw [hallAux, hsome, hupAux] at split
    rw [Real.exp_nat_mul] at hcol
    unfold PreTag.mat112 at split hbig ⊢
    linarith
/-- 清分母时用N控制乘(n+1)的积 -/
theorem powLeN {T N E P:ℝ} {n:ℕ} (hT:0 ≤ T) (hE:0 < E) (hP:0 < P) (hn:n+1 ≤ E*P)
    (h:T^(n+1)+(n+1)*(E*P)^n ≤ E^n*N+(E*P+1)^(n+1)) :
    (n+1)*P^n*(T-E*P-(n+1)/(E*P)) ≤ N := by
  set Q := E*P with hQ
  have hAevalGtElim:0 < Q := mul_pos hE hP
  set u := (n+1:ℝ)/Q with hu
  have hu0:0 ≤ u := by positivity
  have hu1:u ≤ 1 := (div_le_one hAevalGtElim).2 hn
  have hCastEqMvP:u*Q = n+1 := div_mul_cancel₀ _ hAevalGtElim.ne'
  have lower:Q^(n+1)+(n+1)*Q^n*(T-Q) ≤ T^(n+1) := by
    simpa using pow_add_mul_le_add_pow (b := T-Q) hAevalGtElim.le (by linarith) (n+1)
  have upper:(Q+1)^(n+1) ≤ Q^(n+1)*(1+u+u^2) := by
    have h1:1+1/Q ≤ Real.exp (1/Q) := by linarith [Real.add_one_le_exp (1/Q)]
    have h2:Real.exp (1/Q)^(n+1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q+1)^(n+1) = Q^(n+1)*(1+1/Q)^(n+1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q^(n+1)*Real.exp (1/Q)^(n+1) := by gcongr
      _ ≤ Q^(n+1)*(1+u+u^2) := by
          rw [h2]
          gcongr
          linarith
  have expand:Q^(n+1)*(1+u+u^2) = Q^(n+1)+(n+1)*Q^n+(n+1)*Q^n*u := by
    rw [← hCastEqMvP]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have hpowA:E^n*((n+1)*P^n*(T-Q-u)) = (n+1)*Q^n*(T-Q)-(n+1)*Q^n*u := by
    rw [hQ, mul_pow]
    ring
  linarith
end APF.FlatR.FlatLeTop
end
end

/- P.M78003 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SlopeLeArith
/-- 选取L满足Tendsto -/
theorem tendstoGt21 {g:ℝ → ℝ} {B:ℝ} (hg:ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB: ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ B): ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0:0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti:AntitoneOn (fun x => g x-2*B*x) (Set.Ioo 0 (1/2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1:y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2:(g 1-g y)/(1-y) ≤ 2*B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y-2*B*y ≤ g x-2*B*x
    linarith
  have bdd:BddAbove ((fun x => g x-2*B*x) '' Set.Ioo 0 (1/2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x-2*B*x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2:Tendsto (fun x:ℝ => 2*B*x) (𝓝[>] 0) (𝓝 (2*B*0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩
variable {A ι κ:Type} [Fintype A] [Fintype ι] [Fintype κ] (F:Flat)
  (b:κ → mvMat A) (β:κ → ℝ) (a:ι → mvMat A) (α:ι → ℝ) (m:Matrix κ ι ℚ)
/-- 由adjE构造evalIff7 -/
def evalIff7 (η:ℝ):kronT := adjE 1 (fun k => ((b k).evalIff η).up (-β k)) (fun i => ((a i).evalIff η).up (α i)) m
/-- 用y定义adj17 -/
def adj17 (η:ℝ):(adjE 1 b a m).V → EuPl := (evalIff7 b β a α m η).y
/-- 用权重定义adj15 -/
def adj15 (η:ℝ): ∀ v, (adjE 1 b a m).X v → ℝ := (evalIff7 b β a α m η).wt
/-- 把evalIff7化为leftInvSourceEq -/
theorem evalIffEqAdj (η:ℝ) :
    evalIff7 b β a α m η = (adjE 1 b a m).leftInvSourceEq (adj17 b β a α m η) (adj15 b β a α m η) (adjE 1 b a m).finsuppStrictBd := rfl
/-- 逐点证adj17保持加法 -/
theorem adj7 (x y θ:ℝ) :
    adj17 b β a α m ((1-θ)*x+θ*y) = (1-θ) • adj17 b β a α m x+θ • adj17 b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0:EuPl) + !₂[0, 1] = (1-θ) • ((0:EuPl) + !₂[0, 1])+θ • ((0:EuPl) + !₂[0, 1])
    module
  · change ((1-θ)*x+θ*y) • (b l.1).d l.2 + !₂[0, 1] =
      (1-θ) • (x • (b l.1).d l.2 + !₂[0, 1])+θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0:EuPl) = (1-θ) • (0:EuPl)+θ • (0:EuPl)
    module
  · change ((1-θ)*x+θ*y) • (a l.1).d l.2 = (1-θ) • (x • (a l.1).d l.2)+θ • (y • (a l.1).d l.2)
    module
/-- 逐点证adj15保持加法 -/
theorem adjIdId5 (x y θ:ℝ) :
    adj15 b β a α m ((1-θ)*x+θ*y) = (1-θ) • adj15 b β a α m x+θ • adj15 b β a α m y := by
  have hw (p q:ℝ):((1-θ)*x+θ*y)*p+q = (1-θ)*(x*p+q)+θ*(y*p+q) := by ring
  have hw' (p:ℝ):((1-θ)*x+θ*y)*p = (1-θ)*(x*p)+θ*(y*p) := by ring
  have h0:(0:ℝ) = (1-θ)*0+θ*0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
/-- 用和控制ex -/
theorem evalIffBd (x y:ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) :
    (evalIff7 b β a α m ((1-θ)*x+θ*y)).ex F 1 ≤
      (1-θ)*(evalIff7 b β a α m x).ex F 1+θ*(evalIff7 b β a α m y).ex F 1 := by
  have h := kronT.addLePow11 F (adjE 1 b a m) (adj17 b β a α m x) (adj17 b β a α m y) (adj15 b β a α m x)
    (adj15 b β a α m y) (adjE 1 b a m).finsuppStrictBd (adjE 1 b a m).finsuppStrictBd hθ one_pos
  rw [← adj7, ← adjIdId5, ← add_mul, sub_add_cancel, one_mul, ← evalIffEqAdj, ← evalIffEqAdj, ← evalIffEqAdj] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (kronT.valNonneg16 ..)
    (kronT.valNonneg16 ..) (sub_add_cancel ..))
/-- 由evalIff7推得adjEqEvalIff -/
theorem adjEqEvalIff (hF:F.IsPoslyHomog) {s:ℝ} (hs:0 < s) (δ:ℝ) :
    (adjE s (fun k => ((b k).evalIff δ).up (-(s*β k))) (fun i => ((a i).evalIff δ).up (s*α i)) m).ex F s =
      (evalIff7 b β a α m (δ/s)).ex F 1 := by
  rw [evalIff7, ← evalIffId3 F hF hs 1 1]
  simp only [TagTranspose.evalIffE5, TagTranspose.evalIffE, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]
/-- 把ex化为积 -/
theorem exp42 (s G c d:ℝ) (t u:mvMat A) :
    (evalEqZero s (t.up d) (u.up c)).ex F G = Real.exp ((c+d)/G)*(evalEqZero s t u).ex F G := by
  rw [← adjIdId, ← adjIdId, adjEqExp4]
/-- 用指数控制ex -/
theorem evalIffLeExp {η R B:ℝ} (hη:η ∈ Set.Ioc (0:ℝ) 1) (hR:0 ≤ R) (hb: ∀ k, (b k).idealMem ≤ R)
    (ha: ∀ i, (a i).idealMem ≤ R) (hB: ∀ k i, (evalEqZero 1 ((b k).evalIff η) ((a i).evalIff η)).ex F 1 ≤ B) :
    (evalIff7 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k)/(1+4*R))*B^(1/(1+4*R)))^(1+4*R) := by
  have hG:0 < 1+4*R := by positivity
  have hradAux (e:mvMat A) (he:e.idealMem ≤ R) (c:ℝ):((e.evalIff η).up c).idealMem ≤ R :=
    (e.evalIffEqMul3 hη.1.le).trans_le ((mul_le_of_le_one_left e.valNonneg30 hη.2).trans he)
  rw [kronT.pow34 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (kronT.valNonneg16 ..) ?_ hG.le
  refine (sumBd51 F zero_le_one _ _ m (fun k => hradAux _ (hb k) _) (fun i => hradAux _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [exp42, kronT.pow34 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kronT.valNonneg16 ..) (hB k i) (by positivity)) (Real.exp_pos _).le
end APF.FlatR.SlopeLeArith
end
end

/- P.M92021 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {D S C R:Type}
/-- 高斯模型中f的收敛性 -/
private theorem tendsto8 {𝒟:Ultrafilter D} {𝒱:Ultrafilter S} {f:D × S → ℝ} {g:D → ℝ} {a:ℝ}
    (h: ∀ᶠ m in (𝒟:Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg:Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (isHomEqMat 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => filterIff3.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm hMsSet
  exact hm (hU.2.mem_nhds hMsSet)
/-- 用evalIff定义injEqMap -/
def injEqMap {𝒜:S → Type} (u:C → ∀ σ, mvMat (𝒜 σ)) (c:C) (z:ℕ × S):mvMat (𝒜 z.2) :=
  (u c z.2).evalIff (1/(z.1+1))
/-- 要求存在B控制idealMem -/
def IdealMem (𝒱:Filter S) {𝒜:S → Type} (u:C → ∀ σ, mvMat (𝒜 σ)):Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).idealMem ≤ B
/-- 要求存在B控制ex -/
def IocEvalIffH (F:Flat) (𝒱:Filter S) {𝒜:S → Type} [∀ σ, Fintype (𝒜 σ)] (u:C → ∀ σ, mvMat (𝒜 σ))
    (t:R → ∀ σ, mvMat (𝒜 σ)):Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ σ in 𝒱, (evalEqZero 1 ((t k σ).evalIff η) ((u c σ).evalIff η)).ex F 1 ≤ B
variable {F:Flat} (hF:F.IsPoslyHomog) {𝒱:Ultrafilter S} {𝒜:S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u:C → ∀ σ, mvMat (𝒜 σ)} {t:R → ∀ σ, mvMat (𝒜 σ)}
/-- 高斯模型中极限为零 -/
private theorem tendstoGtLam20:Tendsto (fun m:ℕ => (1:ℝ)/(m+1)) elimNe (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
omit [(σ : S) → Fintype (𝒜 σ)] in
/-- 构造TendstoIdealMemH所需见证 -/
theorem IdealMem.arFm3 (h:IdealMem (𝒱:Filter S) u) :
    TendstoIdealMemH (A := fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) (injEqMap u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim:Tendsto (fun z:ℕ × S => (1:ℝ)/(z.1+1)*B) (isHomEqMat elimNe 𝒱) (𝓝 0) :=
    tendsto8 (g := fun m:ℕ => (1:ℝ)/(m+1)*B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendstoGtLam20.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => mvMat.valNonneg30 _) (filterIff3.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ:(0:ℝ) ≤ 1/(m+1) := by positivity
  exact ((u c σ).evalIffEqMul3 hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)
omit [∀ σ, Fintype (𝒜 σ)] in
/-- 选取B控制idealMem -/
private theorem IdealMem.iocLeB (h:IdealMem (𝒱:Filter S) u) {ι:Type} [Fintype ι] (c:ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱:Filter S), ∀ i, (u (c i) σ).idealMem ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩
/-- 选取B控制ex -/
private theorem IocEvalIffH.iocLeB (h:IocEvalIffH F (𝒱:Filter S) u t) {ι κ:Type} [Fintype ι] [Fintype κ]
    (c:ι → C) (r:κ → R): ∃ B, ∀ η ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ σ in (𝒱:Filter S), ∀ k i,
      (evalEqZero 1 ((t (r k) σ).evalIff η) ((u (c i) σ).evalIff η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p:κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩
section EtaleCoordinatesFrameCurParData
variable (F u t) {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ)
/-- 用ex定义val -/
private def val (η:ℝ) (σ:S):ℝ :=
  (SlopeLeArith.evalIff7 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1
variable {F u t}
/-- 选取B控制val -/
private theorem iocLeB2 (hu:IdealMem (𝒱:Filter S) u) (ht:IdealMem (𝒱:Filter S) t)
    (hb:IocEvalIffH F (𝒱:Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ σ in (𝒱:Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨carrier21, evalAux82⟩ := hu.iocLeB fun i => (a i).c
  obtain ⟨MatHyp, hValEq⟩ := ht.iocLeB fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.iocLeB (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (evalAux82.and (hValEq.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    SlopeLeArith.evalIffLeExp F _ _ _ _ m (R := max 0 (max carrier21 MatHyp)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩
/-- 选取函数G满足Tendsto -/
private theorem iocMem (hu:IdealMem (𝒱:Filter S) u) (ht:IdealMem (𝒱:Filter S) t)
    (hb:IocEvalIffH F (𝒱:Filter S) u t): ∃ (G:ℝ → ℝ) (L:ℝ),
      (∀ η ∈ Set.Ioc (0:ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := iocLeB2 b a m hu ht hb
  have h0 (η σ):0 ≤ val F u t b a m η σ := kronT.valNonneg16 ..
  have hG (η) (hη:η ∈ Set.Ioc (0:ℝ) 1):Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultralimit 𝒱 (val F u t b a m η))) :=
    tendstoTendstoGt 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv:ConvexOn ℝ (Set.Ioc 0 1) fun η => ultralimit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ convexIoc => ?_⟩
    obtain rfl:p = 1-θ := eq_sub_of_add_eq convexIoc
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ convexIoc))
      (((hG x hx).const_mul (1-θ)).add ((hG y hy).const_mul θ))
      fun σ => SlopeLeArith.evalIffBd F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := SlopeLeArith.tendstoGt21 (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩
include hF in
/-- 选取L满足Tendsto -/
private theorem tendstoGt38 (hu:IdealMem (𝒱:Filter S) u) (ht:IdealMem (𝒱:Filter S) t)
    (hb:IocEvalIffH F (𝒱:Filter S) u t): ∃ L:ℝ, ∀ s > (0:ℝ),
      Tendsto (fun z:ℕ × S => (adjE s (fun k => (injEqMap t (b k).c z).up (-(s*(b k).h)))
        (fun i => (injEqMap u (a i).c z).up (s*(a i).h)) m).ex F s) (isHomEqMat elimNe 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := iocMem b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη:Tendsto (fun n:ℕ => (1:ℝ)/(n+1)/s) elimNe (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendstoGtLam20.div_const s,
      .of_forall fun n => show (0:ℝ) < 1/(n+1)/s by positivity⟩
  refine tendsto8 ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (SlopeLeArith.adjEqEvalIff F _ _ _ _ m hF hs _).symm
end EtaleCoordinatesFrameCurParData
include hF in
/-- 选取r满足TagMat3 -/
theorem exElimNeFilter (hu:IdealMem (𝒱:Filter S) u) (ht:IdealMem (𝒱:Filter S) t)
    (hb:IocEvalIffH F (𝒱:Filter S) u t): ∃ r:CardMono C R, r.LocSm2 ∧ ∀ s > (0:ℝ),
      TagMat3 F (A := fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) s (injEqMap u) (injEqMap t) r := by
  have hδ (n:ℕ):(1:ℝ)/(n+1) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have pair27 (c k): ∃ B:ℝ, ∀ᶠ z in (isHomEqMat elimNe 𝒱:Filter (ℕ × S)),
      (evalEqZero 1 (injEqMap t k z) (injEqMap u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, filterIff3.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := exDataAtToNNReal F (𝒜 := fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱) one_pos (injEqMap u) (injEqMap t)
    hu.arFm3 ht.arFm3 pair27
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := tendstoGt38 hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs
end APF.FlatR
end
end

/- P.M03842 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SizedPr
variable {A B ι κ:Type} {F F':Flat} {s G:ℝ}
/-- 用外延性得rec2 (rec2 p)=p -/
theorem pE17 (p:EuPl):rec2 (rec2 p) = p := by
  ext i
  fin_cases i <;> simp [rec2]
/-- 证明rec2与数乘相容 -/
theorem finCasesEq9 (t:ℝ) (p:EuPl):rec2 (t • p) = t • rec2 p := by
  ext i
  fin_cases i <;> simp [rec2]
/-- 逐点得e.matGroup.matGroup=e -/
theorem eId4 (e:mvMat A):e.matGroup.matGroup = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => pE17 (e.d l))
/-- 核对matGroup与evalIff相等 -/
theorem evalIffE10 (e:mvMat A) (t:ℝ):(e.evalIff t).matGroup = e.matGroup.evalIff t :=
  congrArg (fun d => { e.evalIff t with d := d }) (funext fun l => finCasesEq9 t (e.d l))
/-- 逐点，把matGroup化为乘积 -/
theorem eqvEq2 (e:mvMat A) (f:mvMat B):(e.mul f).matGroup = e.matGroup.mul f.matGroup := by
  have hd:(e.mul f).matGroup.d = (e.matGroup.mul f.matGroup).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd
/-- 由同余性得e.up 0=e -/
theorem onePtE2 (e:mvMat A):e.up 0 = e := congrArg (fun w => { e with finsuppStrictBd := w }) (add_zero e.finsuppStrictBd)
/-- 高斯模型中有e.Eqv e -/
theorem eqvA2 (e:mvMat A):e.Eqv e := ⟨mvMat.ZXH.reflA e, mvMat.ZXH.reflA e⟩
/-- 高斯模型中有e'.Eqv e -/
theorem eqvA {e e':mvMat A} (h:e.Eqv e'):e'.Eqv e := ⟨h.2, h.1⟩
/-- 高斯模型中有e.Eqv e'' -/
theorem eqvE {e e' e'':mvMat A} (h:e.Eqv e') (h':e'.Eqv e''):e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩
variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
omit [Fintype A] in
/-- 推出(e.up c).Eqv (e'.up c) -/
theorem eqv11 {e e':mvMat A} (h:e.Eqv e') (c:ℝ):(e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩
omit [Fintype A] in
/-- 推出e.matGroup.Eqv e'.matGroup -/
theorem eqv45 {e e':mvMat A} (h:e.Eqv e'):e.matGroup.Eqv e'.matGroup := ⟨h.1.matGroup, h.2.matGroup⟩
omit [Fintype A] [Fintype B] in
/-- 推出(e.mul f).Eqv (e'.mul f') -/
theorem eqv19 {e e':mvMat A} {f f':mvMat B} (h:e.Eqv e') (h':f.Eqv f'):(e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩
/-- 推出e.matGroup.MvPLenD -/
theorem eqvEEqv {e:mvMat A} (h:e.MvPLenD):e.matGroup.MvPLenD := eqvE (eqv45 h) mvMat.addZeroZero
/-- 双向比较证明leMatEq -/
theorem leMatEq (hG:0 < G) {t t' u u':mvMat A} (ht:t.Eqv t') (hu:u.Eqv u') :
    (evalEqZero s t u).ex F G = (evalEqZero s t' u').ex F G :=
  le_antisymm ((mat132 ht.1 hu.1).sumLeCard F hG) ((mat132 ht.2 hu.2).sumLeCard F hG)
/-- 双向比较证明leAntisymmEq -/
theorem leAntisymmEq (hG:0 < G) {b b':κ → mvMat A} {a a':ι → mvMat A} (hb: ∀ k, (b k).Eqv (b' k))
    (ha: ∀ i, (a i).Eqv (a' i)) (m:Matrix κ ι ℚ):(adjE s b a m).ex F G = (adjE s b' a' m).ex F G :=
  le_antisymm ((matComapSm (fun k => (hb k).1) (fun i => (ha i).1) m).sumLeCard F hG)
    ((matComapSm (fun k => (hb k).2) (fun i => (ha i).2) m).sumLeCard F hG)
/-- 由adjIdId推得transposeMatEq -/
theorem transposeMatEq (hm:ExpMul F F') (t u:mvMat A):(evalEqZero s t u.matGroup).ex F G = (evalEqZero s u t.matGroup).ex F' G := by
  rw [← adjIdId, ← adjIdId, transposeE hm, Matrix.transpose_one]
  simp only [eId4]
/-- 分类估计ex的上界 -/
theorem shiftUnfoldLe (hG:0 < G) {τ:mvMat A} (hτ:τ.mvP4 F ≤ 0) (u:mvMat A) :
    (evalEqZero s τ u).ex F G ≤ (evalEqZero s (mvMat.sub9 A) u).ex F G := by
  have hCutEqMin:((evalEqZero 0 τ (mvMat.sub9 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold kronT.ex
    split_ifs with h
    · exact zero_le_one
    · rw [kronT.shiftEqMod F (evalEqZero 0 τ (mvMat.sub9 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((zShift2 s τ u).sumLeCard F hG).trans ?_
  rw [kronT.mul46]
  exact mul_le_of_le_one_right (kronT.valNonneg16 F G _) hCutEqMin
/-- 第二分量的收敛性 -/
theorem tendstoFilter5 {D S:Type} (𝒟:Ultrafilter D) (𝒱:Ultrafilter S) :
    Tendsto Prod.snd (isHomEqMat 𝒟 𝒱:Filter (D × S)) 𝒱 :=
  fun _ hp => filterIff3.2 (Eventually.of_forall fun _ => hp)
/-- 用atTop控制elimNe -/
theorem elimNeLeTop2:(elimNe:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
variable {C R:Type} (r:CardMono C R)
/-- 由ackMem推得ackMemE -/
theorem ackMemE (c:C) (k:R):r.matGroup.ackMem ⟨c, 0⟩ ⟨k, 0⟩ = r.ackMem ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [PreTag.ackMem, PreTag.tagE, Matrix.transpose_one, Function.comp_def, Tag.exAlgClos, neg_zero]
end APF.FlatR.SizedPr
end
end

/- P.M89696 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatRec
open Flat (Vleft)
variable {A B:Type} [Fintype A] [Fintype B] (F:Flat) {s G:ℝ}
/-- 分类时用指数控制a.ex F G -/
theorem expBd230 (a:kronT):a.ex F G ≤ Real.exp (a.zMod7 F/G) := by
  unfold kronT.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]
/-- 用基数控制ex -/
theorem expBd123 {V:Type} [Fintype V] [DecidableEq V] (M:Type) [Fintype M] [Nonempty M] (y:V → EuPl)
    (hG:0 < G) {v:ℝ} (hvAux:Vleft y ≤ v):(kronT.mvPE M y).ex F G ≤ Real.exp (v*Real.log (Fintype.card M)/G) := by
  refine (expBd230 F _).trans ?_
  rw [kronT.zEqVleft]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
/-- 分类得(a.shift c).ex F G=a.ex F G -/
theorem shiftE6 (a:kronT) (c:EuPl):(a.shift c).ex F G = a.ex F G := by
  by_cases h:a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [kronT.shiftEqMod F a h])).trans (ite_eq_right h).symm
/-- 逐项，将T展开为求和 -/
theorem inl58 (t u:mvMat A) (z: ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l))*u.T ω fun l => z (.inr l) := by
  classical
  simp only [evalEqZero, kronT.up, intE2, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _
/-- 分情形，把suppLeUniv化为和 -/
theorem log142 {t u:mvMat A} (ht: ∀ l x, t.wt l x = 0) (hu: ∀ l x, u.wt l x = 0) (z: ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).suppLeUniv z = t.finsuppStrictBd+u.finsuppStrictBd-s*Real.log (Fintype.card A) := by
  have: ∑ v, (evalEqZero s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [kronT.suppLeUniv, this, zero_add]
  rfl
open Classical in
/-- 由L和z构造elimPos -/
def elimPos (M:Type) [Fintype M] {Q:Type} [Fintype Q] (q:Q → ℝ) (c:ℝ):mvMat M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  finsuppStrictBd := c
/-- 用ite_eq_left推出ImpRight -/
theorem elimPosGt (M:Type) [Fintype M] {Q:Type} [Fintype Q] (q:Q → ℝ) (c:ℝ) :
    ImpRight (elimPos M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl
/-- 由log142推得elimPosZX -/
private theorem elimPosZX {M Q Q':Type} [Fintype M] [Fintype Q] [Fintype Q'] (q:Q → ℝ) (q':Q' → ℝ)
    (c c':ℝ):(evalEqZero s (elimPos M q c) (elimPos M q' c')).ZXH
      ((kronT.mvPE M (evalEqZero s (elimPos M q c) (elimPos M q' c')).y).up (c+c'-s*Real.log (Fintype.card M))) := by
  classical
  refine kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, inl58]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((elimPosGt M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H:(fun l => z (.inl l)) = (fun _ => z (.inl none):Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none):Option Q' → M)
    · have all: ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u:(evalEqZero s (elimPos M q c) (elimPos M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((elimPosGt M q c).zero _ _) ((elimPosGt M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [log142 (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [kronT.suppLeUniv, kronT.up, kronT.mvPE, elimPos])
/-- 用外延性证EuPl属于segment -/
private theorem segmentMem {a α:ℝ} (h:a ∈ Set.Icc 0 α) (y:ℝ) :
    (!₂[a, y]:EuPl) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1-a/α, a/α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring
/-- 分类时用指数控制ex -/
theorem elimPosLeExp {M Q Q':Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q:Q → ℝ} {q':Q' → ℝ}
    {γ α:ℝ} (hγ:0 ≤ γ) (hα:0 ≤ α) (hq: ∀ p, q p ∈ Set.Icc 0 γ) (hq': ∀ p, q' p ∈ Set.Icc 0 α) (hs:0 < s)
    (hG:0 < G) :
    (evalEqZero s (elimPos M q (-(γ/2*Real.log (Fintype.card M)))) (elimPos M q' (-(α/2*Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α-γ)^2/(4*s)*Real.log (Fintype.card M)/G) := by
  refine (kronT.ZXH.sumLeCard F (elimPosZX q q' _ _) hG).trans ?_
  set P:Fin 4 → EuPl := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top: ∀ a ∈ Set.Icc 0 γ, (!₂[a, s]:EuPl) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (segmentMem ha s)
  have low: ∀ a ∈ Set.Icc 0 α, (!₂[a, 0]:EuPl) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (segmentMem ha 0)
  have hV:Vleft P ≤ s+(α+γ)/2+(α-γ)^2/(4*s) := by
    rw [hP, vleftEqPow hα hγ hs.le]
    have h₁ := (powBd105 (x := 0-0) hs).2
    have h₂ := (powBd105 (x := α-γ) hs).2
    have h₃:(α-γ)^2/(2*s) = 2*((α-γ)^2/(4*s)) := by field_simp; ring
    have h₄:((0:ℝ)-0)^2/(2*s) = 0 := by simp
    linarith
  rw [kronT.exp8]
  refine (mul_le_mul_of_nonneg_left (expBd123 F M _ hG ((vleftBd _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [evalEqZero, intE2, kronT.up, elimPos]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [evalEqZero, intE2, kronT.up, elimPos]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring
open Classical in
/-- 由L和z构造elim75 -/
def elim75 (M:Type) [Fintype M] {Q:Type} [Fintype Q] (q:Q → EuPl) (c:ℝ):mvMat Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  finsuppStrictBd := c
/-- 用Real.pi*R控制Vleft -/
private theorem vleftLeMul2 {V:Type} [Fintype V] (y:V → EuPl) (c:EuPl) {R:ℝ} (hR:0 ≤ R) (h: ∀ v, ‖y v‖ ≤ R) :
    Vleft (fun v => y v+c) ≤ Real.pi*R := by
  have := vleftBd2 y (fun _ => 0) hR fun v => by simpa using h v
  rwa [vleftEqZero, zero_add, ← vleft3 y c] at this
/-- 推出‖(elim75 M q c).d l‖≤R -/
theorem elimLeR {M Q:Type} [Fintype M] [Fintype Q] {q:Q → EuPl} {R:ℝ} (hR:0 ≤ R) (hq: ∀ p, ‖q p‖ ≤ R)
    (c:ℝ) (l): ‖(elim75 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]
set_option maxHeartbeats 1100000 in
/-- 用基数控制ex -/
theorem elimLeExp {M Q:Type} [Fintype M] [Nonempty M] [Fintype Q] {q:Q → EuPl} {R:ℝ} (hR:0 ≤ R)
    (hq: ∀ p, ‖q p‖ ≤ R) (c:ℝ) (hG:0 < G):(evalEqZero s (elim75 M q c) (elim75 M q c)).ex F G ≤
      Real.exp ((2*c+2*Real.pi*R*Real.log (Fintype.card M))/G) := by
  have h:(evalEqZero s (elim75 M q c) (elim75 M q c)).ZXH
      (((kronT.mvPE M fun l => (elim75 M q c).d l + !₂[0, s]).mul
        (kronT.mvPE M fun l => (elim75 M q c).d l+0)).up (2*c)) := by
    refine kronT.ZXH.locSm id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, inl58, Fintype.sum_unique]
      rfl
    · rw [log142 (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [kronT.suppLeUniv, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [kronT.up, kronT.mvPE, kronT.mul, elim75, two_mul]
  refine (kronT.ZXH.sumLeCard F h hG).trans ?_
  rw [kronT.exp8, kronT.mul46]
  have h₁ := fun c' => expBd123 F M _ hG (vleftLeMul2 _ c' hR (elimLeR (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (kronT.valNonneg16 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
/-- 由adjIdId推得comapSm34 -/
theorem comapSm34 (e:B ≃ A) (t u:mvMat A) :
    (evalEqZero s (t.comapSm e) (u.comapSm e)).ex F G = (evalEqZero s t u).ex F G := by
  rw [← adjIdId, ← adjIdId, comapSm15 F e s G (fun _:Unit => t) fun _:Unit => u]
/-- 由zX3推得prodGtSucc -/
private theorem prodGtSucc {q:ℕ} {M:Fin (q+1) → Type} {e: ∀ i, mvMat (M i)} {ψ: ∀ i, M i → ∀ l, (e i).X l}
    (h: ∀ i, ImpRight (e i) (ψ i)) :
    (mvMat.prodSubms e).ZXH (((e 0).mul (mvMat.prodSubms fun i:Fin q => e i.succ)).comapSm (Fin.consEquiv M).symm) := by
  refine zX3 (ImpRight.prodSubms h) (((h 0).mul (ImpRight.prodSubms fun i:Fin q => h i.succ)).comapSm _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).finsuppStrictBd).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl
/-- 归纳时用连乘控制ex -/
theorem prodLeProd (hs:0 ≤ s) (hG:0 < G) {q:ℕ} {M:Fin q → Type} [∀ i, Fintype (M i)]
    {t u: ∀ i, mvMat (M i)} {ψ: ∀ i, M i → ∀ l, (t i).X l} {ψ': ∀ i, M i → ∀ l, (u i).X l}
    (ht: ∀ i, ImpRight (t i) (ψ i)) (hu: ∀ i, ImpRight (u i) (ψ' i)) :
    (evalEqZero s (mvMat.prodSubms t) (mvMat.prodSubms u)).ex F G ≤ ∏ i, (evalEqZero s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h: ∀ {e: ∀ i, mvMat (M i)} {ψ: ∀ i, M i → ∀ l, (e i).X l}, (∀ i, ImpRight (e i) (ψ i)) →
        (mvMat.prodSubms e).ZXH (mvMat.sub9 _) := fun h =>
      zX3 (ImpRight.prodSubms h) (ImpRight.sub9 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [mvMat.prodSubms, mvMat.sub9])
    refine (kronT.ZXH.sumLeCard F (mat132 (h ht) (h hu)) hG).trans_eq ?_
    have:Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [one13 F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (kronT.ZXH.sumLeCard F (mat132 (prodGtSucc ht) (prodGtSucc hu)) hG).trans ?_
    rw [comapSm34, mul69, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (kronT.valNonneg16 _ _ _)
end APF.FlatR.FlatRec
end
end

/- P.M16123 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatRec
variable {A B N N' M Q ι κ:Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]
/-- 定义rbA -/
def rbA (φ:B × N → A × N') (β:B × N):A × N' × Unit := ((φ β).1, (φ β).2, ())
/-- 用乘积定义evalEqZero13 -/
def evalEqZero13 (N' M:Type) [Fintype N'] [Fintype M] (q:Q → EuPl) (δ:ℝ):mvMat (N' × Unit) :=
  (mvMat.sub9 N').mul (elim75 M q δ)
/-- 定义Elim2 -/
def Elim2 (φ:B × N → A × N') (M:Type) [Fintype M] (q:Q → EuPl) (δ:ℝ) (e':mvMat B) (e:mvMat A):Prop :=
  (push (e'.mul (mvMat.sub9 N)) (rbA φ)).ZXH (e.mul (evalEqZero13 N' M q δ))
omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
/-- 用外延性证rbA φ为单射 -/
theorem inj114 {φ:B × N → A × N'} (hφ:Function.Injective φ):Function.Injective (rbA φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))
omit [Fintype A] [Fintype B] in
/-- 反证得Elim2 φ M q δ e' e -/
theorem elimH7 {φ:B × N → A × N'} (hφ:Function.Injective φ) (c:B × N → M) (q:Q → EuPl) {δ:ℝ}
    {e':mvMat B} {e:mvMat A} {ψ' ψ} (heAux:ImpRight e' ψ') (he:ImpRight e ψ)
    (hInrBd: ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hlab: ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw:e'.finsuppStrictBd ≤ e.finsuppStrictBd+δ):Elim2 φ M q δ e' e := by
  classical
  let χ:B × N → ∀ l, (e.mul (evalEqZero13 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hRbA: ∀ β β', (∀ l, (e.mul (evalEqZero13 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (hInrBd _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine pushZX (inj114 hφ) (heAux.mul (ImpRight.sub9 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃:(elim75 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((ImpRight.sub9 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.xE57 h₁
    have h₂ := (ImpRight.sub9 N').xE57 h₂
    have h₃: ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα:α.1 = (φ β).1 := hInrBd _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (hlab l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases hlab l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [hRbA β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [hRbA β β' h]
  · change e'.finsuppStrictBd+0 ≤ e.finsuppStrictBd+(0+δ)
    rwa [add_zero, zero_add]
/-- 化简得(mvMat.sub9 A).idealMem=0 -/
theorem idealEqZero (A:Type) [Fintype A]:(mvMat.sub9 A).idealMem = 0 := by simp [mvMat.idealMem, mvMat.sub9]
/-- 用R控制idealMem -/
private theorem idealLeR {q:Q → EuPl} {R:ℝ} (hR:0 ≤ R) (hq: ∀ p, ‖q p‖ ≤ R) (δ:ℝ) :
    (evalEqZero13 N' M q δ).idealMem ≤ R := by
  rw [evalEqZero13, mvMat.max4, idealEqZero]
  exact max_le hR (Real.iSup_le (elimLeR hR hq δ) hR)
/-- 用基数控制ex -/
theorem adjBd13 (F:Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ:B × N → A × N'} (hφ:Function.Injective φ) {q:Q → EuPl} {δ R:ℝ} (hR:0 ≤ R) (hq: ∀ p, ‖q p‖ ≤ R)
    {b':κ → mvMat B} {a':ι → mvMat B} {b:κ → mvMat A} {a:ι → mvMat A} (hb: ∀ k, Elim2 φ M q δ (b' k) (b k))
    (ha: ∀ i, Elim2 φ M q δ (a' i) (a i)) (rb': ∀ k, (b' k).idealMem ≤ R) (ra': ∀ i, (a' i).idealMem ≤ R)
    (normLeC: ∀ k, (b k).idealMem ≤ R) (aevalMemSubmodule: ∀ i, (a i).idealMem ≤ R) (m:Matrix κ ι ℚ) :
    (adjE 1 b' a' m).ex F 1 ≤ (adjE 1 b a m).ex F 1*Real.exp
      (Real.log (Fintype.card A*Fintype.card N')-Real.log (Fintype.card B*Fintype.card N)+2*δ +
        2*Real.pi*R*Real.log (Fintype.card M) +
        7*R*(Real.log (Fintype.card ι)+Real.log (Fintype.card κ))) := by
  have up := (adjMat F (s := 1) one_pos b' a' m (fun _:Unit => mvMat.sub9 N) (fun _:Unit => mvMat.sub9 N) 1
    hR rb' ra' (fun _ => (idealEqZero N).trans_le hR) fun _ => (idealEqZero N).trans_le hR).1
  have down := (adjMat F (s := 1) one_pos b a m (fun _:Unit => evalEqZero13 N' M q δ)
    (fun _:Unit => evalEqZero13 N' M q δ) 1 hR normLeC aevalMemSubmodule (fun _ => idealLeR hR hq δ) fun _ => idealLeR hR hq δ).2
  have mid := kronT.ZXH.sumLeCard F (matComapSm (s := 1) (fun k:κ × Unit => hb k.1) (fun i:ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ))) one_pos
  have cat:(evalEqZero 1 (evalEqZero13 N' M q δ) (evalEqZero13 N' M q δ)).ex F 1 ≤
      Real.exp ((2*δ+2*Real.pi*R*Real.log (Fintype.card M))/1) := by
    rw [evalEqZero13, mul69, one13 F zero_le_one, one_mul]
    exact elimLeExp F hR hq δ one_pos
  rw [adjIdId, one13 F zero_le_one, mul_one, adjEqExp3 F (inj114 hφ)] at up
  rw [adjIdId] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (kronT.valNonneg16 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring
/-- 要求存在f满足各项条件 -/
def SuccH (R:ℝ) (e' e:mvMat A):Prop := ∃ f, e'.ZXCondL R f ∧ f.LabHull e
omit [Fintype A] in
/-- 推出SuccH R (e'.up c) (e.up c) -/
theorem SuccH.up {R:ℝ} {e' e:mvMat A} (h:SuccH R e' e) (c:ℝ):SuccH R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩
omit [Fintype A] [Fintype B] in
/-- 推出SuccH R (e'.mul f') (e.mul f) -/
theorem SuccH.mul {R:ℝ} {e' e:mvMat A} {f' f:mvMat B} (h:SuccH R e' e) (h':SuccH R f' f) :
    SuccH R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩
/-- 要求存在f满足有界条件 -/
def ElimIdealMem (φ:B × N → A × N') (M:Type) [Fintype M] (q:Q → EuPl) (δ R:ℝ) (e':mvMat B) (e:mvMat A):Prop :=
  ∃ f' f, e'.ZXH f' ∧ Elim2 φ M q δ f' f ∧ SuccH R f e ∧ f'.idealMem ≤ R ∧ f.idealMem ≤ R
/-- 用基数控制ex -/
theorem adjLeExp (F:Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ:B × N → A × N'} (hφ:Function.Injective φ) {q:Q → EuPl} {δ R:ℝ} (hR:0 ≤ R) (hq: ∀ p, ‖q p‖ ≤ R)
    {b':κ → mvMat B} {a':ι → mvMat B} {b:κ → mvMat A} {a:ι → mvMat A} (hb: ∀ k, ElimIdealMem φ M q δ R (b' k) (b k))
    (ha: ∀ i, ElimIdealMem φ M q δ R (a' i) (a i)) (m:Matrix κ ι ℚ) {D μ:ℝ}
    (hD:Real.log (Fintype.card A*Fintype.card N')-Real.log (Fintype.card B*Fintype.card N) ≤ D)
    (hμ:Real.log (Fintype.card M) ≤ μ) :
    (adjE 1 b' a' m).ex F 1 ≤ Real.exp (D+2*δ+2*Real.pi*R*μ +
      14*R*(Real.log (Fintype.card ι)+Real.log (Fintype.card κ)))*(adjE 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hMul15 rb4 rb3 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ rb2 rb5 using ha
  choose b₃ hMul15 hNormLtOne using hMul15
  choose a₃ ha₃ hHahnSeries3 using ha₃
  have h₁ := kronT.ZXH.sumLeCard F (matComapSm (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := adjBd13 F hφ hR hq hb₂ ha₂ rb4 rb2 rb3 rb5 m
  have h₃ := expBd35 F (s := 1) one_pos hR hMul15 ha₃ m
  have h₄ := expLeNonnegLeftLe F (s := 1) one_pos hNormLtOne hHahnSeries3 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (kronT.valNonneg16 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity:0 ≤ 2*Real.pi*R)
  linarith
omit [Fintype A] [Fintype B] in
/-- 选取φ满足各项条件 -/
theorem inj6 {m lo:ℕ} (τ:Fin m → A → B) (S:B → Finset (Fin m))
    (hS: ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h: ∀ x, lo ≤ #(S x)) :
    ∃ φ:B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β:B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl:x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)
omit [Fintype A] [Fintype B] in
/-- 选取φ满足各项条件 -/
theorem inj5 {m hi:ℕ} (τ:Fin m → A → B) (hτ: ∀ c, Function.Injective (τ c))
    (S:B → Finset (Fin m)) (hS: ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h: ∀ x, #(S x) ≤ hi) :
    ∃ φ:A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f: ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key: ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl:c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl
end APF.FlatR.FlatRec
end
end

/- P.M80161 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 选取r满足Tendsto -/
theorem tendstoBd8 (F:Flat) {q:ℕ} (n:ℕ → Fin q → ℕ) (e:Fin q → ℝ) (he: ∀ i, 0 < e i)
    (hn: ∀ i, Tendsto (fun j => Real.log (n j i)/2^j) atTop (𝓝 (e i))) :
    ∃ r:CardMono (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), TagIcc r ∧
      ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (Fin q → ℝ)) (a:ι → Tag (Fin q → ℝ)) (m:Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (adjE 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
          (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) elimNe
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy:(elimNe:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hElimDistinctEqMonoLeft:TendstoIdealMemH (elimNe:Filter ℕ) (PropFlat.logCard13 n e) := fun ξ => (PropFlat.atTopCard n e ξ).mono_left hhy
  have pair27 := fun ξ ζ => (PropFlat.tendstoGtLogCard F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := exDataAtToNNReal F elimNe one_pos (PropFlat.logCard13 n e) (PropFlat.logCard13 n e) hElimDistinctEqMonoLeft hElimDistinctEqMonoLeft
    fun ξ ζ => ⟨_, (pair27 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ finIdx β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.ackMem F ξ ζ) (pair27 ξ ζ)⟩,
    fun b a m hb ha => PropFlat.tendstoGtTag F he hn hhy hr b a m hb ha⟩
  · refine PropFlat.powBd441 F n e hr m hθ (fun _ => PropFlat.tag6 θ _) ?_
    rintro (_ | i)
    exacts [rfl, PropFlat.tag6 θ _]
  · refine PropFlat.powBd441 F n e hr m hθ ?_ fun _ => PropFlat.tag6 θ _
    rintro (_ | k)
    exacts [rfl, PropFlat.tag6 θ _]
end APF.FlatR
end
end

/- P.M78612 -/
section
open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace APF.FlatR.CastLtConst
/-- 改写证Q的收敛性 -/
theorem tendsto4 {S:Type} {𝒰:Filter S} {P Q:S → ℝ} {L:ℝ} (hP:Tendsto P 𝒰 (𝓝 L))
    (h: ∀ η:ℝ, 1 < η → ∀ᶠ j in 𝒰, P j ≤ η*Q j ∧ Q j ≤ η*P j):Tendsto Q 𝒰 (𝓝 L) := by
  have pick: ∀ {a b:ℝ}, a < b → ∃ η:ℝ, η*a < b ∧ 1 < η := fun {a b} hab => by
    have:Tendsto (fun η:ℝ => η*a) (𝓝[>] 1) (𝓝 (1*a)) :=
      ((continuous_mul_const a).tendsto 1).mono_left nhdsWithin_le_nhds
    exact ((this.eventually_lt_const (by rwa [one_mul])).and self_mem_nhdsWithin).exists
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨η, hη, h1⟩ := pick ha
    filter_upwards [h η h1, hP.eventually_const_lt hη] with j hj hlt
    exact lt_of_mul_lt_mul_left (hlt.trans_le hj.1) (zero_le_one.trans h1.le)
  · obtain ⟨η, hη, h1⟩ := pick hb
    filter_upwards [h η h1, (hP.const_mul η).eventually_lt_const hη] with j hj hlt
    exact hj.2.trans_lt hlt
/-- 逐项得EuclideanInner r pc pr G -/
theorem hrLp (F:Flat) {C R J:Type} {r:CardMono C R} {pc:J → ℝ → C} {pr:J → ℝ → R}
    {G:J → J → ℝ} {q:ℕ} (n:ℕ → Fin q → ℕ) (e:Fin q → ℝ) (he: ∀ i, 0 < e i)
    (hn: ∀ i, Tendsto (fun j => Real.log (n j i)/2^j) atTop (𝓝 (e i))) (ξ:J → Fin q → ℝ)
    (hξ: ∀ c i, 0 ≤ ξ c i) (hG: ∀ c c', ∑ i, ξ c i*ξ c' i*e i = G c c')
    (hlim: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → J × ℝ≥0 × ℝ) (a:ι → J × ℝ≥0 × ℝ) (m:Matrix κ ι ℚ),
      Tendsto (fun j => (adjE 1 (fun k => (hend (n j) j (((b k).2.1:ℝ) • ξ (b k).1)).up (-(b k).2.2))
        (fun i => (hend (n j) j (((a i).2.1:ℝ) • ξ (a i).1)).up (a i).2.2) m).ex F 1) elimNe
        (𝓝 (r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m))) :
    EuclideanInner r pc pr G := by
  obtain ⟨r', hr', hFilterEqBy⟩ := tendstoBd8 F n e he hn
  refine ⟨q, fun c => WithLp.toLp 2 fun i => ξ c i * √(e i), r', hr', fun c c' => ?_, fun b a m => ?_⟩
  · rw [← hG, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (he i).le
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination ξ c i*ξ c' i*this
  · have h0: ∀ (p:J × ℝ≥0 × ℝ) i, 0 ≤ ((p.2.1:ℝ) • ξ p.1) i := fun p i => mul_nonneg p.2.1.2 (hξ _ i)
    have := tendsto_nhds_unique (hlim b a m) (hFilterEqBy (fun k => ⟨((b k).2.1:ℝ) • ξ (b k).1, (b k).2.2⟩)
      (fun i => ⟨((a i).2.1:ℝ) • ξ (a i).1, (a i).2.2⟩) m (fun k => h0 (b k)) fun i => h0 (a i))
    have hs: ∀ (y:ℝ) c, (WithLp.toLp 2 fun i => (y • ξ c) i * √(e i):EuclideanSpace ℝ (Fin q)) =
        y • WithLp.toLp 2 fun i => ξ c i * √(e i) := fun y c => by
      ext i
      simp [mul_assoc]
    rw [NNReal.coe_inj.1 this]
    simp only [Function.comp_def, Tag.map, hs]
end APF.FlatR.CastLtConst
end
end

/- P.M43550 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.MesGeLeDual
open RMA APF.ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ κ₁:ℝ} {l:ℝ≥0}
  {τ:Type} [Fintype τ] [DecidableEq τ] {E:τ → MSS → ZMod (p^n)}
/-- 按条件分段定义inrEqPow -/
def inrEqPow (n:ℕ) (α:τ) (i:ℕ):τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2:ℕ)+1 = i then 1 else 0
omit [Fintype τ] in
/-- 逐点得inrEqPow n α 0=0 -/
theorem valEqZero186 (α:τ):inrEqPow n α 0 = 0 := funext fun q => by simp [inrEqPow]
omit [Fintype τ] in
/-- 逐点，把inrEqPow化为Pi.single -/
theorem addEqSingle2 (α:τ) (i:Fin n):inrEqPow n α (i+1) = Pi.single (α, i) 1 := funext fun q => by
  simp [inrEqPow, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
variable (h:Ultralimits.SmOnePt ζ κ κ₁ l) (hE:LocU fun ω α => E α ω)
include h hE
/-- 化简得ζ E 0=0 -/
theorem valEqZero87:ζ E 0 = 0 := by simpa using h.smul E 0 0 hE
/-- 对s归纳，把和式化为boxSum -/
theorem sumEqSpan2 {J:Type} (s:Finset J) (a:J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = boxSum s fun k => ζ E (a k) := by
  rw [boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact valEqZero87 h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]
/-- 逐点核对ζ的等式 -/
theorem addEqSingle (α:τ) (i:Fin n):ζ E (inrEqPow n α (i+1)) = ζ (fun _:Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _:Unit => α, fun _ _ _ => rfl⟩ (inrEqPow n α (i+1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change inrEqPow n α (i+1) (α, q.2) = _
  simp [inrEqPow, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
/-- 证明cPair保持加法 -/
theorem mat232 (a b c:τ × Fin n → ℝ≥0):cPair (ζ E a) (ζ E (b+c)) = cPair (ζ E a) (ζ E b)+cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 分情形求cPair的值 -/
theorem matEqMin7 (α γ:τ) {i k:ℕ} (hi:i ≤ n) (hk:k ≤ n) :
    cPair (ζ E (inrEqPow n α i)) (ζ E (inrEqPow n γ k)) = if α = γ then (min i k:ℕ)*κ else 0 := by
  rcases i with _ | i
  · simp [valEqZero186, valEqZero87 h hE]
  rcases k with _ | k
  · simp [valEqZero186, valEqZero87 h hE]
  rw [addEqSingle2 α ⟨i, hi⟩, addEqSingle2 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [Ultralimits.cardEqT, min_add_add_right]
end APF.PPM.WittGeo.MesGeLeDual
end
end
