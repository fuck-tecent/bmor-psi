import Conjectures.Goldbach.AlreadRationalRadical.LabelledElimination

/-! 通过分解带标记的矩阵作用，按各指标集的基数估算表示所需的规模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType110 {T:Sort*} (_:T) := T

/- P.M14700 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace LocPos
variable {𝓛:MatSrc} {N q s:ℕ}
/-- 用N控制和 -/
def CardSm (𝓛:MatSrc) (N:ℕ):Prop :=
  card 𝓛.matSm2*(card 𝓛.Ls+card 𝓛.sm25)+2^𝓛.T*((𝓛.H+1)*𝓛.π+𝓛.MatHyp+𝓛.mat10+1) ≤ N
namespace CardSm
variable (h:CardSm 𝓛 N)
include h
/-- 用N控制和 -/
lemma cardLeN:card (𝓛.matSm2 × 𝓛.sm25)+card (ElimInr2 𝓛) ≤ N := by
  have e:card (ElimInr2 𝓛) = 2^𝓛.T*𝓛.MatHyp := by simp
  rw [Fintype.card_prod, e]
  simp only [CardSm, mul_add] at h
  omega
/-- 整数运算得card 𝓛.mat2+1≤2*N -/
lemma cardLeMul:card 𝓛.mat2+1 ≤ 2*N := by
  have e:card 𝓛.mat2 = 2^𝓛.T*((𝓛.H+1)*𝓛.π)+2*(2^𝓛.T*𝓛.MatHyp)+2^𝓛.T*𝓛.mat10 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [CardSm, mul_add, mul_one] at h
  omega
/-- 用N控制积 -/
lemma cardLeN3:card 𝓛.matSm2*card 𝓛.Ls ≤ N := by simp only [CardSm, mul_add] at h; omega
/-- 化简证整数运算得2^𝓛.T≤N -/
lemma exMatDiagonal:2^𝓛.T ≤ N := by simp only [CardSm, mul_add] at h; omega
variable {sgA:Type} [Fintype sgA]
/-- 用N*q控制积 -/
lemma cardLeMul2 (h3:card sgA+2*𝓛.T+4 ≤ q) :
    card 𝓛.matSm2*card (𝓛.Ls ⊕ 𝓛.sm25 × ((Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit)) ≤ N*q := by
  have a:card ((Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit) ≤ q := by simp; omega
  have b:card 𝓛.matSm2*(card 𝓛.Ls+card 𝓛.sm25) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.sm25]
  calc _ ≤ card 𝓛.matSm2*(card 𝓛.Ls*q+card 𝓛.sm25*q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.matSm2*(card 𝓛.Ls+card 𝓛.sm25)*q := by ring
    _ ≤ _ := by gcongr
/-- 用N*q控制基数 -/
lemma cardLeMul9 (h3:2*𝓛.T+1 ≤ q):card ((𝓛.matSm2 × 𝓛.sm25) × Option 𝓛.smEnd) ≤ N*q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.cardLeN) (by simp; omega)
/-- 用2*(N*q)控制基数 -/
lemma framePre (h3:𝓛.b+1 ≤ q):card (𝓛.mat2 × Option (Fin 𝓛.b)) ≤ 2*(N*q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.cardLeMul) (by simpa)
/-- 用N*q控制基数 -/
lemma maximalEqLog (h3:card sgA+1 ≤ q):card (Fin (card (ElimInr2 𝓛)) × Option sgA) ≤ N*q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.cardLeN) (by simpa)
/-- 用5*(N*q)控制基数 -/
lemma cardLeMul7 (h3:𝓛.b+2*𝓛.T+1 ≤ q) :
    card (zMod 𝓛.T × Option ((Fin (𝓛.H+1) × 𝓛.TwoNeg) × (𝓛.Ls ⊕ 𝓛.sm25 × Option 𝓛.smEnd) ⊕
      (𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10) × Option (Fin 𝓛.b))) ≤ 5*(N*q) := by
  have e:card (zMod 𝓛.T × Option ((Fin (𝓛.H+1) × 𝓛.TwoNeg) × (𝓛.Ls ⊕ 𝓛.sm25 × Option 𝓛.smEnd) ⊕
      (𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10) × Option (Fin 𝓛.b))) = card 𝓛.matSm2*card 𝓛.Ls +
      card ((𝓛.matSm2 × 𝓛.sm25) × Option 𝓛.smEnd)+card (𝓛.mat2 × Option (Fin 𝓛.b))+2^𝓛.T := by simp; ring
  have := h.cardLeN3
  have := h.exMatDiagonal
  have := h.cardLeMul9 (q := q) (by omega)
  have := h.framePre (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
/-- 用s+N*q^100控制和 -/
lemma disjointUnionA (h3:card sgA+𝓛.b+2*𝓛.T+100 ≤ q) :
    card ((((𝓛.matSm2 × (𝓛.Ls ⊕ 𝓛.sm25 × ((Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (ElimInr2 𝓛)) × Option sgA) ⊕
      (𝓛.matSm2 × 𝓛.sm25) × Option 𝓛.smEnd) ⊕ 𝓛.mat2 × Option (Fin 𝓛.b)) +
    (s+16*2^card Empty+3*N*q^4+3*N*q^4+3*N*q^4 +
      card (zMod 𝓛.T × Option ((Fin (𝓛.H+1) × 𝓛.TwoNeg) × (𝓛.Ls ⊕ 𝓛.sm25 × Option 𝓛.smEnd) ⊕
        (𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10) × Option (Fin 𝓛.b)))) ≤ s+N*q^100 := by
  have := h.cardLeMul2 (sgA := sgA) (q := q) (by omega)
  have := h.cardLeMul9 (q := q) (by omega)
  have := h.framePre (q := q) (by omega)
  have := h.maximalEqLog (sgA := sgA) (q := q) (by omega)
  have := h.cardLeMul7 (q := q) (by omega)
  have hN:1 ≤ N := Nat.one_le_two_pow.trans h.exMatDiagonal
  have:17 ≤ N*q := by nlinarith
  have:Fact (2 ≤ q) := ⟨by omega⟩
  have:11*(N*q)+9*(N*q^4) ≤ N*q^100 := by
    have:N*q ≤ N*q^1 := by simp
    (apply aLePow10; (case h => repeat' first | with_reducible assumption | exact aLePow7 (by omega) | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (exact le_rfl))) | ((with_reducible apply mulLePow8); (case h' => (exact aLePow6 (by omega))))); omega)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.matSm2, mul_assoc 3]
  omega
end CardSm
end LocPos
end
end APF.DCB
end

/- P.M63457 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 定义gi747x16x0 -/
local instance gi747x16x0:projectionType110 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
namespace LocPos
variable {𝓛:MatSrc} {sm23 sm49 sgA ι κ:Type}
/-- 由z.elim构造elimEncodeBd2 -/
def elimEncodeBd2 (z:Option 𝓛.mat2):Option 𝓛.smEnd → F := z.elim 0 fun n k => k.elim 1 (𝓛.encodeBd2 n)
/-- 由z.elim构造elim10 -/
def elim10 (z:Option (Fin (𝓛.H+1))):Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (valLeOne 𝓛.b c)
/-- 逐点得(𝓛.encodeBd2).Injective -/
lemma injBd:(𝓛.encodeBd2).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
/-- 由absurd推得injAbsurd -/
lemma injAbsurd:(elimEncodeBd2 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (injBd (funext fun k => congrFun h (some k)))
/-- 以映射复合构造sm204 -/
def sm204 (ν:sm23 ≃ saA 𝓛):Option sm23 ↪ (Bool ⊕ 𝓛.smEnd → F) where
  toFun o k := k.elim (fun b => cond b (elimEncodeBd2 (o.map fun o => top2 (ν o)) none) (inlTop ν o))
    fun k => elimEncodeBd2 (o.map fun o => top2 (ν o)) (some k)
  inj' o o' h := Option.map_injective (top28.comp ν.injective) (injAbsurd (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
/-- 逐点得sm204 ν none=0 -/
lemma smEqZero9 (ν:sm23 ≃ saA 𝓛):sm204 ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [valEqZero9 (by simp), rfl, rfl]
/-- 由同余性证明exSmSg -/
lemma exSmSg [Fintype sm49] [Fintype sgA] (h:card sm49 ≤ 2^card sgA) :
    ∃ padicIntDistinct:Option sm49 ↪ (Option sgA → F), padicIntDistinct none = 0 ∧ ∀ t, padicIntDistinct (some t) none = 1 := by
  obtain ⟨e⟩:Nonempty (sm49 ↪ (sgA → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))
/-- 分支取algMapA和elim -/
def inrInlSg2 {inrInl:Type} (algMapA:Option sm23 → inrInl → F) (padicIntDistinct:Option sm49 → sgA → F) (z:Option (sm23 ⊕ sm49 × Bool)) :
    inrInl ⊕ sgA ⊕ Unit → F :=
  Sum.elim (algMapA (z.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjTop ((z.bind Sum.getRight?).map Prod.snd = some true))
/-- 由inrInlSg2推得algInj5 -/
lemma algInj5 {inrInl:Type} (algMapA:Option sm23 ↪ (inrInl → F)) (padicIntDistinct:Option sm49 ↪ (sgA → F)) :
    (inrInlSg2 algMapA padicIntDistinct).Injective := fun z z' h => by
  have h1 := algMapA.injective (funext fun k => congrFun h (.inl k))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [inrInlSg2, Sum.elim_inr, iffAE, pIff] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all
/-- 用bind定义sm320 -/
def sm320 (tg:𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)) (i:ElimInr2 𝓛):Option sm49 :=
  (canHeights9 (fun s:𝓛.matSm2 × 𝓛.sm25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst
/-- 用外延性得SmLeft tg (sm320 tg) -/
lemma sm260 [Fintype sm49] {leCiSupBddAboveRangeLe:𝓛.matSm2 → 𝓛.Ls → F} {tg:𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)}
    {E:(𝓛.sm38 → F) → sm3} {v:(sm23 → sm6 (𝓛.l+1)) → sm3} (hw:MatSm E leCiSupBddAboveRangeLe tg v)
    (h: #{s:𝓛.matSm2 × 𝓛.sm25 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.MatHyp*2^𝓛.T) :
    SmLeft tg (sm320 tg) := by
  let S := fun s:𝓛.matSm2 × 𝓛.sm25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k: ∀ i t, sm320 tg i = some t ↔
      ∃ s:𝓛.matSm2 × 𝓛.sm25, tg s.1 s.2 = some (.inr (t, true)) ∧ rkLeMinpoly S s = Fintype.equivFin _ i := fun i t => by
    simp only [sm320, Option.bind_eq_some_iff (f := fun s:𝓛.matSm2 × 𝓛.sm25 => Option.map _ _), canHeightsIff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl:s = s' := Prod.ext (jId3 hw b b').1 (jId3 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have:rkLeMinpoly S (j, s) < card (ElimInr2 𝓛) := by
      refine (cardLtFinLt (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩
variable [Fintype sm49] [Fintype sgA] {ν:sm23 ≃ saA 𝓛} {padicIntDistinct:Option sm49 ↪ (Option sgA → F)} {FamSym:(ι → F) → Prop}
  {leCiSupBddAboveRangeLe:(ι → F) → 𝓛.matSm2 → 𝓛.Ls → F} {tg:(ι → F) → 𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)}
  {E:(𝓛.sm38 → F) → sm3} {v:(ι → F) → (sm23 → sm6 (𝓛.l+1)) → sm3} {a:(ι → F) → κ → F} {s N q σ:ℕ}
  {equivFin2:(ι → F) → ElimInr2 𝓛 → Option sm49}
omit [Fintype sm49] in
/-- 逐点传递SmElim2条件 -/
lemma powGtElim3 (h:SmElim2 FamSym s a) (c0:padicIntDistinct none = 0) (rk:𝓛.matSm2 × 𝓛.sm25 → (Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit → κ)
    (hk: ∀ x, FamSym x → ∀ p k, a x (rk p k) = inrInlSg2 (sm204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1:card (𝓛.matSm2 × 𝓛.sm25)+card (ElimInr2 𝓛) ≤ N) (h2:N ≤ 2^σ) (h3:card sgA+σ+10^5 ≤ q) :
    SmElim2 FamSym (s+N*q^4) fun x => Sum.elim (a x) fun p:Fin (card (ElimInr2 𝓛)) × Option sgA =>
      padicIntDistinct (sm320 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.addGtElim (sm4.smGtAct (J := 𝓛.matSm2 × 𝓛.sm25) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k:Option sgA) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, inrInlSg2, Sum.elim_inr, Sum.elim_inl, pE11, canHeights3, sm320, Equiv.apply_symm_apply]
    cases canHeights9 (J := 𝓛.matSm2 × 𝓛.sm25) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s+q*N*q*q^2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring
variable (hw: ∀ x, FamSym x → MatSm E (leCiSupBddAboveRangeLe x) (tg x) (v x)) (ho: ∀ x, FamSym x → SmLeft (tg x) (equivFin2 x))
  (c0:padicIntDistinct none = 0) (c1: ∀ t, padicIntDistinct (some t) none = 1) (toPAct:ElimInr2 𝓛 → Option sgA → κ)
  (hr: ∀ x, FamSym x → ∀ i k, a x (toPAct i k) = padicIntDistinct (equivFin2 x i) k)
include hw ho c0 c1 hr
/-- 逐点传递SmElim2条件 -/
lemma powGtElim2 (h:SmElim2 FamSym s a) (k₀:κ)
    (rk:𝓛.matSm2 × 𝓛.sm25 → (Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit → κ)
    (hk: ∀ x, FamSym x → ∀ p k, a x (rk p k) = inrInlSg2 (sm204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1:2*(card (𝓛.matSm2 × 𝓛.sm25)+card (ElimInr2 𝓛)) ≤ N) (h2:N ≤ 2^σ) (h3:card sgA+4*𝓛.T+1000 ≤ q)
    (h4:σ+1 ≤ q):SmElim2 FamSym (s+N*q^4) fun x => Sum.elim (a x) fun p:(𝓛.matSm2 × 𝓛.sm25) × Option 𝓛.smEnd =>
      elimEncodeBd2 ((bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have:Nonempty κ := ⟨k₀⟩
  refine h.smFrame4 (D := 𝓛.matSm2 × 𝓛.sm25 ⊕ ElimInr2 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (toPAct i.1 k)) fun _ => y (toPAct i.1 none)*adjTop (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (toPAct i.1 none)*elimEncodeBd2 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .exHt _) ?_ ?_ (algInj5 (sm204 ν) padicIntDistinct) (fun x z => elimEncodeBd2 (z.bind (matA57 ν (equivFin2 x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (equivFin2 x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.exHt _, .const _, .const _, .const _, .exHt _, (CompH.exHt _).map (· * _)]
  · rintro (p | i) k
    exacts [.exHt _, (CompH.exHt _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, inrInlSg2]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (smEqZero9 ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, matEqTop3 (ho x hx)]; cases k <;> rfl
    · rcases e:equivFin2 x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, elimEncodeBd2]⟩
        rintro (k | k | k) <;> simp [c0, smEqZero9]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, smEqZero9]
        · rw [Option.map_some, Option.bind_some, matEqInr (ho x hx) e, c1, one_mul]
  · rcases e:tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (equivIffInr (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
omit [Fintype sgA] in
/-- 逐点传递SmElim2条件 -/
lemma powGtElim4 (h:SmElim2 FamSym s a) (k₀:κ) (sm2:𝓛.matSm2 × 𝓛.sm25 → Option 𝓛.smEnd → κ)
    (hs: ∀ x, FamSym x → ∀ p k, a x (sm2 p k) = elimEncodeBd2 ((bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2) k)
    (h1:card 𝓛.mat2+card (𝓛.matSm2 × 𝓛.sm25)+1 ≤ N) (h2:N ≤ 2^σ) (h3:𝓛.b+2*𝓛.T+1000 ≤ q)
    (h4:σ+1 ≤ q):SmElim2 FamSym (s+N*q^4) fun x => Sum.elim (a x) fun p:𝓛.mat2 × Option (Fin 𝓛.b) =>
      elim10 ((bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).matSmSm p.1) p.2 := by
  have:Nonempty κ := ⟨k₀⟩
  refine (h.smFrame4 (D := Option (𝓛.matSm2 × 𝓛.sm25)) (σ := σ) (N := N) (q := q)
    (fun y (n:𝓛.mat2) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (toPAct (n.1, r.1) none)) fun _ => 1) *
      elimEncodeBd2 (some n) k)
    (fun y d => d.elim 0 fun p k => y (sm2 p k)) (fun y d => d.elim 0 fun p k => y (sm2 p none)*elim10 (some p.1.2.1) k)
    ?_ ?_ ?_ injAbsurd (fun x z => elim10 (z.bind (bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).matSmSm))
    (fun x n => (sm110 ν (equivFin2 x) n).map fun _ => n)
    (fun x d => d.bind fun p => (bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (CompH.exHt _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .exHt _]
  · rintro (_ | p) k
    exacts [.const _, (CompH.exHt _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [sm110, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases equivFin2 x (g, r.1) <;> simp [c0, c1, elimEncodeBd2]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e:(bindMat ν (equivFin2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2 with _ | n
    · simp [elimEncodeBd2, elim10]
    · simp [elimEncodeBd2, bindMatE (ho x hx) (hw x hx) e]
  · rcases e:sm110 ν (equivFin2 x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := exSm4 (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (bindIffSm2 (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e:sm110 ν (equivFin2 x) p.1 with _ | z
    · rw [(bindIffSm (ho x hx) (hw x hx)).2 e]; rfl
    · rfl
omit ho toPAct hr in
/-- 构造SmElim2所需见证 -/
theorem control (hF:sm4 s fun x => elimMap3 (sm204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x))
    (hc: ∀ x, FamSym x → #{p:𝓛.matSm2 × 𝓛.sm25 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.MatHyp*2^𝓛.T)
    (h1:CardSm 𝓛 N) (h2:3*N ≤ 2^σ) (h3:card sgA+σ+𝓛.b+4*𝓛.T+10^5 ≤ q) :
    SmElim2 FamSym (s+N*q^100) fun x (y:zMod 𝓛.T × Option _) =>
      y.2.elim 1 ((bindMat ν (sm320 (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).smMatSm y.1) := by
  have ho := fun x hx => sm260 (hw x hx) (hc x hx)
  have n1 := h1.cardLeN
  have n2A := h1.cardLeMul
  have g0A := (hF.on (FamSym := FamSym)).addGtElim (g := fun _ (_:Unit) => 1) (sm4.smGt11 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := powGtElim3 (tg := tg) (ν := ν) (N := 3*N) (q := q) g0A c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := powGtElim2 (N := 3*N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have contMap := powGtElim4 (N := 3*N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (contMap.proj fun y:zMod 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.disjointUnionA (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [ShapeKind.smMatSm, elimEncodeBd2, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases ShapeKind.src _ _ _ <;> rfl
  · simp only [ShapeKind.smMatSm, elim10, Option.elim_some, Sum.elim_inr]
    cases ShapeKind.matSmSm _ _ <;> rfl
end LocPos
end
end APF.DCB
end

/- P.M13608 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 定义gi790x15x0 -/
local instance gi790x15x0:projectionType110 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
namespace LocPos
variable {𝓛:MatSrc} {sm23 sm49 sgA ι:Type} [Fintype sm49] [Fintype sgA]
/-- 用congrArg推出MatSm -/
lemma smCongrGt {matSm2 Ls sm25:Type} [Fintype matSm2] {l:ℕ} {E:(Ls ⊕ sm25 × zMod l → F) → sm3} {leCiSupBddAboveRangeLe:matSm2 → Ls → F}
    {tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)} {v:(sm23 → sm6 l) → sm3} (h:MatSm E leCiSupBddAboveRangeLe tg v) (τ:Equiv.Perm matSm2) :
    MatSm E (fun j => leCiSupBddAboveRangeLe (τ j)) (fun j => tg (τ j)) v := by
  have u: ∀ z, (∃! s:matSm2 × sm25, tg s.1 s.2 = z) → ∃! s:matSm2 × sm25, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl sm25)).existsUnique_congr fun _ => Iff.rfl).2
  have n: ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (leCiSupBddAboveRangeLe j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm
/-- 化简证明smId207 -/
lemma smId207 {matSm2 sm25:Type} [Fintype matSm2] [Fintype sm25] (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool))
    (τ:Equiv.Perm matSm2): #{s:matSm2 × sm25 | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s:matSm2 × sm25 | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl sm25)) fun s => by simp
variable {ν:sm23 ≃ saA 𝓛} {padicIntDistinct:Option sm49 ↪ (Option sgA → F)} {FamSym:(ι → F) → Prop}
  {leCiSupBddAboveRangeLe:(ι → F) → 𝓛.matSm2 → 𝓛.Ls → F} {tg:(ι → F) → 𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)}
  {E:(𝓛.sm38 → F) → sm3} {v:(ι → F) → (sm23 → sm6 (𝓛.l+1)) → sm3} {s N q σ:ℕ}
omit [Fintype sm49] in
/-- 选取函数τ满足sm4 -/
lemma equivLeBind (hF:sm4 s fun x => elimMap3 (sm204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (h1:CardSm 𝓛 N) (h2:2*(N*q) ≤ 2^σ)
    (h3:card sgA+σ+2*𝓛.T+10^5 ≤ q): ∃ τ:(ι → F) → Equiv.Perm 𝓛.matSm2,
    sm4 (s+N*q^50) (fun x => elimMap3 (sm204 ν) padicIntDistinct (fun j => leCiSupBddAboveRangeLe x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H+1) * ∑ a:zMod 𝓛.T × 𝓛.TwoNeg, wt (fun s => inlTop ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg x (τ x p) s).bind Sum.getLeft?))+(𝓛.H+1)*card 𝓛.sm25 := by
  have hr := h1.cardLeMul2 (sgA := sgA) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := sm4.cardBd30 (q := q^2)
    ((Equiv.prodAssoc (zMod 𝓛.T) 𝓛.TwoNeg (Fin (𝓛.H+1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (unpairPair := 𝓛.Ls ⊕ 𝓛.sm25 × ((Bool ⊕ 𝓛.smEnd) ⊕ Option sgA ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (elimMap3 (sm204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have:Fact (2 ≤ q) := ⟨by omega⟩
    have:N*q+N*q*(q^2)^20 ≤ N*q^50 := by
      have:N*q ≤ N*q^1 := by simp
      rw [← pow_mul]; (apply aLePow10; (case h => repeat' first | with_reducible assumption | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (exact le_rfl)))); omega)
    rw [Fintype.card_prod]; omega
  · have := t1 (elimMap3 (sm204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => inlTop ν ((tg x p s).bind Sum.getLeft?)]
    exact this
/-- 选取函数cardBd3满足FamSym -/
theorem cardEqElim (c0:padicIntDistinct none = 0) (c1: ∀ t, padicIntDistinct (some t) none = 1)
    (hF:sm4 s fun x => elimMap3 (sm204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (hw: ∀ x, FamSym x → MatSm E (leCiSupBddAboveRangeLe x) (tg x) (v x))
    (hc: ∀ x, FamSym x → #{p:𝓛.matSm2 × 𝓛.sm25 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.MatHyp*2^𝓛.T)
    (h1:CardSm 𝓛 N) (h2:2*(N*q) ≤ 2^σ) (h3:card sgA+σ+𝓛.b+4*𝓛.T+10^5 ≤ q)
    (h4:card 𝓛.sm25 ≤ 2^𝓛.T): ∃ cardBd3:(ι → F) → ShapeKind 𝓛,
    (∀ x, FamSym x → (cardBd3 x).SrLam ∧ ∀ w, (cardBd3 x).val E w = v x fun o => w (ν o)) ∧
    SmElim2 FamSym (s+N*q^50+N*q^100) fun x (y:zMod 𝓛.T × Option _) => y.2.elim 1 ((cardBd3 x).smMatSm y.1) := by
  obtain ⟨τ, t1, t2⟩ := equivLeBind hF h1 h2 (by omega)
  have hw' := fun x hx => smCongrGt (hw x hx) (τ x)
  have hc' := fun x hx => (smId207 (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => sm260 (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨bindFin (ho x hx) (hw' x hx) h4 (t2 x), bindMat2 (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩
/-- 由o和w构造valSrSA2 -/
def valSrSA2 (𝓛:MatSrc):𝓛.valSr × zMod 𝓛.T' ≃ saA 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp
/-- 由o和q构造unifEqRoot -/
def unifEqRoot (𝓛:MatSrc):(zMod 𝓛.T → 𝓛.valSr → F) ≃ (Unit → 𝓛.valSr × zMod 𝓛.T' → sm6 (𝓛.l+1)) where
  toFun y _ o := 𝓛.sm127 y (valSrSA2 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [MatSrc.sm127, valSrSA2]
  right_inv w := by funext _ o j; simp [MatSrc.sm127, valSrSA2]
/-- 用congrArg推出CoreH -/
lemma valE {P:FrameNorm} {k:ℕ} {R:Type} [Fintype R] {lab:R → Option (ℕ × Bool)}
    {f:(zMod 𝓛.T → 𝓛.valSr → F) → sm3} {V:(R → F) → (𝓛.valSr × zMod 𝓛.T' → sm6 (𝓛.l+1)) → sm3}
    (h:DepSmDep P k (fun w:𝓛.valSr × zMod 𝓛.T' → sm6 (𝓛.l+1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) lab V) (hQ:1 ≤ P.Q) (e:R ↪ zMod 𝓛.T × Fin 𝓛.k₀)
    (L:(zMod 𝓛.T → 𝓛.valSr → F) → sm3) (h1: ∀ y, CoeffSupp 0 P.i₀ (L y)) (h2: ∑ y, idealEqLog P.frameA.D (L y) ≤ 2^P.c) :
    CoreH (2*k/2^P.frameA.s) (comapBd P.frameA.H P.i₀ (∑ y, L y*f y)) (comapBd P.frameA.H (P.i₀+k) (∑ y, L y *
      ∑ κ:zMod 𝓛.T × Fin 𝓛.k₀ → F, adjTop ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelRed.ValH P.σ lab fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.sm127 y (valSrSA2 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((unifEqRoot 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(unifEqRoot 𝓛).symm.sum_comp fun y => idealEqLog P.frameA.D (L y)])
  rw [← (unifEqRoot 𝓛).sum_comp, ← (unifEqRoot 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((unifEqRoot 𝓛).left_inv y).symm
  simp only [← mul11, mul_assoc]
  rw [range6 0 e e.injective fun κ => adjTop (LevelRed.ValH P.σ lab κ)*V κ fun o => 𝓛.sm127 y (valSrSA2 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm
/-- 化简证𝓛.k₀对和的封闭性 -/
lemma addLeCard {k u A:ℕ} (hA:𝓛.k₀+k+𝓛.MatHyp+𝓛.mat10 +
    (𝓛.H+1)*(𝓛.π+card 𝓛.TwoNeg*(u+card 𝓛.Ls+card 𝓛.sm25)+1) = A) :
    𝓛.k₀+k+1 ≤ A ∧ CardSm 𝓛 (A*2^𝓛.T) ∧ card 𝓛.matSm2*u ≤ A*2^𝓛.T := by
  have cW:card 𝓛.matSm2 = 2^𝓛.T*((𝓛.H+1)*card 𝓛.TwoNeg) := by simp
  have e:A = 𝓛.k₀+k+𝓛.MatHyp+𝓛.mat10+(𝓛.H+1)*𝓛.π+(𝓛.H+1)*card 𝓛.TwoNeg*u +
      (𝓛.H+1)*card 𝓛.TwoNeg*(card 𝓛.Ls+card 𝓛.sm25)+(𝓛.H+1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [CardSm, cW, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [cW, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
/-- 由单调性合并积与和的条件 -/
lemma powBd283 {A T q k₀ k:ℕ} (hA:k₀+k+1 ≤ A) (hq:1 ≤ q) (h:A*q^1030 ≤ 2^T) :
    2*(A*2^T*q) ≤ 2^(2*T+1) ∧ A*2^T ≤ 2^(2*T) ∧ q ≤ 2^(2*T+1) ∧
      k₀*2^T+k+1 ≤ A*2^T := by
  have hALeAdd:A*q ≤ 2^T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2:A ≤ 2^T := (Nat.le_mul_of_pos_right _ hq).trans hALeAdd
  have hq2Aux:q ≤ 2^T := (Nat.le_mul_of_pos_left _ (by omega)).trans hALeAdd
  have e2:2^(2*T) = 2^T*2^T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, hq2Aux.trans (sub7 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2^T) hA
    have h2 := Nat.le_mul_of_pos_right (k+1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega
/-- 用N*q^1030控制和 -/
lemma powBd314 {N q a b:ℕ} (hN:1 ≤ N) (hq:1000 ≤ q) (ha:a ≤ 150*(N*q)) (hb:b ≤ 5*(N*q)) :
    1+(a+(10*(N*q^1020+N*q^50+N*q^100)+10*b)) ≤ N*q^1030 := by
  have p: ∀ i j, i ≤ j → N*q^i ≤ N*q^j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020+1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N*q^1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega
end LocPos
end
end APF.DCB
end

/- P.M31428 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 选取函数PrA满足CoreH -/
theorem frameLeCore {𝓛:MatSrc} {P:FrameNorm} {k nR tNotMem G q₀ u x:ℕ} {liA:Bool → ℕ} {E:(𝓛.sm38 → F) → sm3}
    {f:(zMod 𝓛.T → 𝓛.valSr → F) → sm3} (h:LowAct P k P.σ nR tNotMem G q₀ u liA E
      fun w:𝓛.valSr × zMod 𝓛.T' → sm6 (𝓛.l+1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ:1 ≤ P.Q) (h1:liA false ≤ card 𝓛.matSm2) (h2:nR ≤ 𝓛.k₀*2^𝓛.T) (h3:tNotMem ≤ G*(𝓛.MatHyp*2^𝓛.T))
    (hG:0 < G) (h4:card 𝓛.sm25 ≤ 2^𝓛.T) (_hb:𝓛.H+1 ≤ 2^𝓛.b) (h5:10^8 ≤ 𝓛.T) (h6Aux:𝓛.b ≤ 𝓛.T)
    (h7:(𝓛.k₀+k+𝓛.MatHyp+𝓛.mat10+(𝓛.H+1)*(𝓛.π+card 𝓛.TwoNeg*(u+card 𝓛.Ls+card 𝓛.sm25)+1)) *
      (q₀+10*𝓛.T)^1030 ≤ x) (h8Aux:x ≤ 2^𝓛.T) :
    ∃ PrA:GoodSrc 𝓛 x, ∀ L:(zMod 𝓛.T → 𝓛.valSr → F) → sm3, (∀ y, CoeffSupp 0 P.i₀ (L y)) → ∑ y, idealEqLog P.frameA.D (L y) ≤ 2^P.c →
      CoreH (2*k/2^P.frameA.s) (comapBd P.frameA.H P.i₀ (∑ y, L y*f y))
        (comapBd P.frameA.H (P.i₀+k) (∑ y, L y * ∑ κ, adjTop (PrA.good κ)*(PrA.cardBd3 κ).val E (𝓛.sm127 y))) := by
  obtain ⟨R, sm49, _, _, lab, V, arg14, hR, hExp3, hS⟩ := h
  generalize hA:𝓛.k₀+k+𝓛.MatHyp+𝓛.mat10 +
    (𝓛.H+1)*(𝓛.π+card 𝓛.TwoNeg*(u+card 𝓛.Ls+card 𝓛.sm25)+1) = A at h7
  generalize hq:q₀+10*𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := LocPos.addLeCard hA
  obtain ⟨hLogBd45, hN, hq2Aux, hk⟩ := LocPos.powBd283 hA1 (by omega) (h7.trans h8Aux)
  have hx:A*2^𝓛.T*q^1030 ≤ x*2^𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨padicIntDistinct, c0, c1⟩ := LocPos.exSmSg (sm49 := sm49) (sgA := Fin (2*𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, hc, hw⟩ := hS false 𝓛.matSm2 _ _ (LocPos.sm204 (LocPos.valSrSA2 𝓛)) padicIntDistinct (A*2^𝓛.T) q (2*𝓛.T+1)
    (LocPos.smEqZero9 _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩:Nonempty (R ↪ zMod 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let FamSym := fun κ:zMod 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelRed.ValH P.σ lab fun r => κ (e r)
  obtain ⟨cardBd3, p1, p2⟩ := LocPos.cardEqElim (FamSym := FamSym) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.suppAlg e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV hLogBd45
    (by rw [Fintype.card_fin]; omega) h4
  have toXA:card (zMod 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀*2^𝓛.T := by simp [mul_comm]
  have p3A := p2.evalNeElim (sm4.algebE e (w := 2*𝓛.T+1) P.σ arg14.1 (by rw [toXA, pow_succ]; omega))
  refine ⟨⟨fun κ => FamSym fun p => κ p.1 p.2, fun κ => cardBd3 fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    p3A.le ?_ fun _ => rfl⟩, fun L l1 l2A => ?_⟩
  · refine (LocPos.powBd314 (by omega) (by omega) ?_ (hV.cardLeMul7 (by omega))).trans hx
    rw [toXA, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3*(A*2^𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert LocPos.valE arg14 hQ e L l1 l2A using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = adjTop (FamSym κ)*(cardBd3 κ).val E _
    by_cases g:FamSym κ
    · rw [(p1 κ g).2]
    · rw [valEqZero9 g, zero_mul, zero_mul]
end
end APF.DCB
end

/- P.M99419 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 由n.2.elim构造matNeAbs -/
def MatSrc.matNeAbs (𝓛:MatSrc) (w:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10) → sm6 (𝓛.l+1))
    (y:zMod 𝓛.T × Fin 𝓛.MatHyp → sm6 (𝓛.l+1)) (n:𝓛.mat2):sm6 (𝓛.l+1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))
/-- 按定义，将cond值化为f s -/
lemma cond8 (s:F) {α:Type} (f:F → α):cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide: ∀ s:F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp
namespace ShapeKind
variable {𝓛:MatSrc} (p:ShapeKind 𝓛) (w:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10) → sm6 (𝓛.l+1))
  (y:zMod 𝓛.T × Fin 𝓛.MatHyp → sm6 (𝓛.l+1))
/-- 由exMatFull构造matSm8 -/
def matSm8 (j:zMod (𝓛.l+1)):zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) → F :=
  exMatFull (fun _ => 1) (𝓛.ψ p.centerInv) fun o => w (o.1, .inl o.2) j
/-- 由p.matSm8构造matEqEval2 -/
def matEqEval2 (s:F):𝓛.srMvP := fun g k => p.matSm8 w (Fin.cons s k.2) (g, .inl k.1)
/-- 由k.1.elim构造limTop -/
def limTop (g:zMod 𝓛.T) (k:𝓛.matSm4 × zMod (𝓛.l+1)):F :=
  k.1.elim (fun r => p.matSm8 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
/-- 按左右分支定义subA -/
def subA (j:𝓛.matSm2):𝓛.sm38 → F := Sum.elim (p.leCiSupBddAboveRangeLe j) fun s => (p.src j s.1).elim 0 (𝓛.matNeAbs w y) s.2
variable {p w y} {c:Fin (𝓛.H+1)} {γ:𝓛.sa8}
/-- 核对p.matSm8与w相等 -/
lemma matSmEqInl (hψ:p.InjIsLeft) (j:zMod (𝓛.l+1)) (o:zMod 𝓛.T × 𝓛.matSm) :
    p.matSm8 w j (𝓛.ψ p.centerInv o) = w (o.1, .inl o.2) j := trueEqIffGt hψ.inj _ o
/-- 逐点求𝓛.elimExtend的值 -/
lemma elimExtendE (hψ:p.InjIsLeft) (hγ: ∀ g k, γ g (.inr k) = p.limTop w y g k)
    (sl:(𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F) {g:zMod 𝓛.T} {i:𝓛.ValVal} {n:𝓛.mat2}
    (hi:p.sm110 c g i = some n) (li: ¬ i.isLeft) :
    𝓛.elimExtend (p.comapIffVal c (γ, (𝓛.toFunAbove c (p.matEqEval2 w 0)).1, (𝓛.toFunAbove c (p.matEqEval2 w 1)).1) g) sl i = 𝓛.matNeAbs w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (inrIffCenterInv2 hψ).1 hi
    have h := cond8 (j 0) fun s => p.matSm8 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ matSmEqInl hψ j o))
    simp only [MatSrc.elimExtend, comapIffVal, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (inrIffCenterInv hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [limTop, Sum.elim_inl, ← ho]
    exact matSmEqInl hψ j o
  · obtain ⟨-, rfl⟩ := inrIff5.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)
/-- 逐点，把sm93化为adjTop -/
lemma smElim4 (hp:p.SrLam) (hψ:p.InjIsLeft) (hγ: ∀ g k, γ g (.inr k) = p.limTop w y g k)
    (sl:zMod 𝓛.T → (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F) {x:zMod 𝓛.T → 𝓛.monEnd2 → F}
    (hx:x = p.comapIffVal c (γ, (𝓛.toFunAbove c (p.matEqEval2 w 0)).1, (𝓛.toFunAbove c (p.matEqEval2 w 1)).1)) :
    sm93 (fun g (k:𝓛.ValVal × ((Bool ⊕ 𝓛.smEnd) ⊕ zMod (𝓛.l+1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.elimExtend (x g) (sl g) k.1)) =
    adjTop (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matNeAbs w y n) := by
  subst hx
  rw [sm93, inl3]
  refine propextExactsEq ((iffEqNeNoneIff (fun i:zMod 𝓛.T × 𝓛.ValVal => p.sm110 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.encodeBd2
    𝓛.inj28 (𝓛.matNeAbs w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => iEqK hp hψ i k) (fun i n => isLeftE2 hp hψ i)
    fun i n hi li => elimExtendE hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h:p.sm110 c i.1 i.2 = none <;> simp [comapIffVal, valBd20, h]
  · simp [comapIffVal, valBd20, hi]
  · funext k; simp [comapIffVal, valBd20, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li
/-- 逐项求𝓛.oneLeVal的值 -/
lemma smSrcGt (hp:p.SrLam) (hψ:p.InjIsLeft) (hγ: ∀ g k, γ g (.inr k) = p.limTop w y g k)
    (Φ:(zMod 𝓛.T → 𝓛.TwoNeg × 𝓛.sm38 → F) → sm3) :
    𝓛.oneLeVal Φ (p.comapIffVal c (γ, (𝓛.toFunAbove c (p.matEqEval2 w 0)).1, (𝓛.toFunAbove c (p.matEqEval2 w 1)).1)) =
      Φ fun g k => p.subA w y (g, c, k.1) k.2 := by
  let sm689:zMod 𝓛.T → (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.matNeAbs w y) k.2
  have hslAux: ∀ sl:zMod 𝓛.T → (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F,
      ((∀ g s j, p.valBd20 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matNeAbs w y n) ↔ sl = sm689 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs:p.src (g, c, s.1) s.2 with _ | n <;> simp only [sm689, hs]
      · exact h0 g s j (by simp [valBd20, sm110, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [sm689, hs]; rfl⟩
      rcases hs:p.src (g, c, s.1) s.2 with _ | n
      · simp only [sm689, hs]; rfl
      · simp [valBd20, sm110, hs] at h
  unfold MatSrc.oneLeVal
  refine (sum_congr rfl fun sl _ => ?_).trans (sum4 sm689 fun sl => Φ fun g k =>
    k.2.elim (p.leCiSupBddAboveRangeLe (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [smElim4 hp hψ hγ sl rfl, ← mul_assoc, mul11, ← propextExactsEq (hslAux sl)]
  rfl
end ShapeKind
end
end APF.DCB
end

/- P.M76314 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 由valEqZero9推得sum362 -/
lemma sum362 {Y B:Type} [Fintype Y] [Fintype B] (s:Y → B) (r:B → Y) (h: ∀ y, r (s y) = y) (f:Y → sm3) :
    ∑ b, adjTop (b = s (r b))*f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [valEqZero9 fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, one2 rfl, one_mul]
namespace ShapeKind
variable {𝓛:MatSrc} {p:ShapeKind 𝓛} {w:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10) → sm6 (𝓛.l+1)}
/-- 逐点，将p.sm164化为积 -/
lemma smEqInr (s:F) (γ:𝓛.sa8) (sg:𝓛.srMvP) :
    p.sm164 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = adjTop (sg = p.matEqEval2 w s) *
      adjTop (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.matSm8 w (Fin.cons s j) (g, .inr r)) := by
  rw [sm164, mul11]
  refine propextExactsEq ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl
/-- 通过β构造tags -/
def tags (β:zMod 𝓛.T → 𝓛.matSm4 × zMod (𝓛.l+1) → F) (t:zMod 𝓛.T × Fin 𝓛.MatHyp):sm6 (𝓛.l+1) :=
  fun j => β t.1 (.inr (.inl t.2), j)
/-- 由sm168推得tagsE -/
lemma tagsE (κ:zMod 𝓛.T → Fin 𝓛.k₀ → F) (β:zMod 𝓛.T → 𝓛.matSm4 × zMod (𝓛.l+1) → F) :
    p.sm168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (adjTop (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.matSm8 w (Fin.cons 0 j) (g, .inr r)) *
        adjTop (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.matSm8 w (Fin.cons 1 j) (g, .inr r))) =
    adjTop (β = p.limTop w (tags β))*adjTop (∀ t, p.matSmSm (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [sm168, mul11, mul11, mul11]
  refine propextExactsEq ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide: ∀ s:F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩
/-- 化简证交换两重连乘次序 -/
lemma smEqProd2 (hp:p.SrLam) (hψ:p.InjIsLeft) (E:(𝓛.sm38 → F) → sm3) {y:zMod 𝓛.T × Fin 𝓛.MatHyp → sm6 (𝓛.l+1)}
    {γ:𝓛.sa8} (hγ: ∀ g k, γ g (.inr k) = p.limTop w y g k) :
    ∏ c, 𝓛.oneLeVal (sm98 E) (p.comapIffVal c (γ, (𝓛.toFunAbove c (p.matEqEval2 w 0)).1, (𝓛.toFunAbove c (p.matEqEval2 w 1)).1)) =
      ∏ j, E (p.subA w y j) := by
  simp only [smSrcGt hp hψ hγ, sm98, Fintype.prod_prod_type]
  exact prod_comm
/-- 逐项，将积写作p.val值 -/
lemma smGtElim3 (hp:p.SrLam) (hψ:p.InjIsLeft) (E:(𝓛.sm38 → F) → sm3) (κ:zMod 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β:zMod 𝓛.T → 𝓛.matSm4 × zMod (𝓛.l+1) → F, ∑ sg:Fin (𝓛.H+2) → 𝓛.srMvP,
      p.sm168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.sm164 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.sm164 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c:Fin (𝓛.H+1), 𝓛.oneLeVal (sm98 E) (p.comapIffVal c (fun g => Sum.elim (κ g) (β g),
            (𝓛.toFunAbove c (sg c.castSucc)).1, (𝓛.toFunAbove c (sg c.succ)).1)) *
          adjTop ((𝓛.toFunAbove c (sg c.castSucc)).2 = (𝓛.toFunAbove c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum362 (p.limTop w) tags (fun _ => rfl) fun y =>
    adjTop (∀ t, p.matSmSm (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.subA w y j))
  have hLogBd36 := 𝓛.lastEqProd (p.matEqEval2 w 0) (p.matEqEval2 w 1) fun c a b =>
    𝓛.oneLeVal (sm98 E) (p.comapIffVal c (fun g => Sum.elim (κ g) (β g), a, b))
  have hdesc4:adjTop (β = p.limTop w (tags β)) * ∏ j, E (p.subA w (tags β) j) = adjTop (β = p.limTop w (tags β)) *
      ∏ c, 𝓛.oneLeVal (sm98 E) (p.comapIffVal c (fun g => Sum.elim (κ g) (β g),
        (𝓛.toFunAbove c (p.matEqEval2 w 0)).1, (𝓛.toFunAbove c (p.matEqEval2 w 1)).1)) := by
    by_cases h:β = p.limTop w (tags β)
    · rw [smEqProd2 hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [valEqZero9 h, zero_mul, zero_mul]
  rw [mul_left_comm, hdesc4, ← mul_assoc, mul_comm (adjTop _) (adjTop _), ← tagsE κ β, ← hLogBd36, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [smEqInr, Sum.elim_inr]
  ring
end ShapeKind
end
end APF.DCB
end

/- P.M97024 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 逐项，把基数和化为P.natDeg -/
theorem goodEqInr {𝓛:MatSrc} {x:ℕ} (P:GoodSrc 𝓛 x) (hψ:𝓛.InjInl) (hb:𝓛.H+1 ≤ 2^𝓛.b) (E:(𝓛.sm38 → F) → sm3)
    (w:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10) → sm6 (𝓛.l+1)) :
    ∑ κ, adjTop (P.good κ)*(P.cardBd3 κ).val E w =
      P.natDeg (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.oneLeVal (sm98 E) z*adjTop (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [GoodSrc.natDeg, evNIdl, elimGt4]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h:P.good κ
  · rw [← ShapeKind.smGtElim3 (P.ok κ h) (ShapeKind.centerNeIffEx (P.ok κ h) hψ hb) E κ, one2 h, one_mul]
    simp only [Sum.elim_inl, one2 h, one_mul]
  · simp only [Sum.elim_inl, valEqZero9 h, zero_mul, sum_const_zero]
end
end APF.DCB
end

/- P.M58545 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 定义gi766x13x0 -/
local instance gi766x13x0:projectionType110 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 化简证整数运算验证sm14 -/
lemma smGt81 {ι:Type} {n:ℕ} {a b:(ι → F) → Fin n → F} {v o:(ι → F) → F} (ha: ∀ i, CompH (a · i))
    (hb: ∀ i, CompH (b · i)) (hvAux:CompH v) (ho:CompH o) :
    sm14 (10*n+5) fun x => adjTop (o x = adjTop (v x = 1 ∧ a x = b x)) := by
  have w: ∀ t, CompH fun x:ι ⊕ Bool → F => x (.inr t) := fun t => CompH.exHt _
  have cmp := fun {ci:(ι ⊕ Bool → F) → F} (h:CompH ci) t => DCB.smSmGt5.smGt7 n (fun i => (ha i).suppAlg Sum.inl)
    (fun i => (hb i).suppAlg Sum.inl) h (w t)
  refine sm27 (smGt6 (smGt3 (smGt3 (cmp (CompH.const 0) false) (cmp (hvAux.suppAlg Sum.inl) true))
    (smGt2 (ho.suppAlg Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => adjTop (fldNorm (a x) < fldNorm (b x) ∨ fldNorm (a x) = fldNorm (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, iffAE,
    ← injA.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize fldNorm (a x) = A, fldNorm (b x) = B
  have: ¬ (0:F) = 1 := zero_ne_one
  grind
namespace MatSrc
variable (𝓛:MatSrc)
/-- 按两类分支定义smMat23 -/
abbrev smMat23 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H+1) × 𝓛.Cc ⊕ 𝓛.matSm × Fin 𝓛.b ⊕ Fin 𝓛.MatHyp
/-- 按两类分支定义ElimZero -/
abbrev ElimZero := ((𝓛.smMat23 ⊕ Option 𝓛.smValSr2) ⊕ 𝓛.matSr) ⊕ Fin 𝓛.T
/-- 要求二进循环中传递ok条件 -/
def InrInl9 (y:𝓛.smMat23 → F) (ok:F) (rw:𝓛.smValSr2 → F) (ar:𝓛.matSr → F) (ad:zMod 𝓛.T):Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.elimInl6 c rw (𝓛.valSr37 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
/-- 按左右分支定义matSr2 -/
def matSr2 (rw:𝓛.smValSr2 → F) (ar:𝓛.matSr → F) (ad:zMod 𝓛.T) :
    𝓛.matSm × Fin 𝓛.b ⊕ (𝓛.matSm ⊕ 𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valSr8 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.valSr36 rw ad (.inl q) k.2) fun a => ar (a, k.2)
section
variable {𝓛} {ι:Type} [Nonempty ι] {y:(ι → F) → 𝓛.smMat23 → F} {ok:(ι → F) → F} {rw:(ι → F) → 𝓛.smValSr2 → F}
  {ar:(ι → F) → 𝓛.matSr → F} {ad:(ι → F) → zMod 𝓛.T}
/-- 分情形传递CompH条件 -/
lemma exactsBdGt (hrw: ∀ k, CompH (rw · k)) (sumBound: ∀ k, CompH (ad · k)) (u k) :
    CompH fun x => 𝓛.valSr36 (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, sumBound _, CompH.const (𝓛.cn u t)]
/-- 分情形传递CompH条件 -/
lemma exactsConstGt (hrw: ∀ k, CompH (rw · k)) (completionEqZero: ∀ k, CompH (ar · k)) (sumBound: ∀ k, CompH (ad · k)) (c i k) :
    CompH fun x => 𝓛.valSr37 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, CompH.const _, hrw _]
  exacts [completionEqZero _, completionEqZero _, exactsBdGt hrw sumBound _ _]
/-- 分情形传递CompH条件 -/
lemma exactsBdGt2 (hrw: ∀ k, CompH (rw · k)) (completionEqZero: ∀ k, CompH (ar · k)) (sumBound: ∀ k, CompH (ad · k)) (k) :
    CompH fun x => 𝓛.matSr2 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, exactsBdGt hrw sumBound _ _, completionEqZero _]
/-- 用sm27推出sm14 -/
lemma smGt76 (c) {d:(ι → F) → 𝓛.ValVal → 𝓛.valSr8 → F} {z:(ι → F) → 𝓛.Cc → F} (hrw: ∀ k, CompH (rw · k))
    (hd: ∀ i k, CompH (d · i k)) (hz: ∀ k, CompH (z · k)) (k) :
    sm14 (10*𝓛.b+5) fun x => adjTop (z x k = 𝓛.elimInl6 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact sm27 (smGt2 (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact sm27 (smGt2 (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = adjTop i.isLeft*b) (by omega)
  · exact smGt81 (fun t => hd i (.inl (some t))) (fun t => CompH.const (valLeOne 𝓛.b c t)) (hd _ _) (hz _)
  · exact sm27 (smGt2 (hz _) (hz _) (hd _ _) fun a b c => a = b*c) (by omega)
/-- 化简验证sm14 -/
lemma smGt99 (hy: ∀ k, CompH (y · k)) (hok:CompH ok) (hrw: ∀ k, CompH (rw · k)) (completionEqZero: ∀ k, CompH (ar · k))
    (sumBound: ∀ k, CompH (ad · k)) :
    sm14 (1+((𝓛.H+1)*(card 𝓛.Cc*(10*𝓛.b+5))+(card 𝓛.matSm*𝓛.b+𝓛.MatHyp)))
      fun x => adjTop (𝓛.InrInl9 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  sm27 (smGt3 (smGt2 hok hok hok fun a _ _ => a = 1) (smGt3
    (smGt fun c => smGt fun k =>
      smGt76 c hrw (exactsConstGt hrw completionEqZero sumBound c) (fun k => hy (.inr (.inl (c, k)))) k) (smGt3
    (smGt fun q => smGt fun t => smGt2 (hy _) (hrw _) hok fun a b _ => a = b)
    (smGt fun r => smGt2 (hy _) (hrw _) hok fun a b _ => a = b)))) (by simp)
end
end MatSrc
namespace ShapeKind
variable {𝓛:MatSrc} {p:ShapeKind 𝓛} (hb:𝓛.H+1 ≤ 2^𝓛.b) (ok:p.SrLam)
include hb ok
/-- 用inr刻画𝓛.InrInl9 -/
lemma inrIff11 (hψ:𝓛.InjInl) (g:zMod 𝓛.T) (y:𝓛.smMat23 → F) :
    𝓛.InrInl9 y 1 (p.smMatSm g) (p.algMap15 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.valBd20 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.centerInv (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = adjTop (p.matSmSm (g, .inr (.inl (r, false))) ≠ none) := by
  have tag: ∀ u, p.smMatSm g (.inr (u, none)) = adjTop (p.matSmSm (g, u) ≠ none) := fun u => by
    simp only [smMatSm, Sum.elim_inr]
    rcases p.matSmSm (g, u) with _ | c <;> simp
  simp only [MatSrc.InrInl9, true_and, inrEqCenterInv ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.elimInlIffBd (nullSr hb ok hψ c g) fun k => y (.inr (.inl (c, k))))
/-- 按定义求Θ的值 -/
lemma keySmGt {Θ:(zMod 𝓛.T → 𝓛.matSm × Fin 𝓛.b ⊕ (𝓛.matSm ⊕ 𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valSr8 → F) → sm3}
    (hΘ: ∀ x, (∀ γ:Fin (𝓛.H+1),
      #{o:zMod 𝓛.T × 𝓛.matSm | fldNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π+1)*2^𝓛.T) →
      (∀ o:zMod 𝓛.T × 𝓛.matSm, fldNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H+1) →
      Θ x = adjTop (∀ g p v, x g (.inr (.inr p, v)) = exMatFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar:zMod 𝓛.T → 𝓛.matSr → F):Θ (fun g => 𝓛.matSr2 (p.smMatSm g) (ar g) g) = adjTop (ar = p.algMap15) := by
  have key: ∀ (o:zMod 𝓛.T × 𝓛.matSm) t, 𝓛.matSr2 (p.smMatSm o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.centerInv o t :=
    fun o t => inrEqCenterInv ok ..
  rw [hΘ _ (by simpa only [key] using matLePow hb ok) (by simpa only [key] using centerLtAdd hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end ShapeKind
/-- 用积控制基数 -/
lemma MatSrc.cardBd220 (𝓛:MatSrc) (h6Aux:𝓛.b ≤ 𝓛.T):card 𝓛.smValSr2 ≤ (𝓛.H+1)*card 𝓛.Cc := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.TwoNeg = w, card 𝓛.Ls = l, card 𝓛.sm25 = s
  have a1:((𝓛.H+1)*𝓛.π+(𝓛.MatHyp*2+𝓛.mat10))*(𝓛.b+1) ≤
      (𝓛.H+1)*(𝓛.π+(𝓛.ratFuncSubmodule+(𝓛.MatHyp*2+𝓛.mat10)))*(2+(𝓛.T+𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H*(𝓛.ratFuncSubmodule+(𝓛.MatHyp*2+𝓛.mat10)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H+1)*w*s)]
/-- 用card 𝓛.Cc控制和 -/
lemma MatSrc.addLeCard10 (𝓛:MatSrc):𝓛.ratFuncSubmodule+𝓛.MatHyp ≤ card 𝓛.Cc := by
  have:card 𝓛.ValVal*1 ≤ card 𝓛.ValVal*card (Bool ⊕ 𝓛.smEnd) := Nat.mul_le_mul_left _ Fintype.card_pos
  have:𝓛.ratFuncSubmodule+𝓛.MatHyp ≤ card 𝓛.ValVal := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.ValVal]; omega
/-- 整数运算证card对和的封闭性 -/
lemma MatSrc.cardBd10 {𝓛:MatSrc} {x c:ℕ} (h5:10^8 ≤ 𝓛.T) (h6Aux:𝓛.b ≤ 𝓛.T)
    (h7:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(c+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x) :
    card (Fin 𝓛.k₀)+card (Option 𝓛.smValSr2) < x ∧ card 𝓛.matSr ≤ x ∧
      c*card 𝓛.matSm*(card 𝓛.valSr8+(𝓛.T+1)^4) ≤ x ∧
      1+((𝓛.H+1)*(card 𝓛.Cc*(10*𝓛.b+5))+(card 𝓛.matSm*𝓛.b+𝓛.MatHyp)) ≤ x := by
  have raw := 𝓛.cardBd220 h6Aux
  have limTop:𝓛.ratFuncSubmodule+𝓛.MatHyp ≤ (𝓛.H+1)*card 𝓛.Cc := 𝓛.addLeCard10.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec':card 𝓛.valSr8 ≤ 4*𝓛.T := by simp; omega
  have arr:card 𝓛.matSr = (card 𝓛.matSm+𝓛.ratFuncSubmodule)*card 𝓛.valSr8 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have primrecGtPair:(𝓛.T+1)^4 ≤ 16*𝓛.T^4 :=
    (Nat.pow_le_pow_left (by omega:_ ≤ 2*𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1:𝓛.T ≤ 𝓛.T^4 := Nat.le_self_pow four_ne_zero _
  have primrecGt:20*𝓛.T^4 ≤ 𝓛.T^5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all: ∀ a e, a ≤ 𝓛.k₀+(𝓛.H+1)*card 𝓛.Cc+c*card 𝓛.matSm+card 𝓛.matSm+2 → e ≤ 20*𝓛.T^4 → a*e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans primrecGt)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H+1)*card 𝓛.Cc+card 𝓛.matSm+1) (10*𝓛.b+6)
      (by omega) (by omega))⟩
  generalize (𝓛.H+1)*card 𝓛.Cc = n, card 𝓛.matSm = w at *
  nlinarith [Nat.zero_le (w*𝓛.b)]
/-- 用sum_eq_zero推出StarCastGtH -/
theorem goodGt {𝓛:MatSrc} {x c:ℕ} (hψ:𝓛.InjInl) (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b) (h5:10^8 ≤ 𝓛.T)
    (h6Aux:𝓛.b ≤ 𝓛.T) (h7:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(c+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x)
    (h8Aux:x ≤ 2^𝓛.T):StarCastGtH (10*x*𝓛.T^4) (2*x*𝓛.T^2) fun (P:GoodSrc 𝓛 x) (y:zMod 𝓛.T → 𝓛.smMat23 → F) =>
      adjTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.cardBd3 fun g k => y g (.inl k)).valBd20 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.cardBd3 fun g k => y g (.inl k)).centerInv (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjTop ((P.cardBd3 fun g k => y g (.inl k)).matSmSm (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, s3A, s4A⟩ := MatSrc.cardBd10 h5 h6Aux h7
  obtain ⟨Θ, hΘ, hEq53⟩ := hn 𝓛.valSr8
  have hrw: ∀ k, CompH fun z:𝓛.ElimZero → F => z (.inl (.inl (.inr (some k)))) := fun _ => CompH.exHt _
  have completionEqZero: ∀ k, CompH fun z:𝓛.ElimZero → F => z (.inl (.inr k)) := fun _ => CompH.exHt _
  have sumBound: ∀ k, CompH fun z:𝓛.ElimZero → F => z (.inr k) := fun _ => CompH.exHt _
  have loc := StarCastGtH.detLog (T := 𝓛.T) (I := GoodSrc 𝓛 x) (sm27 (MatSrc.smGt99 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => CompH.exHt _) (CompH.exHt (.inl (.inl (.inr none)))) hrw completionEqZero sumBound) s4A)
  have psi := (StarCastGtH.srMap (I := GoodSrc 𝓛 x) (mat12.mono hΘ s3A)).comp _ (MatSrc.exactsBdGt2 hrw completionEqZero sumBound)
  refine (StarCastGtH.instMulIdCard h5 ((psi.mul loc).fullEqSingle fun _ g => g).mprA Sum.inl _ (fun P => P.fn) s1 h8Aux).mono ?_ ?_ fun P y => ?_
  · have:x*1 ≤ x*𝓛.T^4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have:1*𝓛.T ≤ x*𝓛.T^2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prodId, Option.elim]
  by_cases hg:P.good fun g k => y g (.inl k)
  · simp only [hg, one4, one_mul, ShapeKind.keySmGt hb (P.ok _ hg) hEq53, sum4, ShapeKind.inrIff11 hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, valEqZero75, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [valEqZero9 fun h => zero_ne_one (h 0).1, mul_zero]
end
end APF.DCB
end

/- P.M54787 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CompVar2
open LevelRed
variable [Val] {ι J J' R smEnd P W₀:Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ:ℕ}
/-- 求和保持sm14 -/
lemma smGt88 {s:J → ℕ} {p:J → (ι → F) → Prop} (h: ∀ j, sm14 (s j) fun x => adjTop (p j x)) :
    sm14 (∑ j, s j) fun x => adjTop (∀ j, p j x) := sm40 (sm14.prodCard h) fun _ => (prodId _).symm
/-- 对S归纳证求和保持sa7 -/
lemma sumGtProd2 {s:J → ℕ} {Θ:J → (zMod T → ι → F) → sm3} (h: ∀ j, sa7 (s j) (Θ j)) :
    sa7 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key: ∀ S:Finset J, sa7 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact smArg (mat12.loc (oneGt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact smArg (mat12.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ
/-- 用exists_congr推出sm14 -/
lemma smGt70 [Nonempty ι] {a:(ι → F) → J → F} {o:(ι → F) → F} (ha: ∀ j, CompH (a · j)) (ho:CompH o) :
    sm14 (5*card J+1) fun x => adjTop (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine sm40 (DCB.smSmGt5.smGt7 (card J) (a := fun _ => 0) (fun _ => CompH.const _) (fun i => ha (e i)) (CompH.const 0) ho)
    fun x => propextExactsEq (iff_congr Iff.rfl ?_)
  have z:fldNorm (0:Fin (card J) → F) = 0 := by simp [sumE]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, injA.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases aId3 (a x (e i)) with h | h <;> simp [h]
/-- 构造sm14所需见证 -/
lemma smGt94 [Nonempty ι] {a:(ι → F) → J → F} {o:(ι → F) → F} (ha: ∀ j, CompH (a · j)) (ho:CompH o)
    (hJA:card J < 2^w):sm14 (1006*(card J+w+1)) fun x => adjTop (o x = 1 ↔ σ < wt (a x)) := by
  have le: ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine sm27 (smGt6 (B := Fin w) (smGt3 (smGt15 (fun j => (ha j).suppAlg Sum.inl) fun i => CompH.exHt (.inr i))
    (DCB.smSmGt5.smGt7 w (fun i => CompH.const (valLeOne w (min σ (card J)) i)) (fun i => CompH.exHt (.inr i)) (CompH.const 0)
      (ho.suppAlg Sum.inl))) (fun x => valLeOne w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    kId ((min_le_right σ _).trans_lt hJA)]
  have e:fldNorm u = wt (a x) ↔ u = valLeOne w (wt (a x)) := ⟨aId2, fun h => h ▸ kId ((le x).trans_lt hJA)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h':fldNorm u = wt (a x) := h
  have := le x
  change min σ (card J) < fldNorm u ↔ σ < wt (a x)
  omega
/-- 用和定义toLinMapHom -/
def toLinMapHom (i₀:ℕ) (j:Fin k × Bool):ℕ × Bool := (i₀+j.1, j.2)
/-- 取满足lab r=some j的子型 -/
abbrev ZSig (lab:R → Option (ℕ × Bool)) (j:ℕ × Bool) := {r // lab r = some j}
variable {lab:R → Option (ℕ × Bool)}
omit [Val] in
/-- 用外延性，把logLeRk化为权重 -/
lemma card16 (κ:R → F) (j):logLeRk lab κ j = wt fun r:ZSig lab j => κ r := by
  rw [logLeRk, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
omit [Val] in
/-- 用card R控制基数和 -/
lemma cardBd171: ∑ j:Fin k × Bool, card (ZSig lab (toLinMapHom i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl:r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl:j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
omit [Val] in
/-- 由toLinMapHom推得labEqJ -/
lemma labEqJ (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (j:ℕ × Bool) :
    (∀ κ, logLeRk lab κ j = 0) ∨ ∃ i:Fin k × Bool, toLinMapHom i₀ i = j := by
  by_cases h: ∃ r, lab r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1-i₀, by omega⟩, j.2), Prod.ext (by simp only [toLinMapHom]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
omit [Val] in
/-- 用logLeRk刻画¬ ValH σ lab κ -/
lemma valIffLab (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (κ:R → F) :
    ¬ ValH σ lab κ ↔ ∃ i:Fin k × Bool, σ < logLeRk lab κ (toLinMapHom i₀ i) := by
  simp only [ValH, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := labEqJ hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
omit [Val] in
/-- 用logLeRk刻画量化式 -/
lemma labIff3 (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (κ:J → R → F) :
    (∀ j, ∑ q, logLeRk lab (κ q) j ≤ σ) ↔ ∀ i:Fin k × Bool, ∑ q, logLeRk lab (κ q) (toLinMapHom i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := labEqJ hl j
  exacts [by simp [e], h i]
omit [Val] in
/-- 分类时用N控制distBd5 -/
lemma distLeN {σ₁ N:ℕ} (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (h:2*k*σ ≤ σ₁*N)
    {κ:J → R → F} (hκ: ∀ j, ∑ q, logLeRk lab (κ q) j ≤ σ):distBd5 (fun q => ¬ ValH σ₁ lab (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁+1) ?_ σ₁.succ_pos
  calc (σ₁+1)*distBd5 (fun q => ¬ ValH σ₁ lab (κ q))
      ≤ ∑ q, ∑ i:Fin k × Bool, logLeRk lab (κ q) (toLinMapHom i₀ i) := by
        rw [distBd5, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (valIffLab hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => logLeRk lab (κ q) (toLinMapHom i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i:Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁+1)*N := by simp; nlinarith
/-- 化简证多项式估算验证sm14 -/
lemma smGtVal [Nonempty ι] (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (hR:card R < 2^w)
    {κ:(ι → F) → R → F} {o:(ι → F) → F} (hκ: ∀ r, CompH (κ · r)) (ho:CompH o) :
    sm14 (3000*(card R+(k+1)*(w+1))) fun x => adjTop (o x = 1 ↔ ¬ ValH σ lab (κ x)) := by
  refine sm27 (smGt6 (B := Fin k × Bool) (smGt3 (smGt88 fun i => smGt94 (σ := σ)
    (fun r:ZSig lab (toLinMapHom i₀ i) => (hκ r).suppAlg Sum.inl) (CompH.exHt (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (smGt70 (fun i => CompH.exHt (.inr i)) (ho.suppAlg Sum.inl))) (fun x i => adjTop (σ < logLeRk lab (κ x) (toLinMapHom i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← card16, funext_iff, iffAE, valIffLab hl]
    exact and_congr_right fun h => by simp only [h]
  · have := cardBd171 (lab := lab) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k*w)]
/-- 化简证多项式估算验证sa7 -/
lemma labGt3 {Q:Type} [Fintype Q] (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k)
    (hQ:card Q*card R ≤ 2^T) {κ:(ι → F) → Q → R → F} (hκ: ∀ q r, CompH (κ · q r)) :
    sa7 (10^5*(card Q*card R+2*k*(T+1)^2)) fun x:zMod T → ι → F =>
      adjTop (∀ j, ∑ q:zMod T × Q, logLeRk lab (κ (x q.1) q.2) j ≤ σ) := by
  refine smArg (sumGtProd2 fun i:Fin k × Bool => sumGt7 (J := Q × ZSig lab (toLinMapHom i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (cardBd171 (lab := lab) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prodId, labIff3 hl]
    simp only [card16, wt, card_filter, Fintype.sum_prod_type]
/-- 取encodeBd2为valLeOne w n (e t) -/
def encodeBd2 (e:smEnd ≃ Fin w) (n:ℕ) (t:smEnd):F := valLeOne w n (e t)
omit [Val] in
/-- 用fldNorm刻画t=encodeBd2 e n -/
lemma encodeBdIff (e:smEnd ≃ Fin w) {n:ℕ} (h:n < 2^w) (t:smEnd → F) :
    t = encodeBd2 e n ↔ fldNorm (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, encodeBd2] using kId h, fun q => funext fun i => ?_⟩
  simpa [encodeBd2] using congrFun (aId2 q) (e i)
omit [Val] in
/-- 按定义得a=b -/
lemma injBd (e:smEnd ≃ Fin w) {N:ℕ} (h:N ≤ 2^w): ∀ a < N, ∀ b < N, encodeBd2 e a = encodeBd2 e b → a = b :=
  fun _a ha _b hb q => ((encodeBdIff e (ha.trans_le h) _).1 rfl).symm.trans ((encodeBdIff e (hb.trans_le h) _).1 q)
/-- 用and_congr推出sm14 -/
lemma elimGt8 [Nonempty ι] [Fintype smEnd] (e:smEnd ≃ Fin w) (hJA:card J < 2^w) (hJ':card J' ≤ 2^w)
    {c:(ι → F) → J → Bool ⊕ smEnd → F} {c':(ι → F) → J' → Bool ⊕ smEnd → F} (hc: ∀ j t, CompH (c · j t))
    (hc': ∀ j t, CompH (c' · j t)) :
    sm14 (10*(card J+card J'+1)*(w+1)) fun x => adjTop (ElimInl (encodeBd2 e) (c x) (c' x)) := by
  have lt: ∀ (S:J → Prop) t, addBd2 S t < 2^w := fun S t => (card_le_univ _).trans_lt hJA
  have v: ∀ t, CompH fun x:ι ⊕ Fin (card J+1) × Fin w → F => x (.inr t) := fun t => CompH.exHt _
  refine (smGt13 (G := Fin (card J+1)) (v := fun x g => addBd2 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        fldNorm (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = encodeBd2 e (equivFin3 j)) ∧
        (c' x j (.inl true) = 1 ↔ equivFin3 j < n (.last _)))
    (smGtBd (fun j => (hc j _).suppAlg Sum.inl) fun t i => v (t, i))
    (sm40 (smGt3
      (smGt fun j => smGt3 (smGt2 ((hc j (.inl false)).suppAlg Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (smGt8 (fun i => (hc j (.inr (e.symm i))).suppAlg Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (smGt fun j => smGt3
        (smGt3 (smGt2 ((hc' j (.inl false)).suppAlg Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (smGt8 (fun t => (hc' j (.inr t)).suppAlg Sum.inl) fun t => .const (encodeBd2 e (equivFin3 j) t)))
        (DCB.smSmGt5.smGt7 w (fun i => .const (valLeOne w (equivFin3 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).suppAlg Sum.inl)))) fun x => ?_)).mono ?_ fun x => propextExactsEq ?_
  · simp only [injA.eq_iff, zero_ne_one, and_false, or_false, kId ((equivLtCard2 _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J*w), Nat.zero_le (card J'*w)]
  · have e1: ∀ (S:J → Prop) j, addBd2 S (Fintype.equivFin J j).castSucc = rkLeMinpoly S j := fun _ _ => rfl
    have e2: ∀ S:J → Prop, addBd2 S (Fin.last (card J)) = distBd5 S := addBdE
    have nonnegativeLtOne: ∀ (S:J → Prop) j, rkLeMinpoly S j < 2^w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => encodeBdIff e (nonnegativeLtOne S j) fun t => c x j (.inr t)]
    simp only [ElimInl, funext_iff, elim4, elimCond3, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, aE14,
      and_true, iffAE]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)
variable [Fintype P] [Fintype W₀] {recInl:(P ⊕ W₀ → F) → sm3} {a:(ι → F) → F} {p:(ι → F) → P → F}
  {y:(ι → F) → W₀ → F}
omit [Fintype P] in
/-- 验证二进循环的sm14 -/
lemma smGt21 [Nonempty ι] (h:SmVal s recInl) (ha:CompH a) (hp: ∀ i, CompH (p · i)) (hy: ∀ i, CompH (y · i)) :
    sm14 (10*card W₀+10*s) fun x => sm46 recInl (a x) (p x) (y x) :=
  sm8 ha (smGt8 hy fun _ => .const 0) ((sm14.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
/-- 验证二进循环的sm14 -/
lemma smGt32 [Nonempty ι] (h:SmVal s recInl) (ha:CompH a) (hp: ∀ i, CompH (p · i)) (hy: ∀ i, CompH (y · i)) :
    sm14 (10*s+10*(card P+card W₀)) fun x => sm175 recInl (a x) (p x) (y x) :=
  sm8 ha ((sm14.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (smGt3 (smGt8 hp fun _ => .const 0) (smGt8 hy fun _ => .const 0))
end CompVar2
end
end APF.DCB
end

/- P.M09849 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CompVar2
open LevelRed
section vars
variable (Q B R X smEnd lab_2 Jb sm38:Type)
/-- 按两类分支定义elim2 -/
abbrev elim2 := Q × R ⊕ Q × (Bool ⊕ smEnd) ⊕ B × (Bool ⊕ smEnd) ⊕ B × (R ⊕ X) ⊕ Q × lab_2 × sm38 ⊕ B × Jb × sm38
/-- 按两类分支定义inrE -/
abbrev inrE := Q × X ⊕ elim2 Q B R X smEnd lab_2 Jb sm38
variable {Q B R X smEnd lab_2 Jb sm38}
/-- 按左右分支定义smZMod9 -/
def smZMod9 (q:Q):R ⊕ X → inrE Q B R X smEnd lab_2 Jb sm38 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
/-- 定义elimInr13 -/
def elimInr13 (q:Q) (t:Bool ⊕ smEnd):inrE Q B R X smEnd lab_2 Jb sm38 := .inr (.inr (.inl (q, t)))
/-- 定义elimInr63 -/
def elimInr63 (b:B) (t:Bool ⊕ smEnd):inrE Q B R X smEnd lab_2 Jb sm38 := .inr (.inr (.inr (.inl (b, t))))
/-- 定义elimInr38 -/
def elimInr38 (b:B) (i:R ⊕ X):inrE Q B R X smEnd lab_2 Jb sm38 := .inr (.inr (.inr (.inr (.inl (b, i)))))
/-- 定义elimInr29 -/
def elimInr29 (q:Q) (i:lab_2 × sm38):inrE Q B R X smEnd lab_2 Jb sm38 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
/-- 定义elimInr56 -/
def elimInr56 (b:B) (i:Jb × sm38):inrE Q B R X smEnd lab_2 Jb sm38 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
/-- 取fractionMap为z j.1 (v j.2 l) -/
def fractionMap {T:ℕ} {I Λ ι:Type} (v:I → Λ → ι) (z:zMod T → ι → F) (j:zMod T × I) (l:Λ):F := z j.1 (v j.2 l)
end vars
variable {Q B R X smEnd lab_2 Jb sm38 N:Type} {T:ℕ}
/-- 按左右分支定义elimExtend -/
def elimExtend (e:R ↪ N) (p:R ⊕ X → F):N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
/-- 由congrFun推得elimExtend2 -/
lemma elimExtend2 [Val] (e:R ↪ N):(elimExtend (X := X) e).Injective := fun p p' h => by
  have h1 := (extendIff e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
/-- 用extendGt推出CompH -/
lemma elimExtendGt [Val] {ι:Type} [Nonempty ι] (e:R ↪ N) (v:R ⊕ X → ι) (n:N ⊕ X) :
    CompH fun z:ι → F => elimExtend e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact extendGt e (fun r => v (.inl r)) n
  | inr i => exact CompH.exHt _
/-- 按左右分支定义matAckMem -/
def matAckMem (e:R ↪ N) (z:inrE Q B R X smEnd lab_2 Jb sm38 → F) :
    (Q ⊕ B) × ((Bool ⊕ smEnd) ⊕ N ⊕ X) ⊕ (Q × lab_2 ⊕ B × Jb) × sm38 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (elimInr13 q t)) (elimExtend e fun i => z (smZMod9 q i)) p.2)
      fun b => Sum.elim (fun t => z (elimInr63 b t)) (elimExtend e fun i => z (elimInr38 b i)) p.2)
    fun p => p.1.elim (fun q => z (elimInr29 q.1 (q.2, p.2))) fun b => z (elimInr56 b.1 (b.2, p.2))
/-- 用exHt推出CompH -/
lemma elimInr40 [Val] (e:R ↪ N) (k):CompH fun z:inrE Q B R X smEnd lab_2 Jb sm38 → F => matAckMem e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact CompH.exHt _
  · exact haveI:Nonempty (inrE Q B R X smEnd lab_2 Jb sm38) := ⟨elimInr13 q (.inl true)⟩; elimExtendGt e (smZMod9 q) n
  · exact CompH.exHt _
  · exact haveI:Nonempty (inrE Q B R X smEnd lab_2 Jb sm38) := ⟨elimInr63 b (.inl true)⟩; elimExtendGt e (elimInr38 b) n
  · exact CompH.exHt _
  · exact CompH.exHt _
variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype smEnd] [Fintype lab_2] [Fintype Jb] [Fintype sm38]
/-- 用连乘定义sm132 -/
def sm132 {lab_2:Type} [Fintype lab_2] (E:(sm38 → F) → sm3) (w:lab_2 × sm38 → F):sm3 := ∏ j, E fun i => w (j, i)
omit [Val] [Fintype R] [Fintype X] [Fintype smEnd] [Fintype sm38] in
/-- 逐点，将both化为积 -/
lemma bothEqInr (e:R ↪ N) (E:(sm38 → F) → sm3) (z:zMod T → inrE Q B R X smEnd lab_2 Jb sm38 → F) :
    both sm93 (sm98 E) (fun g => matAckMem e (z g)) =
      adjTop (ElimInl2 (fractionMap elimInr13 z) (fractionMap elimInr63 z) (fun j => elimExtend e (fractionMap smZMod9 z j)) fun j => elimExtend e (fractionMap elimInr38 z j)) *
        ((∏ j, sm132 E (fractionMap elimInr29 z j)) * ∏ j, sm132 E (fractionMap elimInr56 z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (zMod T) Q B).symm
    rw [sm93, inl3, iffImp (I := fun _:Unit => zMod T × Q ⊕ zMod T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, ElimInl2]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [sm98, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl
/-- 用积定义smMem2 -/
def smMem2 (cd:ℕ → smEnd → F) (lab:R → Option (ℕ × Bool)) (σ σ₁:ℕ) (R₀:((R ⊕ X) ⊕ lab_2 × sm38 → F) → sm3)
    (R₁:((R ⊕ X) ⊕ Jb × sm38 → F) → sm3) (z:zMod T → inrE Q B R X smEnd lab_2 Jb sm38 → F):sm3 :=
  adjTop (∀ j, ∑ q, logLeRk lab (fun r => fractionMap smZMod9 z q (.inl r)) j ≤ σ) *
    inlGt cd R₀ R₁ (fun q => ¬ ValH σ₁ lab fun r => fractionMap smZMod9 z q (.inl r)) (fractionMap smZMod9 z) (fractionMap elimInr13 z) (fractionMap elimInr63 z) (fractionMap elimInr38 z)
      (fractionMap elimInr29 z) (fractionMap elimInr56 z)
variable {cd:ℕ → smEnd → F} {lab:R → Option (ℕ × Bool)} {σ σ₁ k i₀:ℕ} {R₀:((R ⊕ X) ⊕ lab_2 × sm38 → F) → sm3}
  {R₁:((R ⊕ X) ⊕ Jb × sm38 → F) → sm3}
omit [Val] [Fintype X] [Fintype smEnd] [Fintype lab_2] [Fintype Jb] [Fintype sm38] in
/-- 传递SignExacts条件 -/
lemma smLab (h₀: ∀ x, SignExacts (R₀ x)) (h₁: ∀ x, SignExacts (R₁ x)) (z:zMod T → inrE Q B R X smEnd lab_2 Jb sm38 → F) :
    SignExacts (smMem2 cd lab σ σ₁ R₀ R₁ z) :=
  (SignExacts.adjTop _).mul ((SignExacts.adjTop _).mul ((SignExacts.inlMemInr fun _ => (SignExacts.adjTop _).mul ((SignExacts.adjTop _).computableGt2 (h₀ _))).mul
    (SignExacts.inlMemInr fun _ => (h₁ _).computableGt2 (SignExacts.adjTop _))))
omit [Val] in
/-- 由elimGt4推得stepEqIio2 -/
lemma stepEqIio2 {G S Λ A:Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f:(G → S × Λ ⊕ A → F) → sm3) :
    ∑ u, f u = ∑ a:G × S → Λ → F, ∑ b:G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [elimGt4, sumEquivEquivGt]
/-- 由bothEqInr推得labGt5 -/
theorem labGt5 (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (hσ:2*k*σ ≤ σ₁*card (zMod T × B))
    (hcd: ∀ a < card (zMod T × B), ∀ b < card (zMod T × B), cd a = cd b → a = b) (e:R ↪ N)
    {E:(sm38 → F) → sm3} (hE:E 0 = 1) {V:(R → F) → (X → F) → sm3}
    (h₀: ∀ κ, ValH σ₁ lab κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w)*sm132 E w)
    (h₁: ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w)*sm132 E w) (x:zMod T → Q × X → F) :
    ∑ u:zMod T → elim2 Q B R X smEnd lab_2 Jb sm38 → F, smMem2 cd lab σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both sm93 (sm98 E) (fun g => matAckMem e (Sum.elim (x g) (u g))) =
      ∑ κ:zMod T × Q → R → F, adjTop (∀ j, ∑ q, logLeRk lab (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have finsuppStrictBd: ∀ (lab_2:Type) [Fintype lab_2], sm132 E (0:lab_2 × sm38 → F) = 1 := fun lab_2 _ => prod_eq_one fun _ _ => hE
  simp only [bothEqInr, stepEqIio2, sumEquivEquivGt (X := zMod T) (S := B) (Λ := Jb × sm38)]
  refine sum_congr rfl fun κ _ => ?_
  have hp: ∀ u:zMod T → _ → F, fractionMap smZMod9 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      zMod T → inrE Q B R X smEnd lab_2 Jb sm38 → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [smMem2, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ: ∀ j, ∑ q, logLeRk lab (κ q) j ≤ σ
  swap
  · simp only [valEqZero9 hκ, zero_mul]
  congr 1
  refine (inlGtEqElim (distLeN hl hσ hκ) hcd R₀ R₁ (finsuppStrictBd lab_2) (finsuppStrictBd Jb) (elimExtend2 e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]
/-- 构造ArgH所需见证 -/
theorem cardSmMem {w x s₀ s₁:ℕ} (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (e:smEnd ≃ Fin w)
    (h₀:SmVal s₀ R₀) (h₁:SmVal s₁ R₁) (hT:10^8 ≤ T) (hw:w = T+T) (hR:card Q*card R ≤ 2^T)
    (h3:(card Q+card B+1)*T^5 ≤ x) (h4:x ≤ 2^T) :
    ArgH (10^5*(card Q*card R+2*k*(T+1)^2)+(x*T^4 +
      (card Q*(3000*(card R+(k+1)*(T+1+1))+(10*card (lab_2 × sm38)+10*s₀)) +
        card B*(10*s₁+10*(card (R ⊕ X)+card (Jb × sm38)))))) (x*T^2)
      (smMem2 (T := T) (Q := Q) (B := B) (encodeBd2 e) lab σ σ₁ R₀ R₁) := by
  have hw':card smEnd = T+T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5:100*T ≤ T^5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega:100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx:(card Q+card B+1)*(100*T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq:card Q+card B+1 ≤ 2^T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have cbA: ∀ (I:Type) [Fintype I], card (zMod T × I) = 2^T*card I := fun I _ => by simp
  have c0:SmVal (x*2^T) fun y:zMod T × ((Q ⊕ B) × (Bool ⊕ smEnd)) → F =>
      adjTop (ElimInl (encodeBd2 e) (fun (j:zMod T × Q) t => y (j.1, .inl j.2, t))
        fun (j:zMod T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.aevalEqZero_2.{0}
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have:IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have:IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact sm40 oneGt fun y => one2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine sm27 (elimGt8 e ?_ ?_ (fun _ _ => CompH.exHt _) fun _ _ => CompH.exHt _) ?_
    · rw [cbA, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [cbA, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [cbA, cbA, hw]
      calc _ ≤ 10*(2^T*(card Q+card B+1))*(10*T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q+card B+1)*(100*T)*2^T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (StarCastGtH.sub9 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).suppAlg (κ := inrE Q B R X smEnd lab_2 Jb sm38) fun p => p.1.elim elimInr13 elimInr63 p.2
  have c2:sm14 (card Q*(3000*(card R+(k+1)*(T+1+1))+(10*card (lab_2 × sm38)+10*s₀)))
      fun z:inrE Q B R X smEnd lab_2 Jb sm38 → F => ∏ q, adjTop (z (elimInr13 q (.inl true)) = 1 ↔
        ¬ ValH σ₁ lab fun r => z (smZMod9 q (.inl r))) *
        sm46 R₀ (z (elimInr13 q (.inl true))) (fun i => z (smZMod9 q i)) fun i => z (elimInr29 q i) := smGtProd fun q => by
    have:Nonempty (inrE Q B R X smEnd lab_2 Jb sm38) := ⟨elimInr13 q (.inl true)⟩
    have:card R ≤ card Q*card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (smGtVal hl (by rw [pow_succ]; omega) (fun _ => CompH.exHt _) (CompH.exHt _)).mul
      (smGt21 h₀ (CompH.exHt _) (fun _ => CompH.exHt _) fun _ => CompH.exHt _)
  have c3A:sm14 (card B*(10*s₁+10*(card (R ⊕ X)+card (Jb × sm38))))
      fun z:inrE Q B R X smEnd lab_2 Jb sm38 → F => ∏ b,
        sm175 R₁ (z (elimInr63 b (.inl true))) (fun i => z (elimInr38 b i)) fun i => z (elimInr56 b i) := smGtProd fun b => by
    have:Nonempty (inrE Q B R X smEnd lab_2 Jb sm38) := ⟨elimInr63 b (.inl true)⟩
    exact smGt32 h₁ (CompH.exHt _) (fun _ => CompH.exHt _) fun _ => CompH.exHt _
  refine ((StarCastGtH.srMap (labGt3 (σ := σ) hl hR (κ := fun (z:inrE Q B R X smEnd lab_2 Jb sm38 → F) q r => z (smZMod9 q (.inl r)))
    fun _ _ => CompH.exHt _)).mul (c1.mul (StarCastGtH.detLog (c2.mul c3A)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [smMem2, inlGt, Fintype.prod_prod_type, prod_mul_distrib (s := (univ:Finset (zMod T)))]
  rfl
end CompVar2
open LevelRed CompVar2 in
/-- 构造sm22所需见证 -/
theorem smFrame8 [Val] {P:FrameNorm} {k σ₁ nR T sm29 x:ℕ} {minAnalyticAt sz:Bool → ℕ} {X sm38 Q R:Type} [Fintype X] [Fintype sm38]
    [Fintype Q] [Fintype R] {E:(sm38 → F) → sm3} {f:(X → F) → sm3} {lab:R → Option (ℕ × Bool)}
    {V:(R → F) → (X → F) → sm3} (hV:DepSmDep P k f lab V) (hR:card R ≤ nR)
    (h: ∀ facBd, ∃ recInl:((R ⊕ X) ⊕ Fin (minAnalyticAt facBd) × sm38 → F) → sm3, SmVal (sz facBd) recInl ∧ (∀ x, SignExacts (recInl x)) ∧
      ∀ κ, facBd = true ∨ ValH σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0:E 0 = 1)
    (hT:10^8 ≤ T) (h1:card Q*2^T ≤ P.Q) (h2:2*k*P.σ ≤ σ₁*(sm29*2^T))
    (h3:(card Q+sm29+1)*T^5 ≤ x) (h4:x ≤ 2^T) (h5:card Q*nR ≤ 2^T) :
    sm22 P.frameA P.i₀ P.c ⟨k, 0, 10^6*(card Q*(sz false+minAnalyticAt false*card sm38+nR+(k+1)*T) +
            sm29*(sz true+minAnalyticAt true*card sm38+nR+card X)+(k+1)*T^2)+2*x*T^4, x*T^2,
            card Q*(nR+minAnalyticAt false*card sm38+3*T)+sm29*(nR+card X+minAnalyticAt true*card sm38+3*T)⟩
      (sm98 (T := T) (J := Q) f) (both (sm93 (J := Q ⊕ Fin sm29) (smEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (sm98 (J := Q × Fin (minAnalyticAt false) ⊕ Fin sm29 × Fin (minAnalyticAt true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩:Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left sm29 hR
  have cbA:card (zMod T × Fin sm29) = sm29*2^T := by simp [mul_comm]
  have hW:sm29 ≤ 2^T := by
    have:0 < T^5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q*T^5)]
  refine ⟨elim2 Q (Fin sm29) R X (Fin T ⊕ Fin T) (Fin (minAnalyticAt false)) (Fin (minAnalyticAt true)) sm38, inferInstance,
    smMem2 (encodeBd2 finSumFinEquiv) lab P.σ σ₁ R₀ R₁, matAckMem e, ?_,
    (cardSmMem hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (smLab s₀ s₁ z).filterLeB, (smLab s₀ s₁ z).epA⟩, elimInr40 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega:2 ≤ T), Nat.mul_le_mul_left sm29 (by omega:2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1:2*k*(T+1)^2 ≤ 10*((k+1)*T^2) := by
      have:(T+1)^2 ≤ 4*T^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2:card Q*((k+1)*(T+1+1)) ≤ card Q*(2*((k+1)*T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k+1) (by omega:2 ≤ T)])
    generalize (k+1)*(T+1+1) = a, (k+1)*T = b, (k+1)*T^2 = c, 2*k*(T+1)^2 = d,
      minAnalyticAt false*card sm38 = u, minAnalyticAt true*card sm38 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm sm29, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := zMod T × Q) (by simpa [mul_comm] using h1)
      (fun (_:zMod T → Q × X → F) (_ _:Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => SignExacts.ackMem.epA) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [sm98, Fintype.prod_prod_type]
    · rw [labGt5 hV.1 (cbA ▸ h2) (injBd _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [cbA, pow_add]
        exact Nat.mul_le_mul_right _ hW
end
end APF.DCB
end

/- P.M38536 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace AtTopH
variable {𝓛:MatSrc} {x c s α sc term9:ℕ}
/-- 取comapNe为γ g (.inl k) -/
def comapNe (γ:𝓛.sa8) (g:zMod 𝓛.T) (k:Fin 𝓛.k₀):F := γ g (.inl k)
/-- 用积定义term -/
def term (P:GoodSrc 𝓛 x) (sm39:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → F) → sm3)
    (w:zMod 𝓛.T → EvalBall 𝓛 → F) (γ:𝓛.sa8) (u:zMod 𝓛.T → matMod3 𝓛 → F):sm3 :=
  adjTop (P.good (comapNe γ))*((P.cardBd3 (comapNe γ)).sm168 γ (sm297 w)*(P.cardBd3 (comapNe γ)).sm164 0 γ (inlCons 0 w) (midE u 0)) *
    (P.cardBd3 (comapNe γ)).sm164 1 γ (inlCons 1 w) (midE u (.last _)) *
    ∏ c, sm39 c fun g i => argInl (P.cardBd3 (comapNe γ)) w γ u g (sMonSr c i)
/-- 由toFun和k构造toFunInvFun30 -/
def toFunInvFun30 (𝓛:MatSrc):(zMod 𝓛.T → matMod3 𝓛 → F) ≃ (Fin (𝓛.H+1+1) → 𝓛.srMvP) where
  toFun := midE
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl
/-- 按定义求F的值 -/
lemma evalE11 (P:GoodSrc 𝓛 x) (sm39:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → F) → sm3)
    (w:zMod 𝓛.T → EvalBall 𝓛 → F) :
    ∑ b:zMod 𝓛.T → matSmZMod 𝓛 ⊕ matMod3 𝓛 → F, term P sm39 w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.natDeg (sm297 w) (fun c z a b => sm39 c (algIndepAlg z a b)) (inlCons 0 w) (inlCons 1 w) := by
  rw [elimGt4]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (toFunInvFun30 𝓛) _ _ fun u => ?_
  simp only [term, argInlEqSucc]
  rfl
/-- 定义ValGood -/
def ValGood (𝓛:MatSrc) (x sc term9:ℕ):Prop :=
  @StarCastGtH Val.aevalEqZero_2.{0} _ _ _ sc term9 fun (P:GoodSrc 𝓛 x) (y:zMod 𝓛.T → Fin 𝓛.k₀ ⊕ Ci 𝓛 → F) =>
    adjTop (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = smCard2 (P.cardBd3 fun g k => y g (.inl k)))
/-- 用量化式刻画y=smCard2 p -/
lemma smIffInl {p:ShapeKind 𝓛} {y:zMod 𝓛.T → Ci 𝓛 → F}:y = smCard2 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.valBd20 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.centerInv (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = adjTop (p.matSmSm (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]
/-- 核验二进循环中的Le -/
lemma valA4 (V:Val):Val.aevalEqZero_2.{0}.Le V := fun t => Empty.elim t
variable [V:Val] {sm39:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → F) → sm3}
/-- 构造StarCastGtH所需见证 -/
lemma termGt2 (hc:ValGood 𝓛 x sc term9) (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b) (hB: ∀ c, ArgH s α (sm39 c)) :
    StarCastGtH (card (Ci 𝓛)+(sc+(2^(𝓛.l+1)*(𝓛.MatHyp+𝓛.mat10)+2*(c*card 𝓛.matSm*(2^𝓛.l+(𝓛.T+1)^4)) +
             (𝓛.H+1)*s))) (term9+(𝓛.H+1)*α)
      fun (P:GoodSrc 𝓛 x) (y:zMod 𝓛.T → EvalBall 𝓛 ⊕ matSmZMod 𝓛 ⊕ matMod3 𝓛 → F) => term P sm39 (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨hSm161, b1A, b2A⟩ := smId80 (𝓛 := 𝓛)
  obtain ⟨hTerm, l1, l2A⟩ := argInlEqSm hn hb 0 0
  obtain ⟨carrier19, r1, r2⟩ := argInlEqSm hn hb 1 (.last _)
  have valBd20 := (StarCastGtH.lift' (valA4 V) hc).suppAlg
    (κ := sr9 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := StarCastGtH.inlMemInr fun c => ((hB c).evalEqZero_3 fun _:GoodSrc 𝓛 x => ()).suppAlg (sMonSr c)
  have inlGt := valBd20.mul ((StarCastGtH.srMap (mat12.mul (mat12.mul b1A l1) r1)).mul cells)
  refine (StarCastGtH.elim inlGt (fun P y => smCard2 (P.cardBd3 fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg:P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = smCard2 (P.cardBd3 fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e:(fun g => Sum.elim (y g) (smCard2 (P.cardBd3 fun g k => y g (.inr (.inl (.inl k)))) g)) =
        argInl (P.cardBd3 (comapNe fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg':P.good (comapNe fun g k => y g (.inr (.inl k))) := hg
    rw [one2 ⟨hg, rfl⟩, one2 rfl, term, one2 hg', e, b2A, l2A _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [valEqZero9 hg, zero_mul]
    by_cases h:b = smCard2 (P.cardBd3 fun g k => y g (.inr (.inl (.inl k))))
    · have hg': ¬ P.good (comapNe fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, valEqZero9 hg']
      simp only [zero_mul, mul_zero]
    · rw [valEqZero9 h, zero_mul]
/-- 构造ArgH所需见证 -/
lemma inrGt16 (𝓛:MatSrc):ArgH (1000*(𝓛.l+2)*2^(𝓛.l+1)*(card 𝓛.matSm+𝓛.mat10)) 𝓛.T
    fun y:zMod 𝓛.T → 𝓛.valSr ⊕ EvalBall 𝓛 → F =>
      adjTop ((fun g k => y g (.inr k)) = fun g (k:EvalBall 𝓛) => 𝓛.sm127 (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((StarCastGtH.lift' (valA4 V) (inrGt7 𝓛.ε (𝓛.matSm ⊕ Fin 𝓛.mat10) fun _ => True)).suppAlg
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => propextExactsEq ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [MatSrc.sm127] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [MatSrc.sm127] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)
/-- 由单调性验证StarCastGtH -/
lemma smGt46 (hc:ValGood 𝓛 x sc term9) (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b) (hB: ∀ c, ArgH s α (sm39 c)) :
    StarCastGtH (card (EvalBall 𝓛)+(1000*(𝓛.l+2)*2^(𝓛.l+1)*(card 𝓛.matSm+𝓛.mat10)+(card (matSmZMod 𝓛 ⊕ matMod3 𝓛) +
             (card (Ci 𝓛)+(sc+(2^(𝓛.l+1)*(𝓛.MatHyp+𝓛.mat10)+2*(c*card 𝓛.matSm*(2^𝓛.l+(𝓛.T+1)^4)) +
             (𝓛.H+1)*s)))))) (𝓛.T+(term9+(𝓛.H+1)*α)) fun (P:GoodSrc 𝓛 x) (y:zMod 𝓛.T → 𝓛.valSr → F) =>
      P.natDeg (fun a => 𝓛.sm127 y (a.1, .inr a.2)) (fun c z a b => sm39 c (algIndepAlg z a b)) (𝓛.mulReal 0 y) (𝓛.mulReal 1 y) := by
  have unifEqRoot:StarCastGtH _ _ fun (P:GoodSrc 𝓛 x) (w:zMod 𝓛.T → EvalBall 𝓛 → F) =>
      P.natDeg (sm297 w) (fun c z a b => sm39 c (algIndepAlg z a b)) (inlCons 0 w) (inlCons 1 w) :=
    (termGt2 hc hn hb hB).mprA.mono le_rfl le_rfl fun P w => evalE11 P sm39 w
  refine StarCastGtH.elim (((inrGt16 𝓛).evalEqZero_3 fun _ => ()).mul (unifEqRoot.suppAlg (κ := 𝓛.valSr ⊕ EvalBall 𝓛) .inr))
    (fun _ y g k => 𝓛.sm127 y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h:w = fun g k => 𝓛.sm127 y (g, k.1) k.2
  · subst h; rfl
  · rw [valEqZero9 h, zero_mul, zero_mul]
omit V in
/-- 用10*x*T^4控制和 -/
lemma cardLePow33 {k₀ A W b c T x:ℕ} (h5:10^8 ≤ T) (h6Aux:b ≤ T) {A':ℕ} (hA:A ≤ A')
    (h7:(k₀+A'+(c+1)*(W+1))*T^5 ≤ x):k₀+A+W*b+2*(c*W*(T+1)^4) ≤ 10*x*T^4 := by
  have hT:1 ≤ T := by omega
  have univPiFinset:(T+1)^4 ≤ T^5 := calc
    (T+1)^4 ≤ (2*T)^4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16*T^4 := by ring
    _ ≤ T*T^4 := Nat.mul_le_mul_right _ (by omega)
    _ = T^5 := by ring
  have ltOfLeOfNeSubAddCancel:T ≤ T^5 := Nat.le_self_pow (by omega) T
  have a1:k₀+A ≤ x := calc
    k₀+A ≤ (k₀+A'+(c+1)*(W+1))*1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a2:W*b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c*W)]) (h6Aux.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a3:c*W*(T+1)^4 ≤ x := (Nat.mul_le_mul (by nlinarith) univPiFinset).trans h7
  have a4A:10*x*1 ≤ 10*x*T^4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega
omit V in
/-- 以乘10^4的积约束和 -/
lemma derSz (W mat10 ratFuncSubmodule MatHyp H l c:ℕ) {L:ℕ} (hL:1 ≤ L) :
    (W+mat10)*(L*2)+1000*(l+2)*(L*2)*(W+mat10)+(ratFuncSubmodule+(MatHyp+mat10))*(L*2)+(H+1+1)*(W*L)+MatHyp +
      L*2*(MatHyp+mat10)+2*(c*W*L) ≤ 10^4*L*((c+l+H+2)*W+(l+2)*(ratFuncSubmodule+(MatHyp+mat10))) := by
  have := Nat.mul_le_mul_left MatHyp hL
  nlinarith [Nat.zero_le (W*L), Nat.zero_le (mat10*L), Nat.zero_le (ratFuncSubmodule*L), Nat.zero_le (MatHyp*L),
    Nat.zero_le (l*W*L), Nat.zero_le (l*mat10*L), Nat.zero_le (l*ratFuncSubmodule*L), Nat.zero_le (l*MatHyp*L),
    Nat.zero_le (H*W*L), Nat.zero_le (c*W*L)]
omit V in
/-- 整数运算估计和的上界 -/
lemma cardLePow (h5:10^8 ≤ 𝓛.T) (h6Aux:𝓛.b ≤ 𝓛.T)
    (h7:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(c+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x) :
    card (EvalBall 𝓛)+(1000*(𝓛.l+2)*2^(𝓛.l+1)*(card 𝓛.matSm+𝓛.mat10)+(card (matSmZMod 𝓛 ⊕ matMod3 𝓛) +
        (card (Ci 𝓛)+(10*x*𝓛.T^4+(2^(𝓛.l+1)*(𝓛.MatHyp+𝓛.mat10) +
        2*(c*card 𝓛.matSm*(2^𝓛.l+(𝓛.T+1)^4))+(𝓛.H+1)*s))))) ≤
      20*x*𝓛.T^4+(𝓛.H+1)*s +
        10^4*2^𝓛.l*((c+𝓛.l+𝓛.H+2)*card 𝓛.matSm+(𝓛.l+2)*card 𝓛.matSm4) := by
  have h1 := cardLePow33 (A := (𝓛.H+1)*card 𝓛.Cc) h5 h6Aux (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := derSz (card 𝓛.matSm) 𝓛.mat10 𝓛.ratFuncSubmodule 𝓛.MatHyp 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1:card (EvalBall 𝓛) = (card 𝓛.matSm+𝓛.mat10)*(2^𝓛.l*2) := by simp [pow_succ]
  have c2:card (matSmZMod 𝓛 ⊕ matMod3 𝓛) = 𝓛.k₀+(𝓛.ratFuncSubmodule+(𝓛.MatHyp+𝓛.mat10))*(2^𝓛.l*2) +
      (𝓛.H+1+1)*(card 𝓛.matSm*2^𝓛.l) := by simp [pow_succ]
  have c3A:card (Ci 𝓛) = (𝓛.H+1)*card 𝓛.Cc+(card 𝓛.matSm*𝓛.b+𝓛.MatHyp) := by simp
  have ofNatH:card 𝓛.matSm4 = 𝓛.ratFuncSubmodule+(𝓛.MatHyp+𝓛.mat10) := by simp
  have e:20*x*𝓛.T^4 = 10*x*𝓛.T^4+10*x*𝓛.T^4 := by ring
  rw [c1, c2, c3A, ofNatH, e, pow_succ 2 𝓛.l, mul_add (c*card 𝓛.matSm)]
  omega
omit V in
/-- 推出T+(2*x*T^2+α)≤3*x*T^2+α -/
lemma powBd473 {A W T:ℕ} (h5:10^8 ≤ T) (h7:(A+(c+1)*(W+1))*T^5 ≤ x) :
    T+(2*x*T^2+α) ≤ 3*x*T^2+α := by
  have a1:1*T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c*W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2:x*1 ≤ x*T^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith
end AtTopH
end
end APF.DCB
end

/- P.M28351 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 核验二进循环中的StarCastGtH -/
theorem goodGt2 {𝓛:MatSrc} {x c:ℕ} (hψ:𝓛.InjInl) (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b) (h5:10^8 ≤ 𝓛.T)
    (h6Aux:𝓛.b ≤ 𝓛.T) (h7:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(c+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x)
    (h8Aux:x ≤ 2^𝓛.T): @StarCastGtH Val.aevalEqZero_2.{0} _ _ _ (10*x*𝓛.T^4) (2*x*𝓛.T^2) fun (P:GoodSrc 𝓛 x)
      (y:zMod 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H+1) × 𝓛.Cc ⊕ 𝓛.matSm × Fin 𝓛.b ⊕ Fin 𝓛.MatHyp → F) =>
      adjTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.cardBd3 fun g k => y g (.inl k)).valBd20 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.cardBd3 fun g k => y g (.inl k)).centerInv (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjTop ((P.cardBd3 fun g k => y g (.inl k)).matSmSm (g, .inr (.inl (r, false))) ≠ none)) :=
  goodGt hψ hn hb h5 h6Aux h7 h8Aux
/-- 由单调性验证StarCastGtH -/
theorem inrGt6 [V:Val] {𝓛:MatSrc} {x c s α:ℕ} (hψ:𝓛.InjInl) (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b)
    (h5:10^8 ≤ 𝓛.T) (h6Aux:𝓛.b ≤ 𝓛.T)
    (h7:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(c+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x) (h8Aux:x ≤ 2^𝓛.T)
    (sm39:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → F) → sm3) (hB: ∀ c, ArgH s α (sm39 c)) :
    StarCastGtH (20*x*𝓛.T^4+(𝓛.H+1)*s +
             10^4*2^𝓛.l*((c+𝓛.l+𝓛.H+2)*card 𝓛.matSm+(𝓛.l+2)*card 𝓛.matSm4))
      (3*x*𝓛.T^2+(𝓛.H+1)*α) fun (P:GoodSrc 𝓛 x) (y:zMod 𝓛.T → 𝓛.valSr → F) =>
      P.natDeg (fun a => 𝓛.sm127 y (a.1, .inr a.2)) (fun c z a b => sm39 c (algIndepAlg z a b)) (𝓛.mulReal 0 y) (𝓛.mulReal 1 y) := by
  have valBd20:AtTopH.ValGood 𝓛 x (10*x*𝓛.T^4) (2*x*𝓛.T^2) :=
    @StarCastGtH.mono Val.aevalEqZero_2.{0} _ _ _ _ _ _ _ _ _ (goodGt2 hψ hn hb h5 h6Aux h7 h8Aux) le_rfl le_rfl fun P y =>
      propextExactsEq (and_congr_right' (AtTopH.smIffInl (y := fun g k => y g (.inr k))).symm)
  exact (AtTopH.smGt46 valBd20 hn hb hB).mono (AtTopH.cardLePow h5 h6Aux h7) (AtTopH.powBd473 h5 h7) fun _ _ => rfl
end
end APF.DCB
end

/- P.M37345 -/
section
namespace APF.DCB.SignApply
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 取二进循环中的差 -/
def powEqHasAntidiagonal (d:ℕ) (v:Fin (d+1) → F):SignType × ℤ := (1, (fldNorm v:ℤ)-2^d)
/-- 取值为Fin (i+1)×Fin (d+1) -/
abbrev snocLast (i d:ℕ) := Fin (i+1) × Fin (d+1)
/-- 用连乘定义sm37 -/
def sm37 {i d:ℕ} (φ:snocLast i d → F):sm3 := ∏ j:Fin (i+1), mono j (powEqHasAntidiagonal d fun t => φ (j, t))
variable {i d c m D:ℕ}
/-- 用2^(i+1)控制idealEqLog -/
lemma smLePow7 (hD:2^d ≤ D) (φ:snocLast i d → F):idealEqLog D (sm37 φ) ≤ 2^(i+1) := by
  refine (prodBd _ _).trans ?_
  have h: ∀ j:Fin (i+1), idealEqLog D (mono j (powEqHasAntidiagonal d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine monoBd ?_
    have h1:((fldNorm fun t => φ (j, t):ℕ):ℤ) < 2^(d+1) := by exact_mod_cast powLt _
    have h2:(2:ℤ)^d ≤ D := by exact_mod_cast hD
    have h3:(0:ℤ) ≤ (fldNorm fun t => φ (j, t):ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [powEqHasAntidiagonal]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j:Fin (i+1), (2:ℝ) := prod_le_prod₀ (fun j _ => valNN _ _) fun j _ => h j
    _ = 2^(i+1) := by simp
/-- 推出CoeffSupp 0 (i+1) (sm37 φ) -/
lemma sm257 (φ:snocLast i d → F):CoeffSupp 0 (i+1) (sm37 φ) :=
  CoeffSupp.inlMemInr fun j _ => mono3 _ (Nat.zero_le _) j.2
/-- 对s归纳，把连乘化为和式 -/
lemma monoEqFinsupp {R:Type} [Fintype R] (v:R → ℕ) (a:R → ℤ) :
    ∏ r, mono (v r) (1, a r) = normEqCastGt (∑ r, Finsupp.single (v r) (a r)) := by
  have key: ∀ s:Finset R, ∏ r ∈ s, mono (v r) (1, a r) = normEqCastGt (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [normEqCastGt, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, normEqCastGt, AddMonoidAlgebra.single_mul_single]
  exact key univ
/-- 由单调性，将mono化为积 -/
lemma mono9 (i:ℕ) (s:SignType) (a:ℤ):mono i (s, a) = mono i (1, a)*(s:sm3) := by
  cases s <;> simp [mono]
/-- 由Fin.snoc构造ackBd -/
def ackBd (d c:ℕ) (p:(Fin i → Fin (2*c+1)) × Fin (m+1)):Fin (i+1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j+(2^d-c)) (2^d-p.2)
/-- 由valLeOne构造encardLeB -/
def encardLeB (d c:ℕ) (p:(Fin i → Fin (2*c+1)) × Fin (m+1)) (a:snocLast i d):F := valLeOne (d+1) (ackBd d c p a.1) a.2
/-- 将fldNorm值化为ackBd d c p j -/
lemma ackBdE2 (h:c+m < 2^d) (p:(Fin i → Fin (2*c+1)) × Fin (m+1)) (j:Fin (i+1)) :
    fldNorm (fun t => encardLeB d c p (j, t)) = ackBd d c p j := by
  refine kId (n := d+1) (k := ackBd d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [ackBd, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [ackBd, Fin.snoc_castSucc]; omega
/-- 由ackBdE2推得encardBd -/
lemma encardBd (h:c+m < 2^d):(encardLeB (i := i) (m := m) d c).Injective := by
  intro p q e
  have k: ∀ j, ackBd d c p j = ackBd d c q j := fun j => by rw [← ackBdE2 h, ← ackBdE2 h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [ackBd] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [ackBd, Fin.snoc_last] at h1
    omega
/-- 整数运算，将sm37化为积 -/
lemma smEqMono (h:c+m < 2^d) (p:(Fin i → Fin (2*c+1)) × Fin (m+1)) :
    sm37 (encardLeB d c p) = normEqCastGt (mat384 Fin.val c fun r => p.1 r)*mono i (1, -(p.2.1:ℤ)) := by
  have h2 := p.2.2
  simp only [sm37, powEqHasAntidiagonal, ackBdE2 h, Fin.prod_univ_castSucc, ackBd, Fin.snoc_last, Fin.snoc_castSucc, mat384, ← monoEqFinsupp]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring
/-- 选取函数β满足MatFinsupp -/
theorem exSignSm {w:sm3} (hD:0 < D) (hn:idealEqLog D w ≤ 2^m) (he:CoeffSupp 0 i w) (h:D*m+m < 2^d) :
    ∃ β:(snocLast i d → F) → SignType, MatFinsupp i (∑ φ, sm37 φ*(β φ:sm3)) w := by
  obtain ⟨b, hb⟩ := indicator2 (v := (Fin.val:Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (encardLeB d (D*m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (encardLeB d (D*m)) (encardBd h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encardBd h).extend_apply, smEqMono h, mono9 i (b p.1 p.2), mul_assoc]
end
end APF.DCB.SignApply
end

/- P.M26444 -/
section
namespace APF.DCB.SignApply
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 按条件分段定义mulEqSMon -/
def mulEqSMon (a b:F):SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
/-- 用向量定义encodeBd2 -/
def encodeBd2 (s:SignType):Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]
/-- 分情形，将mulEqSMon值化为s -/
lemma encodeEqS (s:SignType):mulEqSMon (encodeBd2 s 0) (encodeBd2 s 1) = s := by cases s <;> simp [mulEqSMon, encodeBd2]
section role2
variable {J sm49 Q N:Type}
/-- 要求RoleInlRole含subA及matEqEval -/
structure RoleInlRole (role:Q × N → J ⊕ sm49):Prop where
  subA: ∀ j, ∃ p, role p = .inl j
  matEqEval: ∀ q t, ∃ n, role (q, n) = .inr t
/-- 选取role使RoleInlRole role -/
lemma exRoleSm [Fintype J] [Fintype sm49] [Fintype Q] [Fintype N] [Nonempty sm49] {n:ℕ}
    (h1:card J ≤ card Q*n) (h2:card sm49+n ≤ card N): ∃ role:Q × N → J ⊕ sm49, RoleInlRole role := by
  obtain ⟨e⟩:Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩:Nonempty (sm49 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty sm49›
  let evalEqUniv:Q × Fin n → J ⊕ sm49 := Function.extend e .inl fun _ => .inr t₀
  let item (q:Q):N → J ⊕ sm49 := Function.extend f (Sum.elim .inr fun a => evalEqUniv (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, evalEqUniv, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]
variable {smEnd Kv:Type} {role:Q × N → J ⊕ (smEnd → F)}
/-- 用elim定义sm110 -/
def sm110 (role:Q × N → J ⊕ (smEnd → F)) (tb:(smEnd → F) → Kv → F) (tag:J → smEnd → F) (val:J → Kv → F)
    (p:Q × N × (smEnd ⊕ Kv)):F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2
/-- 由DeductionA推得deductionEqTag -/
lemma deductionEqTag [Fintype J] [Fintype Q] (h:RoleInlRole role) (tb:(smEnd → F) → Kv → F) (tag:J → smEnd → F)
    (val:J → Kv → F): ∏ q, DeductionA (fun p => sm110 role tb tag val (q, p)) = ∏ j, adjTop (val j = tb (tag j)) := by
  simp only [DeductionA, prodId]
  refine propextExactsEq ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.subA j
    obtain ⟨b, hb⟩ := h.matEqEval q (tag j)
    funext k
    simpa [sm110, ha, hb] using H q a b (fun k => by simp [sm110, ha, hb]) k
  · have key: ∀ a, sm110 role tb tag val (q, a, .inr k) = tb (fun k => sm110 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [sm110]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]
/-- 用h1推出CompH -/
lemma smGt102 {ι:Type} [Nonempty ι] (tb:(smEnd → F) → Kv → F) {tag:(ι → F) → J → smEnd → F}
    {val:(ι → F) → J → Kv → F} (h1: ∀ j k, CompH (tag · j k)) (h2: ∀ j k, CompH (val · j k)) (p:Q × N × (smEnd ⊕ Kv)) :
    CompH fun x => sm110 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [sm110]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact CompH.const _
end role2
section inlGt
variable {J sm38 smEnd:Type} [Fintype J] {i d:ℕ}
/-- 由Unit构造roleA -/
abbrev roleA (J:Type) (i d:ℕ) := Unit ⊕ J × (snocLast i d ⊕ Fin 2)
/-- 用积定义sm112 -/
def sm112 (u:snocLast i d ⊕ Fin 2 → F):sm3 := sm37 (fun a => u (.inl a))*(mulEqSMon (u (.inr 0)) (u (.inr 1)):sm3)
/-- 用积定义inlGt -/
def inlGt (y:(J × sm38) ⊕ roleA J i d → F):sm3 :=
  adjTop (y (.inr (.inl ())) = 0) * ∏ j, sm112 fun a => y (.inr (.inr (j, a)))
/-- 用sm27推出sm14 -/
lemma smGtInlGt [V:Val] (hV: ∀ j ≤ i, V.SrcIffTgt j (powEqHasAntidiagonal d)) :
    sm14 (1+card J*((i+1)*1+1)) (inlGt (J := J) (sm38 := sm38) (i := i) (d := d)) := by
  have hvAux: ∀ a:(J × sm38) ⊕ roleA J i d, CompH fun y:(J × sm38) ⊕ roleA J i d → F => y a := CompH.exHt
  refine (sm14.ackMem (hvAux (.inr (.inl ()))) (hvAux (.inr (.inl ()))) (hvAux (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (smGtProd fun j => sm14.mul ?_ ?_)
  · exact sm27 (smGtProd fun l:Fin (i+1) => sm14.matEqEval (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => hvAux (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact sm14.val (hvAux (.inr (.inr (j, .inr 0)))) (hvAux (.inr (.inr (j, .inr 1)))) (hvAux (.inr (.inl ())))
      fun a b _ => (mulEqSMon a b:sm3)
/-- 用2^(i+1)控制idealEqLog -/
lemma smLePow21 {D:ℕ} (hD:2^d ≤ D) (u:snocLast i d ⊕ Fin 2 → F):idealEqLog D (sm112 u) ≤ 2^(i+1) :=
  calc _ ≤ _ := mulLeCard
    _ ≤ (2:ℝ)^(i+1)*1 := mul_le_mul (smLePow7 hD _) (SignExacts.coe _).filterLeB (valNN _ _) (by positivity)
    _ = _ := mul_one _
/-- 用2的幂控制idealEqLog -/
lemma inlGtLeCard {D:ℕ} (hD:2^d ≤ D) (y:(J × sm38) ⊕ roleA J i d → F) :
    idealEqLog D (inlGt y) ≤ 2^(card J*(i+1)) :=
  calc _ ≤ _ := mulLeCard
    _ ≤ 1 * ∏ _j:J, (2:ℝ)^(i+1) := mul_le_mul (oneBd3 _) ((prodBd _ _).trans
        (prod_le_prod₀ (fun _ _ => valNN _ _) fun _ _ => smLePow21 hD _)) (valNN _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
/-- 推出CoeffSupp 0 (i+1) (inlGt y) -/
lemma inlGt8 (y:(J × sm38) ⊕ roleA J i d → F):CoeffSupp 0 (i+1) (inlGt y) :=
  (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun _ _ => (sm257 _).mul (SignExacts.coe _).epA)
/-- 通过extend构造sub69 -/
def sub69 (e:sm38 ⊕ snocLast i d ↪ smEnd) (y:(J × sm38) ⊕ roleA J i d → F) (j:J):smEnd → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0
/-- 由encodeBd2构造mvPEqEval3 -/
def mvPEqEval3 (e:sm38 ⊕ snocLast i d ↪ smEnd) (β:(sm38 → F) → (snocLast i d → F) → SignType) (t:smEnd → F):Fin 2 → F :=
  encodeBd2 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))
omit [Fintype J] in
/-- 分类得CompH (sub69 e · j k) -/
lemma injApply (e:sm38 ⊕ snocLast i d ↪ smEnd) (j:J) (k:smEnd):CompH (sub69 e · j k) := by
  by_cases h: ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [sub69, e.injective.extend_apply]
    cases a <;> exact CompH.exHt _
  · simp only [sub69, Function.extend_apply' _ _ _ h]
    exact CompH.const _
omit [Fintype J] in
/-- 把mvPEqEval3化为encodeBd2 -/
lemma encodeBdE2 (e:sm38 ⊕ snocLast i d ↪ smEnd) (β:(sm38 → F) → (snocLast i d → F) → SignType)
    (y:(J × sm38) ⊕ roleA J i d → F) (j:J) :
    mvPEqEval3 e β (sub69 e y j) = encodeBd2 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [mvPEqEval3, sub69, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]
/-- 逐项，将积展开为求和 -/
lemma sm184 (β:(snocLast i d → F) → SignType) :
    ∑ u:snocLast i d ⊕ Fin 2 → F, sm112 u*adjTop ((fun k => u (.inr k)) = encodeBd2 (β fun a => u (.inl a))) =
      ∑ φ, sm37 φ*(β φ:sm3) := by
  rw [inlEqSum]
  refine sum_congr rfl fun φ _ => ?_
  simp only [sm112, Sum.elim_inl, Sum.elim_inr, mul_comm _ (adjTop _)]
  rw [sum4 (encodeBd2 (β φ)) fun v => sm37 φ*(mulEqSMon (v 0) (v 1):sm3), encodeEqS]
variable {Q N:Type} [Fintype Q] {role:Q × N → J ⊕ (smEnd → F)}
/-- 由sm110构造rangeUnion -/
def rangeUnion (role:Q × N → J ⊕ (smEnd → F)) (e:sm38 ⊕ snocLast i d ↪ smEnd) (β:(sm38 → F) → (snocLast i d → F) → SignType)
    (y:(J × sm38) ⊕ roleA J i d → F):Q × N × (smEnd ⊕ Fin 2) → F :=
  sm110 role (mvPEqEval3 e β) (sub69 e y) fun j k => y (.inr (.inr (j, .inr k)))
/-- 逐点，将积展开为连乘 -/
lemma inlGtEqSm (h:RoleInlRole role) (e:sm38 ⊕ snocLast i d ↪ smEnd) (β:(sm38 → F) → (snocLast i d → F) → SignType) (x:J × sm38 → F) :
    ∑ u:roleA J i d → F, inlGt (Sum.elim x u) * ∏ q, DeductionA (fun p => rangeUnion role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, sm37 φ*(β (fun k => x (j, k)) φ:sm3) := by
  simp only [rangeUnion, deductionEqTag h, encodeBdE2, inlGt, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sm184]
  rw [inlEqSum, ← sum8, ← sum10]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum19 (Q := fun a:Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, one4, one_mul]
end inlGt
/-- 用2^(n*2^T)控制连乘 -/
lemma prodLePow13 {T D n:ℕ} {f:zMod T → sm3} (h: ∀ g, idealEqLog D (f g) ≤ 2^n):idealEqLog D (∏ g, f g) ≤ 2^(n*2^T) :=
  calc _ ≤ _ := prodBd _ _
    _ ≤ ∏ _g:zMod T, (2:ℝ)^n := prod_le_prod₀ (fun _ _ => valNN _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]
/-- 整数运算证n对和的封闭性 -/
lemma logBd {k n W:ℕ} (hk:3 ≤ k) (h:2*n ≤ W*2^(2*k)) :
    n ≤ W*2^(2*k-1) ∧ 2^(k-2)+2^(2*k-1) ≤ 2^(2*k) := by
  have e:2^(2*k) = 2*2^(2*k-1) := by rw [← pow_succ']; congr 1; omega
  have l:2^(k-2) ≤ 2^(2*k-1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega
/-- 用inlMemInr推出sm22 -/
theorem pre [V:Val] {frameA:Frame} {T i c h D₁ m d k W:ℕ} {J sm38:Type} [Fintype J] [Fintype sm38]
    {E:(sm38 → F) → sm3} (hE: ∀ x, idealEqLog D₁ (E x) ≤ 2^m ∧ CoeffSupp 0 i (E x)) (h0:0 < D₁) (h1:D₁*m+m < 2^d)
    (h2:2^d ≤ frameA.D) (hV: ∀ j ≤ i, V.SrcIffTgt j (powEqHasAntidiagonal d)) (h3:card sm38+(i+1)*(d+1)+3 ≤ k)
    (h4:2*card J ≤ W*2^(2*k)) (hF:frameA.Flat i (i+1) h) (hc:c+2*(card J*k+1)*2^T+frameA.s ≤ h) :
    sm22 frameA i c ⟨1, card J*k, 10*(card J*k+1), 0, card J*k+1⟩ (sm98 (T := T) (J := J) E)
      (sm148 (Q := Fin W) (J := Fin (2^(2*k))) (smEnd := Fin (k-2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exSignSm h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩:Nonempty (sm38 ⊕ snocLast i d ↪ Fin (k-2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := logBd (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exRoleSm (J := J) (sm49 := Fin (k-2) → F) (Q := Fin W) (N := Fin (2^(2*k)))
    (n := 2^(2*k-1)) (by simpa using r1) (by simpa using r2)
  have hik:i+2 ≤ k := by nlinarith [Nat.zero_le (i*d), Nat.zero_le (card sm38)]
  have hA:card (roleA J i d) ≤ card J*k+1 := by
    have:card J*((i+1)*(d+1)+2) ≤ card J*k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn: ∀ x:zMod T → (J × sm38) ⊕ roleA J i d → F, idealEqLog frameA.D (∏ g, inlGt (x g)) ≤ 2^(card J*k*2^T) :=
    fun x => prodLePow13 fun g => (inlGtLeCard h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he: ∀ x:zMod T → (J × sm38) ⊕ roleA J i d → F, CoeffSupp 0 (i+1) (∏ g, inlGt (x g)) :=
    fun x => CoeffSupp.inlMemInr fun g _ => inlGt8 _
  have hs: ∀ x:zMod T → Fin W × Fin (2^(2*k)) × (Fin (k-2) ⊕ Fin 2) → F, SignExacts (sm148 x) :=
    fun x => SignExacts.inlMemInr fun g => SignExacts.inlMemInr fun q => SignExacts.adjTop _
  refine ⟨roleA J i d, inferInstance, fun x => ∏ g, inlGt (x g), rangeUnion role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    smGt102 _ (injApply e) fun j t => CompH.exHt _, fun h' => ?_⟩
  · refine (StarCastGtH.detLog (smGtInlGt hV)).mono ?_ le_rfl fun _ _ => rfl
    have:card J*((i+1)*1+1) ≤ card J*k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10*(card J*k+1)
    omega
  refine SmSpan3.aevalEqEval (m := 2*(card J*k+1)*2^T) hF (fun z _ _ => ?_)
    (fun z _ _ => CoeffSupp.mprA fun u _ => (he _).mul (hs _).epA) (fun z _ _ => ?_) hc
  · simp only [sm148, ← prod_mul_distrib]
    rw [sum8 fun g u => inlGt (Sum.elim (z g) u) * ∏ q, DeductionA fun p => rangeUnion role e β (Sum.elim (z g) u) (q, p)]
    simp only [inlGtEqSm hr]
    exact MatFinsupp.inlMemInr fun g _ => MatFinsupp.inlMemInr fun j _ => hβ _
  · have hu:(card (zMod T → roleA J i d → F):ℝ) ≤ 2^((card J*k+1)*2^T) := by
      have:card (zMod T → roleA J i d → F) = 2^(card (roleA J i d)*2^T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := sumBd2 _ _
      _ ≤ ∑ _u:zMod T → roleA J i d → F, (2:ℝ)^(card J*k*2^T)*1 := sum_le_sum fun u _ =>
          mulLeCard.trans (mul_le_mul (hn _) (hs _).filterLeB (valNN _ _) (by positivity))
      _ ≤ 2^((card J*k+1)*2^T)*2^(card J*k*2^T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))
end
end APF.DCB.SignApply
end

/- P.M44256 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LevelRed
/-- 要求存在R满足有界条件 -/
def LabSm (P:FrameNorm) (k σ₁ nR:ℕ) (minAnalyticAt sz:Bool → ℕ) {X sm38:Type} [Fintype X] [Fintype sm38] (E:(sm38 → F) → sm3)
    (f:(X → F) → sm3):Prop :=
  ∃ (R:Type) (_:Fintype R) (lab:R → Option (ℕ × Bool)) (V:(R → F) → (X → F) → sm3), DepSmDep P k f lab V ∧
    card R ≤ nR ∧ ∀ facBd, ∃ recInl:((R ⊕ X) ⊕ Fin (minAnalyticAt facBd) × sm38 → F) → sm3, SmVal (sz facBd) recInl ∧ (∀ x, SignExacts (recInl x)) ∧
      ∀ κ, facBd = true ∨ ValH σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)
/-- 构造LabSm所需见证 -/
theorem liGt4 {P:FrameNorm} {k σ₁ nR tNotMem G q₀ u l Λ:ℕ} {liA:Bool → ℕ} {X sm23 Ls sm25:Type} [Fintype X] [Fintype sm23]
    [Fintype Ls] [Fintype sm25] (e:X ≃ sm23 × zMod l) {E:(Ls ⊕ sm25 × zMod l → F) → sm3} {f:(X → F) → sm3}
    (h:LowAct P k σ₁ nR tNotMem G q₀ u liA E fun w => f fun i => w (e i).1 (e i).2)
    (h1: ∀ b, 2*(liA b*(u+card (Ls ⊕ sm25 × zMod l))+card X+1) ≤ 2^Λ) (h2:nR < 2^Λ) (h3:q₀ ≤ 2^Λ) :
    LabSm P k σ₁ nR liA (fun b => 2*liA b*u*(q₀+3*Λ)^1020+nR +
      10^6*(liA b*card (Ls ⊕ sm25 × zMod l)+card X+1)*(Λ+l+1)^3) E f := by
  obtain ⟨R, sm49, _, _, lab, V, arg14, hR, hExp3, H⟩ := h
  have hX:card X = card (sm23 × zMod l) := Fintype.card_congr e
  let ε:(X → F) ≃ (sm23 → sm6 l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, lab, fun κ x => V κ (ε x), ?_, hR, fun facBd => ?_⟩
  · simpa [ε] using arg14.isomorphic2 ε
  have h1 := h1 facBd
  rw [mul_add (liA facBd)] at h1
  have hAddLeL:card sm23 ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨algMapA, h0⟩ := valEqZero140 (A := sm23) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨padicIntDistinct, h0Aux⟩ := valEqZero140 (A := sm49) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, -, ep3⟩ := H facBd (Fin (liA facBd)) (Fin Λ) (Fin Λ) algMapA padicIntDistinct (liA facBd*u) (q₀+3*Λ) Λ h0 h0Aux
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := GetRightLeft.cardBd71 (sm23 := sm23) (matSm2 := Fin (liA facBd)) (Ls := Ls) (sm25 := sm25) (l := l)
  have hDistEqHcover := GetRightLeft.inlGt e h0 h0Aux hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at hDistEqHcover
  refine ⟨_, @sm27 .aevalEqZero_2 _ _ _ _ hDistEqHcover ?_, fun _ => SignExacts.adjTop _, fun κ hκ x => GetRightLeft.sum167 (ep3 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega
/-- 构造sm22所需见证 -/
theorem smFrame7 [Val] {P:FrameNorm} {k σ₁ nR T sm29 x:ℕ} {minAnalyticAt sz:Bool → ℕ} {X sm38 Q:Type} [Fintype X] [Fintype sm38]
    [Fintype Q] {E:(sm38 → F) → sm3} {f:(X → F) → sm3} (h:LabSm P k σ₁ nR minAnalyticAt sz E f) (h0:E 0 = 1)
    (hT:10^8 ≤ T) (h1:card Q*2^T ≤ P.Q) (h2:2*k*P.σ ≤ σ₁*(sm29*2^T))
    (h3:(card Q+sm29+1)*T^5 ≤ x) (h4:x ≤ 2^T) (h5:card Q*nR ≤ 2^T) :
    sm22 P.frameA P.i₀ P.c ⟨k, 0, 10^6*(card Q*(sz false+minAnalyticAt false*card sm38+nR+(k+1)*T) +
            sm29*(sz true+minAnalyticAt true*card sm38+nR+card X)+(k+1)*T^2)+2*x*T^4, x*T^2,
            card Q*(nR+minAnalyticAt false*card sm38+3*T)+sm29*(nR+card X+minAnalyticAt true*card sm38+3*T)⟩
      (sm98 (T := T) (J := Q) f) (both (sm93 (J := Q ⊕ Fin sm29) (smEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (sm98 (J := Q × Fin (minAnalyticAt false) ⊕ Fin sm29 × Fin (minAnalyticAt true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  smFrame8 hV hR H h0 hT h1 h2 h3 h4 h5
/-- 用差定义signType_6 -/
def signType_6 (d:ℕ) (v:Fin (d+1) → F):SignType × ℤ := (1, (fldNorm v:ℤ)-2^d)
/-- 验证二进循环的sm22 -/
theorem smFrame4 [V:Val] {frameA:Frame} {T i c h D₁ m d k W:ℕ} {J sm38:Type} [Fintype J] [Fintype sm38] {E:(sm38 → F) → sm3}
    (hE: ∀ x, idealEqLog D₁ (E x) ≤ 2^m ∧ CoeffSupp 0 i (E x)) (h0:0 < D₁) (h1:D₁*m+m < 2^d) (h2:2^d ≤ frameA.D)
    (hV: ∀ j ≤ i, V.SrcIffTgt j (signType_6 d)) (h3:card sm38+(i+1)*(d+1)+3 ≤ k) (h4:2*card J ≤ W*2^(2*k))
    (hF:frameA.Flat i (i+1) h) (hc:c+2*(card J*k+1)*2^T+frameA.s ≤ h) :
    sm22 frameA i c ⟨1, card J*k, 10*(card J*k+1), 0, card J*k+1⟩ (sm98 (T := T) (J := J) E)
      (sm148 (Q := Fin W) (J := Fin (2^(2*k))) (smEnd := Fin (k-2)) (Kv := Fin 2)) :=
  SignApply.pre hE h0 h1 h2 hV h3 h4 hF hc
end
end APF.DCB
end

/- P.M46599 -/
section
namespace APF.DCB.PrP11
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable {𝓛:MatSrc}
/-- 由zMod构造mat398 -/
abbrev mat398 (𝓛:MatSrc) := zMod 𝓛.T → zMod (𝓛.l+1) × Fin 𝓛.mat10 → F
/-- 由p.2.elim构造valSr27 -/
def valSr27 (δ:mat398 𝓛) (xl ofRealMulVec:𝓛.srMvP):zMod 𝓛.T → 𝓛.valSr → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else ofRealMulVec) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)
/-- 通过δ构造unifEqRoot -/
def unifEqRoot (δ:mat398 𝓛) (a:zMod 𝓛.T × Fin 𝓛.mat10):sm6 (𝓛.l+1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)
/-- 把𝓛.sm127化为unifEqRoot -/
lemma sm57 (δ:mat398 𝓛) (xl ofRealMulVec:𝓛.srMvP):(fun a => 𝓛.sm127 (valSr27 δ xl ofRealMulVec) (a.1, .inr a.2)) = unifEqRoot δ := rfl
/-- 逐点求𝓛.mulReal的值 -/
lemma valSr9 (δ:mat398 𝓛) (xl ofRealMulVec:𝓛.srMvP) (s:F):𝓛.mulReal s (valSr27 δ xl ofRealMulVec) = if s = 0 then xl else ofRealMulVec := by
  funext g p
  simp [MatSrc.mulReal, MatSrc.sm127, valSr27]
/-- 要求二进循环中核对x的等式 -/
def ValFilter2 (x:zMod 𝓛.T → 𝓛.valSr → F):Prop :=
  ∀ g (p:zMod (𝓛.l+1) × 𝓛.matSm), x g (p.1, .inl p.2) = x (g+𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)
/-- 用xl=ofRealMulVec刻画ValFilter2 -/
lemma valSrIff6 (δ:mat398 𝓛) (xl ofRealMulVec:𝓛.srMvP):ValFilter2 (valSr27 δ xl ofRealMulVec) ↔ xl = ofRealMulVec := by
  have ht: ∀ j:zMod (𝓛.l+1), Fin.tail (j+Pi.single 0 1:zMod (𝓛.l+1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [valSr27, ht] using this
  · rintro rfl g p
    simp [valSr27, ht]
/-- 由mul_one推得valCard -/
lemma valCard: @sa7 Val.aevalEqZero_2.{0} _ _ (card 𝓛.valSr) fun x:zMod 𝓛.T → 𝓛.valSr → F => adjTop (ValFilter2 x) := by
  let _ := Val.aevalEqZero_2.{0}
  refine smArg (prodGt3 (smGt fun p:zMod (𝓛.l+1) × 𝓛.matSm =>
    smGt2 (CompH.exHt (0, (p.1, .inl p.2))) (CompH.exHt (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (CompH.exHt (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prodId, add_zero, ValFilter2]
/-- 由pow_mul推得valGtPow -/
lemma valGtPow {T s h₀:ℕ} {ι:Type} {Θ:(zMod T → ι → F) → sm3} (H: @sa7 Val.aevalEqZero_2.{0} _ _ s Θ) :
    @sa7 Val.aevalEqZero_2.{0} _ _ (h₀+s) fun x => 2^(h₀*2^T)*Θ x := by
  let _ := Val.aevalEqZero_2.{0}
  refine smArg (elimGt2 (B := Fin h₀) (argRelGt (f := fun x i => x (.inl i)) H fun _ => CompH.exHt _)) (by simp)
    fun x => ?_
  simp [pow_mul]
/-- 选取U满足各项条件 -/
lemma intgBd3 {I:Type} {s α h₀ y:ℕ} {Ψ:I → (zMod 𝓛.T → 𝓛.valSr → F) → ℤ}
    (H: @StarCastGtH Val.aevalEqZero_2.{0} _ _ _ s α fun i x => (Ψ i x:sm3)) (hα:α ≤ 2^(𝓛.l+1)*𝓛.mat10)
    (hy:10*(h₀+card 𝓛.valSr+s)+𝓛.T+1 ≤ y) :
    ∃ U:(zMod 𝓛.T → 𝓛.valSr → F) → sm3, @sa7 Val.aevalEqZero_2.{0} _ _ y U ∧ ∀ i, ∃ δ:mat398 𝓛, ∀ xl ofRealMulVec, U (valSr27 δ xl ofRealMulVec) =
      ((2^(h₀*2^𝓛.T)*adjTop (xl = ofRealMulVec)+Ψ i (valSr27 δ xl ofRealMulVec):ℤ):sm3) := by
  let _ := Val.aevalEqZero_2.{0}
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := zMod (𝓛.l+1) × Fin 𝓛.mat10)
    (by simpa using hD.trans hα)
  have hCellsE := argRelGt (f := fun x:𝓛.valSr → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact CompH.exHt _)
  refine ⟨_, smArg (addGt13 (valGtPow (h₀ := h₀) valCard) hCellsE) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl ofRealMulVec => ?_⟩⟩
  have e: ∀ g a, valSr27 (fun g => Function.extend em (d i g) 0) xl ofRealMulVec g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, valSrIff6]
  by_cases q:xl = ofRealMulVec <;> simp [q]
end
end APF.DCB.PrP11
end
