import Conjectures.Goldbach.AlreadRationalRadical.SymmetricLevelBounds
import Conjectures.Goldbach.AlreadRationalRadical.MatrixProductBounds

/-! 重排有限指标上的标记和变量，从分块表示的规模条件推出统一消元界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType105 {T:Sort*} (_:T) := T

/- P.M82024 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable {l T T' z D₀ finsuppAntidiagIffDegree km σ₁ val36:ℕ} [hz:Fact (2 ≤ z)] {𝓜:MidSum l} {vanIdl:Val.{0}} {Pl U C:Type} [Fintype Pl]
  [Fintype U] [Fintype C]
/-- 定义exSubalgSingle -/
abbrev exSubalgSingle (h:RelativeSm 𝓜 vanIdl) (D₀ finsuppAntidiagIffDegree z:ℕ) [Fact (2 ≤ z)] (P:FrameNorm) (p:AMAlgD) (km σ₁ val36:ℕ) {sm23:Type}
    [Fintype sm23] (f:(sm23 → sm6 l) → sm3):SmCand :=
  ⟨relativeMono h D₀ finsuppAntidiagIffDegree, sm23, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, val36, f⟩
/-- 给出二进循环条件 -/
def argA2.optionLeftEqEval3 {A:Type} (ε:zMod T' × zMod l ≃+ zMod T) (arg:C → A → zMod T × (Pl ⊕ U)) (φ:C → (A → F) → sm3)
    (t₀:A):argA2 C A Pl U → Bool → (Option A → sm6 l) → sm3
  | .inl c, false => fun a => adjTop (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q+(ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1
/-- 把二重积化为积 -/
lemma argA2.argEqInl {A:Type} [Fintype A] (ε:zMod T' × zMod l ≃+ zMod T) (arg:C → A → zMod T × (Pl ⊕ U))
    (φ:C → (A → F) → sm3) (t₀:A) (a:argA2 C A Pl U × zMod T' → Option A → sm6 l) :
    ∏ v, ∏ b, argA2.optionLeftEqEval3 ε arg φ t₀ v.1 b (a v) = adjTop (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q+(ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, argA2.optionLeftEqEval3, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prodId]
  rw [mul_comm]
  exact congrArg (· * _) (propextExactsEq ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)
/-- 将card值化为vanIdl.a+3 -/
lemma cardEqAdd13:card (@NumRk4 vanIdl) = vanIdl.a+3 := by simp [add_comm]
/-- 用eq推出mvP2 -/
lemma smGtArg (h:RelativeSm 𝓜 vanIdl) (hm:2*2^l ≤ finsuppAntidiagIffDegree) (ha:vanIdl.a+3 ≤ z) {P:FrameNorm} {p:AMAlgD}
    (hV:vanIdl.SrLam D₀ 0 P.i₀) (ε:zMod T' × zMod l ≃+ zMod T) (arg:C → @NumRk4 vanIdl → zMod T × (Pl ⊕ U))
    (rel:C → @MatOver vanIdl) {f:(zMod T → Pl → F) → sm3}
    (hf: ∀ x, f x = ∑ u:zMod T → U → F, ∏ g, ∏ c, @MatOver.ev vanIdl (rel c) fun t =>
      Sum.elim (x (g+(arg c t).1)) (u (g+(arg c t).1)) (arg c t).2)
    {σ:Equiv.Perm (argA2 C (@NumRk4 vanIdl) Pl U)} {ρ:Equiv.Perm (@NumRk4 vanIdl)} (s1: ∀ p, argA2.inrGt3 arg (σ p) = argA2.inrGt3 arg p)
    (s2: ∀ (β:Type) (w:_ → β), (∀ p, w p = w (σ p)) → ∀ p q, argA2.inrGt3 arg q = argA2.inrGt3 arg p → w p = w q)
    (r2: ∀ (β:Type) (w:_ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (FamSym:(Empty → F) → Prop)
    {f':(Pl × zMod T' → sm6 l) → sm3} (hf': ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    mvP2 (exSubalgSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ val36 f') 0 (card (argA2 C (@NumRk4 vanIdl) Pl U × zMod T')*(vanIdl.a+6)) FamSym (fun _ => f')
      fun _ (a:argA2 C (@NumRk4 vanIdl) Pl U × zMod T' → Option (@NumRk4 vanIdl) → sm6 l) =>
        adjTop ((∀ p g, a (p, g) none = a (σ p, g+(argA2.exMvPEval ε arg p-argA2.exMvPEval ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (argA2.eval12 ρ p, g) (some r)) := by
  have z2A := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => argA2.mulDiag v i, fun v b _ => argA2.optionLeftEqEval3 ε arg (fun c => @MatOver.ev vanIdl (rel c))
    (.inl 0) v.1 b, by simp [RealDep.logLeRk2]; omega, by simp [RealDep.logLeRk2]; omega,
    fun _ _ => (psIdl.const _).mono (by simp [RealDep.logLeRk2]) zero_le, fun _ _ => (psIdl.const _).mono (by simp [RealDep.logLeRk2]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => argA2.exInrInl2 o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact RelativeAt3.eq h ..
    · simp only [argA2.optionLeftEqEval3]
      split_ifs
      exacts [RelativeAt3.cardEqMap h hV hm (rel c.1) some _, RelativeAt3.ackMem]
    all_goals exact RelativeAt3.ackMem
  · refine (sum_le_card_nsmul _ _ (card (Option (@NumRk4 vanIdl))+card Bool) fun v _ =>
      (add_le_add) (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, cardEqAdd13, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← argA2.argInlEqElim ε arg x (fun c => @MatOver.ev vanIdl (rel c)) (.inl 0)]
    refine (argA2.argInlEqDeduction ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @MatOver.ev vanIdl (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q+(ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prodId, argA2.argEqInl, ← mul_assoc, mul_right_comm, mul11, mul11]
    exact congrArg (· * _) (propextExactsEq ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)
/-- 用2*card A*y控制基数 -/
lemma cardBd176 {A:Type} [Fintype A] {y:ℕ} (hA:3 ≤ card A) (hy:1 ≤ y) (hP:card Pl ≤ y) (hU:card U ≤ y)
    (hC:card C ≤ y):card (argA2 C A Pl U) ≤ 2*card A*y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith
/-- 用hl推出sm10 -/
theorem elimInr14 (h:RelativeSm 𝓜 vanIdl) (hm:2*2^l ≤ finsuppAntidiagIffDegree) (ha:vanIdl.a+3 ≤ z) {P:FrameNorm} {p:AMAlgD}
    (hV:vanIdl.SrLam D₀ 0 P.i₀) {D:Type} [Fintype D] (hD:4 ≤ card D) (ε:zMod T' × zMod l ≃+ zMod T) {y:ℕ}
    (hy:1 ≤ y) (hP:card Pl ≤ y) {f:(zMod T → Pl → F) → sm3} (hf: @sa7 vanIdl _ _ y f) {B:ℕ}
    (hB:B = card D*(2*((vanIdl.a+3)^2*y*2^T'))) :
    sm10 (exSubalgSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ val36 fun x:Pl × zMod T' → sm6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vanIdl.a+3) (2*(vanIdl.a+3)*y) T' B (B^2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := exEquivPerm3 (argA2.inrGt3 arg)
  obtain ⟨ρ, r2⟩ := exEquivPerm (@NumRk4 vanIdl)
  obtain ⟨β, hβ⟩: ∃ β:D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩: ∃ α, α = vanIdl.a+3 := ⟨_, rfl⟩
  let en:Fin α ≃ @NumRk4 vanIdl := (Fintype.equivFinOfCardEq (cardEqAdd13.trans hα.symm)).symm
  have hY:card (argA2 C (@NumRk4 vanIdl) Pl U) ≤ 2*α*y := by
    simpa only [cardEqAdd13, hα] using cardBd176 (A := @NumRk4 vanIdl) (cardEqAdd13 ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX:card (argA2 C (@NumRk4 vanIdl) Pl U × zMod T')*α ≤ 2*(α^2*y*2^T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp:_ ≤ 2^T'))).trans_eq (by ring)
  have hS := smGtArg (km := km) (σ₁ := σ₁) (val36 := val36) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (ValH σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN:card (argA2 C (@NumRk4 vanIdl) Pl U × zMod T') = toExtA at hX hS
  have hB':card D*(toExtA*α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have frameA8:4*(toExtA*α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl: ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π:Bool → Equiv.Perm (argA2 C (@NumRk4 vanIdl) Pl U × zMod T') := fun b => Equiv.prodShear (cond b (argA2.eval12 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (argA2.exMvPEval ε arg p-argA2.exMvPEval ε arg (σ p)))
  let cell:Bool → Fin z → Option (@NumRk4 vanIdl) := fun b j =>
    cond b (if e:j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D*(toExtA*α^2), ?_, ⟨_, _, .refl _, hY, fun k =>
    add146.2 ⟨_, fun p => cond (β k) 0 (argA2.exMvPEval ε arg p-argA2.exMvPEval ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@NumRk4 vanIdl), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, DepSmDep.reflA _, (hS.mono le_rfl ?_).congr fun ω a => propextExactsEq ?_, fun _ _ => MonoH.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (toExtA*vanIdl.a)]
  · nlinarith [Nat.zero_le (toExtA*vanIdl.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j:Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (toExtA*α^2:ℝ) fun k _ => (sum_le_card_nsmul _ _ (α^2:ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring
end
end APF.DCB.LevelRed
end

/- P.M89967 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 要求存在R满足有界条件 -/
def SmLab {l} (𝓜:MidSum l) (P:FrameNorm) (k σ₁ a I n:ℕ) {sm23:Type} [Fintype sm23] (f:(sm23 → sm6 l) → sm3):Prop :=
  ∃ (R X Λ C sm49:Type) (_:Fintype R) (_:Fintype X) (_:Fintype Λ) (_:Fintype C) (_:Fintype sm49)
    (st:X → Λ → (R → F) → Option (Option (sm23 ⊕ sm49 × Bool))) (op:X → C → (R → F) → (Λ → sm6 l) → sm3)
    (lab:R → Option (ℕ × Bool)) (V:(R → F) → (sm23 → sm6 l) → sm3), DepSmDep P k f lab V ∧
    card R ≤ 2^(a*I)*n ∧ card sm49 ≤ 2^(a*I)*n ∧ 2^I*card X ≤ a*n ∧
    card Λ ≤ 2^(a*I) ∧ card C ≤ 2^(a*I) ∧
    (∀ v i, DecCard (a*I) (2^(a*I)) (st v i)) ∧ (∀ v c, DecCard (a*I) (2^(a*I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.RelativeAt Λ (op v c κ)) ∧
    (∀ κ, ValH σ₁ lab κ →
      #{p:X × Λ | st p.1 p.2 κ ≠ none} + #{p:X × C | op p.1 p.2 κ ≠ 1} ≤ a*I*n ∧
      2^I * #{p:X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a*n) ∧
    (∀ κ o, ∃! p:X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p:X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y:sm49 → sm6 l, adjTop (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w:Λ → sm6 l, adjTop (∀ i, IsSaturatedA (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w
/-- 定义Core -/
def Core (a e:ℕ) {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl:G → Equiv.Perm H) (β ld:ℕ):Prop :=
  ∀ (vanIdl V:Val.{0}) (D i₀ l s I:ℕ) (p:AMAlgD), 0 < D → vanIdl.Le V → vanIdl.SrLam D 0 i₀ → 2^l ≤ s → 1 ≤ I → vanIdl.a+3 ≤ 2^I →
    (∀ j, i₀ ≤ j → j < i₀+e*I → @RowSide V D j p l s ∧ @Sm16 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜:MidSum l, card 𝓜.mid6 ≤ card (@MatOver vanIdl)+a*I ∧ (∀ k, card (𝓜.NumRk4 k) ≤ vanIdl.a+a) ∧
      (∀ k, @smPoly V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁:ℕ) (ε:zMod T' × zMod l ≃+ zMod T) (Pl:Type) [Fintype Pl] (P:FrameNorm), 1 ≤ y →
        card Pl ≤ y → n = (vanIdl.a+3)^2*y*2^T' → (vanIdl.a+3)^2*y*2^(a*I) ≤ 2^T' →
        2^(a*I)*σ₁ ≤ n → D ≤ P.frameA.D → P.i₀ = i₀ → P.frameA.Flat i₀ (i₀+e*I) P.h →
        P.c+P.Q*(2^(a*I)*n)*(2^l+2*s+p.m+3)+P.frameA.s ≤ P.h →
        p.SignVec P.h (P.Q*(2^(a*I)*n)) P.σ →
        ∀ f:(zMod T → Pl → F) → sm3, @sa7 vanIdl _ _ y f → SmLab 𝓜 P (e*I) σ₁ a I n
          fun x:Pl × zMod T' → sm6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2
/-- 归纳得DepSmDep p (k+k') f lab V -/
private lemma lab_9 {p:FrameNorm} {k:ℕ} {X R:Type} [Fintype X] [Fintype R] {f:X → sm3}
    {lab:R → Option (ℕ × Bool)} {V:(R → F) → X → sm3} (H:DepSmDep p k f lab V) (he: ∀ κ x, CoeffSupp 0 (p.i₀+k) (V κ x))
    (k':ℕ) (hF:p.frameA.Flat p.i₀ (p.i₀+(k+k')) p.h):DepSmDep p (k+k') f lab V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).sumSmallGt hF fun κ x => (he κ x).mono le_rfl (by omega)
/-- 用trans推出SmLab -/
private lemma valDual {l D₀ finsuppAntidiagIffDegree z k k' km σ₁ val36 nR N K prodGe1 s B B' a I n:ℕ} [Fact (2 ≤ z)] {𝓜:MidSum l} {vanIdl:Val.{0}}
    {h:RelativeSm 𝓜 vanIdl} {sm23 D:Type} [Fintype sm23] [Fintype D] {Γ:RealDep (Fin z) z} {P:FrameNorm} {p:AMAlgD}
    {f:(sm23 → sm6 l) → sm3}
    (H:sm10 ⟨relativeMono h D₀ finsuppAntidiagIffDegree, sm23, z, Γ, P, p, k, km, σ₁, val36, f⟩ 0 D nR N K prodGe1 s (B/2^I) ((B'/2^I)^2))
    (hF:P.frameA.Flat P.i₀ (P.i₀+(k+k')) P.h) (h1:nR ≤ 2^(a*I)*n) (h2:card D*(B*z) ≤ 2^(a*I)*n)
    (h3:B ≤ a*n) (h4:Γ.S+1+card D*(2*z)+z^2 ≤ 2^(a*I)) (h5:N+4*B' ≤ a*I*n)
    (h6Aux:2*B' ≤ a*n):SmLab 𝓜 P (k+k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, lab, V, a2, hR, ⟨C, _, st, op, b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, aclA⟩,
    a3, -, a4A⟩, ackBd2⟩ := H
  dsimp only at *
  have c0:Γ.logLeRk2 0 = Γ.S+1 := by simp [RealDep.logLeRk2]
  have c3A:Γ.logLeRk2 0 ≤ 2^(a*I) := by omega
  have ofNatH:z^(0+2) ≤ 2^(a*I) := le_of_add_le_right h4
  have c1:2^I*card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2: ∀ κ, ValH σ₁ lab κ → 2^I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    sumLeB4 (a4A κ hκ) (by exact_mod_cast ackBd2)
  have he: ∀ κ x, CoeffSupp 0 (P.i₀+k) (V κ x) := fun κ x => aclA κ x ▸ CoeffSupp.mprA fun a _ =>
    (CoeffSupp.inlMemInr fun v _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun j _ => (ptLePow v j κ).2.1 _)).mul (SignExacts.adjTop _).epA
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => LatCoord.sm242 π (m · · κ) (st · · κ) v i,
    fun v j κ => LatCoord.sm274 π cl (m · · κ) (op · · κ) v j, lab, V, lab_9 hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => LatCoord.smEqInl _ _ _ (phi2 κ o), fun κ t => LatCoord.smNeInr .., fun κ x => (aclA κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(psIdl.map (b3A v i) (Option.map (·.map Sum.inl))).powLeIffRightOneLtTwo c3A c3A,
      (psIdl.map (a3 ..) (LatCoord.sm250 π sm23 v i)).powLeIffRightOneLtTwo ofNatH c3A]
  · rintro v (i | i)
    exacts [(psIdl.map (b4A v i) fun f (w:_ ⊕ _ → _) => f fun i => w (.inl i)).powLeIffRightOneLtTwo c3A c3A,
      (psIdl.map (a3 ..) (LatCoord.sm278 cl (sm6 l) i)).powLeIffRightOneLtTwo ofNatH c3A]
  · rintro v (i | i) κ
    · exact ((ptLePow v i κ).suppAlg fun j => some (Sum.inl j)).1
    · simp only [LatCoord.sm274, LatCoord.sm278, Sum.elim_inr]
      split_ifs
      exacts [(RelativeAt3.eq (D := D₀) (finsuppAntidiagIffDegree := finsuppAntidiagIffDegree) (i := 0) h ..).1, .inl rfl]
  · have k1A := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have k2A := LatCoord.finsuppLeCard π cl (m · · κ) (st · · κ) (op · · κ)
    have k3 := phiA κ hκ
    rw [← depE3, ← depE3]
    exact k2A.trans (by omega)
  · rw [← depE3]
    refine (Nat.mul_le_mul_left _ (LatCoord.smGt26 π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans h6Aux
  · exact LatCoord.valueAux π cl (m · · κ) (st · · κ) (op · · κ) x
/-- 构造SmLab所需见证 -/
private lemma msLeVolume {hyp:ZeroSm2 → AMAlgD → ℕ → Prop} {D:Type} [Fintype D] {c f e a:ℕ} (hD:4 ≤ card D)
    (h:InjNat hyp D c f e) (a1:(c+3)*(2*c+2*card D+20) ≤ a) (a2:(5*c+1)*(card D*2) ≤ a)
    (a3:c+f ≤ a) {l s I:ℕ} {𝓜:MidSum l} {vanIdl:Val.{0}} (hM:RelativeSm 𝓜 vanIdl) {p:AMAlgD} {P:FrameNorm}
    (hV:vanIdl.SrLam P.frameA.D 0 P.i₀) (hs:2^l ≤ s) (hI:1 ≤ I) (hα:vanIdl.a+3 ≤ 2^I)
    (hg: ∀ j, P.i₀ ≤ j → j < P.i₀+(e+1)*I → hyp (relativeMono hM P.frameA.D (2*s)) p j) {T' T y n σ₁:ℕ}
    (ε:zMod T' × zMod l ≃+ zMod T) {Pl:Type} [Fintype Pl] (hy:1 ≤ y) (hP:card Pl ≤ y)
    (hn:n = (vanIdl.a+3)^2*y*2^T') (hT:(vanIdl.a+3)^2*y*2^(a*I) ≤ 2^T') (hσ:2^(a*I)*σ₁ ≤ n)
    (hF:P.frameA.Flat P.i₀ (P.i₀+(e+1)*I) P.h)
    (hc:P.c+P.Q*(2^(a*I)*n)*(2^l+2*s+p.m+3)+P.frameA.s ≤ P.h)
    (hp:p.SignVec P.h (P.Q*(2^(a*I)*n)) P.σ) {φ:(zMod T → Pl → F) → sm3} (hφ: @sa7 vanIdl _ _ y φ) :
    SmLab 𝓜 P ((e+1)*I) σ₁ a I n fun x:Pl × zMod T' → sm6 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩: ∃ z, PairComm c (card D) a I z := ⟨_, sqrtBd hI a1⟩
  have:Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := logBd a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩: ∃ B, B = card D*(2*n) := ⟨_, rfl⟩
  have scale: ∀ {t u}, t ≤ 2^(a*I) → u = t*n → u ≤ 2^(a*I)*n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have b0A:0+c*I*B*z ≤ 2^(a*I)*n := scale S.index (by rw [hB]; ring)
  have b1A:c^(I+1)*B*(z+z^c) ≤ 2^(a*I)*n := scale S.cells (by rw [hB]; ring)
  have b2A:c*2^I*(z*σ₁) ≤ B :=
    calc c*2^I*(z*σ₁) = c*2^I*z*σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.inl11).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have b3A:card D*(B*z) ≤ 2^(a*I)*n := scale S.tags (by rw [hB]; ring)
  have algMap6:(e+1)*I = 0+e*I+I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (exSubalgSingle hM P.frameA.D (2*s) z P p ((e+1)*I) σ₁ (2^(a*I)*n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (algMap6.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' b0A b1A b2A
    (elimInr14 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have b4A:Γ.S+1+card D*(2*z)+z^2 ≤ 2^(a*I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [algMap6] at hF ⊢
  have hB':B = card D*2*n := by rw [hB]; ring
  refine valDual (h := hM) H hF b0A b3A ?_ b4A ?_ ?_
  all_goals
    rw [hB']
    generalize card D*2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d*n) hI, Nat.mul_le_mul_left (c*(d*n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega
/-- 选取n控制1 -/
theorem sEval (hR:EquivPerm3) (C:ℕ): ∃ n k₀, ∀ k ≥ k₀, ∀ (G:Type) [Fintype G] (fl:G → Equiv.Perm (zMod k))
    (β ld:ℕ), 0 < card G → card G^n ≤ 2^k → 0 < β → (ld+1)*card G ≤ C*β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 contMap sgAux2 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 contMap sgAux2
  obtain ⟨a, a1, a2, a3, a4A, ackBd2⟩: ∃ a, (c+3)*(2*c+2*card D+20) ≤ a ∧ (5*c+1)*(card D*2) ≤ a ∧
      c+f+1 ≤ a ∧ (e+1)*(16+3*card (zMod k)^2) ≤ a ∧
      16+(2*β+2*card G*(ld+1+2*β*card (zMod k))) ≤ a := by
    have key: ∀ t₁ t₂ t₃ t₄ t₅:ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁+t₂+t₃+t₄+t₅, by omega⟩
    exact key ..
  refine ⟨a, e+1, by omega, by omega, fun vanIdl V D₀ i₀ l s I p hFacE hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, prodEqMul, maxLeMaxRightMap, modelA⟩ := exCardMid fl β ld hFacE hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (prodEqMul k).trans (Nat.add_le_add_left ackBd2 _), maxLeMaxRightMap, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ a4A
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ poly117 rfl hF hc hp φ hφ
  exact msLeVolume hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 poly117)⟩) hs hI hα (modelA _ poly117) ε hy hP
    hn hT hσ hF hc hp hφ
end
end APF.DCB.LevelRed
end

/- P.M75134 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LevelRed
/-- 要求连乘保持sm6 -/
def MatSm {sm23 sm49 matSm2 Ls sm25:Type} [Fintype sm49] [Fintype matSm2] {l:ℕ} (E:(Ls ⊕ sm25 × zMod l → F) → sm3)
    (leCiSupBddAboveRangeLe:matSm2 → Ls → F) (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (v:(sm23 → sm6 l) → sm3):Prop :=
  (∀ o, ∃! s:matSm2 × sm25, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s:matSm2 × sm25, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y:sm49 → sm6 l, adjTop (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (leCiSupBddAboveRangeLe j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)
/-- 由y.2.elim构造elimMap3 -/
def elimMap3 {sm23 sm49 matSm2 Ls sm25 inrInl sgA:Type} (algMapA:Option sm23 → inrInl → F) (padicIntDistinct:Option sm49 → sgA → F) (leCiSupBddAboveRangeLe:matSm2 → Ls → F)
    (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (y:matSm2 × (Ls ⊕ sm25 × (inrInl ⊕ sgA ⊕ Unit))):F :=
  y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => z.2.elim (algMapA ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (padicIntDistinct (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      adjTop (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))
/-- 要求存在R满足有界条件 -/
def LowAct (P:FrameNorm) (k σ₁ nR tNotMem G q₀ u:ℕ) (liA:Bool → ℕ) {sm23 Ls sm25:Type} [Fintype sm23] [Fintype sm25] {l:ℕ}
    (E:(Ls ⊕ sm25 × zMod l → F) → sm3) (f:(sm23 → sm6 l) → sm3):Prop :=
  ∃ (R sm49:Type) (_:Fintype R) (_:Fintype sm49) (lab:R → Option (ℕ × Bool)) (V:(R → F) → (sm23 → sm6 l) → sm3),
    DepSmDep P k f lab V ∧ card R ≤ nR ∧ card sm49 ≤ nR ∧
    ∀ (facBd:Bool) (matSm2 inrInl sgA:Type) [Fintype matSm2] [Fintype inrInl] [Fintype sgA] (algMapA:Option sm23 ↪ (inrInl → F))
      (padicIntDistinct:Option sm49 ↪ (sgA → F)) (N q σ:ℕ), algMapA none = 0 → padicIntDistinct none = 0 → liA facBd ≤ card matSm2 → card matSm2*u ≤ N →
      q₀+card inrInl+card sgA+σ ≤ q → 2*N ≤ 2^σ → q₀ ≤ 2^σ →
      ∃ (leCiSupBddAboveRangeLe:(R → F) → matSm2 → Ls → F) (tg:(R → F) → matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)),
        sm4 (N*q^1020) (fun κ => elimMap3 algMapA padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) ∧
        (∀ κ, ValH σ₁ lab κ → G * #{s:matSm2 × sm25 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ tNotMem) ∧
        ∀ κ, facBd = true ∨ ValH σ₁ lab κ → MatSm E (leCiSupBddAboveRangeLe κ) (tg κ) (V κ)
/-- 分支取algMapA和elim -/
private def inrInlSg {sm23 sm49 inrInl sgA:Type} (algMapA:Option sm23 → inrInl → F) (padicIntDistinct:Option sm49 → sgA → F)
    (o:Option (sm23 ⊕ sm49 × Bool)):inrInl ⊕ sgA ⊕ Unit → F :=
  Sum.elim (algMapA (o.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjTop ((o.bind Sum.getRight?).map Prod.snd = some true))
/-- 用外延性证inrInlSg为零 -/
private lemma algEqZero13 {sm23 sm49 inrInl sgA:Type} {algMapA:Option sm23 → inrInl → F} {padicIntDistinct:Option sm49 → sgA → F}
    (hL:algMapA none = 0) (hw:padicIntDistinct none = 0):inrInlSg algMapA padicIntDistinct none = 0 := by
  ext (k | k | k) <;> simp [inrInlSg, hL, hw]
/-- 按定义，把elimMap3化为y.2.elim -/
private lemma algEqElim {sm23 sm49 matSm2 Ls sm25 inrInl sgA:Type} (algMapA:Option sm23 → inrInl → F) (padicIntDistinct:Option sm49 → sgA → F)
    (leCiSupBddAboveRangeLe:matSm2 → Ls → F) (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) :
    elimMap3 algMapA padicIntDistinct leCiSupBddAboveRangeLe tg = fun y => y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => inrInlSg algMapA padicIntDistinct (tg y.1 z.1) z.2 := rfl
/-- 构造MatSm所需见证 -/
private lemma smMatSm4 {l a cardFac J M γ:ℕ} {𝓜:MidSum l} (e: ∀ k, 𝓜.NumRk4 k ↪ Fin (a+1))
    {cd:𝓜.mid6 → Fin cardFac → F} (hc:cd.Injective) (h0: ∀ k, cd k ≠ 0) (hγ:1 ≤ γ)
    {X Λ C sm23 sm49 matSm2:Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype sm49] [Fintype matSm2]
    {st:X → Λ → Option (Option (sm23 ⊕ sm49 × Bool))} {op:X → C → (Λ → sm6 l) → sm3} {v:(sm23 → sm6 l) → sm3}
    (h:ParSpan.MatSm13 γ st op matSm2 J M) {cl:Option Λ ↪ (Fin J → F)} (hl:cl none = 0)
    (hopAux: ∀ v c, op v c = 1 ∨ 𝓜.RelativeAt Λ (op v c)) (hinAux: ∀ o, ∃! p:X × Λ, st p.1 p.2 = some (some (.inl o)))
    (eqnCutSubIff: ∀ t, (∀ b, ∃! p:X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hvAux: ∀ x, v x = ∑ y:sm49 → sm6 l, adjTop (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ParSpan.sm240 st op (Sum.elim x fun t => y t.1) v) :
    MatSm (sm138 e cd J M γ) (ParSpan.elimHeights (matSm2 := matSm2) e cd γ st op cl) (ParSpan.bindHeights γ st op) v := by
  refine ⟨fun o => ParSpan.exMatSm h (hinAux o), fun t => (eqnCutSubIff t).imp
    (fun ht b => ParSpan.exMatSm h (ht b)) fun ht b => (ParSpan.matSmIff h _).2 (ht b), fun x => ?_⟩
  simp only [hvAux, ParSpan.matSmIff h, ParSpan.matSmEqSm e cd h hl hc h0 hγ hopAux]
/-- 用和控制和式 -/
private lemma distLeCard3 {l a I n γ:ℕ} (hG:γ ≤ 2^I) {X Λ C sm23 sm49:Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype sm23] {st:X → Λ → Option (Option (sm23 ⊕ sm49))} {op:X → C → (Λ → sm6 l) → sm3}
    (hX:2^I*card X ≤ a*n) (hinAux: ∀ o, ∃! p:X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1: #{p:X × Λ | st p.1 p.2 ≠ none} + #{p:X × C | op p.1 p.2 ≠ 1} ≤ a*I*n)
    (h2:2^I * #{p:X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a*n) :
    ∑ v, (γ*(1+distBd5 (ParSpan.arSm st op v true))+distBd5 (ParSpan.arSm st op v false)) ≤ a*(I+2)*n+γ*card sm23 := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have c3A := Nat.mul_le_mul_left γ (ParSpan.cardBd87 hinAux)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, ParSpan.distBdEqAdd, ParSpan.distBdE4]
  nlinarith
/-- 由单调性得2*(x*(5*Z*γ))≤c*γ -/
private lemma mulBd295 {x a n Z γ c:ℕ} (hx:x ≤ a*n) (h:16*a*Z*n ≤ c):2*(x*(5*Z*γ)) ≤ c*γ :=
  calc 2*(x*(5*Z*γ)) ≤ 2*(a*n*(8*Z*γ)) := by gcongr; omega
    _ = 16*a*Z*n*γ := by ring
    _ ≤ c*γ := Nat.mul_le_mul_right γ h
/-- 构造LowAct所需见证 -/
theorem cardLI {l a a' cardFac I n₀ k σ₁ J M γ:ℕ} {𝓜:MidSum l} {P:FrameNorm} (e: ∀ k, 𝓜.NumRk4 k ↪ Fin (a'+1))
    {cd:𝓜.mid6 → Fin cardFac → F} (hc:cd.Injective) (h0: ∀ k, cd k ≠ 0) {sm23:Type} [Fintype sm23]
    {f:(sm23 → sm6 l) → sm3} (h:SmLab 𝓜 P k σ₁ a I n₀ f) (hJA:J = a*I+1) (hγ:1 ≤ γ) (hG:γ ≤ 2^I)
    (h1:J ≤ M) (liA:Bool → ℕ) (h2:2*(a*(I+2)*n₀+γ*card sm23) ≤ liA false*(2^M*γ))
    (h3:16*a*2^(a*I)*n₀ ≤ liA true*2^M) :
    LowAct P k σ₁ (2^(a*I)*n₀) (a*n₀) (2^I) (10^5+4*2^J*γ+cardFac+(a'+1)*(l+J)) (2^M) liA
      (sm138 e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, sm49, iR, _, _, _, hSmLab, st, op, lab, V, arg14, hR, hExp3, hX, hΛ, hC, hst, hopAux, isInt181, hgood, hinAux,
    eqnCutSubIff, hV⟩ := h
  refine ⟨R, sm49, iR, hSmLab, lab, V, arg14, hR, hExp3, ?_⟩
  intro facBd matSm2 inrInl sgA _ _ _ algMapA padicIntDistinct N q σ hL hw hcap hN hq hσ hq₀
  have p0:0 < 2^(a*I) := by positivity
  have isPr24:2^J = 2^(a*I)*2 := by rw [hJA, pow_succ]
  have hLePosRight := Nat.le_mul_of_pos_right (2^J) hγ
  obtain ⟨cl, hl⟩ := valEqZero140 (A := Λ) (K := Fin J) (by simp; omega)
  have hCardEqMulLeMulRight_2:γ*card X ≤ a*n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have hValuePos_32:card X ≤ a*n₀ := (Nat.le_mul_of_pos_left _ hγ).trans hCardEqMulLeMulRight_2
  have hMulLeRight := Nat.mul_le_mul_right (2^M*γ) hcap
  have hMatSm: ∀ κ, facBd = true ∨ ValH σ₁ lab κ → ParSpan.MatSm13 γ (st · · κ) (op · · κ) matSm2 J M := fun κ hκ => by
    refine ParSpan.matSm7 hγ h1 (by simp; omega) (le_trans ?_ hMulLeRight)
    cases facBd
    · obtain ⟨g1, g2⟩ := hgood κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (distLeCard3 (st := (st · · κ)) (op := (op · · κ)) hG hX (hinAux κ) g1
        (by convert g2))).trans h2
    · have c1 := ParSpan.distLeCard2 (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (liA true) _ γ ▸ mulBd295 hValuePos_32 h3)
  have hXN:card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases facBd
    · refine Nat.le_of_mul_le_mul_left (hCardEqMulLeMulRight_2.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have:a*2*n₀ = 2*(a*n₀) := by ring
      omega
    · refine hValuePos_32.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega:a ≤ 16*a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => ParSpan.elimHeights e cd γ (st · · κ) (op · · κ) cl, fun κ => ParSpan.bindHeights γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a'+1)] at hq hq₀
    simp only [algEqElim]
    exact ParSpan.smGtElim4 e cd hst hopAux hJA hΛ hC cl (algEqZero13 hL hw) hγ h1 hN hXN (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgood κ hκ).2
    convert ParSpan.matSmBd (hMatSm κ (.inr hκ)) Sum.inr
  · exact smMatSm4 e hc h0 hγ (hMatSm κ hκ) hl (isInt181 · · κ) (hinAux κ) (eqnCutSubIff κ) (hV κ)
end
end APF.DCB
end

/- P.M86632 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 用key推出DepSmDep -/
lemma DepSmDep.isomorphic2 {p:FrameNorm} {k:ℕ} {X X' R:Type} [Fintype X] [Fintype X'] [Fintype R] {f:X → sm3}
    {lab:R → Option (ℕ × Bool)} {V:(R → F) → X → sm3} (H:DepSmDep p k f lab V) (e:X' ≃ X) :
    DepSmDep p k (fun x => f (e x)) lab fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E:(Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => idealEqLog p.frameA.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key
namespace GetRightLeft
variable {sm23 sm49 S inrInl sgA:Type} {l:ℕ}
/-- 用布尔值定义ExpCarrier -/
abbrev ExpCarrier (S sm23:Type) (l:ℕ) := Bool × S × zMod l ⊕ sm23 × zMod l
/-- 按左右分支定义name -/
def name (nm:S → Option (sm23 ⊕ sm49)):ExpCarrier S sm23 l → Option (sm23 ⊕ sm49) × zMod l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)
/-- 按左右分支定义pairIndicator -/
def pairIndicator (v:S → sm6 l) (x:sm23 → sm6 l):ExpCarrier S sm23 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2
/-- 要求核对pairIndicator的等式 -/
def DeductionA (nm:S → Option (sm23 ⊕ sm49)) (v:S → sm6 l) (x:sm23 → sm6 l):Prop :=
  ∀ a b:ExpCarrier S sm23 l, name nm a = name nm b → pairIndicator v x a = pairIndicator v x b
/-- 构造DeductionA所需见证 -/
lemma deductionGtElim (nm:S → Option (sm23 ⊕ sm49)) (x:sm23 → sm6 l) (y:sm49 → sm6 l) :
    DeductionA nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key: ∀ a:ExpCarrier S sm23 l, pairIndicator (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]
/-- 逐点证使v s与elim相等 -/
lemma DeductionA.inlCone {nm:S → Option (sm23 ⊕ sm49)} {v:S → sm6 l} {x:sm23 → sm6 l} (h:DeductionA nm v x) :
    ∃ y:sm49 → sm6 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht: ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs:nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht: ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)
/-- 按左右分支定义encodeBd2 -/
def encodeBd2 (algMapA:Option sm23 → inrInl → F) (padicIntDistinct:Option sm49 → sgA → F) (n:Option (sm23 ⊕ sm49) × zMod l) :
    (inrInl ⊕ sgA) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (algMapA (n.1.bind Sum.getLeft?)) (padicIntDistinct (n.1.bind Sum.getRight?))) n.2
/-- 用外延性证明injBd -/
lemma injBd (algMapA:Option sm23 ↪ (inrInl → F)) (padicIntDistinct:Option sm49 ↪ (sgA → F)) :
    (encodeBd2 (l := l) algMapA padicIntDistinct).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := algMapA.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all
variable {matSm2 Ls sm25:Type}
/-- 用映射定义sm425 -/
def sm425 (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (s:matSm2 × sm25):Option (sm23 ⊕ sm49) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)
/-- 用量化式刻画sm425 -/
lemma smIffInr {tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)} {t:sm49} :
    (∀ s, sm425 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [sm425, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs:tg j s with _ | o | ⟨t', b⟩ <;> simp [sm425, hs] at e
  exact h b j s (e ▸ hs)
/-- 分情形证明smEqElim5 -/
lemma smEqElim5 (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (x:sm23 → sm6 l) (y:sm49 → sm6 l) (j:matSm2) (s:sm25) :
    (sm425 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold sm425
  rcases tg j s with _ | _ | _ <;> rfl
/-- 通过w构造cardLeN -/
def cardLeN (w:matSm2 × (Ls ⊕ sm25 × zMod l) → F) (s:matSm2 × sm25):sm6 l := fun p => w (s.1, .inr (s.2, p))
/-- 定义combBox -/
def combBox (leCiSupBddAboveRangeLe:matSm2 → Ls → F) (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (x:sm23 → sm6 l)
    (w:matSm2 × (Ls ⊕ sm25 × zMod l) → F):Prop :=
  (∀ k:matSm2 × Ls, w (k.1, .inl k.2) = leCiSupBddAboveRangeLe k.1 k.2) ∧ DeductionA (sm425 tg) (cardLeN w) x
/-- 逐点，将v x展开为求和 -/
lemma sum167 [Fintype sm49] [Fintype matSm2] [Fintype Ls] [Fintype sm25] {E:(Ls ⊕ sm25 × zMod l → F) → sm3}
    {leCiSupBddAboveRangeLe:matSm2 → Ls → F} {tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)} {v:(sm23 → sm6 l) → sm3} (h:MatSm E leCiSupBddAboveRangeLe tg v)
    (x:sm23 → sm6 l):v x = ∑ w, adjTop (combBox leCiSupBddAboveRangeLe tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← smIffInr, ← smEqElim5]
  refine sum68 (fun y k => Sum.elim (leCiSupBddAboveRangeLe k.1) (fun p => (sm425 tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deductionGtElim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht: ∀ s, sm425 tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, hvAux⟩ := hw.2.inlCone
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (hvAux (j, s)) p).symm]
/-- 由matSm2构造ElimInl -/
abbrev ElimInl (matSm2 Ls sm25 inrInl sgA:Type) := matSm2 × (Ls ⊕ sm25 × (inrInl ⊕ sgA ⊕ Unit))
/-- 按左右分支定义sub69 -/
def sub69 (algMapA:Option sm23 → inrInl → F) (c:ElimInl matSm2 Ls sm25 inrInl sgA → F):ExpCarrier (matSm2 × sm25) sm23 l → (inrInl ⊕ sgA) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (algMapA (some a.1)) 0) a.2
/-- 逐点，把sub69化为encodeBd2 -/
lemma algEqBd {algMapA:Option sm23 → inrInl → F} {padicIntDistinct:Option sm49 → sgA → F} (h0:algMapA none = 0) (h0Aux:padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe:matSm2 → Ls → F) (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (a:ExpCarrier (matSm2 × sm25) sm23 l) :
    sub69 algMapA (elimMap3 algMapA padicIntDistinct leCiSupBddAboveRangeLe tg) a = encodeBd2 algMapA padicIntDistinct (name (sm425 tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [sub69, encodeBd2, name, sm425, elimMap3, h0, h0Aux]
  all_goals rcases tg j s with _ | _ | _ <;> rfl
/-- 要求核对pairIndicator的等式 -/
def MatInl (algMapA:Option sm23 → inrInl → F) (c:ElimInl matSm2 Ls sm25 inrInl sgA → F) (x:sm23 → sm6 l)
    (w:matSm2 × (Ls ⊕ sm25 × zMod l) → F):Prop :=
  (∀ k:matSm2 × Ls, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b:ExpCarrier (matSm2 × sm25) sm23 l, sub69 algMapA c a = sub69 algMapA c b → pairIndicator (cardLeN w) x a = pairIndicator (cardLeN w) x b
/-- 化简证MatInl的等价判据 -/
lemma algMapIff25 {algMapA:Option sm23 ↪ (inrInl → F)} {padicIntDistinct:Option sm49 ↪ (sgA → F)} (h0:algMapA none = 0) (h0Aux:padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe:matSm2 → Ls → F) (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (x:sm23 → sm6 l)
    (w:matSm2 × (Ls ⊕ sm25 × zMod l) → F):MatInl algMapA (elimMap3 algMapA padicIntDistinct leCiSupBddAboveRangeLe tg) x w ↔ combBox leCiSupBddAboveRangeLe tg x w := by
  simp only [MatInl, algEqBd h0 h0Aux, (injBd algMapA padicIntDistinct).eq_iff]
  rfl
/-- 用const推出SmVal -/
lemma algMapGt20 [Fintype sm23] [Fintype matSm2] [Fintype Ls] [Fintype sm25] [Fintype inrInl] [Fintype sgA] {ι:Type} {σ:ℕ}
    (algMapA:Option sm23 → inrInl → F) (rc:ElimInl matSm2 Ls sm25 inrInl sgA → ι) (submatAux:sm23 × zMod l → ι)
    (rw:matSm2 × (Ls ⊕ sm25 × zMod l) → ι) (hσ:card (ExpCarrier (matSm2 × sm25) sm23 l) ≤ 2^σ) :
    SmVal (card (matSm2 × Ls)+1000*card (ExpCarrier (matSm2 × sm25) sm23 l)*(card inrInl+card sgA+l+2)*(σ+1)^2)
      fun z:ι → F => adjTop (MatInl algMapA (fun k => z (rc k)) (fun o p => z (submatAux (o, p))) fun k => z (rw k)) := by
  let := Val.aevalEqZero_2.{0}
  have cons := consMvP ι (ExpCarrier (matSm2 × sm25) sm23 l) ((inrInl ⊕ sgA) ⊕ Fin l) Unit σ (fun z => sub69 algMapA fun k => z (rc k))
    (fun z a _ => pairIndicator (cardLeN fun k => z (rw k)) (fun o p => z (submatAux (o, p))) a) hσ ?_ ?_
  · refine sm40 (sm27 (smGt3 (smGt fun k:matSm2 × Ls => smGt2 (CompH.exHt (rw (k.1, .inl k.2)))
      (CompH.exHt (rc (k.1, .inl k.2))) (CompH.exHt (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => propextExactsEq ?_
    simp only [MatInl, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have:Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [CompH.const _, CompH.const _, CompH.exHt _, CompH.const _]
    · have:Nonempty ι := ⟨submatAux (o, p)⟩
      exact CompH.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have:Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [CompH.const _, CompH.exHt _]
    · exact CompH.exHt _
/-- 以乘2的积约束基数 -/
lemma cardBd71 [Fintype sm23] [Fintype matSm2] [Fintype Ls] [Fintype sm25] :
    card (ExpCarrier (matSm2 × sm25) sm23 l) ≤ 2*(card matSm2*card (Ls ⊕ sm25 × zMod l)+card (sm23 × zMod l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega
/-- 用积控制基数 -/
lemma cardBd217 [Fintype matSm2] [Fintype Ls] [Fintype sm25] (Λ:ℕ) :
    card (ElimInl matSm2 Ls sm25 (Fin Λ) (Fin Λ)) ≤ card matSm2*card (Ls ⊕ sm25 × zMod l)*(2*Λ+1) := by
  have hS:card sm25 ≤ card sm25*card (zMod l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))
/-- 以乘10^6的积约束和 -/
lemma cardLePow [Fintype sm23] [Fintype matSm2] [Fintype Ls] [Fintype sm25] (Λ:ℕ) :
    card (ElimInl matSm2 Ls sm25 (Fin Λ) (Fin Λ))+(card (matSm2 × Ls) +
      1000*card (ExpCarrier (matSm2 × sm25) sm23 l)*(Λ+Λ+l+2)*(Λ+1)^2) ≤
      10^6*(card matSm2*card (Ls ⊕ sm25 × zMod l)+card (sm23 × zMod l)+1)*(Λ+l+1)^3 := by
  obtain ⟨n, hn⟩: ∃ n, n = card matSm2*card (Ls ⊕ sm25 × zMod l)+card (sm23 × zMod l)+1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩: ∃ m, m = Λ+l+1 := ⟨_, rfl⟩
  have hMBound:m ≤ m^3 := Nat.le_self_pow (by omega) _
  have h1:card (ElimInl matSm2 Ls sm25 (Fin Λ) (Fin Λ)) ≤ n*(2*m^3) :=
    (cardBd217 (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2:card (matSm2 × Ls) ≤ n*m^3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3:1000*card (ExpCarrier (matSm2 × sm25) sm23 l)*(Λ+Λ+l+2)*(Λ+1)^2 ≤ 1000*(2*n)*(2*m)*m^2 := by
    have := cardBd71 (sm23 := sm23) (matSm2 := matSm2) (Ls := Ls) (sm25 := sm25) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n*(2*m^3)+(n*m^3+1000*(2*n)*(2*m)*m^2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003*(n*m^3) := by ring
    _ ≤ 10^6*(n*m^3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring
/-- 化简验证SmVal -/
lemma inlGt [Fintype sm23] [Fintype sm49] [Fintype matSm2] [Fintype Ls] [Fintype sm25] {R X:Type} {Λ s:ℕ}
    (e:X ≃ sm23 × zMod l) {algMapA:Option sm23 ↪ (Fin Λ → F)} {padicIntDistinct:Option sm49 ↪ (Fin Λ → F)} (h0:algMapA none = 0)
    (h0Aux:padicIntDistinct none = 0) {leCiSupBddAboveRangeLe:(R → F) → matSm2 → Ls → F} {tg:(R → F) → matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)}
    (hF:sm4 s fun κ => elimMap3 algMapA padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) (hΛ:card (ExpCarrier (matSm2 × sm25) sm23 l) ≤ 2^Λ) :
    SmVal (s+10^6*(card matSm2*card (Ls ⊕ sm25 × zMod l)+card (sm23 × zMod l)+1)*(Λ+l+1)^3)
      fun z:(R ⊕ X) ⊕ matSm2 × (Ls ⊕ sm25 × zMod l) → F => adjTop (combBox (leCiSupBddAboveRangeLe fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.aevalEqZero_2.{0}
  have key := sm4.use (hF.suppAlg (R := (R ⊕ X) ⊕ matSm2 × (Ls ⊕ sm25 × zMod l)) fun r => .inl (.inl r))
    (algMapGt20 algMapA .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine sm40 (sm27 key ?_) fun z => propextExactsEq (algMapIff25 h0 h0Aux ..).symm
  have := cardLePow (sm23 := sm23) (matSm2 := matSm2) (Ls := Ls) (sm25 := sm25) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _
end GetRightLeft
end
end APF.DCB
end

/- P.M76830 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LevelRed
/-- 以a为首项构造valA6 -/
abbrev Val.valA6 (lo k:ℕ) {a:ℕ} (φ:(Fin a → F) → SignType × ℤ):Val.{0} :=
  ⟨a, Fin k, fun j => lo+j, fun _ => φ⟩
/-- 按两类分支定义mprA -/
abbrev Val.mprA (V V':Val.{0}):Val.{0} := ⟨V.a+V'.a, V.mat55 ⊕ V'.mat55, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'':Val.{0}} {D D' lo lo' hi hi' k j a:ℕ} {φ:(Fin a → F) → SignType × ℤ}
/-- 按定义证整数运算证明valA8 -/
lemma Val.valA8 (h1:lo ≤ j) (h2:j < lo+k):(Val.valA6 lo k φ).SrcIffTgt j φ :=
  ⟨⟨j-lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
/-- 构造valLo的见证 -/
lemma Val.valLo (h: ∀ v, |(φ v).2| ≤ D) (h1:lo' ≤ lo) (h2:lo+k ≤ hi):(Val.valA6 lo k φ).SrLam D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
/-- 按定义得V.Le (V.mprA V') -/
lemma Val.inlEmb:V.Le (V.mprA V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
/-- 按定义得V'.Le (V.mprA V') -/
lemma Val.inrEmb:V'.Le (V.mprA V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
/-- 推出V'.SrcIffTgt j ψ -/
lemma Val.SrcIffTgt.mono {κ:Type} {ψ:(κ → F) → SignType × ℤ} (h:V.SrcIffTgt j ψ) (h':V.Le V'):V'.SrcIffTgt j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
/-- 推出(V.mprA V').SrLam D lo hi -/
lemma Val.SrLam.mprA (h:V.SrLam D lo hi) (h':V'.SrLam D lo hi):(V.mprA V').SrLam D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
/-- 推出V.SrLam D' lo' hi' -/
lemma Val.SrLam.mono (h:V.SrLam D lo hi) (h0:D ≤ D') (h1:lo' ≤ lo) (h2:hi ≤ hi'):V.SrLam D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
/-- 按定义，将card化为和 -/
lemma card33:card (@MatOver V) = 6561+card V.mat55*(4*4^V.a) := by
  have pow45:card SignType = 3 := rfl
  simp [pow45]
end
/-- 以C*2^l/K为首项构造signType4 -/
def signType4 (K C C' l:ℕ):AMAlgD := ⟨C*2^l/K, K*C*2^l, C'*2^l/K, K*2^l*logAbs (2^l)⟩
/-- 验证和满足vanIdl.SrLam -/
def GenElim (a e K n₀:ℕ):Prop := ∀ (vanIdl:Val.{0}) (D₁ i₀ l I C C' n M γ cardFac:ℕ), vanIdl.SrLam D₁ 0 i₀ → 1 ≤ I →
  vanIdl.a+3 ≤ 2^I → 1 ≤ C → K*C ≤ C' → n₀*(C+C')^3 ≤ n → n ∣ 2^l → K*n ≤ 2^l →
  K*(C+C')*n ≤ D₁ → 1 ≤ γ → γ ≤ 2^I → a*I+1 ≤ M → card (@MatOver vanIdl)+a*I < 2^cardFac →
  ∃ (V:Val.{0}) (E:(Lst (a*I+1) M γ cardFac l (vanIdl.a+a+1) ⊕ lstFac (a*I+1) M × zMod l → F) → sm3),
    V.SrLam D₁ 0 (i₀+e*I) ∧ V.a = vanIdl.a+K*n ∧ card V.mat55 ≤ card vanIdl.mat55+2*(e*I) ∧ E 0 = 1 ∧
    (∀ x, idealEqLog D₁ (E x) ≤ 2^((a*I+2)*2^M*γ*((vanIdl.a+a+1)*2^l+2*(K*2^l*logAbs (2^l)))) ∧
      CoeffSupp 0 (i₀+e*I) (E x)) ∧
    (∀ q, 2^(a*I+1)*γ ≤ 2^l → card (@MatOver vanIdl)+a*I+cardFac ≤ q → vanIdl.a+a+1000 ≤ q → l ≤ q →
      @sm14 V _ ((a*I+2)*2^M*γ*(K*2^l*logAbs (2^l)*q^50)) E) ∧
    ∀ (T' T y n₁ σ₁:ℕ) (ε:zMod T' × zMod l ≃+ zMod T) (Pl:Type) [Fintype Pl] (P:FrameNorm) (liA:Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vanIdl.a+3)^2*y*2^T' → (vanIdl.a+3)^2*y*2^(a*I) ≤ 2^T' →
      2^(a*I)*σ₁ ≤ n₁ → D₁ ≤ P.frameA.D → P.i₀ = i₀ → P.frameA.Flat i₀ (i₀+e*I) P.h →
      P.c+P.Q*(2^(a*I)*n₁)*(4*(K*2^l*logAbs (2^l))+3)+P.frameA.s ≤ P.h →
      (signType4 K C C' l).SignVec P.h (P.Q*(2^(a*I)*n₁)) P.σ →
      2*(a*(I+2)*n₁+γ*(card Pl*2^T')) ≤ liA false*(2^M*γ) →
      16*a*2^(a*I)*n₁ ≤ liA true*2^M →
      ∀ f:(zMod T → Pl → F) → sm3, @sa7 vanIdl _ _ y f →
        LowAct P (e*I) σ₁ (2^(a*I)*n₁) (a*n₁) (2^I)
          (10^5+4*2^(a*I+1)*γ+cardFac+(vanIdl.a+a+1)*(l+(a*I+1))) (2^M) liA E
          fun x:Pl × zMod T' → sm6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2
/-- 二进循环中有1≤logAbs w -/
private lemma oneBd45 (w:ℕ):1 ≤ logAbs w := Nat.one_le_pow _ _ (Nat.succ_pos _)
/-- 要求存在a₁满足有界条件 -/
private def SignVal {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl:G → Equiv.Perm H)
    (β ld K n₀:ℕ):Prop :=
  ∀ D l C C' n:ℕ, 1 ≤ C → K*C ≤ C' → n₀*(C+C')^3 ≤ n → n ∣ 2^l → K*n ≤ 2^l → K*(C+C')*n ≤ D →
    ∃ (a₁ a₂:ℕ) (φ₁:(Fin a₁ → F) → SignType × ℤ) (φ₂:(Fin a₂ → F) → SignType × ℤ), a₁+a₂ ≤ K*n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V:Val.{0}) (j:ℕ), V.SrcIffTgt j φ₁ → V.SrcIffTgt j φ₂ →
        @RowSide V D j (signType4 K C C' l) l (K*2^l*logAbs (2^l)) ∧
          @Sm16 V D j (signType4 K C C' l) l (K*2^l*logAbs (2^l)) _ _ _ _ _ fl β ld
/-- 多项式估算得(C+C'+b)*n≤D -/
private lemma addLe {K C C' b n D:ℕ} (hC:1 ≤ C) (hK:1+b ≤ K) (hD:K*(C+C')*n ≤ D) :
    (C+C'+b)*n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C+C'+b ≤ (1+b)*(C+C') := by nlinarith [Nat.zero_le (b*C')]
    _ ≤ K*(C+C') := Nat.mul_le_mul_right _ hK
/-- 多项式估算得c*(C+b)≤K*C -/
private lemma addLeMul17 {c K C b:ℕ} (hC:1 ≤ C) (hK:c*(1+b) ≤ K):c*(C+b) ≤ K*C :=
  calc c*(C+b) ≤ c*((1+b)*C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K*C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK
/-- 由单调性证明distLeRight -/
private lemma distLeRight {sa37 β K C C' n l D j:ℕ} {φ} (h:Val2.{0} 4 sa37 C C' β n φ) (hC:1 ≤ C)
    (h1:160*(1+β) ≤ K) (h2:1000*(sa37+1) ≤ K) (hl:n ∣ 2^l) (hn:K*n ≤ 2^l)
    (hD:K*(C+C')*n ≤ D) (V:Val.{0}) (hV:V.SrcIffTgt j φ) :
    @RowSide V D j (signType4 K C C' l) l (K*2^l*logAbs (2^l)) := by
  have distBd4 := h.2 V D j (2^l) 4 hV (addLe hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short:2^l ≤ 2^l*logAbs (2^l) := Nat.le_mul_of_pos_right _ (oneBd45 _)
  refine (sideA distBd4).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000*(sa37*2^l*logAbs (2^l)+2^l) ≤ 1000*(sa37*2^l*logAbs (2^l)+2^l*logAbs (2^l)) := by omega
      _ = 1000*(sa37+1)*2^l*logAbs (2^l) := by ring
      _ ≤ K*2^l*logAbs (2^l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (addLeMul17 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
/-- 由addLeMul17推得powGtEquiv -/
private lemma powGtEquiv {k d β ld mvP23 b K C C' n l D j:ℕ} {g:Fin d → zMod k} {φ}
    (h:ValEquiv g β ld mvP23 C C' b n φ) (hC:1 ≤ C) (h0:0 < mvP23) (h1:mvP23 ≤ K) (h2:1+b ≤ K) (hl:n ∣ 2^l)
    (hn:K*n ≤ 2^l) (hD:K*(C+C')*n ≤ D) (V:Val.{0}) (hV:V.SrcIffTgt j φ) :
    @Sm16 V D j (signType4 K C C' l) l (K*2^l*logAbs (2^l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size:mvP23*2^l*logAbs (2^l) ≤ K*2^l*logAbs (2^l) := by gcongr
  refine (h.2 V D j l hV (addLe hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using addLeMul17 (c := 1) hC (by omega:1*(1+b) ≤ K)
/-- 选取K控制1 -/
private lemma xMemC (h₁:Perm2) {k d β ld finrankEqProd b mvP23:ℕ} {g:Fin d → zMod k} (h0:0 < mvP23)
    (hr: ∀ C C' n:ℕ, 1 ≤ C → mvP23*(C+b) ≤ C' → finrankEqProd*(C+C')^3 ≤ n → ∃ φ, ValEquiv g β ld mvP23 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ SignVal (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨instValSubrMax, hSA4, sa37, -, hq⟩ := impMid.{0} h₁ 4
  have hb:1+b ≤ mvP23*(1+b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, k1A, k2A, k3, k4⟩: ∃ K, 160*(1+hSA4) ≤ K ∧ 1000*(sa37+1) ≤ K ∧ mvP23*(1+b) ≤ K ∧ 16+mvP23 ≤ K :=
    ⟨160*(1+hSA4)+1000*(sa37+1)+mvP23*(1+b)+(16+mvP23), by omega, by omega, by omega, by omega⟩
  refine ⟨K, instValSubrMax+finrankEqProd, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((addLeMul17 hC k1A).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((addLeMul17 hC k3).trans hC') (by omega)
  have n1:1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (addLe hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (addLe hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨distLeRight q hC k1A k2A hl hK hD V v₁, powGtEquiv r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8*n+8+mvP23*n ≤ (16+mvP23)*n := by rw [add_mul]; omega
    _ ≤ K*n := Nat.mul_le_mul_right _ k4
/-- 选取V满足V.SrcIffTgt -/
private lemma exValCard {vanIdl:Val.{0}} {D i₀ a₁ a₂ A:ℕ} (m:ℕ) (hV:vanIdl.SrLam D 0 i₀)
    {φ₁:(Fin a₁ → F) → SignType × ℤ} {φ₂:(Fin a₂ → F) → SignType × ℤ} (hA:a₁+a₂ ≤ A)
    (h₁: ∀ v, |(φ₁ v).2| ≤ D) (h₂: ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V:Val.{0}, V.SrLam D 0 (i₀+m) ∧ V.a = vanIdl.a+A ∧ card V.mat55 ≤ card vanIdl.mat55+2*m ∧ vanIdl.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀+m → V.SrcIffTgt j φ₁ ∧ V.SrcIffTgt j φ₂ := by
  let pad:Val.{0} := ⟨A-(a₁+a₂), Empty, nofun, nofun⟩
  let new:Val.{0} := ((Val.valA6 i₀ m φ₁).mprA (Val.valA6 i₀ m φ₂)).mprA pad
  refine ⟨vanIdl.mprA new, ?_, ?_, ?_, Val.inlEmb, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).mprA
      (((Val.valLo h₁ zero_le le_rfl).mprA (Val.valLo h₂ zero_le le_rfl)).mprA fun t => t.elim)
  · show vanIdl.a+(a₁+a₂+(A-(a₁+a₂))) = vanIdl.a+A
    omega
  · show card (vanIdl.mat55 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.valA8 l r).mono Val.inlEmb).mono Val.inlEmb).mono Val.inrEmb
  · exact (((Val.valA8 l r).mono Val.inrEmb).mono Val.inlEmb).mono Val.inrEmb
/-- 选取cd满足各项条件 -/
private lemma injNeZero3 {A:Type} [Fintype A] {cardFac:ℕ} (h:card A < 2^cardFac) :
    ∃ cd:A → Fin cardFac → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := valEqZero140 (A := A) (K := Fin cardFac) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩
/-- 由单调性得GenElim a e K n₀ -/
private lemma cardHC {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl:G → Equiv.Perm H}
    {β ld a e K n₀:ℕ} (hK:1 ≤ K) (hT:SignVal fl β ld K n₀) (hc:Core a e fl β ld):GenElim a e K n₀ := by
  intro vanIdl D i₀ l I C C' n M γ cardFac hV hI hα hC hC' hn hl hKn hD hγ hγ' hM hkbAux
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, hHC_3⟩ := hT D l C C' n hC hC' hn hl hKn hD
  obtain ⟨V, ok, arity, inlGtEqX, le, hasAux⟩ := exValCard (e*I) hV hA b₁ b₂
  have n1:1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have D0Aux:0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs:2^l ≤ K*2^l*logAbs (2^l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (oneBd45 _))
  obtain ⟨𝓜, kinds, args, maskA, msLeVolume⟩ := hc vanIdl V D i₀ l _ I (signType4 K C C' l) D0Aux le hV hs hI hα
    fun j l r => hHC_3 V j (hasAux j l r).1 (hasAux j l r).2
  obtain ⟨cd, inj, nz⟩ := injNeZero3 (kinds.trans_lt hkbAux)
  have em: ∀ k, 𝓜.NumRk4 k ↪ Fin (vanIdl.a+a+1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, sm138 em cd (a*I+1) M γ, ok, arity, inlGtEqX, smEqOne2 em cd nz, smBd21 em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => sm271 em cd maskA hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨sm14.filterLeB (maskA k) ok fun p => x p.1 p.2, sm14.epA (maskA k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P liA y1A hPl hn₁ hT' hσ poly117 hi flat logBd completionGt linearIndependentHT_3 gLeFinrank f hf
  refine cardLI em inj nz (msLeVolume T' T y n₁ σ₁ ε Pl P y1A hPl hn₁ hT' hσ poly117 hi flat (le_trans ?_ logBd) completionGt f hf)
    rfl hγ hγ' hM liA (by simpa using linearIndependentHT_3) gLeFinrank
  have:2^l+2*(K*2^l*logAbs (2^l))+(signType4 K C C' l).m+3 ≤ 4*(K*2^l*logAbs (2^l))+3 := by
    simp only [signType4]; omega
  gcongr
/-- 选取a控制1 -/
theorem exLogCard (h₁:Perm2) (h₂:SmSpan8): ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ GenElim a e K n₀ := by
  obtain ⟨K₀, smEqInlGt⟩ := exUnfoldAddMul h₂
  obtain ⟨ν, k₀, hEquivGt⟩ := sEval (inlStrictBd equivGt) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, hValuePos_27, hLdNonneg, finrankEqProd, b, mvP23, hMvP61, hr⟩ := smEqInlGt ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := hEquivGt k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) hValuePos_27 (by simpa using hLdNonneg)
  obtain ⟨K, n₀, K1, hT⟩ := xMemC h₁ hMvP61 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, cardHC K1 hT hc⟩
end
end APF.DCB
end

/- P.M36468 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- MatSrc含ε及i1A -/
structure MatSrc where
  (T' l T H π b ratFuncSubmodule MatHyp mat10 k₀:ℕ)
  ε:zMod T' × zMod (l+1) ≃+ zMod T
  (TwoNeg Ls sm25:Type)
  [i1A:Fintype TwoNeg] [i2A:Fintype Ls] [i3A:Fintype sm25]
  ψ:(zMod T × Fin (H+1) × Fin π → Fin b → F) → zMod T × Fin (H+1) × Fin π →
    zMod T × (Fin (H+1) × Fin π ⊕ Fin ratFuncSubmodule)
  cn:Fin (H+1) × Fin π ⊕ Fin MatHyp × Bool ⊕ Fin mat10 ↪ zMod T
/-- 定义gi743x26x0 -/
instance gi743x26x0:projectionType105 @MatSrc.i1A := @MatSrc.i1A
/-- 定义gi743x26x1 -/
instance gi743x26x1:projectionType105 @MatSrc.i2A := @MatSrc.i2A
/-- 定义gi743x26x2 -/
instance gi743x26x2:projectionType105 @MatSrc.i3A := @MatSrc.i3A
namespace MatSrc
variable (𝓛:MatSrc)
/-- 定义matSm -/
abbrev matSm := Fin (𝓛.H+1) × Fin 𝓛.π
/-- 由zMod构造mat2 -/
abbrev mat2 := zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10)
/-- 由zMod构造matSm2 -/
abbrev matSm2 := zMod 𝓛.T × Fin (𝓛.H+1) × 𝓛.TwoNeg
/-- 按两类分支定义smEnd -/
abbrev smEnd := Fin 𝓛.T ⊕ Fin 𝓛.T
/-- 按两类分支定义matSm4 -/
abbrev matSm4 := Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.MatHyp ⊕ Fin 𝓛.mat10
/-- 由𝓛.TwoNeg构造ValVal -/
abbrev ValVal := 𝓛.TwoNeg × 𝓛.sm25 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10
/-- 由𝓛.TwoNeg构造Cc -/
abbrev Cc := 𝓛.TwoNeg × 𝓛.Ls ⊕ 𝓛.ValVal × (Bool ⊕ 𝓛.smEnd)
/-- 由𝓛.Cc构造monEnd2 -/
abbrev monEnd2 := 𝓛.Cc ⊕ 𝓛.matSm4 × zMod (𝓛.l+1) ⊕ Bool × Fin 𝓛.π × zMod 𝓛.l
/-- 定义saValSr -/
abbrev saValSr := Fin 𝓛.H × Fin 𝓛.π × zMod 𝓛.l
/-- 由zMod构造srMvP -/
abbrev srMvP := zMod 𝓛.T → 𝓛.matSm × zMod 𝓛.l → F
/-- 由zMod构造saMatSm -/
abbrev saMatSm := zMod 𝓛.T → Fin 𝓛.π × zMod 𝓛.l → F
/-- 由zMod构造sa8 -/
abbrev sa8 := zMod 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.matSm4 × zMod (𝓛.l+1) → F
/-- 由zMod构造valSr -/
abbrev valSr := zMod (𝓛.l+1) × (𝓛.matSm ⊕ Fin 𝓛.mat10)
/-- 由𝓛.Ls构造sm38 -/
abbrev sm38 := 𝓛.Ls ⊕ 𝓛.sm25 × zMod (𝓛.l+1)
/-- 由s和p构造toFunAbove -/
def toFunAbove (c:Fin (𝓛.H+1)):𝓛.srMvP ≃ 𝓛.saMatSm × (zMod 𝓛.T → 𝓛.saValSr → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
/-- 按左右分支定义encodeBd2 -/
def encodeBd2 (n:𝓛.mat2):𝓛.smEnd → F := Sum.elim n.1 (𝓛.cn n.2)
/-- 通过x构造sm127 -/
def sm127 (x:zMod 𝓛.T → 𝓛.valSr → F) (o:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10)):sm6 (𝓛.l+1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
/-- 由𝓛.sm127构造mulReal -/
def mulReal (s:F) (x:zMod 𝓛.T → 𝓛.valSr → F):𝓛.srMvP := fun g p => 𝓛.sm127 x (g, .inl p.1) (Fin.cons s p.2)
/-- 要求fldNorm (k o)=p.1 -/
def InjInl:Prop := ∀ k, (∀ γ:Fin (𝓛.H+1), #{o | fldNorm (k o) = γ} ≤ (𝓛.π+1)*2^𝓛.T) →
  (∀ o, fldNorm (k o) < 𝓛.H+1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → fldNorm (k o) = p.1
/-- 要求存在Θ满足有界条件 -/
def MatSm2 (c:ℕ):Prop := ∀ (Kv:Type) [Fintype Kv],
  ∃ Θ:(zMod 𝓛.T → 𝓛.matSm × Fin 𝓛.b ⊕ (𝓛.matSm ⊕ 𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) × Kv → F) → sm3,
    @sa7 Val.aevalEqZero_2.{0} _ _ (c*card 𝓛.matSm*(card Kv+(𝓛.T+1)^4)) Θ ∧ ∀ x, (∀ γ:Fin (𝓛.H+1),
      #{o:zMod 𝓛.T × 𝓛.matSm | fldNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π+1)*2^𝓛.T) →
      (∀ o:zMod 𝓛.T × 𝓛.matSm, fldNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H+1) →
      Θ x = adjTop (∀ g p v, x g (.inr (.inr p, v)) = exMatFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))
/-- 由i.elim构造elimExtend -/
def elimExtend (x:𝓛.monEnd2 → F) (sl:(𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F) (i:𝓛.ValVal) (j:zMod (𝓛.l+1)):F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
/-- 用求和定义oneLeVal -/
def oneLeVal (Φ:(zMod 𝓛.T → 𝓛.TwoNeg × 𝓛.sm38 → F) → sm3) (x:zMod 𝓛.T → 𝓛.monEnd2 → F):sm3 :=
  ∑ sl:zMod 𝓛.T → (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F,
    adjTop (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (sm93 (fun g (p:𝓛.ValVal × ((Bool ⊕ 𝓛.smEnd) ⊕ zMod (𝓛.l+1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.elimExtend (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end MatSrc
/-- 用二重积定义sm98 -/
def sm98 {T:ℕ} {J sm38:Type} [Fintype J] (E:(sm38 → F) → sm3) (x:zMod T → J × sm38 → F):sm3 :=
  ∏ g, ∏ j, E fun k => x g (j, k)
/-- ShapeKind含src等字段 -/
structure ShapeKind (𝓛:MatSrc) where
  leCiSupBddAboveRangeLe:𝓛.matSm2 → 𝓛.Ls → F
  src:𝓛.matSm2 → 𝓛.sm25 → Option 𝓛.mat2
namespace ShapeKind
variable {𝓛:MatSrc} (p:ShapeKind 𝓛)
/-- 按条件分段定义matSmSm -/
def matSmSm (n:𝓛.mat2):Option (Fin (𝓛.H+1)) :=
  if h: ∃ s:𝓛.matSm2 × 𝓛.sm25, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
/-- 由valLeOne构造centerInv -/
def centerInv (o:zMod 𝓛.T × 𝓛.matSm):Fin 𝓛.b → F := valLeOne 𝓛.b ((p.matSmSm (o.1, .inl o.2)).elim 0 Fin.val)
/-- 定义SrLam -/
def SrLam:Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.matSmSm (g, .inl q) ≠ none) ∧ (∀ g a, p.matSmSm (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.matSmSm (g, .inr (.inl (r, false))) = none ↔ p.matSmSm (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o:zMod 𝓛.T × 𝓛.matSm | p.matSmSm (o.1, .inl o.2) = some c} ≤ (𝓛.π+1)*2^𝓛.T
/-- 用有限和定义val -/
def val (E:(𝓛.sm38 → F) → sm3) (w:zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10) → sm6 (𝓛.l+1)):sm3 :=
  ∑ y:zMod 𝓛.T × Fin 𝓛.MatHyp → sm6 (𝓛.l+1),
    adjTop (∀ t, p.matSmSm (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.leCiSupBddAboveRangeLe j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
/-- 按左右分支定义sm110 -/
def sm110 (c:Fin (𝓛.H+1)) (g:zMod 𝓛.T):𝓛.ValVal → Option 𝓛.mat2 :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h: ∃ o, 𝓛.ψ p.centerInv o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h: ∃ o, 𝓛.ψ p.centerInv o = (g, .inr r) ∧ p.matSmSm (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.matSmSm (g, .inr u) = some c then some (g, .inr u) else none))
/-- 按左右分支定义valBd20 -/
def valBd20 (c:Fin (𝓛.H+1)) (g:zMod 𝓛.T):𝓛.Cc → F :=
  Sum.elim (fun k => p.leCiSupBddAboveRangeLe (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => adjTop (p.sm110 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.sm110 c g k.1).elim 0 𝓛.encodeBd2)
/-- 由adjTop构造sm164 -/
def sm164 (s:F) (γ:𝓛.sa8) (x sg:𝓛.srMvP):sm3 :=
  adjTop (∀ g j, (∀ q, sg g (q, j) = exMatFull (fun _ => 1) (𝓛.ψ p.centerInv) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = exMatFull (fun _ => 1) (𝓛.ψ p.centerInv) (fun o => x o.1 (o.2, j)) (g, .inr r))
/-- 由adjTop构造sm168 -/
def sm168 (γ:𝓛.sa8) (w:zMod 𝓛.T × Fin 𝓛.mat10 → sm6 (𝓛.l+1)):sm3 :=
  adjTop (∀ g j, (∀ r, p.matSmSm (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
/-- 分支取valBd20和elim -/
def comapIffVal (c:Fin (𝓛.H+1)) (z:𝓛.sa8 × 𝓛.saMatSm × 𝓛.saMatSm) (g:zMod 𝓛.T):𝓛.monEnd2 → F :=
  Sum.elim (p.valBd20 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
/-- 按左右分支定义smMatSm -/
def smMatSm (g:zMod 𝓛.T):(Fin (𝓛.H+1) × 𝓛.TwoNeg) × (𝓛.Ls ⊕ 𝓛.sm25 × Option 𝓛.smEnd) ⊕
    (𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.leCiSupBddAboveRangeLe (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.encodeBd2 n))
    fun k => (p.matSmSm (g, k.1)).elim 0 fun c => k.2.elim 1 (valLeOne 𝓛.b c)
end ShapeKind
/-- GoodSrc含good及cardBd3 -/
structure GoodSrc (𝓛:MatSrc) (x:ℕ) where
  good:(zMod 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  cardBd3:(zMod 𝓛.T → Fin 𝓛.k₀ → F) → ShapeKind 𝓛
  ok: ∀ κ, good κ → (cardBd3 κ).SrLam
  fn:sm4 (x*2^𝓛.T) fun (κ:zMod 𝓛.T × Fin 𝓛.k₀ → F) (y:zMod 𝓛.T × Option _) =>
    adjTop (good fun g k => κ (g, k))*y.2.elim 1 ((cardBd3 fun g k => κ (g, k)).smMatSm y.1)
/-- 由evNIdl构造natDeg -/
def GoodSrc.natDeg {𝓛:MatSrc} {x:ℕ} (P:GoodSrc 𝓛 x) (w:zMod 𝓛.T × Fin 𝓛.mat10 → sm6 (𝓛.l+1))
    (saMat:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 → F) → (zMod 𝓛.T → 𝓛.saValSr → F) → (zMod 𝓛.T → 𝓛.saValSr → F) → sm3)
    (xl ofRealMulVec:𝓛.srMvP):sm3 :=
  evNIdl 𝓛.toFunAbove (fun (γ:𝓛.sa8) x s => adjTop (P.good fun g k => γ g (.inl k)) *
      ((P.cardBd3 fun g k => γ g (.inl k)).sm168 γ w*(P.cardBd3 fun g k => γ g (.inl k)).sm164 0 γ x s))
    (fun γ x s => (P.cardBd3 fun g k => γ g (.inl k)).sm164 1 γ x s)
    (fun c z => saMat c ((P.cardBd3 fun g k => z.1 g (.inl k)).comapIffVal c z)) xl ofRealMulVec
end
end APF.DCB
end

/- P.M17570 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 定义gi758x14x0 -/
local instance gi758x14x0:projectionType105 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
namespace LocPos
variable {𝓛:MatSrc} {sm23 sm49:Type}
/-- 由zMod构造saA -/
abbrev saA (𝓛:MatSrc) := zMod 𝓛.T × (𝓛.matSm ⊕ Fin 𝓛.mat10)
/-- 由zMod构造ElimInr2 -/
abbrev ElimInr2 (𝓛:MatSrc) := zMod 𝓛.T × Fin 𝓛.MatHyp
/-- 要求SmLeft含inj及used -/
structure SmLeft {matSm2 sm25 I:Type} (tg:matSm2 → sm25 → Option (sm23 ⊕ sm49 × Bool)) (equivFin2:I → Option sm49):Prop where
  inj: ∀ i i' t, equivFin2 i = some t → equivFin2 i' = some t → i = i'
  used: ∀ t, (∃ i, equivFin2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))
variable (ν:sm23 ≃ saA 𝓛) (equivFin2:ElimInr2 𝓛 → Option sm49)
/-- 由n.2.elim构造sm110 -/
def sm110 (n:𝓛.mat2):Option (sm23 ⊕ sm49 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (equivFin2 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
/-- 按条件分段定义matA57 -/
def matA57 (z:sm23 ⊕ sm49 × Bool):Option 𝓛.mat2 :=
  if h: ∃ n, sm110 ν equivFin2 n = some z then some h.choose else none
/-- 组合ShapeKind数据得到bindMat -/
def bindMat (leCiSupBddAboveRangeLe:𝓛.matSm2 → 𝓛.Ls → F) (tg:𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)):ShapeKind 𝓛 :=
  ⟨leCiSupBddAboveRangeLe, fun j s => (tg j s).bind (matA57 ν equivFin2)⟩
/-- 由adjTop构造inlTop -/
def inlTop (o:Option sm23):F := adjTop (∃ w:zMod 𝓛.T × 𝓛.matSm, o = some (ν.symm (w.1, .inl w.2)))
/-- 由o.1构造top2 -/
def top2 (o:saA 𝓛):𝓛.mat2 := (o.1, o.2.map id .inr)
/-- 将sm110值化为some (.inl o) -/
lemma smEqInl2 (o:sm23):sm110 ν equivFin2 (top2 (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [sm110, top2]
/-- 由top2推得top28 -/
lemma top28:(top2 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [top2]
variable {ν equivFin2} {leCiSupBddAboveRangeLe:𝓛.matSm2 → 𝓛.Ls → F} {tg:𝓛.matSm2 → 𝓛.sm25 → Option (sm23 ⊕ sm49 × Bool)} (ho:SmLeft tg equivFin2)
include ho
/-- 分情形得n=n' -/
lemma nE27 {n n' z} (h:sm110 ν equivFin2 n = some z) (h':sm110 ν equivFin2 n' = some z):n = n' := by
  rw [← h'] at h
  have hz:sm110 ν equivFin2 n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [sm110, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e:equivFin2 (g, r) with _ | t <;> rcases e':equivFin2 (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h
/-- 分类证matA57的等价判据 -/
lemma matIffSm {z n}:matA57 ν equivFin2 z = some n ↔ sm110 ν equivFin2 n = some z := by
  unfold matA57
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (nE27 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩
/-- 用量化式刻画src -/
lemma bindIffSm2 {j s n}:(bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ sm110 ν equivFin2 n = some z := by
  simp only [bindMat, Option.bind_eq_some_iff, matIffSm ho]
/-- 把matA57化为some -/
lemma matEqTop3 (o:sm23):matA57 ν equivFin2 (.inl o) = some (top2 (ν o)) := (matIffSm ho).2 (smEqInl2 ..)
/-- 把matA57化为some -/
lemma matEqInr {i t} (h:equivFin2 i = some t) (b) :
    matA57 ν equivFin2 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (matIffSm ho).2 (by simp [sm110, h])
variable [Fintype sm49] {E:(𝓛.sm38 → F) → sm3} {v:(sm23 → sm6 (𝓛.l+1)) → sm3} (hw:MatSm E leCiSupBddAboveRangeLe tg v)
include hw
omit ho in
/-- 分情形得j=j'∧s=s' -/
lemma jId3 {j s j' s' z} (h:tg j s = some z) (h':tg j' s' = some z):j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_:(j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'
/-- 用量化式刻画equivFin2 -/
lemma equivIffInr (t b):(∃ i, equivFin2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k: ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩
/-- 分情形得∃j s,tg j s=some z -/
lemma exSm4 {n z} (h:sm110 ν equivFin2 n = some z): ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (equivIffInr ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [sm110] at h
    exact ⟨_, h.1⟩
/-- 把matSmSm化为some j.2.1 -/
lemma bindMatE {j s n} (h:(bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).src j s = some n) :
    (bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).matSmSm n = some j.2.1 := by
  have e: ∃ p:𝓛.matSm2 × 𝓛.sm25, (bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (bindIffSm2 ho).1 h
  obtain ⟨z', a', b'⟩ := (bindIffSm2 ho).1 e.choose_spec
  obtain rfl:z = z' := Option.some.inj (b.symm.trans b')
  rw [ShapeKind.matSmSm, dite_eq_left e, (jId3 hw a a').1]
/-- 用sm110刻画matSmSm -/
lemma bindIffSm {n}:(bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).matSmSm n = none ↔ sm110 ν equivFin2 n = none := by
  rcases e:sm110 ν equivFin2 n with _ | z
  · simp [ShapeKind.matSmSm, bindIffSm2 ho, e]
  · obtain ⟨j, s, h⟩ := exSm4 ho hw e
    simp [bindMatE ho hw ((bindIffSm2 ho).2 ⟨z, h, e⟩)]
/-- 化简证使tg j s与sm110相等 -/
lemma smId122 {n c} (h:(bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).matSmSm n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = sm110 ν equivFin2 n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (bindIffSm (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := exSm4 ho hw e
  exact ⟨j, s, Option.some.inj ((bindMatE ho hw ((bindIffSm2 ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩
omit ho in
/-- 反证时用积控制和式 -/
lemma inlTopLePow: ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) ≤ 2^𝓛.T*((𝓛.H+1)*𝓛.π) := by
  have e: ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) =
      #{p:𝓛.matSm2 × 𝓛.sm25 | inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.matSm2)]
  have k: ∀ p:𝓛.matSm2 × 𝓛.sm25, ∃ w:Option (zMod 𝓛.T × 𝓛.matSm), inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h:inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := pIff.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl:u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (jId3 hw b b').1 (jId3 hw b b').2
/-- 用和式控制基数 -/
lemma bindLeInlTop (c): #{o:zMod 𝓛.T × 𝓛.matSm | (bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).matSmSm (o.1, .inl o.2) = some c} ≤
    ∑ a:zMod 𝓛.T × 𝓛.TwoNeg, wt fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e: ∑ a:zMod 𝓛.T × 𝓛.TwoNeg, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p:(zMod 𝓛.T × 𝓛.TwoNeg) × 𝓛.sm25 | inlTop ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := zMod 𝓛.T × 𝓛.TwoNeg)]
  rw [e, ← card_image_of_injective _ (f := fun o:zMod 𝓛.T × 𝓛.matSm =>
    (some (.inl (ν.symm (o.1, .inl o.2))):Option (sm23 ⊕ sm49 × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := smId122 ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact pIff.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩
/-- 由bindIffSm推得bindFin -/
lemma bindFin (h4:card 𝓛.sm25 ≤ 2^𝓛.T) (hb: ∀ c, (𝓛.H+1) *
      ∑ a:zMod 𝓛.T × 𝓛.TwoNeg, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?))+(𝓛.H+1)*card 𝓛.sm25) :
    (bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).SrLam := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (bindIffSm2 ho).1 h
    obtain ⟨z', a', b'⟩ := (bindIffSm2 ho).1 h'
    obtain rfl:z = z' := Option.some.inj (b.symm.trans b')
    exact jId3 hw a a'
  · simp [bindIffSm ho hw, sm110]
  · simp [bindIffSm ho hw, sm110]
  · simp [bindIffSm ho hw, sm110]
  · refine (bindLeInlTop ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := inlTopLePow (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H+1) h4]
/-- 逐项，将val写作v值 -/
lemma bindMat2 (w:saA 𝓛 → sm6 (𝓛.l+1)):(bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).val E w = v fun o => w (ν o) := by
  have un: ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, equivFin2 i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (equivIffInr ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (equivIffInr ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn: ∀ i:ElimInr2 𝓛, (bindMat ν equivFin2 leCiSupBddAboveRangeLe tg).matSmSm (i.1, .inr (.inl (i.2, false))) = none ↔ equivFin2 i = none :=
    fun i => by simp [bindIffSm ho hw, sm110]
  rw [hw.2.2, ShapeKind.val]
  simp only [un, cn]
  refine (sum68 (fun y i => (equivFin2 i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [bindMat]
    rcases e:tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, matEqTop3 ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (equivIffInr ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, matEqInr ho hi]
      simp [hi]
  · by_cases q: ∃ i, equivFin2 i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q: ∃ i, equivFin2 i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e:equivFin2 i with _ | t
    · exact (h i e).symm
    · have q: ∃ i, equivFin2 i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]
end LocPos
end
end APF.DCB
end

/- P.M55193 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {ι κ κ':Type} {T:ℕ}
/-- 要求存在A满足有界条件 -/
def sm22 [Val] (frameA:Frame) (i c:ℕ) (p:AddBoxD) [Fintype ι] (f:(zMod T → ι → F) → sm3)
    (g:(zMod T → κ → F) → sm3):Prop :=
  ∃ (A:Type) (_:Fintype A) (L:(zMod T → ι ⊕ A → F) → sm3) (r:(ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    ArgH p.s p.α L ∧ (∀ x, idealEqLog frameA.D (L x) ≤ 2^(p.cm*2^T) ∧ CoeffSupp 0 (i+p.epA) (L x)) ∧ (∀ k, CompH (r · k)) ∧
    ∀ h, SmSpan3 frameA h i p.epA c (fun z (_ _:Unit) => f z) fun z _ _ => ∑ u:zMod T → A → F,
      L (fun g => Sum.elim (z g) (u g))*g fun h => r (Sum.elim (z h) (u h))
/-- 化简传递CompH条件 -/
private lemma ownGt {φ:(κ → F) → F} {r:(ι → F) → κ → F} (hφ:CompH φ) (hr: ∀ k, CompH (r · k)) :
    CompH fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ
/-- 用2^(a*2^T)控制基数 -/
private lemma powBd1281 {A:Type} [Fintype A] {a:ℕ} (h:card A ≤ a) :
    card (zMod T → A → F) ≤ 2^(a*2^T) := by
  have:card (zMod T → A → F) = 2^(card A*2^T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)
/-- 用2^((a+m)*2^T)控制和式 -/
private lemma sumLePow19 {A:Type} [Fintype A] {D a m:ℕ} (h:card A ≤ a) {w:(zMod T → A → F) → sm3}
    (hw: ∀ u, idealEqLog D (w u) ≤ 2^(m*2^T)): ∑ u, idealEqLog D (w u) ≤ 2^((a+m)*2^T) := by
  rw [add_mul]
  exact sumLePow2 (powBd1281 h) hw
/-- 用2^(m'*2^T)控制(2:ℝ)的幂 -/
private lemma powBd166 {m m':ℕ} (h:m ≤ m'):(2:ℝ)^(m*2^T) ≤ 2^(m'*2^T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)
/-- SmSpan3对积的封闭性 -/
private lemma SmSpan3.frameGtSum2 {frameA:Frame} {h i k c m:ℕ} {Z Z' A:Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ':Z → sm3} (H:SmSpan3 frameA h i k (c+m) (fun z (_ _:Unit) => Φ z) fun z _ _ => Φ' z) (M:Z' → A → sm3)
    (r:Z' → A → Z) (he: ∀ z y, CoeffSupp 0 i (M z y)) (hn: ∀ z, ∑ y, idealEqLog frameA.D (M z y) ≤ 2^m) :
    SmSpan3 frameA h i k c (fun z (_ _:Unit) => ∑ y, M z y*Φ (r z y)) fun z _ _ => ∑ y, M z y*Φ' (r z y) :=
  (H.comapMap (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).frameGt
    (Equiv.punitProd Unit).symm
/-- 由单调性得Box frameA h i q f -/
private lemma Box.monoEqSm [Val] [Fintype ι] {frameA:Frame} {h i:ℕ} {p q:AddBoxD} {f:(zMod T → ι → F) → sm3}
    (H:Box frameA h i p f) (h0:p.epA = q.epA) (e:p.Le q):Box frameA h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3A, e4⟩ := e
  refine ⟨S, _, B, hS.trans e4, hB.mono e2 e3A fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBd166 e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2^T) e1
  omega
section
variable [V:Val] [Fintype ι] [Fintype κ] [Fintype κ'] {frameA:Frame} {i c c' s α a:ℕ} {p q:AddBoxD}
  {f:(zMod T → ι → F) → sm3} {g:(zMod T → κ → F) → sm3} {k:(zMod T → κ' → F) → sm3}
omit [Fintype κ] in
/-- 由单调性得sm22 frameA i c' q f g -/
lemma sm22.mono (H:sm22 frameA i c p f g) (hc:c' ≤ c) (h0:p.epA = q.epA) (h:p.Le q):sm22 frameA i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, e3A, e4⟩ := h
  exact ⟨A, _, L, r, hA.trans e4, hL.mono e2 e3A fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBd166 e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩
omit [Fintype κ] in
/-- 构造sm22所需见证 -/
lemma sm22.srMap (H:SmCard4 s α a f g):sm22 frameA i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, StarCastGtH.lift' (V := Val.aevalEqZero_2) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).filterLeB, (hs x).epA⟩, hr,
    fun h => (SmSpan3.reflA _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩
omit [Fintype κ'] in
/-- 推出sm22 frameA i c (p+q) f k -/
lemma sm22.trans (H:sm22 frameA i c p f g) (H':sm22 frameA (i+p.epA) (c+(p.S+p.cm)*2^T) q g k) :
    sm22 frameA i c (p+q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x:ι ⊕ A ⊕ A' → F) (j:ι ⊕ A):F := x (j.map id .inl)
  let snd (x:ι ⊕ A ⊕ A' → F):κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have hElim47 z u v:fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have hElim40 z u v:snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, hElim47, Sum.elim_inr]
  have hBy424: ∀ j, CompH (snd · j) := by
    rintro (j | j)
    exacts [(hr j).suppAlg _, .exHt _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g))*L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.suppAlg _).mul (hL'.comp snd hBy424), fun x => ⟨?_, ?_⟩, fun j => ownGt (hr' j) hBy424, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (mulLePow9 (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show CoeffSupp 0 (i+(p.epA+q.epA)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).frameGtSum2
      (fun (z:zMod T → ι → F) (u:zMod T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sumLePow19 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [elimGt4, hElim47, hElim40, mul_sum, mul_assoc]
omit [Fintype κ] in
/-- 用外延性传递sm22条件 -/
lemma sm22.both (H:sm22 frameA i c p f g) (hk: ∀ x, SignExacts (k x)):sm22 frameA i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x:(κ' ⊕ ι) ⊕ A → F) (j:ι ⊕ A):F := x (j.map .inr id)
  have hOwnEqElim z u:own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.suppAlg _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.exHt _, (hr j).suppAlg _]
  · have comapSm3 := SmSpan3.frameGtSum2 (c := c) (m := 0) (hR h)
      (fun (z:zMod T → κ' ⊕ ι → F) (_:Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).epA) fun z => by simpa using (hk _).filterLeB
    refine comapSm3.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [DCB.both, Fintype.sum_unique]
    · simp only [DCB.both, Fintype.sum_unique, hOwnEqElim, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end
/-- 用detLog推出SmCard4 -/
lemma cardSm3 (𝓛:MatSrc) (Φ:(zMod 𝓛.T → 𝓛.TwoNeg × 𝓛.sm38 → F) → sm3) :
    SmCard4 (card 𝓛.TwoNeg*card 𝓛.sm25*2^(𝓛.l+1)) 0 (card 𝓛.TwoNeg*card 𝓛.sm25*2^(𝓛.l+1)) (𝓛.oneLeVal Φ)
      (both (sm93 (J := 𝓛.ValVal) (smEnd := 𝓛.smEnd) (Kv := zMod (𝓛.l+1))) Φ) := by
  let A := (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1)
  have hA:card A = card 𝓛.TwoNeg*card 𝓛.sm25*2^(𝓛.l+1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, adjTop (∀ a:A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.elimExtend (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => SignExacts.inlMemInr fun g => SignExacts.adjTop _, ?_, fun x => ?_⟩
  · let _ := Val.aevalEqZero_2
    have v (j:𝓛.monEnd2 ⊕ A):CompH fun x:𝓛.monEnd2 ⊕ A → F => x j := .exHt j
    exact StarCastGtH.detLog (sm27 (smGt fun a:A => smGt2 (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .exHt _
  · simp only [MatSrc.oneLeVal, both, sm93, prodId, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]
/-- 要求存在mid满足有界条件 -/
def MidEnd [Val] (frameA:Frame) (𝓛:MatSrc) (E:(𝓛.sm38 → F) → sm3) (h i₁ k₁ c m i₂ r:ℕ) (p:AddBoxD):Prop :=
  ∃ mid:(zMod 𝓛.T → 𝓛.monEnd2 → F) → sm3,
    SmSpan3 frameA h i₁ k₁ c (fun z (_ _:Unit) => 𝓛.oneLeVal (sm98 E) z) (fun z _ _ => mid z) ∧
    (∀ x, idealEqLog frameA.D (mid x) ≤ 2^(m*2^𝓛.T) ∧ CoeffSupp 0 (i₁+k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i+p.epA ≤ r → Box frameA h i p mid
/-- 用trans推出MidEnd -/
theorem frame50 [Val] {frameA:Frame} {𝓛:MatSrc} {E:(𝓛.sm38 → F) → sm3} [Fintype κ] {g:(zMod 𝓛.T → κ → F) → sm3}
    {h i₁ c i₂ r:ℕ} {p q:AddBoxD} (H:sm22 frameA i₁ c p (𝓛.oneLeVal (sm98 E)) g) (hg: ∀ x, SignExacts (g x))
    (hi:i₁+p.epA ≤ i₂) (B: ∀ i, i₂ ≤ i → i+q.epA ≤ r → Box frameA h i q g) :
    MidEnd frameA 𝓛 E h i₁ p.epA c (p.S+p.cm) i₂ r (q+⟨0, p.S+p.cm, p.s+p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(sumBd2 _ _).trans (sumLePow19 hA fun u => ?_), CoeffSupp.mprA fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact mulLeCard.trans ((mul_le_of_le_one_right (valNN _ _) (hg _).filterLeB).trans (hn _).1)
  · exact (hn _).2.mul (hg _).epA
  let own (x:(𝓛.monEnd2 ⊕ Bool × Empty) ⊕ A → F) (j:𝓛.monEnd2 ⊕ A):F := x (j.map .inl id)
  have hOwnEqElim_2 z a b u g:own (Sum.elim (algIndepAlg (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.primesLeX (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).suppAlg _) (hL.suppAlg _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (SmSpan3.reflA _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).monoEqSm (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [hOwnEqElim_2, one2 (Subsingleton.elim a b), mul_one]
  · show p.cm+card A+q.cm ≤ q.cm+(p.S+p.cm)
    omega
  · show p.s+card A+q.s ≤ q.s+(p.s+p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty+q.S ≤ q.S+0
    simp
/-- 化简验证SmCard4 -/
lemma sm249 {Q sm38:Type} [Fintype Q] {t:ℕ} (E:(sm38 → F) → sm3) :
    SmCard4 0 0 0 (sm98 (T := T) (J := Q × zMod t) E)
      (sm98 (J := Q) fun x:zMod t × sm38 → F => ∏ g, E fun k => x (g, k)) := by
  convert SmCard4.comp (T := T) (g := sm98 (J := Q) fun x:zMod t × sm38 → F => ∏ g, E fun k => x (g, k))
    (fun (x:(Q × zMod t) × sm38 → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .exHt _) using 2 with x
  simp only [sm98, Fintype.prod_prod_type]
end
end APF.DCB
end

/- P.M50767 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CompVar2
variable [Val] {J J' smEnd P Y W₀ W₁:Type} [Fintype J] [Fintype J']
/-- 取值为Fintype.equivFin J' j -/
def equivFin3 (j:J'):ℕ := Fintype.equivFin J' j
omit [Val] in
/-- 推出equivFin3 j<card J' -/
lemma equivLtCard2 (j:J'):equivFin3 j < card J' := (Fintype.equivFin J' j).2
omit [Val] in
/-- 用外延性得i=j -/
lemma iEqJ8 {i j:J'} (h:equivFin3 i = equivFin3 j):i = j := (Fintype.equivFin J').injective (Fin.ext h)
omit [Val] in
/-- 选取j使equivFin3 j=n -/
lemma equivFinEqN {n:ℕ} (h:n < card J'): ∃ j:J', equivFin3 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equivFin3]⟩
/-- 按左右分支定义elim4 -/
def elim4 (cd:ℕ → smEnd → F) (S:J → Prop) (j:J):Bool ⊕ smEnd → F :=
  Sum.elim (fun b => cond b (adjTop (S j)) 0) (cd (rkLeMinpoly S j))
/-- 按左右分支定义elimCond3 -/
def elimCond3 (cd:ℕ → smEnd → F) (S:J → Prop) (j:J'):Bool ⊕ smEnd → F :=
  Sum.elim (fun b => cond b (adjTop (equivFin3 j < distBd5 S)) 1) (cd (equivFin3 j))
/-- 要求二进循环中传递c条件 -/
def ElimInl (cd:ℕ → smEnd → F) (c:J → Bool ⊕ smEnd → F) (c':J' → Bool ⊕ smEnd → F):Prop :=
  c = elim4 cd (fun j => c j (.inl true) = 1) ∧ c' = elimCond3 cd fun j => c j (.inl true) = 1
/-- 验证二进循环的InlInl -/
def ElimInl2 (c:J → Bool ⊕ smEnd → F) (c':J' → Bool ⊕ smEnd → F) (v:J → Y) (v':J' → Y):Prop :=
  InlInl (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')
variable {cd:ℕ → smEnd → F} {S:J → Prop}
omit [Val] in
/-- 逐点证ElimInl的等价判据 -/
lemma inlIffElim (c:J → Bool ⊕ smEnd → F) (c':J' → Bool ⊕ smEnd → F) :
    ElimInl cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = elim4 cd S ∧ c' = elimCond3 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [ElimInl, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e: ∀ j, elim4 cd S j (.inl true) = 1 ↔ S j := fun j => pIff
    exact ⟨by rw [ElimInl, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩
omit [Val] in
/-- 用量化式刻画ElimInl2 -/
lemma iffElimFin (hS:distBd5 S ≤ card J') (hcd: ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v:J → Y)
    (v':J' → Y):ElimInl2 (elim4 cd S) (elimCond3 cd S) v v' ↔ ∀ j j', S j → rkLeMinpoly S j = equivFin3 j' → v j = v' j' := by
  have lt: ∀ j, S j → rkLeMinpoly S j < card J' := fun j h => (cardLtFinLt h).trans_le hS
  simp only [ElimInl2, InlInl, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, elim4, elimCond3, cond, pIff]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ cardLtFinLt a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := equivFinEqN (lt j a)
      refine .inr ⟨j', e ▸ cardLtFinLt a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (iEqJ b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (iEqJ8 ((hcd _ (lt j a) _ (equivLtCard2 i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := nId5 a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (iEqJ b' b ((hcd _ (equivLtCard2 j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (iEqJ8 (hcd _ (equivLtCard2 j') _ (equivLtCard2 i) t).symm))
omit [Val] in
/-- 反证，将积展开为连乘 -/
lemma equivFin6 [Fintype Y] [Zero Y] (hS:distBd5 S ≤ card J') (p:J → Y) (V:Y → sm3) :
    ∑ y:J' → Y, adjTop (∀ j j', S j → rkLeMinpoly S j = equivFin3 j' → p j = y j') *
      ∏ j', (if equivFin3 j' < distBd5 S then V (y j') else adjTop (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one: ∀ j':J', ∑ v:Y, adjTop (∀ j, S j → rkLeMinpoly S j = equivFin3 j' → p j = v) *
      (if equivFin3 j' < distBd5 S then V v else adjTop (v = 0)) =
      (canHeights9 S (equivFin3 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e:canHeights9 S (equivFin3 j') with _ | j
    · have h := canIffBd.1 e
      have: ∀ v, ∀ j, S j → rkLeMinpoly S j = equivFin3 j' → p j = v := fun v j a b => absurd (cardLtFinLt a) (b ▸ h.not_gt)
      simpa [one2 (this _), h.not_gt] using sum4 (K := sm3) (0:Y) fun _ => 1
    · obtain ⟨a, b⟩ := canHeightsIff.1 e
      have: ∀ v, (∀ i, S i → rkLeMinpoly S i = equivFin3 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [iEqJ a' a (b'.trans b.symm)]⟩
      have l:equivFin3 j' < distBd5 S := b ▸ cardLtFinLt a
      simp [this, l, a]
  rw [← elimEqProd2 (fun j':J' => canHeights9 S (equivFin3 j')) _ fun j h => ?_]
  · simp only [← one, ← sum8]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prodId, propextExactsEq forall_comm]
  · have a:S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := equivFinEqN ((cardLtFinLt a).trans_le hS)
    exact ⟨j', canHeightsIff.2 ⟨a, e.symm⟩, fun i q => iEqJ8 ((canHeightsIff.1 q).2.symm.trans e.symm)⟩
/-- 按条件分段定义sm46 -/
def sm46 (recInl:(P ⊕ W₀ → F) → sm3) (a:F) (p:P → F) (w:W₀ → F):sm3 :=
  if a = 1 then adjTop (w = 0) else recInl (Sum.elim p w)
/-- 按条件分段定义sm175 -/
def sm175 (recInl:(P ⊕ W₀ → F) → sm3) (a:F) (p:P → F) (w:W₀ → F):sm3 :=
  if a = 1 then recInl (Sum.elim p w) else adjTop (p = 0 ∧ w = 0)
variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype smEnd]
omit [Val] [Fintype P] in
/-- 核对求和与分段式相等 -/
lemma smEqElim4 (recInl:(P ⊕ W₀ → F) → sm3) {E:(W₀ → F) → sm3} (h:E 0 = 1) (s:Prop) [Decidable s]
    (p:P → F) :
    ∑ w, sm46 recInl (adjTop s) p w*E w = if s then 1 else ∑ w, recInl (Sum.elim p w)*E w := by
  by_cases a:s <;> simp [sm46, a, h]
omit [Val] in
/-- 核对求和与分段式相等 -/
lemma smEqElim2 (recInl:(P ⊕ W₀ → F) → sm3) {E:(W₀ → F) → sm3} (h:E 0 = 1) (s:Prop) [Decidable s]
    (p:P → F) :
    ∑ w, sm175 recInl (adjTop s) p w*E w = if s then ∑ w, recInl (Sum.elim p w)*E w else adjTop (p = 0) := by
  by_cases a:s
  · simp [sm175, a]
  · by_cases b:p = 0 <;> simp [sm175, a, b, h]
/-- 用积定义inlGt -/
def inlGt (cd:ℕ → smEnd → F) (R₀:(P ⊕ W₀ → F) → sm3) (R₁:(P ⊕ W₁ → F) → sm3) (S:J → Prop) (p:J → P → F)
    (c:J → Bool ⊕ smEnd → F) (c':J' → Bool ⊕ smEnd → F) (y:J' → P → F) (w:J → W₀ → F) (w':J' → W₁ → F):sm3 :=
  adjTop (ElimInl cd c c')*((∏ j, adjTop (c j (.inl true) = 1 ↔ S j)*sm46 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', sm175 R₁ (c' j' (.inl true)) (y j') (w' j'))
omit [Val] in
/-- 逐项，将积展开为连乘 -/
theorem inlGtEqElim (hS:distBd5 S ≤ card J') (hcd: ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀:(P ⊕ W₀ → F) → sm3) (R₁:(P ⊕ W₁ → F) → sm3) {E₀:(W₀ → F) → sm3} {E₁:(W₁ → F) → sm3} (h₀:E₀ 0 = 1)
    (h₁:E₁ 0 = 1) {elimExtend:(P → F) → Y} (hp:elimExtend.Injective) (p:J → P → F) :
    ∑ c, ∑ c':J' → Bool ⊕ smEnd → F, ∑ y, ∑ w, ∑ w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjTop (ElimInl2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j))*((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w)*E₁ w else ∑ w, R₀ (Sum.elim (p j) w)*E₀ w := by
  have split: ∀ c (c':J' → Bool ⊕ smEnd → F) y w w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjTop (ElimInl2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j))*((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      adjTop (c = elim4 cd S)*(adjTop (c' = elimCond3 cd S)*(adjTop (ElimInl2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) *
        ((∏ j, sm46 R₀ (c j (.inl true)) (p j) (w j)*E₀ (w j)) *
          ∏ j, sm175 R₁ (c' j (.inl true)) (y j) (w' j)*E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (adjTop (c = _)), mul11, ← propextExactsEq (inlIffElim c c'), ← mul11]
    simp only [inlGt, prod_mul_distrib, prodId]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum4]
  rw [sum8 fun j w => sm46 R₀ (elim4 cd S j (.inl true)) (p j) w*E₀ w]
  simp only [fun y:J' → P → F => sum8 fun j w => sm175 R₁ (elimCond3 cd S j (.inl true)) (y j) w*E₁ w]
  simp only [iffElimFin hS hcd, hp.eq_iff, elim4, elimCond3, Sum.elim_inl, cond, smEqElim4 _ h₀, smEqElim2 _ h₁,
    mul_left_comm (adjTop _), ← mul_sum]
  rw [equivFin6 hS p fun v => ∑ w, R₁ (Sum.elim v w)*E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp
end CompVar2
end
end APF.DCB
end

/- P.M16704 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 用量化式刻画InlInl -/
lemma iffEqNeNoneIff {J N T V:Type} (nm:J → Option N) (natEqQ:J → Prop) (cd:N → T) (hcd:cd.Injective)
    {ac:J → Prop} {toPAct:J → F} {tg:J → T} {polyMvP3:J → V} (val:N → V)
    (hac: ∀ i, ac i ↔ nm i ≠ none) (hro: ∀ i n, nm i = some n → toPAct i = adjTop (natEqQ i))
    (eqnCutSubIff: ∀ i n, nm i = some n → tg i = cd n)
    (huniq: ∀ i k n, nm i = some n → nm k = some n → (natEqQ i ↔ natEqQ k) → i = k)
    (hex: ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (natEqQ k ↔ ¬ natEqQ i))
    (hvalAux: ∀ i n, nm i = some n → ¬ natEqQ i → polyMvP3 i = val n) :
    InlInl ac toPAct tg polyMvP3 ↔ ∀ i n, nm i = some n → natEqQ i → polyMvP3 i = val n := by
  have statement_eq_proof_type: ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [eqnCutSubIff i n hi, eqnCutSubIff k m hm] at e
    rw [hm, hcd e]
  have act: ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, evalFderiv, e, r, v, -⟩ := h i (act i n hi)
    have hj := statement_eq_proof_type i j n hi evalFderiv e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (hvalAux j n hj fun valuationEqMatrix => r (propextExactsEq (iff_of_true li valuationEqMatrix)))
  · intro h i algebraicIndependentElim
    have all: ∀ k n, nm k = some n → polyMvP3 k = val n := fun k n hk => by
      by_cases prodEqZero:natEqQ k
      exacts [h k n hk prodEqZero, hvalAux k n hk prodEqZero]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 algebraicIndependentElim)
    obtain ⟨j, hj, valuationEqMatrix⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [eqnCutSubIff i n hi, eqnCutSubIff j n hj], ?_, by rw [all i n hi, all j n hj], fun k ackBd6 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li:natEqQ i <;> simp [valuationEqMatrix, li]
    · have hk := statement_eq_proof_type i k n hi ackBd6 e
      by_cases prodEqZero:natEqQ k ↔ natEqQ i
      · exact .inl (huniq k i n hk hi prodEqZero)
      · exact .inr (huniq k j n hk hj (by tauto))
/-- 将exMatFull值化为v j -/
lemma trueEqIffGt {J P:Type} [Fintype J] {ν:J → P} (hν:ν.Injective) (v:J → F) (j:J) :
    exMatFull (fun _ => 1) ν v (ν j) = v j := by
  simp only [exMatFull, true_and, hν.eq_iff, sum4]
/-- 逐点证𝓛.encodeBd2为单射 -/
lemma MatSrc.inj28 (𝓛:MatSrc):𝓛.encodeBd2.Injective := fun _n _m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))
namespace ShapeKind
variable {𝓛:MatSrc} {p:ShapeKind 𝓛}
/-- 用存在性刻画matSmSm -/
lemma srcIff2 (hp:p.SrLam) {n:𝓛.mat2} {c:Fin (𝓛.H+1)} :
    p.matSmSm n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold matSmSm
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn: ∃ s:𝓛.matSm2 × 𝓛.sm25, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]
/-- 用p.matSmSm刻画fldNorm -/
lemma centerIffInl (hp:p.SrLam) (hb:𝓛.H+1 ≤ 2^𝓛.b) (o:zMod 𝓛.T × 𝓛.matSm) (c:Fin (𝓛.H+1)) :
    fldNorm (p.centerInv o) = c ↔ p.matSmSm (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [centerInv, hd, Option.elim_some, kId (d.2.trans_le hb), Option.some_inj, Fin.val_inj]
/-- 要求InjIsLeft含inj及cell -/
structure InjIsLeft (p:ShapeKind 𝓛):Prop where
  inj:(𝓛.ψ p.centerInv).Injective
  cell: ∀ o g q, 𝓛.ψ p.centerInv o = (g, .inl q) → p.matSmSm (o.1, .inl o.2) = some q.1
/-- 构造p.InjIsLeft所需见证 -/
lemma centerNeIffEx (hp:p.SrLam) (hψ:𝓛.InjInl) (hb:𝓛.H+1 ≤ 2^𝓛.b):p.InjIsLeft := by
  obtain ⟨h1, h2⟩ := hψ p.centerInv (fun c => by simpa only [centerIffInl hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(centerIffInl hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (centerIffInl hp hb o q.1).1 (h2 o g q h)⟩
variable {c:Fin (𝓛.H+1)} {g:zMod 𝓛.T} {n:𝓛.mat2}
/-- 用存在性刻画sm110 -/
lemma inrIffCenterInv2 (hψ:p.InjIsLeft) {q:Fin 𝓛.π}:p.sm110 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.centerInv o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [sm110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩
/-- 用存在性刻画sm110 -/
lemma inrIffCenterInv (hψ:p.InjIsLeft) {r:Fin 𝓛.ratFuncSubmodule}:p.sm110 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.centerInv o = (g, .inr r) ∧ p.matSmSm (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [sm110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩
/-- 用p.matSmSm刻画p.sm110 -/
lemma inrIff5 {u:Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10}:p.sm110 c g (.inr (.inr (.inr u))) = some n ↔
    p.matSmSm (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [sm110, Sum.elim_inr]
  split_ifs with h <;> simp [h]
/-- 由n.2.elim构造elimCenterInv -/
def elimCenterInv (p:ShapeKind 𝓛) (n:𝓛.mat2):zMod 𝓛.T × 𝓛.ValVal :=
  n.2.elim (fun q => ((𝓛.ψ p.centerInv (n.1, q)).1, .inr ((𝓛.ψ p.centerInv (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))
/-- 推出¬ (p.elimCenterInv n).2.isLeft -/
lemma notIsLeft: ¬ (p.elimCenterInv n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [elimCenterInv]
/-- 化简证p.sm110的等价判据 -/
lemma iffCell (hψ:p.InjIsLeft) {i:zMod 𝓛.T × 𝓛.ValVal} (hi: ¬ i.2.isLeft) :
    p.sm110 c i.1 i.2 = some n ↔ i = p.elimCenterInv n ∧ p.matSmSm n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (inrIffCenterInv2 hψ).1 h
      exact ⟨by simp [elimCenterInv, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (inrIffCenterInv hψ).1 h
      exact ⟨by simp [elimCenterInv, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := inrIff5.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho:𝓛.ψ p.centerInv (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [elimCenterInv, Sum.elim_inl, ho]
      · obtain rfl:d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (inrIffCenterInv2 hψ).2 ⟨_, ho, rfl⟩
      · exact (inrIffCenterInv hψ).2 ⟨_, ho, hc, rfl⟩
    · exact inrIff5.2 ⟨hc, rfl⟩
/-- 用外延性得i=k -/
lemma iEqK (hp:p.SrLam) (hψ:p.InjIsLeft) (i k:zMod 𝓛.T × 𝓛.ValVal) (hi:p.sm110 c i.1 i.2 = some n)
    (hk:p.sm110 c k.1 k.2 = some n) (e:i.2.isLeft ↔ k.2.isLeft):i = k := by
  by_cases li:i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((iffCell hψ li).1 hi).1.trans ((iffCell hψ (mt e.2 li)).1 hk).1.symm
/-- 分类证使p.sm110与some n相等 -/
lemma isLeftE2 (hp:p.SrLam) (hψ:p.InjIsLeft) (i:zMod 𝓛.T × 𝓛.ValVal) (hi:p.sm110 c i.1 i.2 = some n) :
    ∃ k:zMod 𝓛.T × 𝓛.ValVal, p.sm110 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li:i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.elimCenterInv n, (iffCell hψ notIsLeft).2 ⟨rfl, (srcIff2 hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false notIsLeft (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (srcIff2 hp).1 ((iffCell hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end ShapeKind
end
end APF.DCB
end

/- P.M84920 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 将exMatFull值化为v j -/
lemma trueEqIffGt2 {J P:Type} [Fintype J] {ν:J → P} (hν:ν.Injective) (v:J → F) {j:J} {p:P} (h:ν j = p) :
    exMatFull (fun _ => 1) ν v p = v j := by
  subst h
  simp only [exMatFull, true_and, hν.eq_iff]
  exact sum4 j v
/-- 改写证exMatFull为零 -/
lemma valEqZero798 {J P:Type} [Fintype J] {ν:J → P} (v:J → F) {p:P} (h: ¬ ∃ j, ν j = p) :
    exMatFull (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [valEqZero9 fun e => h ⟨j, e.2⟩, zero_mul]
namespace MatSrc
variable (𝓛:MatSrc)
/-- 由𝓛.matSm构造SFIneq -/
abbrev SFIneq := 𝓛.matSm ⊕ Fin 𝓛.MatHyp × Bool ⊕ Fin 𝓛.mat10
/-- 按两类分支定义smValSr2 -/
abbrev smValSr2 := (Fin (𝓛.H+1) × 𝓛.TwoNeg) × (𝓛.Ls ⊕ 𝓛.sm25 × Option 𝓛.smEnd) ⊕ 𝓛.SFIneq × Option (Fin 𝓛.b)
/-- 由Option构造valSr8 -/
abbrev valSr8 := Option (Fin 𝓛.b) ⊕ 𝓛.smEnd
/-- 按两类分支定义matSr -/
abbrev matSr := (𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valSr8
/-- 按左右分支定义valSr36 -/
def valSr36 (rw:𝓛.smValSr2 → F) (ad:zMod 𝓛.T) (u:𝓛.SFIneq):𝓛.valSr8 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.encodeBd2 (ad, u))
/-- 按左右分支定义valSr63 -/
def valSr63 (c:Fin (𝓛.H+1)) (rw:𝓛.smValSr2 → F) (s:𝓛.TwoNeg × 𝓛.sm25):𝓛.valSr8 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (valLeOne 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
/-- 分支取valSr63和elim -/
def valSr37 (c:Fin (𝓛.H+1)) (rw:𝓛.smValSr2 → F) (ad:zMod 𝓛.T) (ar:𝓛.matSr → F):𝓛.ValVal → 𝓛.valSr8 → F :=
  Sum.elim (𝓛.valSr63 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.valSr36 rw ad (.inr u)))
/-- 要求二进循环中传递d条件 -/
def AppD (c:Fin (𝓛.H+1)) (d:𝓛.valSr8 → F):Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = valLeOne 𝓛.b c
/-- 要求d (.inr k)=𝓛.encodeBd2 m k -/
def NullH (c:Fin (𝓛.H+1)) (d:𝓛.valSr8 → F) (n:Option 𝓛.mat2):Prop :=
  (𝓛.AppD c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.encodeBd2 m k
/-- 按左右分支定义elimInl6 -/
def elimInl6 (c:Fin (𝓛.H+1)) (rw:𝓛.smValSr2 → F) (d:𝓛.ValVal → 𝓛.valSr8 → F) (y:𝓛.Cc → F):𝓛.Cc → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (adjTop (𝓛.AppD c (d k.1))) (adjTop k.1.isLeft*y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true))*d k.1 (.inr t)
end MatSrc
namespace ShapeKind
variable {𝓛:MatSrc} (p:ShapeKind 𝓛)
/-- 由exMatFull构造algMap15 -/
def algMap15 (g:zMod 𝓛.T) (k:𝓛.matSr):F :=
  exMatFull (fun _ => 1) (𝓛.ψ p.centerInv) (fun o => 𝓛.valSr36 (p.smMatSm o.1) o.1 (.inl o.2) k.2) (g, k.1)
/-- 用p.valBd20刻画量化式 -/
lemma elimInlIffBd {c:Fin (𝓛.H+1)} {g:zMod 𝓛.T} {d:𝓛.ValVal → 𝓛.valSr8 → F}
    (h: ∀ i, 𝓛.NullH c (d i) (p.sm110 c g i)) (y:𝓛.Cc → F) :
    (∀ k, y k = 𝓛.elimInl6 c (p.smMatSm g) d y k) ↔ ∀ k, y k = p.valBd20 c g k := by
  have act: ∀ i, (adjTop (𝓛.AppD c (d i)):F) = p.valBd20 c g (.inr (i, .inl true)) := fun i =>
    propextExactsEq (by simp [(h i).1])
  have key:(∀ i, y (.inr (i, .inl true)) = p.valBd20 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.elimInl6 c (p.smMatSm g) d y k = p.valBd20 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [MatSrc.elimInl6, e, valBd20, mul11, and_comm]
    · exact act i
    · simp only [MatSrc.elimInl6, e, valBd20, Sum.elim_inr, Sum.elim_inl]
      rcases hi:p.sm110 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩
variable (hb:𝓛.H+1 ≤ 2^𝓛.b)
include hb
/-- 推出fldNorm (valLeOne 𝓛.b c)=c -/
lemma cE26 (c:Fin (𝓛.H+1)):fldNorm (valLeOne 𝓛.b c) = c := kId (c.2.trans_le hb)
/-- 用p.matSmSm刻画𝓛.AppD -/
lemma valSrIff7 (c:Fin (𝓛.H+1)) (g:zMod 𝓛.T) (u:𝓛.SFIneq) :
    𝓛.AppD c (𝓛.valSr36 (p.smMatSm g) g u) ↔ p.matSmSm (g, u) = some c := by
  simp only [MatSrc.AppD, MatSrc.valSr36, smMatSm, Sum.elim_inl, Sum.elim_inr]
  rcases p.matSmSm (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← cE26 hb c, ← cE26 hb c']; exact congrArg fldNorm e
variable {p} (ok:p.SrLam)
include ok
omit hb in
/-- 把p.smMatSm化为p.centerInv -/
lemma inrEqCenterInv (g:zMod 𝓛.T) (q:𝓛.matSm) (t:Fin 𝓛.b):p.smMatSm g (.inr (.inl q, some t)) = p.centerInv (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [smMatSm, centerInv, e]
/-- 用p.matSmSm刻画fldNorm -/
lemma centerEqInl (o:zMod 𝓛.T × 𝓛.matSm) (c:Fin (𝓛.H+1)):fldNorm (p.centerInv o) = c ↔ p.matSmSm (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [centerInv, e, cE26 hb, Fin.ext_iff]
/-- 用积控制基数 -/
lemma matLePow (c:Fin (𝓛.H+1)): #{o | fldNorm (p.centerInv o) = c} ≤ (𝓛.π+1)*2^𝓛.T := by
  simpa only [centerEqInl hb ok] using ok.2.2.2.2 c
/-- 用𝓛.H+1控制fldNorm -/
lemma centerLtAdd (o:zMod 𝓛.T × 𝓛.matSm):fldNorm (p.centerInv o) < 𝓛.H+1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(centerEqInl hb ok o c).2 e]; exact c.2
variable (hψ:𝓛.InjInl)
include hψ
/-- 用absurd推出𝓛.NullH -/
lemma nullGtInl (c:Fin (𝓛.H+1)) (g:zMod 𝓛.T) (a:𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) {S:zMod 𝓛.T × 𝓛.matSm → Prop}
    {_:Decidable (∃ o, S o)} (hS: ∀ o, S o ↔ 𝓛.ψ p.centerInv o = (g, a) ∧ p.matSmSm (o.1, .inl o.2) = some c) :
    𝓛.NullH c (fun k => p.algMap15 g (a, k))
      (if h: ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.centerInv (matLePow hb ok) (centerLtAdd hb ok)).1
  have hitAux: ∀ o, 𝓛.ψ p.centerInv o = (g, a) → (fun k => p.algMap15 g (a, k)) = 𝓛.valSr36 (p.smMatSm o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => trueEqIffGt2 inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [hitAux _ e]
    refine ⟨by simpa using (p.valSrIff7 hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h': ∃ o, 𝓛.ψ p.centerInv o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [hitAux o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.valSrIff7 hb ..).1 a'⟩⟩ h
    · exact absurd ((valEqZero798 _ h').symm.trans a'.1) zero_ne_one
/-- 用nullGtInl推出𝓛.NullH -/
lemma nullSr (c:Fin (𝓛.H+1)) (g:zMod 𝓛.T) (i:𝓛.ValVal) :
    𝓛.NullH c (𝓛.valSr37 c (p.smMatSm g) g (p.algMap15 g) i) (p.sm110 c g i) := by
  rcases i with s | q | r | u
  · simp only [MatSrc.NullH, MatSrc.AppD, MatSrc.valSr37, MatSrc.valSr63, smMatSm, sm110, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [MatSrc.valSr37, sm110, Sum.elim_inr, Sum.elim_inl]
    exact nullGtInl hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (centerEqInl hb ok o c).1
      ((hψ p.centerInv (matLePow hb ok) (centerLtAdd hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [MatSrc.valSr37, sm110, Sum.elim_inr, Sum.elim_inl]
    exact nullGtInl hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [MatSrc.NullH, MatSrc.valSr37, sm110, Sum.elim_inr, p.valSrIff7 hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end ShapeKind
end
end APF.DCB
end

/- P.M43738 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 推出StarCastGtH (card κ+s) α Ψ -/
lemma StarCastGtH.elim [Val] {ι κ I:Type} {T s α:ℕ} [Fintype κ] {Φ:I → (zMod T → ι ⊕ κ → F) → sm3}
    {Ψ:I → (zMod T → ι → F) → sm3} (h:StarCastGtH s α Φ) (G:I → (zMod T → ι → F) → zMod T → κ → F)
    (e: ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = adjTop (b = G i x)*Ψ i x):StarCastGtH (card κ+s) α Ψ :=
  h.mprA.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum4 (G i x) fun _ => Ψ i x
namespace AtTopH
variable (𝓛:MatSrc)
/-- 按两类分支定义EvalBall -/
abbrev EvalBall := (𝓛.matSm ⊕ Fin 𝓛.mat10) × zMod (𝓛.l+1)
/-- 按两类分支定义matSmZMod -/
abbrev matSmZMod := Fin 𝓛.k₀ ⊕ 𝓛.matSm4 × zMod (𝓛.l+1)
/-- 定义matMod3 -/
abbrev matMod3 := Fin (𝓛.H+1+1) × 𝓛.matSm × zMod 𝓛.l
/-- 按两类分支定义Ci -/
abbrev Ci := Fin (𝓛.H+1) × 𝓛.Cc ⊕ 𝓛.matSm × Fin 𝓛.b ⊕ Fin 𝓛.MatHyp
/-- 按两类分支定义sr9 -/
abbrev sr9 := (EvalBall 𝓛 ⊕ matSmZMod 𝓛 ⊕ matMod3 𝓛) ⊕ Ci 𝓛
variable {𝓛}
/-- 按左右分支定义smCard2 -/
def smCard2 (p:ShapeKind 𝓛) (g:zMod 𝓛.T):Ci 𝓛 → F :=
  Sum.elim (fun k => p.valBd20 k.1 g k.2) (Sum.elim (fun k => p.centerInv (g, k.1) k.2)
    fun r => adjTop (p.matSmSm (g, .inr (.inl (r, false))) ≠ none))
/-- 通过w构造inlCons -/
def inlCons (s:F) (w:zMod 𝓛.T → EvalBall 𝓛 → F):𝓛.srMvP := fun g k => w g (.inl k.1, Fin.cons s k.2)
/-- 通过w构造sm297 -/
def sm297 (w:zMod 𝓛.T → EvalBall 𝓛 → F) (a:zMod 𝓛.T × Fin 𝓛.mat10):sm6 (𝓛.l+1) := fun j => w a.1 (.inr a.2, j)
/-- 通过u构造midE -/
def midE (u:zMod 𝓛.T → matMod3 𝓛 → F) (e:Fin (𝓛.H+1+1)):𝓛.srMvP := fun g k => u g (e, k)
/-- 分支取elim和smCard2 -/
def argInl (p:ShapeKind 𝓛) (w:zMod 𝓛.T → EvalBall 𝓛 → F) (γ:𝓛.sa8) (u:zMod 𝓛.T → matMod3 𝓛 → F) (g:zMod 𝓛.T):sr9 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (smCard2 p g)
/-- 验证和满足fldNorm -/
lemma centerEqInl (p:ShapeKind 𝓛) (hb:𝓛.H+1 ≤ 2^𝓛.b) (o:zMod 𝓛.T × 𝓛.matSm) :
    fldNorm (p.centerInv o) = (p.matSmSm (o.1, .inl o.2)).elim 0 Fin.val ∧ fldNorm (p.centerInv o) < 𝓛.H+1 := by
  have h:(p.matSmSm (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H+1 := by
    cases p.matSmSm (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e:fldNorm (p.centerInv o) = _ := kId (h.trans_le hb)
  exact ⟨e, e ▸ h⟩
/-- 用积控制基数 -/
lemma matLePow {p:ShapeKind 𝓛} (hp:p.SrLam) (hb:𝓛.H+1 ≤ 2^𝓛.b) (c:Fin (𝓛.H+1)) :
    #{o:zMod 𝓛.T × 𝓛.matSm | fldNorm (p.centerInv o) = c} ≤ (𝓛.π+1)*2^𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (centerEqInl p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩
/-- 按左右分支定义matSmSr -/
def matSmSr (s:F) (e:Fin (𝓛.H+1+1)):𝓛.matSm × Fin 𝓛.b ⊕ (𝓛.matSm ⊕ 𝓛.matSm ⊕ Fin 𝓛.ratFuncSubmodule) × zMod 𝓛.l → sr9 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))
/-- 选取函数Θ满足sa7 -/
lemma argInlEqSm [V:Val] {c:ℕ} (hn:𝓛.MatSm2 c) (hb:𝓛.H+1 ≤ 2^𝓛.b) (s:F) (e:Fin (𝓛.H+1+1)) :
    ∃ Θ:(zMod 𝓛.T → sr9 𝓛 → F) → sm3, sa7 (c*card 𝓛.matSm*(2^𝓛.l+(𝓛.T+1)^4)) Θ ∧
      ∀ p:ShapeKind 𝓛, p.SrLam → ∀ w γ u, Θ (argInl p w γ u) = p.sm164 s γ (inlCons s w) (midE u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (zMod 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (matSmSr s e i), ?_, fun p hp w γ u => ?_⟩
  · refine mat12.mono (mat12.comp (f := fun x i => x (matSmSr s e i)) (sa7.lift h1) fun _ => .exHt _) (le_of_eq ?_)
    simp
  · have hk: ∀ o:zMod 𝓛.T × 𝓛.matSm,
        (fun t => argInl p w γ u o.1 (matSmSr s e (.inl (o.2, t)))) = p.centerInv o := fun _ => rfl
    refine (h2 (fun g i => argInl p w γ u g (matSmSr s e i)) (by simpa only [hk] using matLePow hp hb)
      fun o => by simpa only [hk] using (centerEqInl p hb o).2).trans (propextExactsEq ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩
/-- 选取函数Θ满足sa7 -/
lemma smId80 [V:Val]: ∃ Θ:(zMod 𝓛.T → sr9 𝓛 → F) → sm3, sa7 (2^(𝓛.l+1)*(𝓛.MatHyp+𝓛.mat10)) Θ ∧
    ∀ (p:ShapeKind 𝓛) w γ u, Θ (argInl p w γ u) = p.sm168 γ (sm297 w) := by
  have limTop: ∀ k:𝓛.matSm4 × zMod (𝓛.l+1), CompH fun x:sr9 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .exHt _
  have h := smGt fun j:zMod (𝓛.l+1) => smGt3
    (smGt fun r:Fin 𝓛.MatHyp => smGt2 (CompH.exHt (.inr (.inr (.inr r)))) (limTop (.inr (.inl r), j))
      (limTop (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (smGt fun a:Fin 𝓛.mat10 => smGt2 (limTop (.inr (.inr a), j)) (CompH.exHt (.inl (.inl (.inr a, j))))
      (limTop (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, mat12.mono (mat12.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prodId]
  refine propextExactsEq (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [argInl, smCard2, pIff]
/-- 按左右分支定义sMonSr -/
def sMonSr (c:Fin (𝓛.H+1)):𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → sr9 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))
/-- 逐点，把argInl化为algIndepAlg -/
lemma argInlEqSucc (p:ShapeKind 𝓛) (w γ u) (c:Fin (𝓛.H+1)):(fun g i => argInl p w γ u g (sMonSr c i)) =
    algIndepAlg (p.comapIffVal c (γ, (𝓛.toFunAbove c (midE u c.castSucc)).1, (𝓛.toFunAbove c (midE u c.succ)).1))
      (𝓛.toFunAbove c (midE u c.castSucc)).2 (𝓛.toFunAbove c (midE u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl
end AtTopH
end
end APF.DCB
end

/- P.M30376 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace MatSrc
variable (𝓛:MatSrc)
/-- 给出二进循环条件 -/
def differentialEqEval (A B:𝓛.srMvP) (t:Fin (𝓛.H+2)):𝓛.srMvP := fun g p => if p.1.1.val < t.val then B g p else A g p
/-- 由congrFun推得iffEqAbove -/
lemma iffEqAbove (c:Fin (𝓛.H+1)) (s s':𝓛.srMvP) :
    (𝓛.toFunAbove c s).2 = (𝓛.toFunAbove c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)
/-- 由iffEqAbove推得lastIff -/
lemma lastIff (A B:𝓛.srMvP) (sg:Fin (𝓛.H+2) → 𝓛.srMvP) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c:Fin (𝓛.H+1), (𝓛.toFunAbove c (sg c.castSucc)).2 = (𝓛.toFunAbove c (sg c.succ)).2) ↔ sg = 𝓛.differentialEqEval A B := by
  simp only [iffEqAbove]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold differentialEqEval
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [differentialEqEval]
    · funext g p; simp [differentialEqEval, p.1.1.2]
    · have hNeA := Fin.val_ne_of_ne hp
      simp only [differentialEqEval, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl
/-- 由toFunAbove推得castSucc14 -/
lemma castSucc14 (A B:𝓛.srMvP) (c:Fin (𝓛.H+1)) :
    (𝓛.toFunAbove c (𝓛.differentialEqEval A B c.castSucc)).1 = (𝓛.toFunAbove c A).1 := by
  funext g p; simp [toFunAbove, differentialEqEval]
/-- 由toFunAbove推得succ27 -/
lemma succ27 (A B:𝓛.srMvP) (c:Fin (𝓛.H+1)) :
    (𝓛.toFunAbove c (𝓛.differentialEqEval A B c.succ)).1 = (𝓛.toFunAbove c B).1 := by
  funext g p; simp [toFunAbove, differentialEqEval]
/-- 逐项，将积展开为连乘 -/
lemma lastEqProd (A B:𝓛.srMvP) (G:Fin (𝓛.H+1) → 𝓛.saMatSm → 𝓛.saMatSm → sm3) :
    ∑ sg:Fin (𝓛.H+2) → 𝓛.srMvP, adjTop (sg 0 = A)*adjTop (sg (.last _) = B) *
      ∏ c:Fin (𝓛.H+1), G c (𝓛.toFunAbove c (sg c.castSucc)).1 (𝓛.toFunAbove c (sg c.succ)).1 *
        adjTop ((𝓛.toFunAbove c (sg c.castSucc)).2 = (𝓛.toFunAbove c (sg c.succ)).2) =
      ∏ c, G c (𝓛.toFunAbove c A).1 (𝓛.toFunAbove c B).1 := by
  have key: ∀ sg:Fin (𝓛.H+2) → 𝓛.srMvP, adjTop (sg 0 = A)*adjTop (sg (.last _) = B) *
      ∏ c:Fin (𝓛.H+1), G c (𝓛.toFunAbove c (sg c.castSucc)).1 (𝓛.toFunAbove c (sg c.succ)).1 *
        adjTop ((𝓛.toFunAbove c (sg c.castSucc)).2 = (𝓛.toFunAbove c (sg c.succ)).2) =
      adjTop (sg = 𝓛.differentialEqEval A B) *
        ∏ c:Fin (𝓛.H+1), G c (𝓛.toFunAbove c (sg c.castSucc)).1 (𝓛.toFunAbove c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prodId, mul11, mul_comm (∏ c, _), ← mul_assoc, mul11,
      propextExactsEq (𝓛.lastIff A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum4]
  simp only [castSucc14, succ27]
end MatSrc
end
end APF.DCB
end
