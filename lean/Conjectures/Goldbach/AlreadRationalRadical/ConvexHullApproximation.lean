import Conjectures.Goldbach.AlreadRationalRadical.IntegratedColumnModels
import Conjectures.Goldbach.AlreadRationalRadical.CoordinateMasks
import Conjectures.Goldbach.AlreadRationalRadical.PermutationReduction

/-! 以有限点集的凸包逼近平面约束，估计逼近误差和系数大小。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType81 {T:Sort*} (_:T) := T

/- P.M44394 -/
section
namespace APF.DCB.ParSpan
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {l a cardFac:ℕ} {𝓜:MidSum l} (e: ∀ k, 𝓜.NumRk4 k ↪ Fin (a+1)) (cd:𝓜.mid6 → Fin cardFac → F)
variable {X Λ C T matSm2:Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matSm2] {J M:ℕ} (γ:ℕ)
variable (st:X → Λ → Option (Option T)) (op:X → C → (Λ → sm6 l) → sm3)
/-- 取值为matSm2×Fin (2^(M-j)) -/
abbrev MatAct (matSm2:Type) (J M:ℕ) (j:Fin (J+1)):Type := matSm2 × Fin (2^(M-j))
/-- 取值为arActA (st v) (op v) -/
def arSm (v:X):Bool → C ⊕ Λ → Prop := arActA (st v) (op v)
/-- 由equivFin2构造equivSm -/
def equivSm (j:matSm2) (p:lstFac2 J M):Option X := equivFin2 γ (arSm st op) (MatAct matSm2 J M) ⟨p.1, j, p.2⟩
/-- 用bind定义bindHeights -/
def bindHeights (j:matSm2) (s:lstFac J M):Option T :=
  (equivSm γ st op j s.1).bind fun v => (canHeights9 (arSm st op v true) s.2).bind (intOnGtNorm (st v))
/-- 用elim定义elimHeights -/
def elimHeights (cl:Option Λ ↪ (Fin J → F)) (j:matSm2) (y:Lst J M γ cardFac l (a+1)):F :=
  (equivSm γ st op j y.1).elim 0 fun v => (canHeights9 (arSm st op v y.2.1) y.2.2.1).elim 0 (cardFac9 e cd (st v) (op v) cl) y.2.2.2
/-- 要求MatSm13要求存在见证 -/
def MatSm13 (matSm2:Type) [Fintype matSm2] (J M:ℕ):Prop := ∀ v, ∃! p:matSm2 × lstFac2 J M, equivSm γ st op p.1 p.2 = some v
variable {γ st op}
/-- 核对积与card matSm2*2^M相等 -/
lemma card60 (h:J ≤ M) (j:Fin (J+1)):card (MatAct matSm2 J M j)*2^j.1 = card matSm2*2^M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
/-- 改写得MatSm13 γ st op matSm2 J M -/
lemma matSm7 (hγ:1 ≤ γ) (hM:J ≤ M) (h1:card (C ⊕ Λ) ≤ 2^J)
    (h:2 * ∑ v, (γ*(1+distBd5 (arSm st op v true))+distBd5 (arSm st op v false)) ≤ card matSm2*(2^M*γ)) :
    MatSm13 γ st op matSm2 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := equivFinE2 (Pl := MatAct matSm2 J M) hγ h1
    (fun j => by rwa [← mul_assoc, card60 hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩
/-- 用积控制distBd5 -/
lemma distBdLe2 {j:matSm2} {p:lstFac2 J M} {v:X} (h:equivSm γ st op j p = some v) (b:Bool) :
    distBd5 (arSm st op v b) ≤ 2^p.1.1*cond b 1 γ := distBdLeH h b
/-- 用存在性刻画bindHeights -/
lemma canHeightsIff3 {j:matSm2} {s:lstFac J M} {t:T}:bindHeights γ st op j s = some t ↔ ∃ v i, equivSm γ st op j s.1 = some v ∧
    canHeights9 (arSm st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [bindHeights, Option.bind_eq_some_iff, intOnGtNorm, Option.join_eq_some_iff]
/-- 用外延性得s=s' -/
lemma sE51 (h:MatSm13 γ st op matSm2 J M) {s s':matSm2 × lstFac J M} {v:X} {i:C ⊕ Λ}
    (c:equivSm γ st op s.1 s.2.1 = some v) (d:canHeights9 (arSm st op v true) s.2.2 = some i)
    (c':equivSm γ st op s'.1 s'.2.1 = some v) (d':canHeights9 (arSm st op v true) s'.2.2 = some i):s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (iId d d')]
/-- 用量化式刻画matSm2 -/
lemma matSmIff2 (h:MatSm13 γ st op matSm2 J M) (t:T) :
    (∃ (j:matSm2) (s:lstFac J M), bindHeights γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := canHeightsIff3.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (canHeightsIff2 (distBdLe2 hp true) (.inr i)).1 (by simp [arSm, arActA, intOnGtNorm, hi])
  exact ⟨j, ⟨p, s⟩, canHeightsIff3.2 ⟨v, i, hp, hs, hi⟩⟩
/-- 用量化式刻画matSm2 -/
lemma matSmIff (h:MatSm13 γ st op matSm2 J M) (t:T) :
    (∀ (j:matSm2) (s:lstFac J M), bindHeights γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, matSmIff2 h]
/-- 使bindHeights与some t相等 -/
lemma exMatSm (h:MatSm13 γ st op matSm2 J M) {t:T} (ht: ∃! p:X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s:matSm2 × lstFac J M, bindHeights γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (matSmIff2 h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, c3A⟩ := canHeightsIff3.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := canHeightsIff3.1 hs'
  cases (hu (v, i) c3A).trans (hu (v', i') d3).symm
  exact sE51 h d1 d2 c1 c2
/-- 二进循环中基数的上界 -/
lemma matSmBd (h:MatSm13 γ st op matSm2 J M) {A:Type} (S:A → T) :
    #{s:matSm2 × lstFac J M | ∃ t, bindHeights γ st op s.1 s.2 = some (S t)} ≤
      #{p:X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p:X × Λ) (s:matSm2 × lstFac J M) => equivSm γ st op s.1 s.2.1 = some p.1 ∧
    canHeights9 (arSm st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, c3A⟩ := canHeightsIff3.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, c3A⟩, c1, c2⟩
  · exact sE51 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2
/-- 整数运算，将ofNat值化为s -/
lemma ofNatEqS (hγ:1 ≤ γ) (j:Fin (J+1)) (b:Bool) (s:Fin (2^j.1*cond b 1 γ)) :
    (Fin.ofNat (2^J*γ+1) s:ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (sub7 (by omega)) (by cases b <;> simp [hγ]))))
/-- 用求和定义sm240 -/
def sm240 (st:X → Λ → Option (Option T)) (op:X → C → (Λ → sm6 l) → sm3) (x:T → sm6 l) (v:X):sm3 :=
  ∑ w:Λ → sm6 l, adjTop (∀ i, IsSaturatedA x (st v i) (w i)) * ∏ c, op v c w
/-- 逐项，将sm138展开为连乘 -/
lemma elim68 {cl:Option Λ ↪ (Fin J → F)} (hl:cl none = 0) (hc:cd.Injective) (h0: ∀ k, cd k ≠ 0) (hγ:1 ≤ γ)
    (hopAux: ∀ v c, op v c = 1 ∨ 𝓜.RelativeAt Λ (op v c)) (x:T → sm6 l) (j:matSm2) :
    sm138 e cd J M γ (Sum.elim (elimHeights e cd γ st op cl j) fun p => (bindHeights γ st op j p.1).elim 0 x p.2) =
      ∏ p:lstFac2 J M, (equivSm γ st op j p).elim 1 (sm240 st op x) := by
  simp only [sm138, Sum.elim_inl, Sum.elim_inr, elimHeights, bindHeights, ofNatEqS hγ _ true, ofNatEqS hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp:equivSm γ st op j p with _ | v
  · refine (srEqIsSaturated e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [arActA]) (by rintro (_ | _) <;> simp [arActA, intOnGtNorm]) (by simp)
      x).trans ?_
    simpa [IsSaturatedA, funext_iff] using sum4 (K := sm3) (0:Λ → sm6 l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact srEqIsSaturated e cd (st v) (op v) (fun s:Fin (2^p.1.1*γ) => canHeights9 (arSm st op v false) s)
      (fun s:Fin (2^p.1.1*1) => canHeights9 (arSm st op v true) s) hl hc h0 (hopAux v) (canHeightsIff2 (distBdLe2 hp false))
      (canHeightsIff2 (distBdLe2 hp true)) (fun _ _ _ p q => Fin.ext (iId p q)) x
/-- 由elimEqProd2推得matSmEqSm -/
lemma matSmEqSm (h:MatSm13 γ st op matSm2 J M) {cl:Option Λ ↪ (Fin J → F)} (hl:cl none = 0) (hc:cd.Injective)
    (h0: ∀ k, cd k ≠ 0) (hγ:1 ≤ γ) (hopAux: ∀ v c, op v c = 1 ∨ 𝓜.RelativeAt Λ (op v c)) (x:T → sm6 l) :
    ∏ j:matSm2, sm138 e cd J M γ (Sum.elim (elimHeights e cd γ st op cl j) fun p => (bindHeights γ st op j p.1).elim 0 x p.2) =
      ∏ v, sm240 st op x v := by
  simp only [elim68 e cd hl hc h0 hγ hopAux]
  rw [← Fintype.prod_prod_type']
  exact elimEqProd2 (fun q:matSm2 × lstFac2 J M => equivSm γ st op q.1 q.2) _ fun v _ => h v
/-- 把求和化为基数 -/
lemma distBdEqAdd: ∑ v, distBd5 (arSm st op v false) =
    #{p:X × Λ | st p.1 p.2 ≠ none} + #{p:X × C | op p.1 p.2 ≠ 1} := by
  simp only [distBd5, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!
/-- 逐项，把和式化为基数 -/
lemma distBdE4: ∑ v, distBd5 (arSm st op v true) = #{p:X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [distBd5, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [arSm, arActA, intOnGtNorm, Option.ne_none_iff_exists', Option.join_eq_some_iff]
/-- 用和控制基数 -/
lemma cardBd87 {sm23 sm49:Type} [Fintype sm23] {st:X → Λ → Option (Option (sm23 ⊕ sm49))}
    (h: ∀ o, ∃! p:X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p:X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card sm23 + #{p:X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)
/-- 用积控制和式 -/
lemma distLeCard2 {Z:ℕ} (hγ:1 ≤ γ) (hZImpl:1 ≤ Z) (h:card (C ⊕ Λ) ≤ 2*Z) :
    ∑ v, (γ*(1+distBd5 (arSm st op v true))+distBd5 (arSm st op v false)) ≤ card X*(5*Z*γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1:distBd5 (arSm st op v true) ≤ 2*Z := (card_le_univ _).trans h
  have h2:distBd5 (arSm st op v false) ≤ 2*Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ hZImpl]
end
end APF.DCB.ParSpan
end

/- P.M12642 -/
section
namespace APF.DCB.ParSpan
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
/-- 实现projectionType81实例 -/
local instance gi785x14x0:projectionType81 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
variable {l a cardFac:ℕ} {𝓜:MidSum l} (e: ∀ k, 𝓜.NumRk4 k ↪ Fin (a+1)) (cd:𝓜.mid6 → Fin cardFac → F)
variable {R X Λ C T matSm2 U:Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matSm2] [Fintype U] {J M γ m N q σ:ℕ}
variable {st:X → Λ → (R → F) → Option (Option T)} {op:X → C → (R → F) → (Λ → sm6 l) → sm3}
omit [Fintype X] in
/-- 按定义验证sm4 -/
lemma smGt87 (hst: ∀ v i, DecCard m (2^m) (st v i)) {s:ℕ}
    (hs:(card Λ+1)*(2*(m+2^m)+16*(2^m)^2) ≤ s) (v:X) (i:Λ) (g:Option (Option T) → F) :
    sm4 s fun κ (_:Unit) => g (st v i κ) :=
  ((hst v i).selA (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl
omit [Fintype X] [Fintype C] in
/-- 按定义验证sm4 -/
lemma smGt55 (hst: ∀ v i, DecCard m (2^m) (st v i)) (hopAux: ∀ v c, DecCard m (2^m) (op v c)) {s:ℕ}
    (hs:(card Λ+1)*(2*(m+2^m)+16*(2^m)^2) ≤ s) (v:X) (c:C)
    (sl:((Λ → sm6 l) → sm3) → Option Λ) (g:((Λ → sm6 l) → sm3) → Option (Option (Option T)) → F) :
    sm4 s fun κ (_:Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((hopAux v c).selA (hst v) sl g).le hs fun _ => rfl
omit [Fintype X] [Fintype C] in
/-- 用smGt55推出sm4 -/
lemma smGt61 (hst: ∀ v i, DecCard m (2^m) (st v i)) (hopAux: ∀ v c, DecCard m (2^m) (op v c)) {s:ℕ}
    (hs:(card Λ+1)*(2*(m+2^m)+16*(2^m)^2) ≤ s) (v:X) (b:Bool) (j:C ⊕ Λ) :
    sm4 s fun κ (_:Unit) => adjTop (arSm (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact smGt55 hst hopAux hs v c (fun _ => none) fun u _ => adjTop (u ≠ 1)
  · exact smGt87 hst hs v i fun u => adjTop (u ≠ none)
  · exact smGt55 hst hopAux hs v c (fun _ => none) fun _ _ => adjTop ((none:Option T) ≠ none)
  · exact smGt87 hst hs v i fun u => adjTop (u.join ≠ none)
omit [Fintype U] in
omit [Fintype X] [Fintype C] in
/-- 用smGt55推出sm4 -/
lemma smGtElim5 (hst: ∀ v i, DecCard m (2^m) (st v i)) (hopAux: ∀ v c, DecCard m (2^m) (op v c)) {s:ℕ}
    (hs:(card Λ+1)*(2*(m+2^m)+16*(2^m)^2) ≤ s) (cl:Option Λ ↪ (Fin J → F))
    (valBd5:Option T → U → F) (v:X) (j:C ⊕ Λ) (k:CoeffZero cardFac l (a+1) J ⊕ U) :
    sm4 s fun κ (_:Unit) => Sum.elim (cardFac9 e cd (st v · κ) (op v · κ) cl j) (valBd5 (intOnGtNorm (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact smGt55 hst hopAux hs v c (fun _ => none) fun u _ => cardFac11 e cd u k
  · exact smGt55 hst hopAux hs v c (fun _ => none) fun u _ => elimInj2 e cd u k
  · exact smGt55 hst hopAux hs v c (elimInj e cd · k.1) fun u o => cl (if o = some none then none else elimInj e cd u k.1) k.2
  · exact smGt55 hst hopAux hs v c (fun _ => none) fun _ _ => valBd5 none k
  · exact smGt87 hst hs v i fun _ => 0
  · exact smGt87 hst hs v i fun _ => 0
  · exact smGt87 hst hs v i fun _ => cl (some i) k.2
  · exact smGt87 hst hs v i fun u => valBd5 u.join k
/-- 用N*q^1020控制和 -/
lemma cardLePow33 [Fact (2 ≤ q)] {S:Type} [Fintype S] (hγ:1 ≤ γ) (h3:card matSm2*2^M ≤ N) (h5:2^J*γ+1 ≤ q)
    (h6Aux:card S+card U ≤ q) :
    card ((Σ j, MatAct matSm2 J M j) × Bool × Fin (2^J*γ+1) × (S ⊕ U))+(N*(q^10)^100 +
      card (matSm2 × ((lstFac2 J M × Bool × Fin (2^J*γ+1) × S) ⊕ lstFac J M × U))*(16*2^card Unit)) ≤
      N*q^1020 := by
  have hLePosRight := Nat.le_mul_of_pos_right (2^J) hγ
  have c0:J+1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1:card matSm2*card (lstFac2 J M) ≤ N*q^1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2^M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2^M) fun j _ => by simpa using sub7 (by omega)).trans
      (by simp))
  have c2:card (lstFac J M) ≤ card (lstFac2 J M)*q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (sub7 (by omega)).trans (by omega:2^J ≤ q)
  have c3A:card matSm2*card (lstFac J M) ≤ N*q^(1+1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mulLePow27 c1 (aLePow6 le_rfl))
  have ofNatH:card (Σ j, MatAct matSm2 J M j) ≤ N*q^1 := by
    simpa [mul_sum] using c1
  have ofNat2 := le_refl (N*q^(10*100))
  have dvdRflAlg:32 ≤ q^5 := (by norm_num:32 = 2^5) ▸ Nat.pow_le_pow_left Fact.out 5
  have dvdRflMk:2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card matSm2),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card matSm2), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16*2^1 = 32 from rfl]
  generalize 2^J*γ+1 = Z, card matSm2*card (lstFac2 J M) = A, card matSm2*card (lstFac J M) = B,
    card (Σ j, MatAct matSm2 J M j) = D at *
  (apply aLePow10; (case h => repeat' first | with_reducible assumption | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (solve | repeat' first | with_reducible assumption | exact aLePow6 (by omega) | with_reducible apply castMat2)))); omega)
/-- 用le_trans推出sm4 -/
lemma smGtElim4 (hst: ∀ v i, DecCard m (2^m) (st v i)) (hopAux: ∀ v c, DecCard m (2^m) (op v c)) (hJA:J = m+1)
    (hΛ:card Λ ≤ 2^m) (hC:card C ≤ 2^m) (cl:Option Λ ↪ (Fin J → F)) {valBd5:Option T → U → F}
    (hd:valBd5 none = 0) (hγ:1 ≤ γ) (hM:J ≤ M) (h3:card matSm2*2^M ≤ N) (h4:card X ≤ N)
    (h5:2^J*γ+1 ≤ q) (h6Aux:card (CoeffZero cardFac l (a+1) J)+card U ≤ q) (h7:σ ≤ q) (h8Aux:10^5 ≤ q)
    (h9Aux:2*N ≤ 2^σ) (h10Aux:2*(2^J*γ+1) ≤ 2^σ) :
    sm4 (N*q^1020) fun κ (y:matSm2 × (Lst J M γ cardFac l (a+1) ⊕ lstFac J M × U)) =>
      y.2.elim (elimHeights e cd γ (st · · κ) (op · · κ) cl y.1) fun z => valBd5 (bindHeights γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have:Fact (2 ≤ q) := ⟨by omega⟩
  have isPr24:2^J = 2^m*2 := by rw [hJA, pow_succ]
  have hMulEqZeroE:q ≤ q^10 := Nat.le_self_pow (by omega) _
  have:Fact (2 ≤ q^10) := ⟨by omega⟩
  have hLePosRight := Nat.le_mul_of_pos_right (2^J) hγ
  have hZImpl:(card Λ+1)*(2*(m+2^m)+16*(2^m)^2) ≤ q^10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2^m = Z at *
    exact le_trans (by (solve | repeat' first | exact aLePow6 (by omega) | with_reducible apply addLePow4 | with_reducible apply castMat2 | with_reducible apply powBd497)) (powBd46 (by omega))
  have hEquivFinIff := smGtFin (J := J) (γ := γ) (N := N) (q := q^10) (σ := σ) (fun κ => arSm (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (cardFac9 e cd (st v · κ) (op v · κ) cl j) (valBd5 (intOnGtNorm (st v · κ) j)))
    (smGt61 hst hopAux hZImpl) (smGtElim5 e cd hst hopAux hZImpl cl valBd5) (MatAct matSm2 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card60 hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h9Aux h10Aux
  refine (hEquivFinIff.comp (sm4.smCard2 fun y => sm4.smGt11 (fun _:Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (cardLePow33 hγ h3 h5 h6Aux) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [elimHeights, equivSm, Sum.elim_inl]
    cases equivFin2 γ (arSm (st · · κ) (op · · κ)) (MatAct matSm2 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases canHeights9 (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [bindHeights, equivSm, Sum.elim_inr, ofNatEqS hγ _ true]
    cases equivFin2 γ (arSm (st · · κ) (op · · κ)) (MatAct matSm2 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases canHeights9 (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl
end
end APF.DCB.ParSpan
end

/- P.M79427 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType81实例 -/
local instance gi730x15x0:projectionType81 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
/-- 要求存在Φ满足各项条件 -/
def SmElim2 {ι κ:Type} (FamSym:(ι → F) → Prop) (s:ℕ) (g:(ι → F) → κ → F):Prop :=
  ∃ Φ:(ι ⊕ κ → F) → sm3, SmVal s Φ ∧ ∀ x, FamSym x → ∀ b, Φ (Sum.elim x b) = adjTop (b = g x)
variable {ι κ μ:Type} {FamSym:(ι → F) → Prop} {s s':ℕ} {a:(ι → F) → κ → F} {g:(ι → F) → μ → F}
/-- 按定义得SmElim2 FamSym s a -/
lemma sm4.on (h:sm4 s a):SmElim2 FamSym s a := ⟨_, h, fun _ _ _ => rfl⟩
/-- 改写得SmElim2 FamSym s' a' -/
lemma SmElim2.le {a':(ι → F) → κ → F} (h:SmElim2 FamSym s a) (hs:s ≤ s') (e: ∀ x, FamSym x → a' x = a x) :
    SmElim2 FamSym s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, sm27 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩
/-- 逐点传递SmElim2条件 -/
lemma SmElim2.ext (h:SmElim2 FamSym s a) {Ψ:(κ ⊕ μ → F) → sm3} (h':SmVal s' Ψ)
    (e: ∀ x, FamSym x → ∀ b, Ψ (Sum.elim (a x) b) = adjTop (b = g x)) :
    SmElim2 FamSym (s+s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (smGt5 h1 (Sum.map id .inl)).mul (smGt5 h' .inr), fun x hx b => ?_⟩
  have e1:(fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2:(fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q:(fun k => b (.inl k)) = a x
  · rw [q, e x hx, one2 rfl, one_mul]
    exact propextExactsEq (by simp [funext_iff, ← q])
  · rw [valEqZero9 q, zero_mul, valEqZero9 fun o => q (by rw [o]; rfl)]
/-- 用外延性传递SmElim2条件 -/
lemma SmElim2.addGtElim (h:SmElim2 FamSym s a) {f:(κ → F) → μ → F} (h':sm4 s' f) (e: ∀ x, FamSym x → g x = f (a x)) :
    SmElim2 FamSym (s+s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl
/-- 逐点传递SmElim2条件 -/
lemma SmElim2.proj [Fintype κ] [Fintype μ] (h:SmElim2 FamSym s a) (r:μ → κ) :
    SmElim2 FamSym (card κ+(s+card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, smCard ((smGt5 h1 (Sum.map .inl id)).mul (smGt8 (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .exHt _) fun _ => .exHt _)), fun x hx b => ?_⟩
  have e1: ∀ u:κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum4, Sum.elim_inl, Sum.elim_inr]
/-- 逐点传递SmElim2条件 -/
lemma SmElim2.smFrame4 {Q D K V Z:Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ:ℕ} (h:SmElim2 FamSym s a)
    (matA58:(κ → F) → Q → K → F) (detBound:(κ → F) → D → K → F) (vandermondeEqProd:(κ → F) → D → V → F)
    (lq: ∀ j k, CompH (matA58 · j k)) (ld: ∀ j k, CompH (detBound · j k)) (lv: ∀ j k, CompH (vandermondeEqProd · j k))
    {key:Z → K → F} (hkeyAux:key.Injective) (val:(ι → F) → Z → V → F) (isAlgIff:(ι → F) → Q → Z)
    (cardIdentityEqZero:(ι → F) → D → Z) (e1: ∀ x, FamSym x → ∀ j, matA58 (a x) j = key (isAlgIff x j))
    (e2: ∀ x, FamSym x → ∀ j, detBound (a x) j = key (cardIdentityEqZero x j) ∧ vandermondeEqProd (a x) j = val x (cardIdentityEqZero x j))
    (e3A: ∀ x, FamSym x → ∀ j, ∃ d, cardIdentityEqZero x d = isAlgIff x j) (h1:card Q+card D ≤ N) (h2:N ≤ 2^σ)
    (h3:card K+card V+1 ≤ q) (h4:σ+1 ≤ q) (h5:1000 ≤ q) :
    SmElim2 FamSym (s+N*q^4) fun x => Sum.elim (a x) fun p:Q × V => val x (isAlgIff x p.1) p.2 := by
  refine h.ext (sm27 (consMvP (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (matA58 fun i => y (.inl i)) (detBound fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (vandermondeEqProd fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).suppAlg _, (ld j k).suppAlg _])
    (by rintro (j | j) k; exacts [.exHt _, (lv j k).suppAlg _])) ?_) fun x hx b => propextExactsEq ?_
  · calc _ ≤ q*N*q*q^2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hkeyAux.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := e3A x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩
/-- 逐点证sm4对积的封闭性 -/
lemma SmElim2.evalNeElim [Fintype μ] (h:SmElim2 FamSym s g) (hG:sm4 s' fun x (_:Unit) => adjTop (FamSym x)) :
    sm4 (1+(s'+(10*s+10*card μ))) fun x k => adjTop (FamSym x)*g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z:SmVal (card μ) fun y:(ι ⊕ μ) ⊕ Unit → F => adjTop ((fun k => y (.inl (.inr k))) = 0) :=
    smGt8 (fun _ => .exHt _) fun _ => .const _
  refine sm40 (sm27 (sm4.use (hG.suppAlg (R := ι ⊕ μ) .inl)
    (sm8 (.exHt (.inr ())) (smGt5 h1 .inl) z)) (by simp)) fun y => ?_
  have e:(fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, pIff]
  by_cases q:FamSym fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]
/-- 用iff_of_eq推出sm4 -/
lemma sm4.smGtAct4 {J:Type} [Fintype J] {w:ℕ} (n:ℕ) {act:(ι → F) → J → F} (ha: ∀ j, CompH (act · j))
    (hJA:card J < 2^w):sm4 (20*(card J+1)*(w+1)) fun x (_:Unit) => adjTop (wt (act x) ≤ n) := by
  have v: ∀ t, CompH fun x:(ι ⊕ Unit) ⊕ Fin (card J+1) × Fin w → F => x (.inr t) := fun t => CompH.exHt _
  have hc: ∀ (p:J → Prop) t, fldNorm (valLeOne w (addBd2 p t)) = addBd2 p t := fun p t => kId ((card_le_univ _).trans_lt hJA)
  have hn:fldNorm (valLeOne w (min n (card J))) = min n (card J) := kId ((min_le_right ..).trans_lt hJA)
  have hw: ∀ x, wt (act x) ≤ n ↔ addBd2 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [addBdE, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine sm27 (smGt6 (smGt3 (smGtBd (fun j => (ha j).suppAlg fun i => .inl (.inl i)) fun t k => v (t, k))
    (DCB.smSmGt5.smGt7 w (fun k => v (.last _, k)) (fun k => CompH.const (valLeOne w (min n (card J)) k))
      (CompH.const 1) (CompH.exHt (.inl (.inr ()))))) (fun x p => valLeOne w (addBd2 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J*w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, iffAE]
  refine ⟨fun h => ⟨funext fun p => congrFun (injA ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩
/-- 构造sm4所需见证 -/
lemma sm4.algebE [Fintype ι] {R:Type} [Fintype R] (e:R ↪ ι) {lab:R → Option (ℕ × Bool)} {i₀ k w:ℕ} (σ:ℕ)
    (hl: ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀+k) (hw:card ι+2*k < 2^w) :
    sm4 (50*(card ι+2*k+1)*(w+1)) fun x (_:Unit) =>
      adjTop ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ LevelRed.ValH σ lab fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let repEqZero := fun j:Fin k × Bool => {r // lab r = some (i₀+j.1, j.2)}
  have hF: ∑ j, card (repEqZero j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl:r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl:j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1:sm4 (∑ j, 20*(card (repEqZero j)+1)*(w+1)) fun (x:ι → F) (j:Fin k × Bool) =>
      adjTop (wt (fun r:repEqZero j => x (e r)) ≤ σ) :=
    sm40 (sm14.prodCard fun j => smGt5 (sm4.smGtAct4 (w := w) σ (act := fun x (r:repEqZero j) => x (e r)) (fun _ => .exHt _)
      (by have := Fintype.card_subtype_le fun r => lab r = some (i₀+j.1, j.2); simp only [repEqZero]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prodId, funext_iff]
  have h2 := sm4.smGtAct4 (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j)+1)
    (by rintro (p | j); exacts [(CompH.exHt _).map fun a => if ∃ r, e r = p then 0 else a, (CompH.exHt _).map (· + 1)])
    (by simp; omega)
  refine sm40 (sm27 (sm4.use (h1.suppAlg (R := ι ⊕ Unit) .inl)
    (smGt5 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => propextExactsEq ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w+1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k*w), Nat.zero_le (card ι*w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => propextExactsEq ?_))
  obtain ⟨x, hx⟩: ∃ x:ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c: ∀ j:Fin k × Bool, wt (fun r:repEqZero j => x (e r)) = logLeRk lab (fun r => x (e r)) (i₀+j.1, j.2) := fun j => by
    unfold wt logLeRk
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have b1A: ∀ a:F, ¬ a = 1 ↔ a = 0 := by decide
  have b2A: ∀ p:Prop, (adjTop p:F)+1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, b1A, b2A, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q:i₀ ≤ j.1 ∧ j.1 < i₀+k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1-i₀, by omega⟩, j.2)
  · rw [logLeRk, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp
end
end APF.DCB
end

/- P.M84179 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType81实例 -/
local instance gi741x15x0:projectionType81 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
/-- 选取函数f满足card -/
lemma cardBd169 (A C:Type) [Fintype A] [Fintype C]: ∃ f:A × C → ℕ, f.Injective ∧
    ∀ (v:A × C → ℕ) (M:ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p+card C*M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h:i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i:Fin n) (_:i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]
/-- 选取函数σ满足sm4 -/
lemma sm4.smBd20 {I Kv:Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ:ℕ}
    (grpOverEqSpan:Fin h → Kv) (hn:2*card I ≤ 2^τ): ∃ σ:(I × Kv → F) → Equiv.Perm I,
    (∀ (x:I × Kv → F) (p q:I), p < q → fldNorm (fun b => x (σ x p, grpOverEqSpan b)) ≤ fldNorm fun b => x (σ x q, grpOverEqSpan b)) ∧
    sm4 (3000*(card I*(card Kv+3*τ+h+4)*(τ+1)^2)) fun x (p:I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := exSm2 (τ := τ) grpOverEqSpan (show n+1 ≤ _ by omega)
  let ρ:Bool × Fin (n+1) × Kv ⊕ Fin (n+1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n+1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x:I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => fldNorm fun b => x (o q, grpOverEqSpan b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => fldNorm fun b => x (o q, grpOverEqSpan b)) (o.symm.strictMono l).le, ?_⟩
  have hp := sm126 (J := Bool × Fin (n+1)) (smEnd := Fin τ) (Kv := Kv) (N := 2*card I) (k := τ)
    (b := card Kv+3*τ+h+4) (by simp [e]) hn (by simp; omega)
  refine sm40 (sm27 (smCard ((smGt5 h2 ρ).mul (hp.comp fun i => (h1 i).suppAlg ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I*(card Kv+3*τ+h+4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n*card Kv), Nat.zero_le (n*τ), Nat.zero_le (n*h)]
  refine (propextExactsEq ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl
/-- 选取函数σ满足card -/
lemma sm4.cardBd30 {A C I unpairPair sm25:Type} [Fintype A] [Fintype C] [Fintype I] [Fintype unpairPair] [Fintype sm25] {N q τ:ℕ}
    (equivPerm:A × C ≃ I) (ac:sm25 ↪ unpairPair) (h1:card I*card unpairPair ≤ N) (h2:2*N ≤ 2^τ) (h3:5*τ+10^4 ≤ q) :
    ∃ σ:(I × unpairPair → F) → Equiv.Perm I, (∀ (x:I × unpairPair → F) (c:C),
      card C * ∑ a:A, wt (fun s => x (σ x (equivPerm (a, c)), ac s)) ≤
        ∑ p:I, wt (fun s => x (p, ac s))+card C*card sm25) ∧
      sm4 (N*q^20) fun x (p:I × unpairPair) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × unpairPair) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, sm40 oneGt fun x => one2 (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (equivPerm (a, c), ac s)]
    simp
  have:Nonempty I := hE.map Prod.fst
  have:Nonempty unpairPair := hE.map Prod.snd
  have hI:card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR:card unpairPair ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS:card I*card sm25 ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos:0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := cardBd169 A C
  obtain ⟨σ, s1, s2⟩ := @sm4.smBd20 I (unpairPair ⊕ Fin τ) _ (.lift' _ (f1.comp equivPerm.symm.injective)) _ _ _ τ τ .inr (by omega)
  have submatEqMul: ∀ a:sm25 → F, fldNorm (valLeOne τ (wt a)) = wt a := fun a => kId ((card_le_univ _).trans_lt (by omega))
  let fractionMap := fun (x:I × unpairPair → F) (p:I × (unpairPair ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (valLeOne τ (wt fun s => x (p.1, ac s))) p.2
  have hτ:1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1:sm4 (card I*(card unpairPair+300*(card sm25+1)*(τ+1))) fractionMap := by
    refine sm40 (smGt fun p:I => smGt3
      (smGt8 (fun k => .exHt (.inr (p, .inl k))) fun k => .exHt (.inl (p, k)))
      (smGtSum (a := fun (x:_ ⊕ _ → F) s => mvPId6 τ fun _:Fin 1 => x (.inl (p, ac s)))
        (fun _ => constGt fun _ => .exHt _) fun t => .exHt (.inr (p, .inr t)))) fun x => propextExactsEq ?_
    have: ∀ a:sm25 → F, ∑ s, fldNorm (mvPId6 τ fun _:Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [sumEqSubsetEq hτ]; rcases aId3 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, fractionMap, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg fldNorm (funext h)).trans (submatEqMul _), fun h => congrFun (aId2 h)⟩
  refine ⟨fun x => σ (fractionMap x), fun x c => ?_, ((g1.comp s2).comp (sm4.smCard2 fun p:I × unpairPair =>
    sm4.smGt11 (fun _:Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (fractionMap x) (equivPerm p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← submatEqMul, ← submatEqMul fun s => x (σ _ (equivPerm q), ac s)]
      exact s1 (fractionMap x) (equivPerm p) (equivPerm q) (by change f (equivPerm.symm (equivPerm p)) < f (equivPerm.symm (equivPerm q)); simpa using o)
    · exact congrArg (· + _) ((equivPerm.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have:Fact (2 ≤ q) := ⟨by omega⟩
  have a1:card I*(card unpairPair+τ) ≤ N*q := by nlinarith [Nat.mul_le_mul hI (show τ+1 ≤ q by omega)]
  have a2:card I*(card unpairPair+300*(card sm25+1)*(τ+1)) ≤ N*q^2 := by
    have:(601*(τ+1)) ≤ q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3:card I*(card unpairPair+τ+3*τ+τ+4) ≤ N*q := by
    nlinarith [Nat.mul_le_mul hI (show 5*τ+5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N*q+(N*q+(N*q^2+3000*(N*q*q^2))+N*(16*2^1)) := by gcongr; omega
    _ ≤ _ := by have:N*q ≤ N*q^1 := by simp
                (apply aLePow10; (case h => repeat' first | with_reducible assumption | exact aLePow7 (by omega) | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (solve | repeat' first | with_reducible exact le_rfl | exact aLePow6 (by omega)))) | ((with_reducible apply mulLePow8); (case h' => (solve | repeat' first | exact aLePow6 (by omega))))); omega)
end
end APF.DCB
end

/- P.M81659 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {H G Bl mat2 N:Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype N] {κ σ R l β ld r:ℕ}
  (T:MatFail H G mat2 ((Bool × Fin β) × N) (Fin ld × N)) (fl:G → Equiv.Perm H) (ε:Bl × N ≃ zMod l) (v₀:H) (i₀:G)
  (e:MatSrc κ H Bl mat2 ((Bool × Fin β) × N) (zMod l)) (e':H × Bool × Fin β ≃ Fin r)
/-- 通过x构造expInt -/
def expInt (x:H → Bool × Fin β → sm6 l) (b:Bl) (p:H × (Bool × Fin β) × N):F := x p.1 p.2.1 (ε (b, p.2.2))
/-- 用积定义rowH -/
def rowH (v:H) (a:Bool × Fin β ⊕ (Bool × G) × Fin (ld+1) → sm6 l):sm3 :=
  adjTop (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.pNeDeg e (a (.inr ((false, i₀), 0))) else 1)*T.exMvIdeal e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))
/-- 用积定义inl11 -/
def inl11 (κ:ℕ) (s:amAlg) (v:H) (a:Bool × Fin β ⊕ (Bool × G) × Fin r → sm6 l):sm3 :=
  adjTop (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (adjTop (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.inlGt fl κ s (expInt ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)
/-- 由q和θ构造sm506 -/
def sm506:((Bl → (H × G) × Fin ld × N → F) × (H × G → sm6 l)) ≃ (H × G → Fin (ld+1) → sm6 l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp
variable {fl} in
/-- 逐项，把连乘化为T.inlGt -/
lemma smEqInlGt2 (h:sMonMat fl) (x:H → Bool × Fin β → sm6 l) :
    ∑ θ:H × G → Fin (ld+1) → sm6 l, ∏ v, rowH T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (evalEqZero2 fl v q.1) q.2) =
      T.inlGt fl κ none (expInt ε x) := by
  have:Nonempty H := ⟨v₀⟩
  rw [← (sm506 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [rowH, sm506, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [prodEqSum5 h i₀ fun v Θ => (if v = v₀ then T.pNeDeg e Θ else 1)*T.exMvIdeal e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (evalEqZero2 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl
variable {fl} in
/-- 逐点，把连乘化为T.inlGt -/
lemma smEqInlGt3 (h:sMonMat fl) (s:amAlg) (x:H → Bool × Fin β → sm6 l) :
    ∑ θ:H × G → Fin r → sm6 l, ∏ v, inl11 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (evalEqZero2 fl v q.1) q.2) =
      T.inlGt fl κ s (expInt ε x) := by
  have:Nonempty H := ⟨v₀⟩
  simp only [inl11, Sum.elim_inl, Sum.elim_inr]
  rw [prodEqSum5 h i₀ fun v (Θ:Fin r → sm6 l) => adjTop (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.inlGt fl κ s (expInt ε fun u t => Θ (e' (u, t))) else 1]
  have key: ∀ Θ:Fin r → sm6 l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prodId, prod_ite_eq', mem_univ, ite_true, key, sum4, Equiv.symm_apply_apply]
variable [Val] {T} (hd:sm14 1 T.TotalSr2) (hvAux: ∀ v, sm14 1 (T.artinLSeriesFilter v))
  (hF:MatPosBits H G Bl mat2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)
/-- 分类传递sm14条件 -/
lemma smGt91 {ι:Type} {s:ℕ} {Φ:(ι → F) → sm3} (h:sm14 s Φ) (p:Prop) [Decidable p] :
    sm14 s fun x => if p then Φ x else 1 := by
  by_cases hp:p <;> simp only [hp, ite_true, ite_false]
  exacts [h, oneGt]
include hd hvAux hF
/-- 构造smPoly所需见证 -/
lemma cardRow (v:H) :
    smPoly ((2*card G+1)*2^l+400404*mvPE (card Bl) R σ) (rowH T ε v₀ i₀ e v) := by
  have:Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld+1)) × zMod l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine sm27 ((smGt fun p:Bool × G => smGt8 (K := zMod l) (fun _ => CompH.exHt _) fun _ => CompH.exHt _).mul
    ((smGt91 (smGt39 hd hF e fun _ => CompH.exHt _) _).mul
      (smCard5 hvAux hF e v (fun _ => CompH.exHt _) (fun _ _ => CompH.exHt _) fun _ _ => CompH.exHt _))) (le_of_eq ?_)
  simp
  ring
/-- 构造smPoly所需见证 -/
lemma cardInl2 (t₀:Fin β) (s:amAlg) (v:H) :
    smPoly ((2*card G*r+2*β)*2^l+402*mvPE (card Bl) R σ) (inl11 T fl ε v₀ i₀ e' κ s v) := by
  have:Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × zMod l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((smGt fun p:Bool × G => smGt fun t:Fin r => smGt8 (K := zMod l)
      (fun k => CompH.exHt (Sum.inr (p, t), k)) fun k => CompH.exHt (Sum.inr ((false, i₀), t), k)).mul
    ((smGt fun t:Bool × Fin β => smGt8 (K := zMod l) (fun k => CompH.exHt (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => CompH.exHt (Sum.inl t, k)).mul (smGt91 (smGtInlGt hd hvAux hF fl s (X := fun a => expInt ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => CompH.exHt _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [inl11, funext_iff (β := fun _:Fin r => sm6 l)]
include ε v₀ i₀ e in
/-- 选取A满足smPoly -/
lemma smEqInlGt {fl} (h:sMonMat fl) (hβ:0 < β): ∃ A:LevelRed.LogHt (sm6 l) H G β ld,
    (∀ (x:H → Bool × Fin β → sm6 l) s, ∑ θ:H × G → Fin (LevelRed.elimCard5 (card H) β ld s) → sm6 l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (evalEqZero2 fl v q.1) q.2) = T.inlGt fl κ s (expInt ε x)) ∧
    ∀ s v, smPoly ((2*card G*(2*β*card H+1)+2*β+1)*2^l+400404*mvPE (card Bl) R σ) (A s v) := by
  let e':H × Bool × Fin β ≃ Fin (2*β*card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => rowH T ε v₀ i₀ e
    | some c => inl11 T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [smEqInlGt2 T ε v₀ i₀ e h x, smEqInlGt3 T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact sm27 (cardRow ε v₀ i₀ e hd hvAux hF v) (by gcongr; nlinarith [Nat.zero_le (card G*(2*β*card H))])
    · exact sm27 (cardInl2 fl ε v₀ i₀ e' hd hvAux hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))
end
end APF.DCB.FailComp
end

/- P.M61806 -/
section
namespace APF.DCB.FailComp
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
section
variable [V:Val] {H G Bl mat2 N X:Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype mat2] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j:ℕ} {T:MatFail H G mat2 ((Bool × Fin β) × N) (Fin ld × N)}
/-- 选取A满足smPoly -/
lemma use (hV:V.SrLam D j (j+1)) (hd:sm14 1 T.TotalSr2) (hvAux: ∀ v, sm14 1 (T.artinLSeriesFilter v))
    (hF:MatPosBits H G Bl mat2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε:Bl × N ≃ zMod l) (v₀:H) (i₀:G)
    (e:MatSrc κ H Bl mat2 ((Bool × Fin β) × N) (zMod l)) {fl:G → Equiv.Perm H} (hc:sMonMat fl) (hβ:0 < β)
    {B:InrD X J z} {I:X → Prop} (hB:B.Spec lo hi acc I) {toX:(H × (Bool × Fin β) × N → F) → X}
    (hT: ∀ s (x:Bl → _), T.inlGt fl κ s x = B.matNeAbs lo hi j κ I (fun b => toX (x b)) s) {π:H → H}
    (hI: ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p:AMAlgD}
    (h1:p.e+2*card Bl ≤ acc*κ) (h2:lo*card Bl ≤ p.b) (h3:p.ζ+lo*card Bl ≤ hi*κ)
    (h4:804*mvPE (card Bl) R σ ≤ p.m): ∃ A:LevelRed.LogHt (sm6 l) H G β ld, LevelRed.ElimCardCard D j p fl π A ∧
      ∀ s v, smPoly ((2*card G*(2*β*card H+1)+2*β+1)*2^l+400404*mvPE (card Bl) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := smEqInlGt ε v₀ i₀ e hd hvAux hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have:Nonempty (H × (Bool × Fin β) × zMod l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn: ∀ s, idealEqLog D (B.matNeAbs lo hi j κ I (fun b => toX (expInt ε x b)) s) ≤ 2^p.m := fun s => by
    have := (smGtInlGt hd hvAux hF fl s (X := fun (a:H × (Bool × Fin β) × zMod l → F) => expInt ε fun u t k => a (u, t, k))
      fun _ _ => CompH.exHt _).filterLeB hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key:(∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (expInt ε x b)) := by
    simp only [hI, expInt, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert termSumA hB h1 h2 h3 (fun b => toX (expInt ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end
/-- 构造sMonMat所需见证 -/
lemma sMonGtEquiv {k d:ℕ} {g:Fin d → zMod k} (h:Submodule.span NumLam (Set.range g) = ⊤) :
    sMonMat fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' hvAux
  have key: ∀ a ∈ Submodule.span NumLam (Set.range g), ∀ v, Q (v+a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide: ∀ c:NumLam, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [hvAux] using key (v'-v) (h ▸ Submodule.mem_top) v
/-- 以a为首项构造derEqSeries -/
abbrev derEqSeries (j:ℕ) {a:ℕ} (φ:(Fin a → F) → SignType × ℤ):Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
/-- 按定义证明refl4 -/
lemma refl4 (j:ℕ) {a:ℕ} (φ:(Fin a → F) → SignType × ℤ):(derEqSeries j φ).SrcIffTgt j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩
/-- 取值为7+2*β*h+2*β+h*d*ld+h -/
def toX2 (h d β ld:ℕ):ℕ := 7+2*β*h+2*β+h*d*ld+h
/-- 用和定义toXA -/
def toXA (h d β ld:ℕ):ℕ := h*(h+1)+12+2*β*h+2*β+2*d*ld+24*β*h +
  (2*d*(2*β*h+1)+2*β+1)+400404*(4*(toX2 h d β ld+2))
/-- 以乘4的积约束mvPE -/
lemma valLeOne27 {m n l c:ℕ} (hn:0 < n) (h:m*n = 2^l) :
    mvPE m (c*n) (l+1) ≤ 4*(c+2)*(2^l*logAbs (2^l)) := by
  rw [logAbs, Nat.log_pow one_lt_two, ← h, mvPE]
  have h1:c*n+(l+1)+1 ≤ n*((c+2)*(l+1)) := by
    have := Nat.le_mul_of_pos_left (2*(l+1)) hn
    nlinarith [Nat.zero_le (n*c*l)]
  calc _ ≤ m*(n*((c+2)*(l+1)))*(2*(l+1))^2 := by gcongr; omega
    _ = _ := by ring
/-- 多项式估算得2*m≤K*(m/c) -/
lemma cardBd9 {m c K:ℕ} (hc:0 < c) (h1:3*c ≤ K) (h2:K ≤ m):2*m ≤ K*(m/c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4:3 ≤ m/c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m/c) h1, Nat.mul_le_mul_left c h4]
/-- 推出C*(m*n)/K+2*m≤C*n*κ -/
lemma sqrtBd6 {m n κ K C:ℕ} (hK:0 < K) (hC:1 ≤ C) (h1:2*m ≤ K*κ) (h2:2*K ≤ n) :
    C*(m*n)/K+2*m ≤ C*n*κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C*(m*n)) K
  have b := Nat.mul_le_mul_left (C*n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
/-- 推出C'*(m*n)/K+E*n*m≤C'*n*κ -/
lemma addBd22 {m n κ K C' E:ℕ} (hK:0 < K) (hC:K*E ≤ C') (h1:2*m ≤ K*κ) :
    C'*(m*n)/K+E*n*m ≤ C'*n*κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C'*(m*n)) K
  have b := Nat.mul_le_mul_left (C'*n) h1
  have c := Nat.mul_le_mul_right (m*n) hC
  nlinarith
/-- 用m*n控制和 -/
lemma addLeMul19 {m n c:ℕ} (hn:20 ≤ n):m*(5+n/4)+2*(m/(4*c))*(c*n) ≤ m*n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4*c))
  have b := Nat.mul_le_mul_left m (show 2*(5+n/4) ≤ n by omega)
  nlinarith
/-- 选取n₀控制和 -/
lemma cardLeSqrt3 (b:ℕ): ∃ n₀, ∀ S n, 1 ≤ S → n₀*S^3 ≤ n → (S+b)*n+(3*(b*n+1)+1) ≤ 2^(n/4) := by
  obtain ⟨b₀, h⟩ := powGe 5 3
  refine ⟨4*b₀+4*b+4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1:S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2:4*b₀+4*b+4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3:n ≤ 5*(n/4)+2 := by omega
    calc _ ≤ n*n*2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5*(n/4)+2)*(5*(n/4)+2)*(5*(n/4)+2) := by gcongr; omega
      _ = _ := by ring
  · omega
/-- 选取函数φ控制绝对值 -/
lemma inlGtEqX {Q H G mat2 L Y X:Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype mat2] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a:ℕ} (v₀:H) {fl:G → Equiv.Perm H} {B:Q → InrD X J z} {I:Q → X → Prop}
    (hB: ∀ q, (B q).Spec lo hi acc (I q)) {toX:(H × L → F) → X} (hW: ∀ q j, LogH Y fl toX ((B q).t j))
    (nm:BsA J z ↪ (mat2 → F)) (h1:lo ≤ D) (h2:hi+z ≤ D)
    (ha:card Q*(card H+1)+(2*(5+card mat2)+(card H+1)*card L+2*card G*card Y) ≤ a) :
    ∃ φ:(Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V:Val) (j:ℕ), V.SrcIffTgt j φ → ∀ q,
      ∃ T:MatFail H G mat2 L Y, sm14 1 T.TotalSr2 ∧ (∀ v, sm14 1 (T.artinLSeriesFilter v)) ∧ ∀ (Bl:Type) [Fintype Bl] (κ:ℕ) s (x:Bl → _),
        T.inlGt fl κ s x = (B q).matNeAbs lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, mvPolynomialAeval_74, mvP1022⟩ := smGtMono (T := Q × Option H) (A := ((dualNum ⊕ mat2) ⊕ H × L) ⊕ (dualNum ⊕ mat2) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (signType5 lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => signType7 (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨valA6 lo hi (B q) (I q) toX nm v₀ (A q) j,
    sm40 ((mvP1022 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => sm40 ((mvP1022 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun Bl _ κ s x => toXE lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := mvPolynomialAeval_74 v <;> simp only [e, Option.elim]
    · exact signTypeLe2 lo hi (B q) (I q) toX nm h1 h2 _
    · refine signTypeLe (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [CompH.exHt _, CompH.const _]
  · simp only [valA6, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [CompH.const _, CompH.exHt _]
  · simp only [valA6, Option.elim, Sum.elim_inr]
/-- 选取A满足smPoly -/
lemma exSm36 [V:Val] {H G X:Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j:ℕ}
    (hV:V.SrLam D j (j+1)) {T:MatFail H G (Fin (n/4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd:sm14 1 T.TotalSr2) (hvAux: ∀ v, sm14 1 (T.artinLSeriesFilter v)) (v₀:H) (i₀:G) {fl:G → Equiv.Perm H} (hc:sMonMat fl) (hβ:0 < β)
    {B:InrD X J (b*n)} {I:X → Prop} (hB:B.Spec ((C+b)*n) (C'*n) (C*n) I)
    {toX:(H × (Bool × Fin β) × Fin n → F) → X} (hT: ∀ (Bl:Type) [Fintype Bl] (κ:ℕ) s (x:Bl → _),
      T.inlGt fl κ s x = B.matNeAbs ((C+b)*n) (C'*n) j κ I (fun b => toX (x b)) s) {π:H → H}
    (hI: ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK:toXA (card H) (card G) β ld ≤ K) (hC:1 ≤ C) (hC':K*(C+b) ≤ C') (hn:2*K ≤ n) (hm:n ∣ 2^l)
    (hl:K*n ≤ 2^l): ∃ A:DCB.LevelRed.LogHt (sm6 l) H G β ld,
      DCB.LevelRed.ElimCardCard D j ⟨C*2^l/K, (C+b)*2^l, C'*2^l/K, K*2^l*logAbs (2^l)⟩ fl π A ∧
        ∀ s v, smPoly (K*2^l*logAbs (2^l)) (A s v) := by
  unfold toXA at hK
  obtain ⟨m, hm⟩ := hm
  have hn0Aux:0 < n := by omega
  have hK0:0 < K := by omega
  have hH:0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm:m*n = 2^l := by rw [hm, mul_comm]
  have hExpBd11:K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) hn0Aux
  have hc':0 < 4*(card H*(2*β)) := by positivity
  have hκ := cardBd9 hc' (K := K) (by rw [show 3*(4*(card H*(2*β))) = 24*β*card H by ring]; omega) hExpBd11
  have hu := valLeOne27 (c := toX2 (card H) (card G) β ld) hn0Aux hm
  have hlg:2^l ≤ 2^l*logAbs (2^l) := Nat.le_mul_of_pos_right _ (by unfold logAbs; positivity)
  let ε:Fin m × Fin n ≃ zMod l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩:Nonempty (MatSrc (m/(4*(card H*(2*β)))) H (Fin m) (Fin (n/4)) ((Bool × Fin β) × Fin n)
      (zMod l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using addLeMul19 (m := m) (n := n) (c := card H*(2*β)) (by omega))
  have mulEqCard:MatPosBits H G (Fin m) (Fin (n/4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m/(4*(card H*(2*β)))) (l+1) (toX2 (card H) (card G) β ld*n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hn0Aux)
    · have := Nat.le_mul_of_pos_right (card H) hn0Aux
      have := Nat.div_le_self n 4
      simp [toX2]
      nlinarith
  have hs := Nat.mul_le_mul_right (2^l*logAbs (2^l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2*card G*(2*β*card H+1)+2*β+1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd hvAux mulEqCard ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C*2^l/K, (C+b)*2^l, C'*2^l/K, K*2^l*logAbs (2^l)⟩)
    (by simpa [← hm] using sqrtBd6 hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using addBd22 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => sm27 (r2 s v) (by rw [Fintype.card_fin]; omega)⟩
/-- 选取φ控制绝对值 -/
theorem smLePow5 {k d β ld b K C C' n J:ℕ} {g:Fin d → zMod k} (hd:0 < d) (hβ:0 < β)
    (hg:Submodule.span NumLam (Set.range g) = ⊤) {dec: ∀ (π:Equiv.Perm (zMod k)), DecidablePred
      fun x:zMod k → Fin (2^(β*n)) × Fin (2^(β*n)) => ∀ v, (x v).2 = (x (π v)).1}
    {i2A:DecidableEq (zMod k)} {i3A:Fintype (zMod k × Fin d)} {i4A:DecidableEq (zMod k × Fin d)}
    (h: ∀ π:Equiv.Perm (zMod k), MvPHouse (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@SignTypeH _ (zMod k × Fin d) Pi.instFintype i2A i3A i4A _ (fun p c => cond c (p.1+g p.2) p.1) fun _ => ld*n)
      J ((C+b)*n) (C'*n) (C*n) (b*n))
    (hK:toXA (2^k) d β ld ≤ K) (hC:1 ≤ C) (hC':K*(C+b) ≤ C') (hn:2*K ≤ n)
    (hJA:J+(3*(b*n+1)+1) ≤ 2^(n/4)) :
    ∃ φ:(Fin (K*n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C+C'+b)*n:ℕ)) ∧
      ∀ (V:Val) (D j l:ℕ), V.SrcIffTgt j φ → (C+C'+b)*n ≤ D → n ∣ 2^l → K*n ≤ 2^l → ∀ q:zMod k,
        ∃ A:DCB.LevelRed.LogHt (sm6 l) (zMod k) (Fin d) β ld,
          DCB.LevelRed.ElimCardCard D j ⟨C*2^l/K, (C+b)*2^l, C'*2^l/K, K*2^l*logAbs (2^l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, smPoly (K*2^l*logAbs (2^l)) (A s v) ∧
          ∀ a, CoeffSupp j (j+1) (A s v a) ∧ idealEqLog D (A s v a) ≤ 2^(2*(K*2^l*logAbs (2^l))) := by
  rw [show (Pi.instFintype:Fintype (zMod k)) = instFintypeZMod from Subsingleton.elim _ _] at h
  choose B hG hB using fun q:zMod k => exValSpec (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ:(Fin β × Fin n → F) ≃ Fin (2^(β*n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨hasAt, hI⟩: ∃ hasAt:((Bool × Fin β) × Fin n → F) → Fin (2^(β*n)) × Fin (2^(β*n)),
      ∀ y y', (hasAt y).2 = (hasAt y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩:Nonempty (BsA J (b*n) ↪ (Fin (n/4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hJA)
  obtain ⟨φ, mvPolynomialAeval_74, mvP1022⟩ := inlGtEqX (D := (C+C'+b)*n) (a := K*n) 0 hB
    (fun q j => mvPEqGt (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) hasAt) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold toXA at hK
      have hn0Aux:0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2^k*(2^k+1)+12+2*β*2^k+2*β+2*d*ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2^k*(2^k+1)) hn0Aux
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, mvPolynomialAeval_74, fun V D j l hV hD hm hl q => ?_⟩
  have ok:(derEqSeries.{0} j φ).SrLam D j (j+1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (mvPolynomialAeval_74 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, t3A⟩ := mvP1022 _ j (refl4 j φ) q
  obtain ⟨R, r1, r2⟩ := exSm36 (V := derEqSeries j φ) ok t1 t2 0 ⟨0, hd⟩ (sMonGtEquiv hg) hβ (hB q)
    (toX := fun y v => hasAt fun l => y (v, l)) t3A (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨sm14.lift' (V := derEqSeries j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨sm14.epA (V := derEqSeries j φ) (r2 s v) ok fun p => a p.1 p.2,
      sm14.filterLeB (V := derEqSeries j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩
end
end APF.DCB.FailComp
end

/- P.M36002 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace PosMoveAddD
variable (W:PosMoveAddD) {ρ κ ρ' κ':Type}
/-- 中心极限中有(W.mat44 x).FSF -/
theorem mat402 {x:PathP MAI} (h:x.FSF):(W.mat44 x).FSF := let ⟨_, h⟩ := h; ⟨_, W.matUnion h⟩
/-- 构造matAdm的见证 -/
theorem matAdm [DecidableEq ρ] {s:FCS MAI ρ κ} (h:s.IsAdmissible PathP.FSF) :
    (s.mapLabels W.mat44).IsAdmissible PathP.FSF := ⟨fun i => W.mat402 (h.1 i), h.2⟩
/-- 把mapLabels化为blockTriangular -/
theorem mat849 (s:FCS MAI ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS MAI ρ' κ') :
    (s.blockTriangular u s').mapLabels W.mat44 = (s.mapLabels W.mat44).blockTriangular u (s'.mapLabels W.mat44) := by
  simp only [FCS.blockTriangular, FCS.mapLabels, FCS.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl
/-- 把mapLabels化为FCS.twoTest -/
theorem mat351 (x x':PathP MAI) (ϑ:ℝ) :
    (FCS.twoTest x x' ϑ).mapLabels W.mat44 = FCS.twoTest (W.mat44 x) (W.mat44 x') ϑ := by
  simp only [FCS.twoTest, FCS.mapLabels, apply_ite W.mat44]
/-- 把mapLabels化为evalIff -/
theorem evalIffEqMat (s:FCS MAI ρ κ) {ξ:ℝ} (hξ:0 < ξ) :
    (s.evalIff ξ).mapLabels W.mat44 = (s.mapLabels W.mat44).evalIff ξ := by
  simp only [FCS.evalIff, FCS.mapLabels, W.matE210 hξ]
/-- 选取g满足IsRenaming -/
theorem moveEqMat [DecidableEq ρ] [Fintype κ] {s:FCS MAI ρ κ} (hs:s.IsAdmissible PathP.FSF)
    {g:Equiv.Perm (SampSpace MAI)} (hg:IsRenaming g): ∃ g', IsRenaming g' ∧
      (s.mapLabels (PathP.move g)).mapLabels W.mat44 = (s.mapLabels W.mat44).mapLabels (PathP.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := PathP.polyNeNum s.x hs.1
  obtain ⟨g', hg', e⟩ := W.zModE3 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [FCS.mapLabels, fun i => e _ ((hI' i).elimFin Finset.subset_union_right)]
/-- 由mapLabels推得mat743 -/
theorem mat743 {s:FCS MAI ρ κ} {I I':Finset MAI} {x':PathP MAI} (hs:s.IsSuppOn I) (hx':x'.IsFilOn I')
    (hd:Disjoint I I') :
    (s.mapLabels fun x => x.add x').mapLabels W.mat44 = (s.mapLabels W.mat44).mapLabels fun x => x.add (W.mat44 x') := by
  simp only [FCS.mapLabels, fun i => W.mat224 (hs i) hx' hd]
end PosMoveAddD
section Valid
variable {ρ κ ρ' κ':Type} [DecidableEq ρ] [DecidableEq ρ'] {Q:PathP MAI → Prop}
/-- 推出(s.directSum s').IsAdmissible Q -/
private theorem adm3 {s:FCS MAI ρ κ} {s':FCS MAI ρ' κ'} (h:s.IsAdmissible Q) (h':s'.IsAdmissible Q) :
    (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
/-- 推出(FCS.idSys x β).IsAdmissible Q -/
private theorem admA {x:ρ → PathP MAI} (hx: ∀ j, Q (x j)) (β:ρ → ℝ):(FCS.idSys x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid
/-- 要求FilterLim含tendsto等字段 -/
structure FilterLim {I:Type*} (l:Filter I) (W:I → PosMoveAddD) (f f':ColFunct MAI):Prop where
  tendsto: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ), s.IsAdmissible PathP.FSF →
    Tendsto (fun i => f (s.mapLabels (W i).mat44)) l (𝓝 (f' s))
namespace FilterLim
variable {I:Type*} {l:Filter I} [l.NeBot] {W:I → PosMoveAddD} {f f':ColFunct MAI} (lim:FilterLim l W f f')
  {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim
/-- 由同余性得f' s=f' s' -/
theorem eq {s:FCS MAI ρ κ} {s':FCS MAI ρ' κ'} (hs:s.IsAdmissible PathP.FSF) (hs':s'.IsAdmissible PathP.FSF)
    (h: ∀ i, f (s.mapLabels (W i).mat44) = f (s'.mapLabels (W i).mat44)):f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')
/-- 比较f'在s和s'处 -/
theorem le {s:FCS MAI ρ κ} {s':FCS MAI ρ' κ'} (hs:s.IsAdmissible PathP.FSF) (hs':s'.IsAdmissible PathP.FSF)
    (h: ∀ i, f (s.mapLabels (W i).mat44) ≤ f (s'.mapLabels (W i).mat44)):f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h
/-- 改写得ColumnAxioms PathP.FSF f' -/
theorem bGt (h:ColumnAxioms PathP.FSF f):ColumnAxioms PathP.FSF f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (adm3 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FCS.directSum, PosMoveAddD.mat849]
    exact h.add _ _ ((W i).matAdm hs) ((W i).matAdm hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (admA hx β)).congr fun i => h.diag _ β fun j => (W i).mat402 (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvAux hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).matAdm hs) ((W i).matAdm hs') e e' hvAux fun k k' hk =>
      ⟨congrArg (W i).mat44 (hq k k' hk).1, (hq k k' hk).2⟩
  triangular s u s' hs hs' hb := lim.le (adm3 hs hs') hb fun i => by
    have valid := (W i).matAdm hb
    rw [PosMoveAddD.mat849] at valid
    rw [FCS.directSum, PosMoveAddD.mat849, PosMoveAddD.mat849]
    exact h.triangular _ u _ ((W i).matAdm hs) ((W i).matAdm hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).moveEqMat hs hg
    rw [e, h.move _ g' ((W i).matAdm hs) hg']
  context s A A' x' hs on hx' hcovA hd := lim.eq ⟨fun k => ⟨_, (on k).add hcovA hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).mat743 on hcovA hd]
    exact h.context _ _ _ _ ((W i).matAdm hs) (fun k => (W i).matUnion (on k)) ((W i).mat402 hx')
      ((W i).matUnion hcovA) ((W i).disjoint4 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun k => s.β k+c) hs).congr fun i => h.raise _ c ((W i).matAdm hs))
    ((lim.tendsto s hs).add_const _)
/-- 改写得f' (s.evalIff ξ)=ξ*f' s -/
theorem evalIff {Δ:ℕ → ColFunct MAI} (h:GsAxioms PathP.FSF f Δ) (s:FCS MAI ρ κ) {ξ:ℝ} (hξ:0 < ξ)
    (hs:s.IsAdmissible PathP.FSF):f' (s.evalIff ξ) = ξ*f' s := by
  have valid:(s.evalIff ξ).IsAdmissible PathP.FSF := ⟨fun k => evalIffMap.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).evalIffEqMat s hξ]
  exact h.scale _ ξ hξ ((W i).matAdm hs)
/-- 构造ConvexOn所需见证 -/
theorem convexGt {Δ:ℕ → ColFunct MAI} (h:GsAxioms PathP.FSF f Δ) (s:FCS MAI ρ κ) (hs:s.IsAdmissible PathP.FSF) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.withShifts _) hs)
    (((lim.tendsto (s.withShifts β) hs).const_smul a).add ((lim.tendsto (s.withShifts β') hs).const_smul b))
    fun i => (h.convex _ ((W i).matAdm hs)).2 trivial trivial ha hb hab
/-- 推出PrAxioms PathP.FSF f' Δ' -/
theorem letIA {Δ Δ':ℕ → ColFunct MAI} (h:PrAxioms PathP.FSF f Δ)
    (pr34: ∀ ℓ:ℕ, ℓ.Prime → FilterLim l W (Δ ℓ) (Δ' ℓ)):PrAxioms PathP.FSF f' Δ' where
  colFun ℓ hℓ := (pr34 ℓ hℓ).bGt (h.colFun ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (pr34 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).matAdm hs) ((W i).matAdm hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((pr34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).matAdm hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, cardBd3, dimA⟩ := sumBd28 l s.v s.β
      (fun i β => f ((s.withShifts β).mapLabels (W i).mat44)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ*(f (s.mapLabels (W i).mat44)-Δ ℓ (s.mapLabels (W i).mat44)))
      (∑ ℓ ∈ P, Real.log ℓ*(f' s-Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((pr34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).matAdm hs) P hP)
    exact ⟨sh, w, share, cardBd3, dimA.trans (le_add_of_nonneg_right hε.le)⟩
end FilterLim
namespace RepresentedModel
variable (P:RepresentedModel) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
/-- 选取C控制P.J -/
theorem matLeC2 {s:FCS MAI ρ κ} (hs:s.IsAdmissible PathP.FSF) :
    ∃ C, ∀ W:PosMoveAddD, P.J (s.mapLabels W.mat44) ≤ C := by
  refine ⟨jd s.v (fun _ => (0:P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have evalBd := subLeDist8 P.rep.mass hs.2 (fun i => P.F (W.mat44 (s.x i))) (fun _ => 0) s.β
  have norm: ∀ i, dist (P.F (W.mat44 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.addEqRange evalIffMap P.model (W.mat402 (hs.1 i))).2.trans (W.matEqNorm (hs.1 i))
  rw [← P.rep.deg _ (W.matAdm hs), diteEqLeftFintypeGt]
  simp only [norm] at evalBd
  exact sub_le_iff_le_add'.1 (le_of_abs_le evalBd)
/-- 选取C控制绝对值 -/
theorem matLeC3 {f:ColFunct MAI} (hf:BGtAdmSub PathP.FSF P.J f) {s:FCS MAI ρ κ}
    (hs:s.IsAdmissible PathP.FSF): ∃ C, ∀ W:PosMoveAddD, |f (s.mapLabels W.mat44)| ≤ C := by
  obtain ⟨C, hC⟩ := P.matLeC2 hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.bGt.sumBd24 _ c (W.matAdm hs) hc)
    ((hf.le _ (W.matAdm hs)).trans (hC W))⟩
/-- 构造FilterLim所需见证 -/
theorem matGt25 {f:ColFunct MAI} (hf:BGtAdmSub PathP.FSF P.J f) {I:Type*} (𝒰:Ultrafilter I)
    (W:I → PosMoveAddD):FilterLim 𝒰 W f fun s => ultralimit 𝒰 fun i => f (s.mapLabels (W i).mat44) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.matLeC3 hf hs
    tendstoTendstoGt 𝒰 (.of_forall fun i => hC (W i))
end RepresentedModel
end APF
end
end

/- P.M30154 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 环化简，将dist值化为dist x y -/
private theorem dist175 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y:X) :
    dist (APF.RMA.box x y) ((2:ℝ≥0) • x) = dist x y := by
  rw [box, RMA.distE, dist_comm, mid, dist13 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring
namespace RepresentedModel
variable (P:RepresentedModel) (W:ℕ → PosMoveAddD) (𝒰:Ultrafilter ℕ)
/-- 选取J满足P.AdmTendsto -/
theorem exMatModel: ∃ J Δ, P.AdmTendsto W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => ultralimit 𝒰 fun i => P.Δ ℓ (s.mapLabels (W i).mat44), fun s hs =>
    ⟨(P.matGt25 P.model.comapMap 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.matGt25 (P.model.letIBGt hℓ) 𝒰 W).tendsto s hs⟩⟩
/-- 把L2F.rankMeas化为W.castGtNeSec -/
theorem mat835 (W:PosMoveAddD) {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) :
    L2F.rankMeas (P.F (W.mat44 x)) (P.F (W.mat44 x')) = W.castGtNeSec (L2F.rankMeas (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.matEqUniv3, W.matEqUniv3, PosMoveAddD.castGtNeSec]
  exact P.evalIffEqMes (I := I ∪ I') (hI.elimFin Finset.subset_union_left) (hI'.elimFin Finset.subset_union_right)
    (c := fun c:W.s => c.1) Subtype.val_injective (w := fun c:W.s => W.w c) (fun c => W.pos c c.2) Finset.univ
variable {W} in
/-- 选取p满足Tendsto -/
private theorem actEqY2 (hW:PosMoveAddD.AtTopMes W) {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) :
    ∃ p q r:ℝ, dist (P.F x) (P.F x')^2 = (p-q)^2+r^2 ∧
      ∀ (f:ℝ × ℝ → ℝ) (C:ℝ), Continuous f → (∀ z, |f z| ≤ C*(1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂ L2F.rankMeas (P.F ((W i).mat44 x)) (P.F ((W i).mat44 x'))) atTop
          (𝓝 (∫ z, f z ∂mes5 p q r)) := by
  have h2:MemLp id 2 (L2F.rankMeas (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨L2F.memGtMes _ _, L2F.memGtMes2 _ _⟩
  have h0: ∫ z, z ∂ L2F.rankMeas (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.addEqRange evalIffMap P.model hx).1]
    nth_rw 2 [(P.rep.addEqRange evalIffMap P.model hx).1]
    rw [← (P.rep.addEqRange evalIffMap P.model hx').1, L2F.mes7 _ (P.F x'), L2F.mes6 (P.F x),
      ← integral_pair (L2F.integrableGt_2 _ _) (L2F.intgGtMes2 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.tendstoBd15 _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (L2F.memGtMes (P.F x) (P.F x')).integrable_sq
    have sq₂ := (L2F.memGtMes2 (P.F x) (P.F x')).integrable_sq
    have detEqUniv := (L2F.intgGtMes4 (P.F x) (P.F x')).const_mul 2
    have expand: ∀ z:ℝ × ℝ, (z.1-z.2)^2 = z.1^2-2*(z.1*z.2)+z.2^2 := fun z => by ring
    have left:Integrable (fun z:ℝ × ℝ => z.1^2-2*(z.1*z.2)) _ := sq₁.sub detEqUniv
    rw [L2F.distsub]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ detEqUniv, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.mat835 _ hx hx', intEqReal p q r hf] using lim f C hf bound
variable {P W 𝒰} {J:ColFunct MAI} {Δ:ℕ → ColFunct MAI} (hl:P.AdmTendsto W 𝒰 J Δ)
  (h𝒰:(𝒰:Filter ℕ) ≤ atTop) (hW:PosMoveAddD.AtTopMes W)
include hl h𝒰 hW
/-- 多项式估算，将J化为和 -/
private theorem AdmTendsto.evalEqZero {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) (ϑ:ℝ) :
    J (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.actEqY2 hW hx hx'
  have bound: ∀ z:ℝ × ℝ, |max (z.1-z.2-ϑ) 0| ≤ (2 + |ϑ|)*(1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have intCoeff := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [maxE6 hd] at intCoeff
  have valid:(FCS.twoTest x x' ϑ).IsAdmissible PathP.FSF :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) intCoeff
  rw [(W i).mat351]
  exact P.rep.withLpE P.model ((W i).mat402 hx) ((W i).mat402 hx') ϑ
/-- 改写得GsAxioms PathP.FSF J Δ -/
theorem AdmTendsto.unifIffRoot:GsAxioms PathP.FSF J Δ :=
  have lim:FilterLim 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { colFun := lim.bGt P.model.colFun
    primeDefectAxioms := lim.letIA P.model.primeDefectAxioms fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).matAdm hs) ((W i).matAdm hs')
    scale := fun s _ hξ hs => lim.evalIff P.model s hξ hs
    convex := fun s hs => lim.convexGt P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.distEqBd P.model hx hx' hc]
      exact hl.evalEqZero h𝒰 hW hx hx' ϑ }
variable {M:FMS.{0} ℚ} {F:PathP MAI → M.F} (r:RepresentsFn PathP.FSF J M F)
include r
/-- 由deg推得tendstoGt8 -/
private theorem AdmTendsto.tendstoGt8 {ι:Type} [Fintype ι] (w:sm72 ℚ ({x:PathP MAI // x.FSF} × ℝ) ι) :
    Tendsto (fun i => FMS.rank (M := P.M) (w.eval (sub62 PathP.FSF fun x => P.F ((W i).mat44 x)))) 𝒰
      (𝓝 (FMS.rank (M := M) (w.eval (sub62 PathP.FSF F)))) := by
  refine r.tendstoGt8 evalIffMap (hl.unifIffRoot h𝒰 hW) _ PathP.FSF (fun _ h => h) evalIffMap.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).matEqZero19, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).matAdm hs), diteEqLeftFintypeGt, diteEqLeftFintypeGt]
  rfl
/-- 使L2F.rankMeas与mes5 p q s相等 -/
private theorem AdmTendsto.distEqPow6 {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) :
    ∃ p q s:ℝ, dist (P.F x) (P.F x')^2 = (p-q)^2+s^2 ∧ L2F.rankMeas (F x) (F x') = mes5 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.actEqY2 hW hx hx'
  refine ⟨p, q, s, hd, leContEq (l := 𝒰)
    (fun i => L2F.rankMeas (P.F ((W i).mat44 x)) (P.F ((W i).mat44 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [L2F.jointIci]
    have word := hl.tendstoGt8 h𝒰 hW r ((sm72.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [sm72.eval, sub62] at word
    exact word
  · have matEqPlace: ∀ z:ℝ × ℝ, |f z| ≤ 1*(1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf matEqPlace).mono_left h𝒰
/-- 将dist化为距离 -/
theorem AdmTendsto.dist11 {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.distEqPow6 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, L2F.distsub, law, intEqPow]
/-- 选取p实现FMS.rank等式 -/
theorem AdmTendsto.subEqSubmSys (x x':PathP MAI) (hx:x.FSF) (hx':x'.FSF): ∃ p q r, ∀ a b,
    FMS.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateTail p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.distEqPow6 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← real2, ← law, L2F.jointIci]; rfl⟩
/-- 改写得IndepMultiply PathP.FSF F -/
theorem AdmTendsto.inlMemInr:IndepMultiply PathP.FSF F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exSmEval hS
  obtain ⟨w', rfl, hcovA⟩ := exSmEval hT
  obtain ⟨v, hvAux⟩ := w.subEqEval w'
  have step: ∀ i {A:Finset MAI} (x:PathP MAI) (a:ℝ), x.FSF → x.IsFilOn A →
      (P.F ((W i).mat44 x)).step a ∈ stepSubspsOn PathP.FSF P.F ((W i).cardLeMul A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).mat402 hx, (W i).matUnion hA, rfl⟩
  have lim := hl.tendstoGt8 h𝒰 hW r v
  rw [hvAux M.toSMS] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendstoGt8 h𝒰 hW r w).mul (hl.tendstoGt8 h𝒰 hW r w'))
  rw [hvAux P.M.toSMS]
  exact P.prod _ _ ((W i).disjoint4 hd) _ _ (on _ _ _ (step i)) (hcovA _ _ _ (step i))
/-- 推出F y=(APF.RMA.box (F x) (F x')) -/
private theorem AdmTendsto.wId {y x x':PathP MAI} (hy:y.FSF) (hx:x.FSF) (hx':x'.FSF)
    (h:P.F y = (APF.RMA.box (P.F x) (P.F x'))):F y = (APF.RMA.box (F x) (F x')) := by
  have double: ∀ {z:PathP MAI}, z.FSF → dist (F y) ((2:ℝ≥0) • F z) = dist (P.F y) ((2:ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.evalIffEqRoots evalIffMap (hl.unifIffRoot h𝒰 hW) hz two_ne_zero,
        ← P.rep.evalIffEqRoots evalIffMap P.model hz two_ne_zero]
      exact hl.dist11 h𝒰 hW r hy (evalIffMap.scale hz (by norm_num))
  refine wId8 ?_ ?_
  · rw [double hx, h, dist175, hl.dist11 h𝒰 hW r hx hx']
  · rw [double hx', h, boxMidEqL, dist175, hl.dist11 h𝒰 hW r hx hx', dist_comm]
/-- 把路径和映到box组合 -/
theorem AdmTendsto.add (I I':Finset MAI) (x x':PathP MAI) (hx:x.IsFilOn I) (hx':x'.IsFilOn I')
    (hd:Disjoint I I'):F (x.add x') = (APF.RMA.box (F x) (F x')) :=
  hl.wId h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
/-- 分情形求F的值 -/
theorem AdmTendsto.lift (ϱ:ℝ≥0) (I:Finset MAI) (x:PathP MAI) (hx:x.IsFilOn I) :
    F (x.lift ϱ I) = (APF.RMA.box (ϱ • F (PathP.F (coordPart I))) (F x)) := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.valEqZero, RMA.valEqZero3, xIdL]
  have top:(PathP.F (coordPart I)).FSF := ⟨I, PathP.zeroLeOneMove le_rfl⟩
  rw [← r.evalIffEqRoots evalIffMap (hl.unifIffRoot h𝒰 hW) top ne]
  refine hl.wId h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (evalIffMap.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.evalIffEqRoots evalIffMap P.model top ne, P.lift ϱ I x hx]
/-- 将dist化为距离 -/
theorem AdmTendsto.dist24 (ϱ:ℝ≥0) (I:Finset MAI) (x x':PathP MAI) (hx:x.IsFilOn I) (hx':x'.IsFilOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.dist11 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.dist_lift ϱ I x x' hx hx').trans (hl.dist11 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end RepresentedModel
end APF
end
end

/- P.M81179 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 PairwiseSigma
universe u
section AddIsFm4
variable (P:RepresentedModel) {f:ColFunct MAI} (hf:BGtAdmSub PathP.FSF P.J f) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v:Matrix ρ κ ℤ} (hvAux:GsReal v) (β:κ → ℝ)
include hf hvAux
/-- 用和式控制两项之差 -/
private theorem normPlus {I I':Finset MAI} (hd:Disjoint I I') {a b:κ → PathP MAI}
    (ha: ∀ i, (a i).IsFilOn I) (hb: ∀ i, (b i).IsFilOn I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩-f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus: ∀ i, (a i).FSF := fun i => ⟨I, ha i⟩
  have hHS5: ∀ i, ((a i).add (b i)).FSF := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq: ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist4, (P.rep.addEqRange evalIffMap P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.coordLeZero evalIffMap P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨hHS5, hvAux⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.subLeNorm P.model (hHS5 i) (plus i)
  · refine (hf.coordLeZero evalIffMap P.model ⟨v, a, β⟩ _ ⟨plus, hvAux⟩ hHS5).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.subLeNorm P.model (plus i) (hHS5 i)
/-- 用和式控制两项之差 -/
private theorem matNorm {m:ℕ} {I:Fin m → Finset MAI} {A A':Type} [DecidableEq A] [DecidableEq A']
    (𝓕:MvPDen I A) (𝓖:MvPDen I A') {t:Finset A} (ht:t ⊆ 𝓕.s) {e:A → A'} (inj:Function.Injective e)
    (mem:t.image e ⊆ 𝓖.s) (hj: ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw: ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x:κ → Fin m → PathP MAI} (hx: ∀ i j, (x i j).IsFilOn (I j))
    (total: ∀ i, (𝓕.mat44 𝓕.s (x i)).norm = (𝓖.mat44 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.mat44 𝓕.s (x i), β⟩-f ⟨v, fun i => 𝓖.mat44 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.mat44 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, suppAlg, hg⟩ := 𝓕.move8 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.matUnion (hx i) ht
  have hcovA := fun i => 𝓖.matUnion (hx i) mem
  have off := fun i => 𝓕.matUnion (hx i) (Finset.sdiff_subset (t := t))
  have hSdiffSubset := fun i => 𝓖.matUnion (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched:f ⟨v, fun i => 𝓖.mat44 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.mat44 t (x i), β⟩ := by
    simpa only [FCS.mapLabels, fun i => hg (x i) (hx i)] using
      hf.bGt.move ⟨v, fun i => 𝓕.mat44 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, hvAux⟩ suppAlg
  have sumSm2: ∀ i, (𝓖.mat44 (𝓖.s \ t.image e) (x i)).norm = (𝓕.mat44 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.mat290 ht, 𝓖.mat290 mem] at sq
    rw [PathP.norm10 (on i) (off i) (𝓕.disjointBiUnion ht),
      PathP.norm10 (hcovA i) (hSdiffSubset i) (𝓖.disjointBiUnion mem), ← hg (x i) (hx i),
      PathP.FSF.moveEqNorm ⟨_, on i⟩ suppAlg, add_right_inj] at sq
    exact (sq_eq_sq₀ (PathP.normNonneg _) (PathP.normNonneg _)).1 sq.symm
  have left := normPlus P hf hvAux β (𝓕.disjointBiUnion ht) on off
  have right := normPlus P hf hvAux β (𝓖.disjointBiUnion mem) hcovA hSdiffSubset
  simp only [← 𝓕.mat290 ht, ← 𝓖.mat290 mem, matched, sumSm2] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.mat44 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.mat44 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.mat44 𝓖.s (x i), β⟩)]
omit hf hvAux in
/-- 清分母时用和式控制范数 -/
private theorem matLeNorm {m:ℕ} {W:PosMoveAddD} (c:BlockCopies m) {δ:ℝ} (hδ:0 ≤ δ) {T:Fin m → Finset ℕ}
    (hT: ∀ j, ∑ n ∈ W.s \ T j, W.w n^2 ≤ δ^2) {x:Fin m → PathP MAI} (hx: ∀ j, (x j).IsFilOn (c.I j)) :
    ((exSubalgAlgIndep W c).mat44 ((exSubalgAlgIndep W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm^2) := by
  have sumSm2:((exSubalgAlgIndep W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [exSubalgAlgIndep]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(exSubalgAlgIndep W c).matEqNorm2 hx Finset.sdiff_subset, sumSm2, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos:(0:ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [exSubalgAlgIndep, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n^2)*(x j).norm^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)
/-- 用和式控制两项之差 -/
private theorem matOfFn {m:ℕ} {W:PosMoveAddD} (c:BlockCopies m) {δ:ℝ} (hδ:0 ≤ δ)
    (hW: ∀ j, ∃ T e, MemUnpair W (c.q j) (δ^2) T e) {x:κ → Fin m → PathP MAI}
    (hx: ∀ i j, (x i j).IsFilOn (c.I j)) :
    |f ⟨v, fun i => W.mat44 (c.pow (x i)), β⟩-f ⟨v, fun i => W.mat44 (PathP.listSum (List.ofFn (x i))), β⟩| ≤
      δ*(2 * ∑ i, √(∑ j, (x i j).norm^2)) := by
  classical
  choose T e h using hW
  have mem: ∀ {a:Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := matNorm P hf hvAux β (exSubalgAlgIndep W c) (sub9 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [mat338 W c (hx _), mat354 W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact matLeNorm c hδ (fun j => (h j).sumSm2) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← mat338 W c (hx i), ← mat354 W c (hx i), W.matEqNorm (c.ofFnA (hx i)).1,
      W.matEqNorm (c.ofFnA (hx i)).2, c.normEqFn (hx i)]
end AddIsFm4
/-- 由单调性得MatFn f' -/
private theorem diffLim (P:RepresentedModel) {f f':ColFunct MAI} (hf:BGtAdmSub PathP.FSF P.J f) {l:Filter ℕ} [l.NeBot]
    (hl:l ≤ atTop) (lim: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ),
      s.IsAdmissible PathP.FSF → Tendsto (fun i => f (s.mapLabels (matNeAbs i).mat44)) l (𝓝 (f' s))):MatFn f' := by
  intro m c ρ κ _ _ _ v x β hvAux hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.ofFnA (hx i)).1, hvAux⟩).sub
    (lim ⟨v, fun i => PathP.listSum (List.ofFn (x i)), β⟩ ⟨fun i => (c.ofFnA (hx i)).2, hvAux⟩)).abs
  have small: ∀ δ:ℝ, 0 < δ → _ ≤ δ*(2 * ∑ i, √(∑ j, (x i j).norm^2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => atTop8 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => matOfFn P hf hvAux β c hδ.le h hx
  have hTendstoGtSub:Tendsto (fun δ:ℝ => δ*(2 * ∑ i, √(∑ j, (x i j).norm^2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0:ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hTendstoGtSub (eventually_mem_nhdsWithin.mono small)))
/-- 选取函数W满足MatFn -/
theorem exUltrafilterFilter: ∃ W:ℕ → PosMoveAddD, PosMoveAddD.AtTopMes W ∧ ∀ (P:RepresentedModel) (𝒰:Ultrafilter ℕ) J Δ,
    (𝒰:Filter ℕ) ≤ atTop → P.AdmTendsto W 𝒰 J Δ → MatFn J ∧ ∀ ℓ, ℓ.Prime → MatFn (Δ ℓ) :=
  ⟨matNeAbs, filterPos, fun P _ _ _ h𝒰 lim => ⟨diffLim P P.model.comapMap h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => diffLim P (P.model.letIBGt hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩
end APF
end
end

/- P.M35659 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 高斯模型中PowModel非空 -/
theorem RepresentedModel.nonemppowModel (P:RepresentedModel):Nonempty PowModel := by
  obtain ⟨W, hW, pow⟩ := exUltrafilterFilter
  have h𝒰:(hyperfilter ℕ:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exMatModel W (hyperfilter ℕ)
  have h := hl.unifIffRoot h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.idealBd2 evalIffMap
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.inlMemInr h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.dist24 h𝒰 hW r⟩,
    hl.subEqSubmSys h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩
end APF
end
end

/- P.M06599 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.PosIsBdd
variable {B Z W V A M Q:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M] {T:FamA B Z W V X}
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- 素数泛函中T.rkEqSm n非零 -/
theorem valNeZero8 (h0:T ≠ 0) (n:ℕ):T.rkEqSm n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)
omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
/-- 将fderivEqMul展开为有限和 -/
theorem nodeEqFinset (T:FamA B Z W V X) (node:A → B) (DenAct:B → Finset M) (u:B → Z × M → W)
    (θ:B → Z × M → ℚ) (x: ∀ p, setoidMem X (fun _:A => M) p) :
    (T.famSetoidMem node DenAct).fderivEqMul u θ x = ∑ m ∈ Fintype.piFinset DenAct, if ∀ a, x (.inr a) = m (node a) then
      T.fderivEqMul (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [FamA.fderivEqMul, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) fun _ => M).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← sum_subset (subset_univ (Fintype.piFinset DenAct))]
  · refine sum_congr rfl fun m hm => ?_
    rw [Fintype.mem_piFinset] at hm
    by_cases hx: ∀ a, x (.inr a) = m (node a) <;> simp [FamA.famSetoidMem, FamA.fderivEqMul, hm, hx]
  · intro m _ hm
    rw [Fintype.mem_piFinset] at hm
    simp [FamA.famSetoidMem, hm]
omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
/-- 反证得(DenAct b).Nonempty -/
theorem piEqEmptyNotIffEq {node:A → B} {DenAct:B → Finset M} {u:B → Z × M → W} {θ:B → Z × M → ℚ}
    (h:(T.famSetoidMem node DenAct).fderivEqMul u θ ≠ 0) (b:B):(DenAct b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [nodeEqFinset, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty, Pi.zero_apply]
omit [Fintype W] in
/-- 用sum_nonneg推出NodePoly -/
theorem nodeGtG (F:TensVal Q) (y:V → Q) (node:A → B) (pos:A → Q) {s G:ℝ}
    (hG:F.g (Sum.elim y pos) ≤ G) (h: ∀ u θ, T.fderivEqMul u θ ≠ 0 → F.val (labT (T.fderivEqMul u θ) y) ≤ s) :
    NodePoly F T y node pos s fun _ => G := by
  classical
  intro M _ DenAct u θ h0
  let C:(B → M) → (∀ v, X v) → ℚ := fun m => T.fderivEqMul (fun b z => u b (z, m b)) fun b z => θ b (z, m b)
  let S:Fintype.piFinset DenAct → (∀ p, setoidMem X (fun _:A => M) p) → ℚ := fun m x =>
    if ∀ a, x (.inr a) = m.1 (node a) then C m fun v => x (.inl v) else 0
  have hsum:(T.famSetoidMem node DenAct).fderivEqMul u θ = ∑ m, S m := funext fun x => by
    rw [nodeEqFinset, Finset.sum_apply, ← sum_coe_sort]
  have htermA: ∀ m, S m ≠ 0 → F.val (labT (S m) (Sum.elim y pos)) ≤ s := fun m hm => by
    have hC:C m ≠ 0 := fun hC => hm (funext fun x => by simp [S, hC])
    refine le_trans (F.valNonnegNeIffLe Sum.inl (S m) (C m)
      (fun p => match p with | .inl _ => fun _ => 1 | .inr a => fun μ => if μ = m.1 (node a) then 1 else 0)
      (fun _ a => a) (fun x => ?_) _) (h _ _ hC)
    simp [S, Fintype.prod_sum_type, Fintype.prod_boole]
  have hle := F.infLeHt S (Sum.elim y pos) htermA (hsum ▸ h0)
  rw [← hsum, Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun b _ =>
    Nat.cast_ne_zero.2 (piEqEmptyNotIffEq h0 b).card_pos.ne'] at hle
  rw [← mul_sum]
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG ?_))
  exact sum_nonneg fun b _ => Real.log_natCast_nonneg _
open Classical in
/-- 逐分支定义inlInr106 -/
private def inlInr106 (node:A → B) (DenAct:B → Finset M) (u:B → Z × M → W) (θ:B → Z × M → ℚ) (z:B → Z)
    (w:B → W):V ⊕ B → (∀ p, setoidMem X (fun _:A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ DenAct b, if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0
omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
/-- 逐项，将push展开为求和 -/
private theorem inlInrGtInl (T:FamA B Z W V X) (node:A → B) (DenAct:B → Finset M)
    (u:B → Z × M → W) (θ:B → Z × M → ℚ) (ξ:V ⊕ B → ∀ p, setoidMem X (fun _:A => M) p) :
    push (Sum.map id node) ((T.famSetoidMem node DenAct).fderivEqMul u θ) ξ = ∑ l:(B → Z) × (B → W),
      (∏ p, inlInr106 node DenAct u θ l.1 l.2 p (ξ p))*T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  simp only [push, nodeEqFinset, Fintype.prod_sum_type, inlInr106, prod_const_one, one_mul, prod_univ_sum,
    sum_mul, Fintype.prod_ite_zero, Sum.map_inl, Sum.map_inr, id]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hiff: ∀ (z:B → Z) (w:B → W),
      (∀ b, (∀ a, node a = b → ξ (.inr b) (.inr a) = m b) ∧ u b (z b, m b) = w b) ↔
        (∀ a, ξ (.inr (node a)) (.inr a) = m (node a)) ∧ (fun b => u b (z b, m b)) = w := fun z w => by
    rw [forall_and, funext_iff]
    exact and_congr_left' ⟨fun h a => h _ a rfl, fun h b a hab => hab ▸ h a⟩
  simp only [hiff, Fintype.sum_prod_type]
  by_cases hx: ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [hx, FamA.fderivEqMul]
/-- 按定义验证NodePoly -/
theorem nodeElim (F:TensVal Q) (y:V → Q) (node:A → B) (c:B → Q) {s:ℝ}
    (h: ∀ z w, F.val (labT (T z w) y) ≤ s):NodePoly F T y node (c ∘ node)
      (s+F.g (Sum.elim y c)*Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ DenAct u θ h0
  have hOverBd:Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let S:(B → Z) × (B → W) → (V ⊕ B → ∀ p, setoidMem X (fun _:A => M) p) → ℚ := fun l ξ =>
    (∏ p, inlInr106 node DenAct u θ l.1 l.2 p (ξ p))*T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hsum:push (Sum.map id node) ((T.famSetoidMem node DenAct).fderivEqMul u θ) = ∑ l, S l := funext fun ξ => by
    rw [inlInrGtInl, Finset.sum_apply]
  have htermA: ∀ l, S l ≠ 0 → F.val (labT (S l) (Sum.elim y c)) ≤ s := fun l _ =>
    (F.valNonnegNeIffLe Sum.inl (S l) (T l.1 l.2) _ (fun v a => a (.inl v)) (fun _ => rfl) _).trans (h _ _)
  have hle := F.infLeHt S (Sum.elim y c) htermA (hsum ▸ pushNeZero h0 _)
  rw [← hsum, F.push', ← hOverBd] at hle
  simpa using hle
/-- 用基数控制F.val -/
theorem logBd158 (F:TensVal Q) (S:(∀ v, X v) → ℚ) (y:V → Q) :
    F.val (labT S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [F.const S y fun u => hV.elim u]
  · exact F.mulBd29 (LabTens.univUniv (labT S y)) (y v₀) (F.valNonneg17 y) (F.insertIffLe y v₀)
/-- 选取C控制0 -/
theorem exNode (F:TensVal Q) (T:FamA B Z W V X) (y:V → Q) (c:B → Q): ∃ C, 0 ≤ C ∧
    ∀ (A:Type) [Fintype A] [DecidableEq A] (node:A → B) (n:ℕ),
      NodePoly F (T.rkEqSm n) y node (c ∘ node) (n*C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c)*Real.log (Fintype.card ((B → Z) × (B → W))), ?_, fun A _ _ node n => ?_⟩
  · exact add_nonneg (mul_nonneg (F.valNonneg17 _) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.valNonneg17 _) (Real.log_natCast_nonneg _))
  · convert nodeElim F y node c fun z w => logBd158 F (T.rkEqSm n z w) y using 1
    have hcard:Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) = Fintype.card ((B → Z) × (B → W))^n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm]
    simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
    ring
omit [Fintype W] in
/-- 逐点证NodePoly对和的封闭性 -/
theorem nodeGtAdd {F:Flat} {y:V → EuPl} {node:A → B} {pos pos':A → EuPl} {s s' τ:ℝ} {r r':B → ℝ}
    (h:NodePoly F.toTensVal T y node pos s r) (h':NodePoly F.toTensVal T y node pos' s' r') (h0:0 ≤ τ)
    (h1:τ ≤ 1):NodePoly F.toTensVal T y node (fun a => (1-τ) • pos a+τ • pos' a) ((1-τ)*s+τ*s')
      fun b => (1-τ)*r b+τ*r' b := by
  intro M _ DenAct u θ hNeA
  have hc := (F.polyGt ((T.famSetoidMem node DenAct).fderivEqMul u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 τ)
  have hOverBd:(1-τ) • Sum.elim y pos+τ • Sum.elim y pos' =
      Sum.elim y fun a => (1-τ) • pos a+τ • pos' a := by
    funext p
    rcases p with v | a
    · simp [← add_smul]
    · simp
  have e1 := mul_le_mul_of_nonneg_left (h M DenAct u θ hNeA) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (h' M DenAct u θ hNeA) h0
  simp only [hOverBd, smul_eq_mul] at hc
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith
end APF.FlatR.PosIsBdd
end
end

/- P.M37618 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.PosIsBdd
variable {B Z W V Q:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
/-- 要求θ b z=0∨θ b z=1 -/
def HequivH (θ:B → Z → ℚ):Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1
/-- 逐项，把tensPow化为连乘 -/
theorem prod86 (T:FamA B Z W V X) (u:B → Z → W) (θ:B → Z → ℚ) (m:ℕ) :
    tensPow m (T.fderivEqMul u θ) = (T.rkEqSm m).fderivEqMul (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [tensPow, FamA.fderivEqMul, FamA.rkEqSm, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_:B) (_:Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl
/-- 用trans定义split -/
private def split (m ν:ℕ) (Y:Type):(Fin (m*ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)
/-- 由fderivEqMul推得mul566 -/
private theorem mul566 (T:FamA B Z W V X) (m ν:ℕ) (u:B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ:B → (Fin m → Fin ν → Z) → ℚ) (x: ∀ v, Fin (m*ν) → X v) :
    (T.rkEqSm (m*ν)).fderivEqMul (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.rkEqSm ν).rkEqSm m).fderivEqMul u θ fun v => split m ν (X v) (x v) := by
  simp only [FamA.fderivEqMul, FamA.rkEqSm]
  rw [← (Equiv.piCongrRight fun _:B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]
/-- 验证数乘满足T.fderivEqMul -/
private theorem keyE {J:Type} [Fintype J] [DecidableEq J] (T:FamA B Z W V X) (u:B → Z → W)
    (key:Z → J) (c:B → J → ℚ):T.fderivEqMul u (fun b z => c b (key z)) =
      ∑ γ:B → J, (∏ b, c b (γ b)) • T.fderivEqMul u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FamA.fderivEqMul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp
/-- 定义ltLeLeUniv -/
private def ltLeLeUniv [DecidableEq Z] {m:ℕ} (z:Fin m → Z) (a:Z):Fin (m+1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩
/-- 逐项，把连乘化为幂乘积 -/
private theorem prod116 [DecidableEq Z] {m:ℕ} (f:Z → ℚ) (z:Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a^(ltLeLeUniv z a:ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl
/-- 化简证线性组合得a≤b -/
private theorem aLeB9 {a b c:ℝ}
    (h: ∀ m:ℕ, 0 < m → m*a ≤ m*b+c*Real.log (m+1)):a ≤ b := by
  have diffExp:Tendsto (fun m:ℕ => Real.log (m+1)/m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim:Tendsto (fun m:ℕ => b+c*(Real.log (m+1)/m)) atTop (𝓝 b) := by
    simpa using (diffExp.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm':(0:ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F:TensVal Q) {T:FamA B Z W V X} (y:V → Q)
/-- 分类时用s控制F.val -/
private theorem polyLeS {s:ℝ} (h: ∀ m:ℕ, 0 < m → ∀ u θ, HequivH θ → (T.rkEqSm m).fderivEqMul u θ ≠ 0 →
    F.val (labT ((T.rkEqSm m).fderivEqMul u θ) y) ≤ m*s) (u:B → Z → W) (θ:B → Z → ℚ) (h0:T.fderivEqMul u θ ≠ 0) :
    F.val (labT (T.fderivEqMul u θ) y) ≤ s := by
  classical
  refine aLeB9 (c := F.g y*(Fintype.card B*Fintype.card Z)) fun m hm => ?_
  have hsum := prod86 T u θ m
  simp only [prod116] at hsum
  rw [keyE (T.rkEqSm m) _ ltLeLeUniv fun b τ => ∏ a, θ b a^(τ a:ℕ)] at hsum
  have hle := F.infLeHt _ y (s := m*s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ APF.valNeZero8 h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle
/-- 用ν*s控制F.val -/
theorem polyLeMul {s:ℝ} (h: ∀ ν:ℕ, 0 < ν → ∀ u θ, HequivH θ → (T.rkEqSm ν).fderivEqMul u θ ≠ 0 →
    F.val (labT ((T.rkEqSm ν).fderivEqMul u θ) y) ≤ ν*s) (ν:ℕ) (u:B → (Fin ν → Z) → Fin ν → W)
    (θ:B → (Fin ν → Z) → ℚ) (h0:(T.rkEqSm ν).fderivEqMul u θ ≠ 0):F.val (labT ((T.rkEqSm ν).fderivEqMul u θ) y) ≤ ν*s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using logBd158 F ((T.rkEqSm 0).fderivEqMul u θ) y
  refine polyLeS F y (fun m hm u' θ' hθ h0Aux => ?_) u θ h0
  have hequiv := ProtectedH.ofisomorphic (fun v => split m ν (X v)) (mul566 T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.rkBd.lamNeZero h0Aux)
end APF.FlatR.PosIsBdd
end
end

/- P.M96319 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.IntFlat
variable {P ι:Type} {X:P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]
/-- 用连乘定义flat4 -/
def flat4 (a:ι → (∀ s, X s) → ℚ) {n:ℕ} (w:Fin n → ι) (z: ∀ s, Fin n → X s):ℚ :=
  ∏ k, a (w k) fun s => z s k
/-- 由sumSm构造flat7 -/
def flat7 {n:ℕ} (B:(Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z: ∀ s, Fin n → Σ _:ι, X s):ℚ :=
  sumSm (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩
variable [Nonempty P] {n:ℕ}
omit [∀ s, Fintype (X s)] in
omit [DecidableEq P] in
/-- 将flat7值化为B w x -/
theorem flat11 (B:(Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w:Fin n → ι) (x: ∀ s, Fin n → X s) :
    flat7 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sumApplyGt (W := fun _ s => Fin n → X s) B w x
omit [∀ s, Fintype (X s)] [Nonempty P] in
omit [DecidableEq P] in
/-- 反证核对ι条件 -/
theorem orIffNotLeftSigmaGt (z: ∀ s, Fin n → Σ _:ι, X s) :
    (∃ (w:Fin n → ι) (x: ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, flat7 B z = 0) ∧ ∀ a:ι → (∀ s, X s) → ℚ, tensPow n (sumSm (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := exSumApply h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => exSumApply (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩
omit [∀ s, Fintype (X s)] in
omit [DecidableEq P] in
/-- 将tensPow值化为flat4 a w x -/
theorem prodCongrA (a:ι → (∀ s, X s) → ℚ) (w:Fin n → ι) (x: ∀ s, Fin n → X s) :
    tensPow n (sumSm (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = flat4 a w x :=
  prod_congr rfl fun k _ => sumApplyGt (W := fun _ => X) a (w k) fun s => x s k
omit [Nonempty P] in
/-- 反证时用基数控制F.val -/
theorem polyLeLog6 {Q:Type} (F:TensVal Q) (B:(Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p:P → Q) {s:ℝ}
    (hB: ∀ w, B w ≠ 0 → F.val (labT (B w) p) ≤ s) (h0:flat7 B ≠ 0) :
    F.val (labT (flat7 B) p) ≤ s+F.g p*(n*Real.log (Fintype.card ι)) := by
  have hs:0 ≤ s := by
    by_contra hs
    obtain rfl:B = 0 := funext fun w => by_contra fun hw => hs ((F.valNonneg3 _).trans (hB w hw))
    exact h0 (funext fun z => by simp [flat7, sumSm])
  have h := F.logBd24 (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw:B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.rkBd (RatTens.sub' (S := flat7 B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl
/-- 验证素数泛函的Integral -/
def SuccH (F:Flat) (p:P → EuPl) (A B:(∀ s, X s) → ℚ) (N:ℚ) (E s:ℝ):Prop :=
  Integral B ∧ (∀ z, |(B z:ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k:ℤ, A z-B z = N*k) ∧ (B ≠ 0 → F.val (labT B p) ≤ s)
/-- 用sumSm推出SuccH -/
theorem flatVleft2 {F:Flat} {p:P → EuPl} {a:ι → (∀ s, X s) → ℚ} {B:(Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N:ℚ} {E s:ℝ} (h: ∀ w, SuccH F p (flat4 a w) (B w) N E s) :
    SuccH F p (tensPow n (sumSm (X := fun _ => X) a)) (flat7 B) N E
      (s+Flat.Vleft p*(n*Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.sumSm (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := orIffNotLeftSigmaGt z
    · rw [flat11]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := orIffNotLeftSigmaGt z
    · rw [flat11, prodCongrA]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.vleftE]
    exact polyLeLog6 F.toTensVal B p (fun w => (h w).2.2.2) h0
/-- 构造F.HasSAdicApproxs所需见证 -/
theorem poly28 {F:Flat} (hF:F.IsPoslyHomog) (p:P → EuPl) (a:ι → (∀ s, X s) → ℚ) {t:ℝ} (ht:0 ≤ t)
    (S:Finset ℕ) {s H c:ℝ} (b:ℕ → ℕ → ℕ)
    (valuationAlgebraMap_5: ∀ n > 0, ∀ ℓ ∈ S, ∀ w:Fin n → ι, ∃ B, SuccH F p (flat4 a w) B (ℓ^b n ℓ) (H*n) (s*n))
    (hmodAux: ∀ n > 0, ∀ (w:Fin n → ι) z, |(flat4 a w z:ℝ)| * Real.exp (c*n) ≤ ∏ ℓ ∈ S, (ℓ:ℝ)^b n ℓ) :
    F.HasSAdicApproxs (labT (sumSm (X := fun _ => X) a) fun s => t • p s) S
      (t*(s+Flat.Vleft p*Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using valuationAlgebraMap_5 n hn
  refine ⟨b n, fun ℓ => flat7 (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := flatVleft2 (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (labT (flat7 (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := orIffNotLeftSigmaGt (X := X) (ι := ι) z
    · exact (prodCongrA a w x).symm ▸ hmodAux n hn w x
    · rw [show tensPow n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity
end APF.FlatR.IntFlat
end
end

/- P.M77340 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V A:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]
/-- 由convexHull构造zGtAdd -/
def zGtAdd (y:V → EuPl):Set EuPl := convexHull ℝ (Set.range y)
/-- 以y v为首项构造subsetHull -/
def subsetHull (y:V → EuPl) (v:V):zGtAdd y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩
/-- 给出素数泛函条件 -/
def IsCptConvexCond (R:Set EuPl) (K:B → Set EuPl):Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R
/-- 要求ψ.I b pos≤sinA (K b) -/
def IntLog (F:Flat) {R:Set EuPl} {G:ℝ} (K:B → Set EuPl) (ψ:FamNode R B G):Prop :=
  ψ.StrictDer F.toTensVal Subtype.val id ∧
    ∀ (b:B) (A:Type) [Fintype A] [DecidableEq A] (pos:A → R), (∀ a, (pos a:EuPl) ∈ K b) → ψ.I b pos ≤ sinA (K b)
/-- 用下确界定义poly2 -/
def poly2 (F:Flat) (T:FamA B Z W V X) (y:V → EuPl) (K:B → Set EuPl):ℝ :=
  sInf {r | ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), IntLog F K ψ ∧ r = ψ.val T (subsetHull y)}
variable (F:Flat) {T:FamA B Z W V X} {y:V → EuPl}
omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
/-- 把值域化为reduceOrder -/
private theorem rangeEqOrder {R:Set EuPl} (node:A → B) (pos:A → R) (b:B) :
    Set.range (Subtype.val ∘ fun a:{a // node a = b} => pos a) = reduceOrder node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm
/-- 构造IntLog所需见证 -/
theorem convexHullGt {R:Set EuPl} {G:ℝ} (hG:0 < G) {ψ:FamNode R B G} (h:ψ.StrictDer F.toTensVal Subtype.val id)
    {node:A → B} (hn:Function.Surjective node) (pos:A → R)
    (hI: ∀ b, ψ.I b (fun a:{a // node a = b} => pos a) ≤ sinA (reduceOrder node (Subtype.val ∘ pos) b)) :
    IntLog F (fun b => convexHull ℝ (reduceOrder node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have hNeA:Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin:(reduceOrder node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have hHKId := PosIsBdd.posBd6 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a:{a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [rangeEqOrder] at hHKId
  linarith [hI b]
/-- 构造NodePoly所需见证 -/
theorem IntLog.subtyGt {R:Set EuPl} {G:ℝ} (hG:0 < G) {K:B → Set EuPl} {ψ:FamNode R B G} (h:IntLog F K ψ)
    (h0:T ≠ 0) (y:V → R) (node:A → B) (pos:A → R) (hp: ∀ a, (pos a:EuPl) ∈ K (node a)) :
    NodePoly F.toTensVal T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => sinA (K b) := by
  intro M _ DenAct u θ hNeA
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.famBd _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.nodeE hG h0 y node pos DenAct (PosIsBdd.piEqEmptyNotIffEq hNeA)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)
/-- 线性组合得IntLog F K' ψ -/
private theorem IntLog.mono {R:Set EuPl} {G:ℝ} (hG:0 < G) {K K':B → Set EuPl} {ψ:FamNode R B G} (h:IntLog F K ψ)
    (hK:IsCptConvexCond R K) (hK':IsCptConvexCond R K') (hKInclusion: ∀ b, K b ⊆ K' b):IntLog F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := subBd15 (hK b).2.1.isBounded (hK b).1 hε
  have hNeA:Nonempty S := hS.coe_sort
  let pos':S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have hHKId := PosIsBdd.posBd6 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => hKInclusion b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at hHKId
  linarith [h.2 b S pos' fun p => hSK p.2]
/-- 选取ψ控制ψ.val T y -/
private theorem sBd18 {R:Set EuPl} {G:ℝ} (hG:0 < G) (𝒰:Ultrafilter ℕ) (Ψ:ℕ → FamNode R B G)
    (hΨ: ∀ i, (Ψ i).StrictDer F.toTensVal Subtype.val id) {K:B → Set EuPl}
    (hI: ∀ (b:B) (A:Type) [Fintype A] [DecidableEq A] (pos:A → R), (∀ a, (pos a:EuPl) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰:Filter ℕ), (Ψ i).I b pos ≤ sinA (K b)+ε)
    (y:V → R) {s:ℝ} (hs: ∀ ε > 0, ∀ᶠ i in (𝒰:Filter ℕ), (Ψ i).val T y ≤ s+ε) :
    ∃ ψ:FamNode R B G, IntLog F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := FamNode.exLimSig hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)
/-- 最终有1/((i:ℝ)+1)≤ε -/
private theorem addBd258 {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ i:ℕ in (hyperfilter ℕ:Filter ℕ), 1/((i:ℝ)+1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)
/-- 用ψ.val控制poly2 -/
theorem polyBd20 {K:B → Set EuPl} {ψ:FamNode (zGtAdd y) B (Flat.Vleft y)} (h:IntLog F K ψ) :
    poly2 F T y K ≤ ψ.val T (subsetHull y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.valNonneg3 _ _⟩ ⟨ψ, h, rfl⟩
omit [Fintype B] [DecidableEq B] [DecidableEq V] in
/-- 构造IsCptConvexCond所需见证 -/
private theorem rangeMonoGt [Nonempty V]:IsCptConvexCond (zGtAdd y) fun _:B => zGtAdd y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩
omit [DecidableEq V] in
/-- 反证证V非空 -/
private theorem notIffSS (hy:0 < Flat.Vleft y):Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, vleftEqZero] at hy
  exact lt_irrefl _ hy
omit [DecidableEq V] in
/-- 用Flat.Vleft y控制F.g -/
private theorem subtyLeFlat (pos:A → zGtAdd y):F.g (Subtype.val ∘ pos) ≤ Flat.Vleft y := by
  rw [PosIsBdd.range20, ← vleftEqRange]
  exact vleftBd _ _ fun a => (pos a).2
section
variable (h0:T ≠ 0) (hy:0 < Flat.Vleft y)
include h0 hy
/-- 选取ψ满足ψ.StrictDer -/
private theorem subtyLeNode (node:A → B) (pos:A → zGtAdd y) {s:ℝ} {r:B → ℝ}
    (h: ∀ n:ℕ, NodePoly F.toTensVal (T.rkEqSm n) y node (Subtype.val ∘ pos) (n*s) r) :
    ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), ψ.StrictDer F.toTensVal Subtype.val id ∧ ψ.val T (subsetHull y) ≤ s ∧
      ∀ b, ψ.I b (fun a:{a // node a = b} => pos a) ≤ r b :=
  have := notIffSS hy
  nodeBd F.toTensVal Subtype.val hy (fun _ _ _ => subtyLeFlat F) h0 (subsetHull y) node pos s r h
/-- 选取ψ使IntLog F K ψ -/
private theorem exFlatVleft {K:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) :
    ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), IntLog F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos:B → zGtAdd y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := PosIsBdd.exNode F.toTensVal T y c
  obtain ⟨ψ, hψ, -, hI⟩ := subtyLeNode F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have hNeA:Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have hHKId := PosIsBdd.posBd6 hy hψ b (hK b).2.1.isBounded pos' hp (fun a:{a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := valNonneg37 (Set.finite_range (Subtype.val ∘ fun a:{a // id a = b} => pos a)).isBounded
  have hI0:ψ.I b (fun a:{a // id a = b} => pos a) ≤ 0 := hI b
  linarith
/-- 选取ψ满足IntLog -/
theorem exMatIsUnit {K:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) :
    ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), IntLog F K ψ ∧ ψ.val T (subsetHull y) = poly2 F T y K := by
  obtain ⟨mat953, hEvalEqZero_2⟩ := exFlatVleft F h0 hy hK
  have hseq: ∀ i:ℕ, ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), IntLog F K ψ ∧
      ψ.val T (subsetHull y) < poly2 F T y K+1/((i:ℝ)+1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y),
      IntLog F K ψ ∧ r = ψ.val T (subsetHull y)}) ⟨_, mat953, hEvalEqZero_2, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ hvalAux using hseq
  obtain ⟨ψ, hψ, hle⟩ := sBd18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (subsetHull y)
    (s := poly2 F T y K) fun ε hε => (addBd258 hε).mono fun i hi => by linarith [hvalAux i]
  exact ⟨ψ, hψ, hle.antisymm (polyBd20 F hψ)⟩
/-- 比较poly2在K'和K处 -/
theorem polyBd12 {K K':B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) (hK':IsCptConvexCond (zGtAdd y) K')
    (h: ∀ b, K b ⊆ K' b):poly2 F T y K' ≤ poly2 F T y K := by
  obtain ⟨ψ, hψ, hvalAux⟩ := exMatIsUnit F h0 hy hK
  exact hvalAux ▸ polyBd20 F (hψ.mono F hy hK hK' h)
/-- 选取ν满足θ -/
theorem polyNe2 {ε:ℝ} (hε:0 < ε): ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.rkEqSm ν).fderivEqMul u θ ≠ 0 ∧
    ν*(poly2 F T y (fun _ => zGtAdd y)-ε) ≤ F.val (labT ((T.rkEqSm ν).fderivEqMul u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := notIffSS hy
  have hallAux := PosIsBdd.polyLeMul F.toTensVal y fun ν hν u θ hθ hNeA => (hcon ν hν u θ hθ hNeA).le
  let pos:B × V → zGtAdd y := fun a => subsetHull y a.2
  obtain ⟨ψ, hψ, hvalAux, hI⟩ := subtyLeNode F h0 hy Prod.fst pos fun n =>
    PosIsBdd.nodeGtG F.toTensVal y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (subsetHull y) pos ▸ subtyLeFlat F (Sum.elim (subsetHull y) pos)) (hallAux n)
  have hReduceOrderEqRange: ∀ b, reduceOrder Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := convexHullGt F hy hψ Prod.fst_surjective pos fun b => by
    rw [hReduceOrderEqRange, ← vleftEqRange]
    exact hI b
  simp only [hReduceOrderEqRange] at hadm
  have hle:poly2 F T y (fun _ => zGtAdd y) ≤ ψ.val T (subsetHull y) := polyBd20 F hadm
  linarith
/-- 选取K满足IsCptConvexCond -/
private theorem polyLeSum3 {L:B → Set EuPl} (hL:IsCptConvexCond (zGtAdd y) L) (sr43:ℕ → B → Set EuPl)
    (hKs: ∀ i, IsCptConvexCond (zGtAdd y) (sr43 i)) (hsub: ∀ i b, sr43 i b ⊆ L b) {s m:ℝ}
    (hs: ∀ i:ℕ, poly2 F T y (sr43 i) ≤ s+1/((i:ℝ)+1))
    (hm: ∀ i:ℕ, ∑ b, sinA (sr43 i b) ≤ m+1/((i:ℝ)+1)) :
    ∃ K, IsCptConvexCond (zGtAdd y) K ∧ (∀ b, K b ⊆ L b) ∧ poly2 F T y K ≤ s ∧ ∑ b, sinA (K b) ≤ m := by
  choose K hK valuationAlgebraMap_5 using fun b => PosIsBdd.isCptGtFilter (hyperfilter ℕ) (hL b).2.1 (fun i => sr43 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ hvalAux using fun i => exMatIsUnit F h0 hy (hKs i)
    refine (sBd18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (subsetHull y) (s := s) fun ε hε => (addBd258 hε).mono fun i hi => by
        linarith [hvalAux i, hs i]).elim fun ψ hψ => (polyBd20 F hψ.1).trans hψ.2
    have hc:0 < Real.pi+Fintype.card A := by positivity
    filter_upwards [valuationAlgebraMap_5 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := PosIsBdd.posBd7 hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := addBd43 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc:0 < 1+Fintype.card B*Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, hDist7⟩ := ((addBd258 hδ).and (eventually_all.2 fun b => valuationAlgebraMap_5 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_:b ∈ univ) => addBd43 (hKs i b).2.1.isBounded hδ.le (hDist7 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]
/-- 选取函数K满足IsCptConvexCond -/
private theorem sumBd104: ∃ K:B → Set EuPl, IsCptConvexCond (zGtAdd y) K ∧
    poly2 F T y K ≤ poly2 F T y (fun _ => zGtAdd y) ∧ ∀ K':B → Set EuPl, IsCptConvexCond (zGtAdd y) K' →
      poly2 F T y K' ≤ poly2 F T y (fun _ => zGtAdd y) → ∑ b, sinA (K b) ≤ ∑ b, sinA (K' b) := by
  have hV := notIffSS hy
  let D:Set ℝ := {r | ∃ K:B → Set EuPl, IsCptConvexCond (zGtAdd y) K ∧
    poly2 F T y K ≤ poly2 F T y (fun _ => zGtAdd y) ∧ r = ∑ b, sinA (K b)}
  have hNeA:D.Nonempty := ⟨_, _, rangeMonoGt, le_rfl, rfl⟩
  have hbdd:BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => valNonneg37 (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i:ℕ => exists_lt_of_csInf_lt hNeA
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose sr43 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, hAdjBd, hKV⟩ := polyLeSum3 F h0 hy rangeMonoGt sr43 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, hAdjBd, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩
/-- 选取函数K控制和 -/
theorem polyBd18: ∃ K:B → Set EuPl, IsCptConvexCond (zGtAdd y) K ∧
    poly2 F T y K = poly2 F T y (fun _ => zGtAdd y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K':B → Set EuPl,
      IsCptConvexCond (zGtAdd y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (sinA (K b)-sinA (K' b)) →
      poly2 F T y K+θ ≤ poly2 F T y K' := by
  have hV := notIffSS hy
  obtain ⟨K, hK, hΦ, hIsLeastSubsetS⟩ := sumBd104 F h0 hy
  refine ⟨K, hK, hΦ.antisymm (polyBd12 F h0 hy hK rangeMonoGt fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose sr43 hKs hsub hdefAux hlt using fun i:ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, lat18, hV'⟩ := polyLeSum3 F h0 hy hK sr43 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, sinA (K b)-δ) fun i => by
      have h := hdefAux i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hIsLeastSubsetS K' hK' (lat18.trans hΦ)]
/-- 选取ψ控制ψ.I b pos -/
private theorem posLeAdd {K P:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) {c:B → EuPl} (hc: ∀ b, c b ∈ K b)
    {C τ η:ℝ} (hC: ∀ (A:Type) [Fintype A] [DecidableEq A] (node:A → B) (n:ℕ),
      NodePoly F.toTensVal (T.rkEqSm n) y node (c ∘ node) (n*C) 0) (inl57:0 ≤ τ) (hτ1:τ ≤ 1) (hη:0 < η)
    (hP: ∀ b, Bornology.IsBounded (P b)) (hKP: ∀ b, PosIsBdd.restrict2 (c b) τ '' K b ⊆ P b) :
    ∃ ψ:FamNode (zGtAdd y) B (Flat.Vleft y), ψ.StrictDer F.toTensVal Subtype.val id ∧
      ψ.val T (subsetHull y) ≤ (1-τ)*poly2 F T y K+τ*C ∧
      ∀ (b:B) (A:Type) [Fintype A] [DecidableEq A] (pos:A → zGtAdd y), (∀ a, (pos a:EuPl) ∈ P b) →
        ψ.I b pos ≤ sinA (P b)+η := by
  classical
  obtain ⟨mat953, hEvalEqZero_2, hvalAux⟩ := exMatIsUnit F h0 hy hK
  choose S hS hSK hV using fun b => subBd15 (hK b).2.1.isBounded (hK b).1 hη
  have hmem: ∀ a:Σ b, S b, (a.2:EuPl) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let elimPos_10:(Σ b, S b) → zGtAdd y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁:(Σ b, S b) → zGtAdd y := fun a => ⟨PosIsBdd.restrict2 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) inl57 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := subtyLeNode F h0 hy Sigma.fst pos₁ (s := (1-τ)*poly2 F T y K+τ*C)
    (r := fun b => (1-τ)*sinA (K b)) fun n => by
      have h := PosIsBdd.nodeGtAdd (hEvalEqZero_2.subtyGt F hy (PosIsBdd.valNeZero8 h0 n) (subsetHull y) Sigma.fst elimPos_10 hmem)
        (hC _ Sigma.fst n) inl57 hτ1
      rw [mat953.pow, hvalAux, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have hNeA:Nonempty {a:Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange:Set.range (Subtype.val ∘ fun a:{a:Σ b, S b // a.1 = b} => pos₁ a) =
      PosIsBdd.restrict2 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have hHKId := PosIsBdd.posBd6 hy hψ b (hP b) pos hp (fun a:{a:Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, PosIsBdd.restrictEqMul (S b).finite_toSet.isBounded (hS b) _ hτ1] at hHKId
  nlinarith [hI b, hV b, mul_nonneg inl57 hη.le]
/-- 用和控制poly2 -/
private theorem polyBd24 {K P:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) {c:B → EuPl} (hc: ∀ b, c b ∈ K b)
    {C τ:ℝ} (hC: ∀ (A:Type) [Fintype A] [DecidableEq A] (node:A → B) (n:ℕ),
      NodePoly F.toTensVal (T.rkEqSm n) y node (c ∘ node) (n*C) 0) (inl57:0 ≤ τ) (hτ1:τ ≤ 1)
    (hP: ∀ b, Bornology.IsBounded (P b)) (hKP: ∀ b, PosIsBdd.restrict2 (c b) τ '' K b ⊆ P b) :
    poly2 F T y P ≤ (1-τ)*poly2 F T y K+τ*C := by
  choose Ψ hΨ hvalAux hI using fun i:ℕ =>
    posLeAdd F h0 hy hK hc hC inl57 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := sBd18 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (addBd258 hε).mono fun i hi => by linarith [hI i b A pos hp])
    (subsetHull y) fun ε hε => Eventually.of_forall fun i => (hvalAux i).trans (le_add_of_nonneg_right hε.le)
  exact (polyBd20 F hψ).trans hle
/-- 选取函数S控制poly2 -/
theorem polyBd21 {K:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) {ε:ℝ} (hε:0 < ε) :
    ∃ S:B → Finset EuPl, (∀ b, (S b).Nonempty ∧ (S b:Set EuPl) ⊆ K b) ∧
      poly2 F T y (fun b => convexHull ℝ (S b:Set EuPl)) ≤ poly2 F T y K+ε := by
  choose c hc aevalEqEvalEval using fun b => PosIsBdd.restrictInc (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hC0Aux, hC⟩ := PosIsBdd.exNode F.toTensVal T y c
  have hValueNonneg_48:0 < C+ε := by positivity
  have inl57:0 < ε/(C+ε) := div_pos hε hValueNonneg_48
  have hτ1:ε/(C+ε) ≤ 1 := (div_le_one hValueNonneg_48).2 (le_add_of_nonneg_left hC0Aux)
  choose S hS hSK der134 using fun b => aevalEqEvalEval b _ inl57 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (polyBd24 F h0 hy hK hc hC inl57.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) der134).trans ?_⟩
  obtain ⟨ψ, -, hvalAux⟩ := exMatIsUnit F h0 hy hK
  have hΦ:0 ≤ poly2 F T y K := hvalAux ▸ ψ.valNonneg3 _ _
  have mvPowerSeries_49 := div_mul_cancel₀ ε hValueNonneg_48.ne'
  nlinarith [mul_nonneg inl57.le hΦ, mul_pos inl57 hε]
end
end APF.FlatR
end
end
