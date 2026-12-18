import Conjectures.Goldbach.AlreadRationalRadical.PermutationReduction
import Conjectures.Goldbach.AlreadRationalRadical.ArithmeticMatrixBounds

/-! 通过有限映射与置换分配各坐标的负载，并以集合基数估计总量。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType80 {T:Sort*} (_:T) := T

/- P.M07105 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {𝒜:SmCand} {D D' X X' valSr14 R Λ:Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype valSr14] [Fintype R] [Fintype Λ] {c c' nR valSr125 K K' N N':ℕ} {Ψ toAffinePoint_50:ℝ} {en:D → Bool → valSr14 → X}
/-- 由单调性传递GsDist条件 -/
lemma GsDist.mono (h:GsDist 𝒜 c nR N en K Ψ) (hc:c ≤ c') (hR:nR ≤ valSr125) (hN:N ≤ N') (hK:K ≤ K') (hΨ:Ψ ≤ toAffinePoint_50) :
    GsDist 𝒜 c' valSr125 N' en K' toAffinePoint_50 := by
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact ⟨R, Λ, _, _, cl, n, lab, V, h1.trans hR, hV, h2.mono hc hN, fun k o => (h3 k o).mono hc,
    fun k o ω => (h4 k o ω).trans hK, fun ω hω => (h5 ω hω).trans hΨ⟩
/-- 由单调性传递GsDist条件 -/
lemma GsDist.up (h:GsDist 𝒜 c nR N en K Ψ) (hK:K < 𝒜.z) (hc:2*c+412 ≤ c') :
    GsDist (𝒜.up c') 0 nR N en K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, (h2.mono (by omega) le_rfl).up,
    fun k o => (h3 k o).up (fun ω => (h4 k o ω).trans hK.le) hc, h4, h5⟩
/-- 逐项得GsDist 𝒜 c nR N en' K Ψ -/
lemma GsDist.exEncArr (h:GsDist 𝒜 c nR N en K Ψ) (e:D' ≃ D) (ψ:D' → valSr14 ≃ valSr14) {en':D' → Bool → valSr14 → X}
    (H: ∀ k b o, en' k b o = en (e k) b (ψ k o)):GsDist 𝒜 c nR N en' K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine ⟨R, Λ, _, _, fun k => cl (e k), fun k o => n (e k) (ψ k o), lab, V, h1, hV, h2.congr fun ω a =>
    propextExactsEq ?_, fun k o => h3 _ _, fun _ _ _ => h4 .., fun ω hω => le_of_eq_of_le ?_ (h5 ω hω)⟩
  · rw [e.surjective.forall]
    exact forall_congr' fun k => by simp only [H]; symm; rw [(ψ k).surjective.forall]
  · rw [← e.sum_comp]
    exact sum_congr rfl fun k _ => (ψ k).sum_comp fun o => (n (e k) o ω:ℝ)^2
/-- 分情形传递GsDist条件 -/
lemma GsDist.valLtOne3 {e:D → Bool → Equiv.Perm X} (h:GsDist 𝒜 c nR N (fun k b => e k b) K Ψ) (q:D' ≃ D) :
    GsDist 𝒜 c nR N (valLtOne3 fun k => e (q k) true*(e (q k) false)⁻¹) K Ψ :=
  h.exEncArr q (fun k => (e (q k) false)⁻¹) fun k b o => by cases b <;> simp [hPow7.valLtOne3]
/-- 二进循环中有0≤Ψ -/
lemma GsDist.valNonneg3 (h:GsDist 𝒜 c nR N en K Ψ):0 ≤ Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact le_trans (by positivity) (h5 0 (ValH.aevalIff _ lab))
/-- 由单调性得∑k,∑o,n k o≤B -/
lemma expLeY {n:D → valSr14 → ℕ} {B:ℕ} (h: ∑ k, ∑ o, (n k o:ℝ)^2 ≤ Ψ) (h':card valSr14*card D*Ψ ≤ B^2) :
    ∑ k, ∑ o, n k o ≤ B := by
  rw [← Fintype.sum_prod_type'] at h ⊢
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  refine (abs_le_of_sq_le_sq' (sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')) B.cast_nonneg).2
  rw [card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D:ℝ)]; gcongr
/-- 用m控制基数 -/
lemma cardLeM3 {z m:ℕ}:card {j:Fin z // j < m} ≤ m := by
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
/-- 用和控制乘(r:ℝ)的积 -/
private lemma powBd609 {δ:ℝ} (hδ:0 < δ) {t r:ℕ} (ht:1+δ⁻¹ ≤ t) (hr:0 < r) (u:ℕ) :
    (r:ℝ)*((u/r+1:ℕ):ℝ)^2 ≤ (1+δ)*((u:ℝ)^2/r)+(t*r:ℕ) := by
  have h0:(0:ℝ) < r := Nat.cast_pos.2 hr
  have h1:((u/r:ℕ):ℝ) ≤ u/r := Nat.cast_div_le
  have h2:((u/r+1:ℕ):ℝ)^2 ≤ (u/r+1)^2 := by push_cast; gcongr
  have h3:(u:ℝ)^2/r = r*(u/r)^2 := by field_simp
  rw [h3, Nat.cast_mul]
  generalize (u:ℝ)/r = s at *
  have h4:(s+1)^2 ≤ (1+δ)*s^2+t := by
    nlinarith [mul_nonneg hδ.le (sq_nonneg (s-δ⁻¹)), mul_inv_cancel₀ hδ.ne', mul_inv_cancel_left₀ hδ.ne' s,
      mul_inv_cancel_left₀ hδ.ne' δ⁻¹]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h4) h0.le]
omit [Fintype Λ] in
/-- 构造ssrMvP所需见证 -/
private lemma dsimp2 {𝓦:ZeroSm} {z:ℕ} (β:Bd z Λ) :
    ssrMvP (𝓦 := 𝓦) (3*β.1) (fun _:Unit => id) (fun _ => β.valA2) fun x =>
      adjTop (∀ j:Fin z, j < β.1 → x β.2.1.1 (β.2.2 false j) = x β.2.1.2 (β.2.2 true j)) := by
  dsimp only [Bd.valA2]
  rcases β with ⟨m, ⟨s, t⟩, cl⟩
  refine ((Wf.cardGt3 (J := {j:Fin z // j < m}) (a := fun _ => s) (b := fun _ => t) (fun _ => if s = t then none
    else some ()) (fun _ => by split_ifs <;> simp [*]) _ (cl false ·) (cl true ·)).mono
    (Nat.mul_le_mul_left _ cardLeM3) fun _ => ?_).congr fun x => by simp
  dsimp only; split_ifs
  exacts [by simp, by simpa using cardLeM3]
/-- 选取c满足GsDist -/
theorem norm (Q B:Type) [Fintype Q] [Fintype B] (r:Q → ℕ) (hr: ∀ q, 0 < r q) (c:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃ c', ∀ (𝒜:SmCand) (X valSr14 R Λ:Type) [Fintype X] [Fintype valSr14] [Fintype R] [Fintype Λ]
    (wittVec6:Q → Bool → valSr14 → X) (ν:Q → B → valSr14 → (R → F) → Bd 𝒜.z Λ) (K N sm38:ℕ) (Ψ:ℝ)
    (lab:R → Option (ℕ × Bool)) (V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3), DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V →
    (∀ q v, (wittVec6 q v).Injective) → (∀ q b o, MonoH 𝒜.Γ c (ν q b o)) →
    mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V (fun ω (a:X → Λ → 𝒜.W) => adjTop (∀ q o b (j:Fin 𝒜.z), j < (ν q b o ω).1 →
      a (wittVec6 q (ν q b o ω).2.1.1 o) ((ν q b o ω).2.2 false j) =
        a (wittVec6 q (ν q b o ω).2.1.2 o) ((ν q b o ω).2.2 true j))) →
    (∀ q b o ω, (ν q b o ω).1 ≤ K) → c'*(K+1) < 𝒜.z →
    (∀ ω, ValH 𝒜.σ₁ lab ω → ∑ q, ∑ o, ∑ b, (ν q b o ω).1 ≤ sm38) →
    (∀ ω, ValH 𝒜.σ₁ lab ω → ∑ q, ∑ o, (∑ b, ((ν q b o ω).valA2:ℝ))^2/r q ≤ Ψ) →
    GsDist 𝒜 c' (card R) (N+6*sm38) (fun k:Σ q, Fin (r q) => wittVec6 k.1) (c'*(K+1))
      ((1+δ)*Ψ+c'*card valSr14) := by
  obtain ⟨t, ht'⟩ := exists_nat_ge (1+δ⁻¹)
  refine ⟨3*card B+1+(c+card (Q × Bool)+(card B*(c+2)+c)+card (Fin (∑ q, r q))+5) +
    t * ∑ q, r q, fun 𝒜 X valSr14 R Λ _ _ _ _ wittVec6 ν K N sm38 Ψ lab V hV hvAux hν h hK hz hW hΨ => ?_⟩
  have hz' := addBd81 (K := K) (a := 3*card B) (Nat.lt_add_right (t * ∑ q, r q) (Nat.lt_add_right (c+card (Q × Bool) +
    (card B*(c+2)+c)+card (Fin (∑ q, r q))+5) (Nat.lt_add_one _)))
  rw [mul_assoc] at hz'
  have hle: ∀ q, r q ≤ ∑ q, r q := fun q => single_le_sum (fun _ _ => zero_le) (mem_univ q)
  have ht: ∀ q o ω, (∑ b, (ν q b o ω).valA2)/r q+1 ≤ card B*K+1 := fun q o ω =>
    Nat.succ_le_succ ((Nat.div_le_self ..).trans (sum_le_card_nsmul _ _ _ fun b _ => by
      have := hK q b o ω; unfold Bd.valA2; split_ifs <;> omega))
  have := mvP2.rw (SmBind := fun _ _ => 1) (en := fun _:Fin (∑ q, r q) => id) (N' := 3*sm38) wittVec6 hvAux
    (fun q o => MonoH.prodSubms (ν := (ν q · o)) (hν q · o))
    (fun q n x => ∏ b, adjTop (∀ j:Fin 𝒜.z, j < (n b).1 → x (n b).2.1.1 ((n b).2.2 false j) =
      x (n b).2.1.2 ((n b).2.2 true j))) (fun q n p => if p < r q then (∑ b, (n b).valA2)/r q+1 else 0)
    (fun q n => ∑ b, 3*(n b).1) (fun q o ω => ⟨fun p => ?_, ?_, ssrMvP.split (ssrMvP.inlMemInr
      (n := fun b _ => (ν q b o ω).valA2) fun b => dsimp2 _) ?_⟩)
      (fun ω hω => by simp only [← mul_sum]; have := hW ω hω; omega)
      (h.congr fun ω a => by simp [prodId])
  · refine ⟨R, _, _, _, fun k b j => .inr ((k.1, b), .inl (k.2.castLE (hle _), j)),
      fun k o ω => (∑ b, (ν k.1 b o ω).valA2)/r k.1+1, lab, V, le_rfl, hV,
      (this.mono (by omega) (by simp; omega)).congr fun ω a => ?_, fun k o => ((MonoH.prodSubms (hν k.1 · o)).map
      fun n => (∑ b, (n b).valA2)/r k.1+1).mono (by omega), fun k o ω => (ht k.1 o ω).trans (by omega),
      fun ω hω => ?_⟩
    ·
      rw [one_mul]
      refine propextExactsEq ⟨fun H q o p j hj => ?_, fun H k o j hj => H k.1 o _ j (by simpa using hj)⟩
      by_cases hp:p < r q
      exacts [H ⟨q, p, hp⟩ o j (by simpa [hp] using hj), by simp [hp] at hj]
    ·
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hΨ ω hω) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) (by positivity)))
      simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum,
        Nat.cast_sum, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [mul_comm _ (card valSr14:ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun o _ => ?_
      rw [← Nat.cast_sum]
      exact powBd609 hδ ht' (hr q) _
  ·
    have := ht q o ω; dsimp only; split_ifs <;> omega
  ·
    rw [← mul_sum]
    have := sum_le_card_nsmul univ _ _ fun b _ => hK q b o ω
    simp at this ⊢; omega
  ·
    rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (hle q)]
    exact (Nat.lt_mul_div_succ _ (hr q)).le
/-- 选取c控制积 -/
theorem condLeCard (D L ComplIsRev C:Type) [Fintype D] [Fintype C] (hC:2*card D < card C)
    [Fintype L] [AddCommGroup L] [Fintype ComplIsRev] (lab:L ≃ ComplIsRev)
    (c:ℕ) {δ:ℝ} (hδ:0 < δ): ∃ c', ∀ (𝒜:SmCand) (X X':Type) [Fintype X] [Fintype X'] [Nonempty X']
    (π:D → Equiv.Perm X) (π':D → Equiv.Perm X')
    (ε:X' × (C → L) ≃ X) v nR N K (B:ℕ) (Ψ:ℝ), Lift π π' ε v →
    GsDist 𝒜 c nR N (valLtOne3 π) K Ψ → c'*(K+1) < 𝒜.z → card X*card D*Ψ ≤ B^2 → ∃ toAffinePoint_50:ℝ,
    GsDist 𝒜 c' nR (N+6*B) (fun (k:D × ComplIsRev × ComplIsRev) b o => (valLtOne3 π' k.1 b o, cond b k.2.2 k.2.1)) (c'*(K+1)) toAffinePoint_50 ∧
      card X'*card ComplIsRev^2*toAffinePoint_50 ≤
        (1+δ)*card X*Ψ+c'*card X'^2 := by
  obtain ⟨c', hn⟩ := norm (D × ComplIsRev × ComplIsRev) (C → L) (fun _ => 1) (fun _ => one_pos)
    (c+card (C → L)+414) hδ
  refine ⟨c'+c'*card ComplIsRev^2,
    fun 𝒜 X X' _ _ _ π π' ε v nR N K B Ψ hL
      ⟨R, Λ, _, _, cl, n, lb, V, h1, hV, h2, h3, h4, h5⟩ hz hB => ?_⟩
  obtain ⟨χ, hχ⟩ := inlStrictBd2 hC π'
  have hK := Nat.mul_le_mul_right (K+1) (c'.le_add_right (c'*card ComplIsRev^2))
  have hS := h2.surjIffVal (fun _ x => (((ε.symm x).1, lab ((ε.symm x).2 (χ (ε.symm x).1))), (ε.symm x).2))
    (fun y => ε (y.1.1, y.2)) (fun _ _ => by simp) (c' := 0) fun _ => MonoH.const _
  obtain ⟨act, hact⟩: ∃ act:D × ComplIsRev × ComplIsRev → (C → L) → X' → Prop, ∀ k l f o, act (k, l) f o ↔
    (lab (f (χ o)), lab ((f+v k o) (χ (π' k o)))) = l :=
    ⟨fun q f o => (lab (f (χ o)), lab ((f+v q.1 o) (χ (π' q.1 o)))) = q.2, fun _ _ _ _ => Iff.rfl⟩
  have hL0Aux:(0:ℝ) < card ComplIsRev := by
    rw [← Fintype.card_congr lab]; exact_mod_cast Fintype.card_pos
  have := hn 𝒜 _ X' R _ (fun k b o => (valLtOne3 π' k.1 b o, cond b k.2.2 k.2.1)) (fun q f o ω =>
    (if act q f o then n q.1 (ε (o, f)) ω else 0, (false, decide (π' q.1 o ≠ o)),
      fun b j => (cond b (f+v q.1 o) f, cl q.1 b j))) K N B
      (card (C → L)/card ComplIsRev^2*Ψ) lb V hV
      (fun q b o o' h => inj17 _ _ _ (congrArg Prod.fst h))
      (fun q f o => ((h3 q.1 (ε (o, f))).mono (by omega)).map fun s => ((if act q f o then s else 0,
        (false, decide (π' q.1 o ≠ o)), fun b j => (cond b (f+v q.1 o) f, cl q.1 b j)):Bd _ _))
      ((hS.mono (by omega) le_rfl).congr fun ω a => propextExactsEq ?_)
      (fun q b o ω => by dsimp only; split_ifs; exacts [h4 .., zero_le]) (by omega)
      (fun ω hω => ?_) fun ω hω => ?_
  ·
    refine ⟨_, (this.exEncArr (Equiv.sigmaUnique _ _).symm (fun _ => .refl _) fun _ _ _ => rfl).mono
      (by omega) h1 le_rfl hK le_rfl, ?_⟩
    rw [← Fintype.card_congr ε, Fintype.card_prod X']
    push_cast
    rw [mul_add]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    nlinarith [mul_nonneg (by positivity:(0:ℝ) ≤ c')
      (sq_nonneg (card X':ℝ))]
  ·
    simp only [ε.surjective.forall, Prod.forall, valLtOne3, Bool.cond_true, Bool.cond_false, id, hL.1,
      Equiv.symm_apply_apply]
    refine forall_congr' fun k => ⟨fun H o f j hj => ?_, fun H l l' o f j hj => ?_⟩
    · have := H _ _ o f j (hj.trans_eq (ite_eq_left ((hact ..).2 rfl)).symm)
      by_cases ho:π' k o = o
      · simpa [ho, hL.2 k o ho] using this
      · simpa [ho] using this
    · split_ifs at hj with ha
      swap; · omega
      cases (hact ..).1 ha
      have := H o f j hj
      by_cases ho:π' k o = o
      · simpa [ho, hL.2 k o ho] using this
      · simpa [ho] using this
  ·
    refine le_of_eq_of_le ?_ (expLeY (h5 ω hω) hB)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [← ε.sum_comp, Fintype.sum_prod_type (α₁ := X'), sum_comm]
    exact sum_congr rfl fun o _ => by rw [sum_comm]; simp [hact]
  ·
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h5 ω hω) (by positivity))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← ε.sum_comp, Fintype.sum_prod_type (α₁ := X'), sum_comm, mul_sum]
    refine sum_le_sum fun o _ => ?_
    by_cases ho:π' k o = o
    · simp [Bd.valA2, ho]; positivity
    have e: ∑ f, (n k (ε (o, f)) ω:ℝ)^2 =
        ∑ l, ∑ f, if act (k, l) f o then (n k (ε (o, f)) ω:ℝ)^2 else 0 := by
      rw [sum_comm]; simp [hact]
    rw [e, mul_sum]
    refine sum_le_sum fun l _ => ?_
    simp only [Bd.valA2, ho, ne_eq, not_false_eq_true, decide_true, Bool.false_eq_true, ite_false, Nat.cast_one, div_one,
      Nat.cast_ite, Nat.cast_zero]
    refine (sumBd43 (act (k, l) · o) fun f => n k (ε (o, f)) ω).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    rw [le_div_iff₀ (by positivity), ← Fintype.card_congr lab]
    exact_mod_cast card50 (hχ k o ho) _ fun f g hf hg => by
      simpa [and_comm] using ((hact ..).1 hf).trans ((hact ..).1 hg).symm
end
end APF.DCB.LevelRed
end

/- P.M14670 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
/-- 由q.elim构造elimCard3 -/
def elimCard3 (G₁ G:Type) [Fintype G₁] [Fintype G] (q:Option (G₁ ⊕ G)):ℕ :=
  q.elim (card G₁*card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
/-- 通过Σ构造elimCard -/
abbrev elimCard (G₁ G:Type) [Fintype G₁] [Fintype G] := Σ q, Fin (elimCard3 G₁ G q)
namespace UnusedVars
variable {H D G₁ G:Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]
/-- 选取c满足GsDist -/
theorem finish [Nonempty G₁] [Nonempty G] (port:D × Bool ↪ H) (g:G₁ ⊕ G → Equiv.Perm H) (c:ℕ) :
    ∃ c', ∀ (𝒜:SmCand) (X X' R Λ:Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π':D → Equiv.Perm X') (ε:X' × H ≃ X) (lab:R → Option (ℕ × Bool)) (V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3)
    (ne:D → X' → (R → F) → ℕ) (ce:D → Bool → Fin 𝒜.z → Λ) (be:X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (padicIntDistinct:H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N sm38:ℕ) (Ψ:ℝ), DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V →
    (∀ k o, MonoH 𝒜.Γ c (ne k o)) → (∀ o p, MonoH 𝒜.Γ c (be o · p)) →
    mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V (fun ω (a:X → Λ → 𝒜.W) => adjTop ((∀ k o (j:Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, smCompletion (condA g) (be o ω) fun v s => a (ε (o, v)) (padicIntDistinct v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c'*(K+1) < 𝒜.z →
    (∀ ω, ValH 𝒜.σ₁ lab ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ sm38) →
    (∀ ω, ValH 𝒜.σ₁ lab ω → ((∑ k, ∑ o, ne k o ω^2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i)^2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i)^2):ℕ):ℝ) ≤ Ψ) →
    ∃ (pm:elimCard G₁ G → H → Equiv.Perm X') (elimCardEquiv:elimCard G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      GsDist 𝒜 c' (card R) (N+6*sm38) (valLtOne3 fun k => equivPerm3 ε (pm k) (elimCardEquiv k)) (c'*(K+1))
        (2*(Ψ/(card G₁*card G))+c'*card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (elimCard3 G₁ G)
    (by rintro (_ | _ | _) <;> simp [elimCard3, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε lab V ne ce be padicIntDistinct K N sm38 Ψ hR onePow powBd h b1A b2A hz hW hΨ => ?_⟩
  have hi:Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl:Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm:H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid:(D → ℕ) → H → Bd 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => padicIntDistinct u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1: ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have prodEqMul: ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => padicIntDistinct u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have maxLeMaxRightMap: ∀ s (φ:ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [prodEqMul s u hu, h]) fun k => by rw [m1]).symm
  have modelA: ∀ s u, (mid s u).valA2 = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG:(0:ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG':(0:ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (valLtOne3 fun q:Option (G₁ ⊕ G) => equivPerm3 ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => padicIntDistinct (condA g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N sm38 (Ψ/(card G₁*card G))
    lab V hR (inj17 _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu: ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu: ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((onePow k (ε.symm x).1).map fun s => ((s, (false, true), ce k):Bd _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (MonoH.const _).congr fun ω => prodEqMul (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (powBd (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => padicIntDistinct (condA g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)):Bd _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, hPow7.smCompletion]
    refine propextExactsEq (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, valLtOne3, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu: ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, valLtOne3, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [prodEqMul _ _ hu]
    · simp only [valLtOne3, Bool.cond_true, Bool.cond_false, equivPermE3, condA, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu: ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using b1A ..
      · simp [prodEqMul _ _ hu]
    · exact b2A ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ:Finset D))]
      exact sum_congr rfl fun o _ => maxLeMaxRightMap _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have mvPA := hΨ ω hω
    have k1A: ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).valA2:ℝ)^2 = ∑ k, ∑ o, (ne k o ω:ℝ)^2 := by
      rw [sum_comm (s := (univ:Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [modelA]
      exact_mod_cast maxLeMaxRightMap _ (· ^ 2) rfl
    have k2A: ∀ {T:Type} [Fintype T] (φ:X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ:Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at mvPA
    simp only [sum_add_distrib, ← mul_sum] at mvPA
    rw [k2A, k2A, ← k1A] at mvPA
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, elimCard3, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [Bd.valA2, Bool.false_eq_true, ite_false] at mvPA ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G:ℝ) (card G₁), ← add_div]
    gcongr ?_/_
    linarith
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M13393 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace UnusedVars
variable {H D:Type} [Fintype H] [Fintype D] [AddCommGroup H]
/-- 由p.elim构造elimInr21 -/
def elimInr21 (p:Option (Bool × H)) (b:Bool):Bool × H ⊕ Bool := p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)
omit [AddCommGroup H] in
/-- 用sum_le_sum推出ssrMvP -/
lemma inlGt7 {𝓦:ZeroSm} {Λ:Type} {z:ℕ} (cl:Bool → Fin z → Λ) (s:H → ℕ) :
    ssrMvP (11 * ∑ f, s f) elimInr21 (fun p => p.elim (∑ f, s f) fun t => s t.2) fun x:Bool × H ⊕ Bool → Λ → 𝓦.W =>
      adjTop (∀ t:Σ f, {j:Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have e:card (Σ f, {j:Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun _ _ => cardLeM3
  have E := fun a b => Wf.cardGt3 (𝓦 := 𝓦) (J := Σ f, {j:Fin z // j < s f}) (a := a) (b := b) (en := elimInr21 (H := H))
  refine (((E _ (fun _ => .inr false) (fun t => some (some (false, t.1))) fun _ =>
    ⟨false, true, rfl, rfl⟩).trans (E _ (fun _ => .inr true) (fun _ => some none) fun _ =>
    ⟨false, true, rfl, rfl⟩)).trans (E _ _ (fun t => some (some (true, t.1))) fun _ =>
    ⟨true, false, rfl, rfl⟩) _ _ _).mono (by omega) ?_
  rintro (_ | ⟨_ | _, u⟩)
  · simpa using e
  all_goals simp only [sum17, Fintype.sum_sigma]; simpa using cardLeM3
variable {X X':Type} [Fintype X] [Fintype X']
/-- 取值为cond s.2 (π' s.1) 1 -/
def adjEqMvP (π':D → Equiv.Perm X') (s:D × Bool):Equiv.Perm X' := cond s.2 (π' s.1) 1
/-- 由cond构造tLeAbs -/
def tLeAbs (π':D → Equiv.Perm X') (v:D → X' → H) (o:X') (s:D × Bool):H := cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
/-- 通过ε构造portA -/
def portA (π':D → Equiv.Perm X') (ε:X' × H ≃ X) (v:D → X' → H) (o:X') (p:(D × Bool) × H):X :=
  ε ((adjEqMvP π' p.1)⁻¹ o, p.2-tLeAbs π' v o p.1)
/-- 换指标证交换两重求和次序 -/
lemma sum170 (π':D → Equiv.Perm X') (ε:X' × H ≃ X) (v:D → X' → H) (φ:D → X → ℕ) :
    ∑ o, ∑ p:(D × Bool) × H, φ p.1.1 (portA π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have k: ∀ p:D × Bool, ∑ o, ∑ f, φ p.1 (portA π' ε v o (p, f)) = ∑ x, φ p.1 x := fun p => by
    rw [← ε.sum_comp, Fintype.sum_prod_type, ← Equiv.sum_comp (adjEqMvP π' p)⁻¹ fun o => ∑ f, φ p.1 (ε (o, f))]
    exact sum_congr rfl fun o _ => (Equiv.subRight (tLeAbs π' v o p)).sum_comp fun f => φ p.1 (ε ((adjEqMvP π' p)⁻¹ o, f))
  simp only [Fintype.sum_prod_type (α₂ := H)]
  rw [sum_comm]
  simp only [k]
  simp [Fintype.sum_prod_type, mul_sum]
/-- 选取Λ满足mvP2 -/
lemma portGt (port:D × Bool ↪ H) {𝒜:SmCand} {R Λ:Type} [Fintype R] [Fintype Λ] {π:D → Equiv.Perm X}
    {π':D → Equiv.Perm X'} {ε:X' × H ≃ X} {v:D → X' → H} (hL:Lift π π' ε v) {c c₁ N B:ℕ}
    {FamSym:(R → F) → Prop} {V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3} {cl:D → Bool → Fin 𝒜.z → Λ}
    {n:D → X → (R → F) → ℕ} (ho: ∀ k o, MonoH 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz: ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB: ∀ ω, FamSym ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h:mvP2 𝒜 c N FamSym V fun ω a => adjTop (∀ k x (j:Fin 𝒜.z), j < n k x ω →
      a (valLtOne3 π k false x) (cl k false j) = a (valLtOne3 π k true x) (cl k true j))) :
    ∃ (Λ':Type) (_:Fintype Λ') (ce:D → Bool → Fin 𝒜.z → Λ')
      (ci:X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      mvP2 𝒜 (c+c₁+(card D*(2*card H+2)+2*card H+6)) (N+(2*card H+2)*(11*B)) FamSym V
        fun ω (a:X → Λ' → 𝒜.W) => adjTop ((∀ k o (j:Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j:Fin 𝒜.z), j < n p.1.1 (portA π' ε v o p) ω →
            a (ε (o, condPort port p false)) (ci o p false j) = a (ε (o, condPort port p true)) (ci o p true j)) := by
  have s := mvP2.rw (N' := 11*B) (SmBind := fun _ _ => 1) (en := elimInr21)
    (fun k s o => s.elim (fun s => valLtOne3 π k s.1 (ε (o, s.2))) fun b => ε (valLtOne3 π' k b o, port (k, b)))
    (by
      rintro k (s | b) o o' h
      exacts [congrArg Prod.fst (ε.injective (inj17 _ _ _ h)), inj17 _ _ _ (congrArg Prod.fst (ε.injective h))])
    ho (fun k s x => adjTop (∀ t:Σ f, {j:Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨by
      have := hz k o ω
      rintro (_ | p)
      · exact le_trans (by simp only [Option.elim]; omega) this
      · have k := single_le_sum (f := fun f => n k (ε (o, f)) ω) (fun _ _ => zero_le) (mem_univ p.2)
        exact le_trans (by simp only [Option.elim]; omega) this,
      hz k o ω, inlGt7 (𝓦 := 𝒜.relativeAt3) (cl k) _⟩)
    (fun ω hω => by
      have := hB ω hω
      simp only [← ε.sum_comp, Fintype.sum_prod_type] at this
      simp only [← mul_sum]
      omega)
    (h.congr fun ω a => by
      simp only [one_mul, prodId, Sigma.forall, Subtype.forall, ε.surjective.forall, Prod.forall]
      rfl)
  refine ⟨_, _, fun k b j => .inr ((k, .inr b), .inl (none, j)), fun o p b j => .inr ((p.1.1,
    cond b (.inr p.1.2) (.inl (p.1.2, p.2-tLeAbs π' v o p.1))), .inl (some (p.1.2, p.2-tLeAbs π' v o p.1), j)),
    (s.mono (by simp; omega) (by simp)).congr fun ω a => ?_⟩
  simp only [one_mul, hPow7.smCompletion, Option.forall, forall_and]
  refine propextExactsEq (and_congr Iff.rfl ⟨fun H k o ⟨b, f⟩ j => ?_, fun H o ⟨⟨k, b⟩, u⟩ j => ?_⟩)
  · have := H (adjEqMvP π' (k, b) o) ((k, b), f+tLeAbs π' v (adjEqMvP π' (k, b) o) (k, b)) j
    cases b <;> simpa [portA, adjEqMvP, tLeAbs, condPort, elimInr21, valLtOne3, hL.1] using this
  · have := H k ((adjEqMvP π' (k, b))⁻¹ o) (b, u-tLeAbs π' v o (k, b)) j
    cases b <;> simpa [portA, adjEqMvP, tLeAbs, condPort, elimInr21, valLtOne3, hL.1] using this
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M66888 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {D D' D'':Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp:ZeroSm2 → AMAlgD → ℕ → Prop}
/-- 由单调性传递sm10条件 -/
lemma sm10.mono {𝒜 c nR N K prodGe1 s toExtA Φ c' valSr125 N' K' hPow181 hDerivA Φ'} (h:sm10 𝒜 c D nR N K prodGe1 s toExtA Φ) (hc:c ≤ c')
    (hR:nR ≤ valSr125) (hN:N ≤ N') (hK:K ≤ K') (hY:prodGe1 ≤ hPow181) (hX:toExtA ≤ hDerivA) (hΦ:Φ ≤ Φ') :
    sm10 𝒜 c' D valSr125 N' K' hPow181 s hDerivA Φ' := by
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommState_2, comm⟩, state, contDiffAtE⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState.trans hX, ⟨Y, _, e, hCommState_2.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    contDiffAtE.trans hΦ⟩
/-- 二进循环中有0≤toExtA -/
lemma sm10.valNonneg108 {𝒜 c nR N K prodGe1 s toExtA Φ} (h:sm10 𝒜 c D nR N K prodGe1 s toExtA Φ):0 ≤ toExtA := by
  obtain ⟨X, _, _, _, _, hCommState, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) hCommState
/-- 构造sm10所需见证 -/
lemma sm10.up {𝒜 c q nR N K prodGe1 s toExtA Φ} (h:sm10 𝒜 c D nR N K prodGe1 s toExtA Φ) (hK:K < 𝒜.z) (hq:2*c+412 ≤ q) :
    sm10 (𝒜.up q) 0 D nR N K prodGe1 s toExtA Φ := by
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtE⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState, sym, state.up hK hq, contDiffAtE⟩
/-- 将next写作𝒜.next值 -/
lemma SmCand.add296 (𝒜:SmCand) (e e':ℕ):(𝒜.next e).next e' = 𝒜.next (e+e') := by
  simp only [SmCand.next, Nat.add_assoc]
/-- 要求LoadLoad含load及nodes -/
structure LoadLoad (𝒜:SmCand) (c nR K prodGe1 s B:ℕ) (toExtA:ℝ):Prop where
  load:c*(K+1) < 𝒜.z
  mapsToMemRep:c*prodGe1 < 2^s
  nodes:toExtA ≤ B
  index:nR+c*B*𝒜.z ≤ 𝒜.nb
  size:c*B*𝒜.Γ.logLeRk2 c ≤ 𝒜.nb
  inl11:(c*(𝒜.z*𝒜.σ₁):ℕ) ≤ toExtA
/-- 验证𝒜.next满足sm10 -/
def OrderSm (hyp:ZeroSm2 → AMAlgD → ℕ → Prop) (D D':Type) [Fintype D] [Fintype D'] (e:ℕ) (l w:ℝ)
    (c c' f:ℕ):Prop :=
  ∀ (𝒜:SmCand) nR N K prodGe1 s (B:ℕ) (toExtA Φ:ℝ), 𝒜.SrLam → 𝒜.OrderHypotheses hyp → 𝒜.k+e ≤ 𝒜.km →
    LoadLoad 𝒜 c' nR K prodGe1 s B toExtA → Φ ≤ B^2 → sm10 𝒜 c D nR N K prodGe1 (s+f) toExtA Φ →
    sm10 (𝒜.next e) c' D' (nR+c'*B*𝒜.z) (N+c'*B) (c'*(K+1)) (c'*prodGe1) s (w*toExtA) (l*Φ+c'*toExtA^2)
/-- 用存在性刻画SgSm -/
lemma iffCongr {e l w}:SgSm hyp D D' e l w ↔ ∀ c, ∃ c' f, OrderSm hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K prodGe1 s B toExtA Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K prodGe1 s B toExtA Φ ok hy hk sd.load sd.mapsToMemRep sd.nodes hΦ sd.index sd.size sd.inl11
  · intro 𝒜 nR N K prodGe1 s B toExtA Φ ok hy hk h1 h2 h3 hΦ h4 h5 h6Aux
    exact h 𝒜 nR N K prodGe1 s B toExtA Φ ok hy hk ⟨h1, h2, h3, h4, h5, h6Aux⟩ hΦ
namespace LoadLoad
variable {𝒜:SmCand} {t c nR K prodGe1 s s' B:ℕ} {toExtA:ℝ}
/-- 二进循环中有c*(K+1)<𝒜.z -/
lemma addStrictBd2 (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (hc:c ≤ t):c*(K+1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load
/-- 二进循环中有c*prodGe1<2^s -/
lemma mulLtPow (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (hc:c ≤ t):c*prodGe1 < 2^s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.mapsToMemRep
/-- 二进循环中有nR≤𝒜.nb -/
lemma idxBd (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA):nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index
/-- 推出n*𝒜.Γ.logLeRk2 c≤𝒜.nb -/
lemma mulBd59 (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) {n:ℕ} (hn:n ≤ t*B) (hc:c ≤ t) :
    n*𝒜.Γ.logLeRk2 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (powBdLe hc)).trans h.size
/-- 用toExtA控制乘c的积 -/
lemma mulBd178 (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (hc:c ≤ t):(c*(𝒜.z*𝒜.σ₁):ℕ) ≤ toExtA :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.inl11
/-- 用toExtA控制积 -/
lemma inlLeCard (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (ht:1 ≤ t):(𝒜.z*𝒜.σ₁:ℝ) ≤ toExtA := by
  simpa using h.mulBd178 ht
/-- 由单调性传递LoadLoad条件 -/
lemma mono (h:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (hc:c ≤ t) (hs:s ≤ s'):LoadLoad 𝒜 c nR K prodGe1 s' B toExtA where
  load := h.addStrictBd2 hc
  mapsToMemRep := (h.mulLtPow hc).trans_le (sub7 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.mulBd59 (by gcongr) hc
  inl11 := h.mulBd178 hc
end LoadLoad
/-- 要求OneLeLoad含one_le及sqrtLeAdd -/
structure OneLeLoad (l l' w:ℝ) (a b m t:ℕ):Prop where
  one_le:1 ≤ m
  sqrtLeAdd:l+a ≤ m
  mvP4:l' ≤ m
  load:a*b+b ≤ t
  count:a+b*m ≤ t
  contDiffAtE:a*m+b ≤ t
  inl11:b ≤ w*t
/-- 推出∃m t,OneLeLoad l l' w a b m t -/
lemma exExGeNonneg {l l' w:ℝ} (hl:0 ≤ l) (hl':0 ≤ l') (hw:0 < w) (a b:ℕ) :
    ∃ m t, OneLeLoad l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l'+l+a+1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b/w)
  have ha:(0:ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a*b+b)+(a+b*m)+(a*m+b)+u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith:(1:ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _
namespace OneLeLoad
variable {l l' w:ℝ} {a b m t:ℕ} (h:OneLeLoad l l' w a b m t)
include h
/-- 推出b*(a*(K+1)+1)≤t*(K+1) -/
lemma cardInlLeCard (K:ℕ):b*(a*(K+1)+1) ≤ t*(K+1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)
/-- 改写得b*(a*prodGe1)≤t*prodGe1 -/
lemma mulBd243 (prodGe1:ℕ):b*(a*prodGe1) ≤ t*prodGe1 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)
/-- 改写得a*B+b*(m*B)≤t*B -/
lemma finsuppLeCard (B:ℕ):a*B+b*(m*B) ≤ t*B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count
/-- 推出nR+a*B*z+b*(m*B)*z≤nR+t*B*z -/
lemma idxBd (nR B z:ℕ):nR+a*B*z+b*(m*B)*z ≤ nR+t*B*z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.finsuppLeCard B)) _
/-- 转换数域传递LoadLoad条件 -/
lemma resultantIffRoots {𝒜:SmCand} {nR K prodGe1 s B:ℕ} {toExtA:ℝ} (sd:LoadLoad 𝒜 t nR K prodGe1 s B toExtA) (e:ℕ) (hw0:0 ≤ w)
    (hw:w ≤ 1) (hX:0 ≤ toExtA) :
    LoadLoad (𝒜.next e) b (nR+a*B*𝒜.z) (a*(K+1)) (a*prodGe1) s (m*B) (w*toExtA) where
  load := (h.cardInlLeCard K).trans_lt sd.load
  mapsToMemRep := (h.mulBd243 prodGe1).trans_lt sd.mapsToMemRep
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.idxBd nR B 𝒜.z).trans sd.index
  size := sd.mulBd59 ((Nat.le_add_left _ _).trans (h.finsuppLeCard B)) ((Nat.le_add_left _ _).trans h.load)
  inl11 := by
    have inl11 := sd.inl11
    push_cast at inl11 ⊢
    calc (b:ℝ)*(𝒜.z*𝒜.σ₁) ≤ w*t*(𝒜.z*𝒜.σ₁) := mul_le_mul_of_nonneg_right h.inl11 (by positivity)
      _ = w*(t*(𝒜.z*𝒜.σ₁)) := mul_assoc ..
      _ ≤ w*toExtA := mul_le_mul_of_nonneg_left inl11 hw0
/-- 用(m*B:ℕ)^2控制和 -/
lemma sqrtLePow5 {B:ℕ} {toExtA Φ:ℝ} (hl:0 ≤ l) (hClBallMem:0 ≤ toExtA) (hX:toExtA ≤ B) (hΦ:Φ ≤ B^2) :
    l*Φ+a*toExtA^2 ≤ (m*B:ℕ)^2 := by
  have hm:(1:ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l*Φ+a*toExtA^2 ≤ l*B^2+a*B^2 := by gcongr
    _ = (l+a)*B^2 := by ring
    _ ≤ m^2*B^2 := by gcongr; exact h.sqrtLeAdd.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m*B:ℕ)^2 := by push_cast; ring
/-- 用l'*l*Φ+t*toExtA^2控制和 -/
lemma powBd584 {toExtA Φ:ℝ} (hw0:0 ≤ w) (hw:w ≤ 1) (hX:0 ≤ toExtA) :
    l'*(l*Φ+a*toExtA^2)+b*(w*toExtA)^2 ≤ l'*l*Φ+t*toExtA^2 := by
  have hVal7:w*toExtA ≤ toExtA := mul_le_of_le_one_left hX hw
  have ht:(a*m+b:ℝ) ≤ t := by exact_mod_cast h.contDiffAtE
  calc l'*(l*Φ+a*toExtA^2)+b*(w*toExtA)^2 = l'*l*Φ+(a*l'*toExtA^2+b*(w*toExtA)^2) := by ring
    _ ≤ l'*l*Φ+(a*m*toExtA^2+b*toExtA^2) := by gcongr; exact h.mvP4
    _ = l'*l*Φ+(a*m+b)*toExtA^2 := by ring
    _ ≤ l'*l*Φ+t*toExtA^2 := by gcongr
end OneLeLoad
/-- 推出OrderSm hyp D D 0 1 1 c (c+1) 0 -/
lemma OrderSm.reflA (c:ℕ):OrderSm hyp D D 0 1 1 c (c+1) 0 := by
  intro 𝒜 nR N K prodGe1 s B toExtA Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)
/-- 用mono推出OrderSm -/
lemma OrderSm.trans {e e' c a b m t f g:ℕ} {l l' w w':ℝ} (h:OrderSm hyp D D' e l w c a f)
    (h':OrderSm hyp D' D'' e' l' w' a b g) (hc:OneLeLoad l l' w a b m t) (hl:0 ≤ l) (hw0:0 ≤ w)
    (hw:w ≤ 1):OrderSm hyp D D'' (e+e') (l'*l) (w'*w) c t (g+f) := by
  intro 𝒜 nR N K prodGe1 s B toExtA Φ ok hy hk sd hΦ H
  have hX := H.valNonneg108
  have hat:a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K prodGe1 (s+g) B toExtA Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m*B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.resultantIffRoots sd e hw0 hw hX) (hc.sqrtLePow5 hl hX sd.nodes hΦ) first
  rw [SmCand.add296] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.idxBd ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.finsuppLeCard B) _)) (hc.cardInlLeCard K) (hc.mulBd243 prodGe1)
    (mul_assoc ..).ge (hc.powBd584 hw0 hw hX)
end
end APF.DCB.LevelRed
end

/- P.M69753 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {D:Type} [Fintype D] {hyp:ZeroSm2 → AMAlgD → ℕ → Prop}
/-- 要求ResetLoad含reset及eq -/
structure ResetLoad (c q C:ℕ):Prop where
  reset:2*c+412 ≤ q
  eq:C = 2*2^q+c*(c+8)
namespace ResetLoad
variable {c q C:ℕ} (h:ResetLoad c q C)
include h
/-- 二进循环中有2*2^q≤C -/
lemma derivle:2*2^q ≤ C := h.eq ▸ Nat.le_add_right _ _
/-- 二进循环中有c*(c+8)≤C -/
lemma sqrtLePow5:c*(c+8) ≤ C := h.eq ▸ Nat.le_add_left _ _
/-- 整数运算得q≤C -/
lemma qLeC:q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.derivle
  omega
/-- 整数运算得c+8≤C -/
lemma addmem:c+8 ≤ C := by
  have := h.reset
  have := h.qLeC
  omega
/-- 整数运算得0<C^I -/
lemma powPos8 (I:ℕ):0 < C^I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.addmem)
/-- 多项式估算得c*(K+1)+2≤C*(K+2) -/
lemma cardInlLeCard (K:ℕ):c*(K+1)+2 ≤ C*(K+2) := by nlinarith [h.addmem]
/-- 改写得c*((c+8)*B)≤C*B -/
lemma finsuppLeCard (B:ℕ):c*((c+8)*B) ≤ C*B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.sqrtLePow5
/-- 推出(Γ.up q).S+z^C≤C*(Γ.S+z^C) -/
lemma powBd196 {z:ℕ} [Fact (2 ≤ z)] (Γ:RealDep (Fin z) z):(Γ.up q).S+z^C ≤ C*(Γ.S+z^C) := by
  have hz:z^q ≤ z^C := powBd46 h.qLeC
  have hq:1 ≤ 2^q := Nat.one_le_two_pow
  calc (Γ.up q).S+z^C = 2^q*(Γ.S+z^q)+1*(0+z^C) := by simp [RealDep.up, RealDep.logLeRk2]
    _ ≤ 2^q*(Γ.S+z^C)+2^q*(Γ.S+z^C) := by gcongr; exact Nat.zero_le _
    _ = 2*2^q*(Γ.S+z^C) := by ring
    _ ≤ C*(Γ.S+z^C) := Nat.mul_le_mul_right _ h.derivle
/-- 推出Γ.logLeRk2 c≤C*(Γ.S+z^C) -/
lemma rangePolyLe {z:ℕ} [Fact (2 ≤ z)] (Γ:RealDep (Fin z) z):Γ.logLeRk2 c ≤ C*(Γ.S+z^C) := by
  have hq:c ≤ q := by have := h.reset; omega
  exact (powBdLe hq).trans ((Nat.le_add_right _ _).trans (h.powBd196 Γ))
end ResetLoad
/-- 要求LoadLoad2含hAddBd13及load -/
structure LoadLoad2 (𝒜:SmCand) (C e I nR K prodGe1 s B:ℕ) (x:ℝ):Prop where
  hAddBd13:𝒜.k+e*I ≤ 𝒜.km
  load:C^I*(K+2) ≤ 𝒜.z
  mapsToMemRep:C^I*prodGe1 < 2^s
  nodes:x ≤ B
  index:nR+C*I*B*𝒜.z ≤ 𝒜.nb
  size:C^(I+1)*B*(𝒜.Γ.S+𝒜.z^C) ≤ 𝒜.nb
  inl11:(C*2^I*(𝒜.z*𝒜.σ₁):ℕ) ≤ x
namespace LoadLoad2
variable {𝒜:SmCand} {c q C e I nR K prodGe1 s B:ℕ} {x:ℝ} (hc:ResetLoad c q C)
  (sd:LoadLoad2 𝒜 C e (I+1) nR K prodGe1 s B x)
include hc sd
omit sd in
/-- 用nR+C*(I+1)*B*z控制和 -/
lemma finEqRk2 (z:ℕ):nR+c*((c+8)*B)*z+C*I*B*z ≤ nR+C*(I+1)*B*z :=
  calc nR+c*((c+8)*B)*z+C*I*B*z ≤ nR+C*B*z+C*I*B*z := by
        have := hc.finsuppLeCard B
        gcongr nR + ?_*z+_
    _ = nR+C*(I+1)*B*z := by ring
omit sd in
/-- 用积控制乘C^I的积 -/
lemma powBd531:C^I*(c*prodGe1) ≤ C^(I+1)*prodGe1 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.addmem
/-- 用幂律得C^I*(c*(K+1)+2)≤𝒜.z -/
lemma powBd918:C^I*(c*(K+1)+2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.cardInlLeCard K)
/-- 由单调性验证LoadLoad -/
lemma move (s':ℕ):LoadLoad 𝒜 c nR K prodGe1 (s+s') ((c+8)*B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c*(K+1)+2) (hc.powPos8 I)
    have := sd.powBd918 hc
    omega
  mapsToMemRep := ((Nat.le_mul_of_pos_left _ (hc.powPos8 I)).trans (powBd531 hc)).trans_lt
    (sd.mapsToMemRep.trans_le (sub7 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((finEqRk2 hc _).trans sd.index)
  size :=
    calc c*((c+8)*B)*𝒜.Γ.logLeRk2 c ≤ C*B*(C*(𝒜.Γ.S+𝒜.z^C)) :=
          Nat.mul_le_mul (hc.finsuppLeCard B) (hc.rangePolyLe _)
      _ = C^2*B*(𝒜.Γ.S+𝒜.z^C) := by ring
      _ ≤ C^(I+1+1)*B*(𝒜.Γ.S+𝒜.z^C) := by
          gcongr
          exacts [le_trans (by omega) hc.addmem, by omega]
      _ ≤ 𝒜.nb := sd.size
  inl11 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.inl11
    exact ((Nat.le_add_right _ _).trans hc.addmem).trans (Nat.le_mul_of_pos_right _ (by positivity))
/-- 线性组合验证LoadLoad2 -/
lemma polyE2:LoadLoad2 ((𝒜.next e).up q) C e I (nR+c*((c+8)*B)*𝒜.z) (c*(K+1)) (c*prodGe1) s B (x/2) where
  hAddBd13 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.hAddBd13
  load := powBd918 (𝒜 := 𝒜) hc sd
  mapsToMemRep := (powBd531 hc).trans_lt sd.mapsToMemRep
  nodes := by
    have hx:0 ≤ x := (Nat.cast_nonneg _).trans sd.inl11
    linarith [sd.nodes]
  index := (finEqRk2 hc _).trans sd.index
  size :=
    calc C^(I+1)*B*((𝒜.Γ.up q).S+𝒜.z^C) ≤ C^(I+1)*B*(C*(𝒜.Γ.S+𝒜.z^C)) :=
          Nat.mul_le_mul_left _ (hc.powBd196 _)
      _ = C^(I+1+1)*B*(𝒜.Γ.S+𝒜.z^C) := by ring
      _ ≤ 𝒜.nb := sd.size
  inl11 := by
    have inl11 := sd.inl11
    push_cast at inl11 ⊢
    rw [pow_succ] at inl11
    linarith
end LoadLoad2
/-- 用幂控制和 -/
private lemma powBd535 {c:ℕ} {l x:ℝ} (hl:l ≤ 1/8) :
    l*((c+8)*x)^2+c*x^2 ≤ ((c+8)*(x/2))^2 := by
  have hc:(0:ℝ) ≤ c := c.cast_nonneg
  calc l*((c+8)*x)^2+c*x^2 ≤ 1/8*((c+8)*x)^2+1/8*(c+8)^2*x^2 := by
        gcongr
        nlinarith [sq_nonneg (c:ℝ)]
    _ = ((c+8)*(x/2))^2 := by ring
/-- 用nodes推出sm10 -/
lemma OrderSm.inlBd {c q C e f I:ℕ} {l w:ℝ} (h:OrderSm hyp D D e l w 0 c f) (hl:l ≤ 1/8) (hw:w ≤ 1/2)
    (hc:ResetLoad c q C) {𝒜:SmCand} {nR N K prodGe1 s s' B:ℕ} {x:ℝ} (ok:𝒜.SrLam) (hy:𝒜.OrderHypotheses hyp)
    (sd:LoadLoad2 𝒜 C e (I+1) nR K prodGe1 s B x) (H:sm10 𝒜 0 D nR N K prodGe1 (s+s'+f) x (((c+8)*x)^2)) :
    sm10 ((𝒜.next e).up q) 0 D (nR+c*((c+8)*B)*𝒜.z) (N+c*((c+8)*B)) (c*(K+1)) (c*prodGe1) (s+s')
      (x/2) (((c+8)*(x/2))^2) := by
  have hx := H.valNonneg108
  have hAddBd13:𝒜.k+e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.hAddBd13
  have sqrtLeAdd:((c+8)*x)^2 ≤ ((c+8)*B:ℕ)^2 := by
    push_cast
    gcongr
    exact sd.nodes
  have exMatFull := h 𝒜 nR N K prodGe1 (s+s') ((c+8)*B) x _ ok hy hAddBd13 (sd.move hc s') sqrtLeAdd H
  exact (exMatFull.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (powBd535 hl)
/-- 选取Γ控制Γ.S -/
lemma OrderSm.inlStrictBd {c q C e f:ℕ} {l w:ℝ} (h:OrderSm hyp D D e l w 0 c f) (hl:l ≤ 1/8) (hw:w ≤ 1/2)
    (hc:ResetLoad c q C) (I:ℕ): ∀ (𝒜:SmCand) (nR N K prodGe1 s B k':ℕ) (x:ℝ), 𝒜.SrLam → 𝒜.OrderHypotheses hyp →
    k' = 𝒜.k+e*I → LoadLoad2 𝒜 C e I nR K prodGe1 s B x → sm10 𝒜 0 D nR N K prodGe1 (s+f*I) x (((c+8)*x)^2) →
    ∃ Γ:RealDep (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C^I*(𝒜.Γ.S+𝒜.z^C) ∧
      sm10 { 𝒜 with k := k', Γ := Γ } 0 D (nR+C*I*B*𝒜.z) (N+C*I*B) (𝒜.z-1) (C^I*prodGe1) s
        (x/2^I) (((c+8)*x/2^I)^2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K prodGe1 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K prodGe1 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x/2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.polyE2 hc)
      (h.inlBd hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (LoadLoad2.finEqRk2 hc _) ?_ le_rfl (LoadLoad2.powBd531 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.powBd196 _)
    · simpa only [mul_one] using LoadLoad2.finEqRk2 (nR := N) (I := I) (B := B) hc 1
/-- 选取C使InjNat hyp D C f e -/
lemma OrderSm.oneLtLog {c e f:ℕ} {l w:ℝ} (h:OrderSm hyp D D e l w 0 c f) (hl:l ≤ 1/8) (hw:w ≤ 1/2) :
    ∃ C, InjNat hyp D C f e := by
  obtain ⟨C, hc⟩: ∃ C, ResetLoad c (2*c+412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K prodGe1 s B ok hy hAddBd13 load mapsToMemRep index size inl11 H => ?_⟩
  have start:(B:ℝ)^2 ≤ ((c+8)*B)^2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.inlStrictBd hl hw hc I 𝒜 nR N K prodGe1 s B _ B ok hy rfl
    ⟨hAddBd13, load, mapsToMemRep, le_rfl, index, size, Nat.cast_le.2 inl11⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.addmem
end
end APF.DCB.LevelRed
end

/- P.M34873 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {hyp:ZeroSm2 → AMAlgD → ℕ → Prop}
/-- 清分母时用和控制乘x的积 -/
private lemma addLePow50 {x d r c t:ℕ} {Ψ Φ toExtA:ℝ} (hr:0 < r) (hx:x ≤ toExtA) (hΦ:x*d*Ψ ≤ Φ)
    (ht:d*r*c ≤ t):x*(d*r:ℕ)*((1+1)*(Ψ/r)+c*x) ≤ 2*Φ+t*toExtA^2 := by
  have hr':(r:ℝ) ≠ 0 := by positivity
  have ht':(d*r*c:ℝ) ≤ t := by exact_mod_cast ht
  calc x*(d*r:ℕ)*((1+1)*(Ψ/r)+c*x) = 2*(x*d*Ψ)+d*r*c*x^2 := by
        push_cast; field_simp; ring
    _ ≤ 2*Φ+t*toExtA^2 := by gcongr
/-- 选取c满足GsDist -/
lemma addGtCard3 (D:Type) [Fintype D] {r:ℕ} (hr:0 < r) (c:ℕ): ∃ c', ∀ (𝒜:SmCand) (X:Type) [Fintype X]
    (π:D → Equiv.Perm X) (nR N K B:ℕ) (Ψ:ℝ), GsDist 𝒜 c nR N (valLtOne3 π) K Ψ → c'*(K+1) < 𝒜.z →
    card X*card D*Ψ ≤ B^2 → GsDist 𝒜 c' nR (N+6*B) (valLtOne3 fun k:Σ _:D, Fin r => π k.1) (c'*(K+1))
      ((1+1)*(Ψ/r)+c'*card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, hCardEqSqrt, ref, state, powLeIffRightOneLtTwo, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (valLtOne3 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ/r) lab V ref (inj17 _)
    (fun k _ o => (powLeIffRightOneLtTwo k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl hCardEqSqrt le_rfl le_rfl le_rfl
  · simpa using expLeY (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Bd.valA2] using sq ω hω
/-- 选取t满足OrderSm -/
lemma exCardComm (D:Type) [Fintype D] {r:ℕ} (hr:0 < r) (c:ℕ) :
    ∃ t, OrderSm hyp D (Σ _:D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := addGtCard3 D hr c
  obtain ⟨t, h1, h6Aux, hd⟩: ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D*r*c' ≤ t :=
    ⟨c'+6+card D*r*c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K prodGe1 s B toExtA Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommState_2, comm⟩, state, contDiffAtE⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, hCommState_2.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.addStrictBd2 h1) (contDiffAtE.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have hCard74:card (Σ _:D, Fin r) = card D*r := by simp
  rw [hCard74]
  exact addLePow50 hr hCommState contDiffAtE hd
end
end APF.DCB.LevelRed
end

/- P.M31369 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace UnusedVars
section powLeIffRightOneLtTwo
variable {z:ℕ} [hz:Fact (2 ≤ z)] {Γ:RealDep (Fin z) z} {R N ι H G Λ:Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld:ℕ} {𝓦:ZeroSm}
/-- 由单调性证求和保持MonoH -/
lemma monoGtSum {ν:(R → F) → N} (h:MonoH Γ c ν) (r:ι → R) (f:ι → N → F → ℕ) (hι:sr5 z c' ι)
    (hf: ∀ j n t, f j n t ≤ L):MonoH Γ (2*c+2*(c'+L)+410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (castMat2 hι (aLePow3 L)))
    (powBd46 (c := 0) zero_le)).mono ((castMat2 (aLePow3 2) le_rfl).trans (powBd46 (by omega))) le_rfl
/-- 推出sr5 z (card H+4) (UnifBd z H) -/
lemma subrCard4:sr5 z (card H+4) (UnifBd z H) :=
  (sr5.inlMemInr (sr5.inlMemInr sr5.fin (sr5.coeffEqSupp H)) (sr5.coeffEqSupp (Bool ⊕ Unit))).mono (by simp; omega)
/-- 用ld+1+2*β*h控制elimCard5 -/
lemma elimCardLeAdd (h β ld:ℕ) (s:amAlg):elimCard5 h β ld s ≤ ld+1+2*β*h := by
  cases s <;> simp [elimCard5]
variable {r:(R → F) → ℕ} (hr:MonoH Γ c r) (prodEvalIdentity:UnifBd z H → R)
include hr
/-- 分类验证MonoH -/
lemma monoGtSum2:MonoH Γ (2*c+2*(card H+4+(ld+1+2*β*card H))+410)
    fun ω => ∑ i, cardInl β ld (r ω) (fun i => ω (prodEvalIdentity i)) i :=
  monoGtSum hr prodEvalIdentity (fun i n t => if i.1.1 < n ∧ t = 1 then elimCard5 (card H) β ld (elimEncodeBd i.2) else 0) subrCard4
    fun i n t => by split_ifs; exacts [elimCardLeAdd .., zero_le]
/-- 分类验证MonoH -/
lemma monoGt2 (i:UnifBd z H):MonoH Γ (2*c+2*(card H+4+(ld+1+2*β*card H))+410)
    fun ω => exMvPEval (cardInl β ld (r ω) fun i => ω (prodEvalIdentity i)) i :=
  monoGtSum hr prodEvalIdentity (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then elimCard5 (card H) β ld (elimEncodeBd i'.2) else 0) else 0) subrCard4
    fun i n t => by split_ifs; exacts [elimCardLeAdd .., zero_le, zero_le]
/-- 由单调性验证MonoH -/
lemma monoGt5 (i:Option (Fin z × H)):MonoH Γ (2*c+2*card H+2000) fun ω => suppLeLog (r ω) (fun i => ω (prodEvalIdentity i)) i := by
  rcases i with _ | j
  · have h := (hr.logLeRk prodEvalIdentity (fun i n t => ¬ i.1.1 < n ∧ t = 1) subrCard4).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [suppLeLog]
  · exact ((hr.evalEqZero (MonoH.prodSubms fun t => MonoH.sub8 (prodEvalIdentity (j, t)))).map fun s => j.1 < s.1 ∧ ¬ EncodeAct s.2).mono
      (by simp; omega)
omit [Fintype G] in
/-- 由单调性验证MonoH -/
lemma monoGt3 (fl:G → Equiv.Perm H) (A:H → LogHt 𝓦.W H G β ld) (isUnitComap:H → Fin z × H → Bool × Fin β → Λ)
    (v:H) (i:UnifBd z H ⊕ Option (Fin z × H)):MonoH Γ (3*c+2*(card H+(ld+1+2*β*card H))+2000)
    fun ω => sm276 fl A isUnitComap (r ω) (fun i => ω (prodEvalIdentity i)) v i := by
  rcases i with i | i
  · exact (((hr.evalEqZero (MonoH.sub8 (prodEvalIdentity i))).evalEqZero (monoGt2 (β := β) (ld := ld) hr prodEvalIdentity i)).map fun s =>
      sm188 (z := z) (cardGt3 fl) (fun v w => A i.1.2 (elimEncodeBd i.2) v fun l => w (l.map (isUnitComap v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((monoGt5 hr prodEvalIdentity i).map fun (s:Prop) (_:Λ ⊕ (H × G) × Fin z → 𝓦.W) => (adjTop (¬ s):sm3)).mono (by omega)
end powLeIffRightOneLtTwo
section oneInf
variable {R U X' H:Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {lab:R → Option (ℕ × Bool)}
  {σ i z:ℕ}
/-- 按左右分支定义elimLab -/
abbrev elimLab (lab:R → Option (ℕ × Bool)) (U:Type) (i:ℕ):R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none
/-- 化简传递ValH条件 -/
lemma valGtInl2 {ω} (h:ValH σ (elimLab lab U i) ω):ValH σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
/-- 用σ控制sgEval -/
lemma inrBd5 {ω} (h:ValH σ (elimLab lab U i) ω) (c:Bool):sgEval (fun u:U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))
/-- 用2*σ控制和式 -/
lemma unifLeMul {ω} (h:ValH σ (elimLab lab (X' × Fin z × H) i) ω) (r:X' → ℕ) :
    ∑ o, inl11 (r o) (fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))) ≤ 2*σ := by
  have k: ∀ o, inl11 (r o) (fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c:Bool, sgEval fun j:Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (candLe fun _ h => h.2).trans_eq (by simp only [sum17]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (sum30 fun u:X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (inrBd5 h c)
/-- 由mul_add推得unifLeCard -/
lemma unifLeCard {β ld:ℕ} {ω} (h:ValH σ (elimLab lab (X' × Fin z × H) i) ω) (r:X' → ℕ) (hr: ∀ o, r o ≤ z) :
    ∑ o, (∑ j, cardInl β ld (r o) (fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))) j)^2 ≤
      2 * ∑ o, (r o*card H*(ld+1))^2+8*card H*(2*β*card H)^2*(z*σ) := by
  have k := unifLeMul h r
  calc _ ≤ ∑ o, (2*(r o*card H*(ld+1))^2+4*card H*(2*β*card H)^2*z *
        inl11 (r o) fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (cardInlLeCard _) 2).trans add_sq_le).trans ?_
        have := (inlLeCard (r := r o) fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize inl11 (r o) (fun i:UnifBd z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2*(2*β*card H)^2*f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end oneInf
variable {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H]
/-- 要求二进循环中核对x的等式 -/
def AddLeLeft {W Λ:Type} {z β:ℕ} (isUnitComap:H → Fin z × H → Bool × Fin β → Λ) (r:ℕ) (x:H → Λ → W):Prop :=
  ∀ u:Fin z × H, u.1 < r → ∀ v t, x v (isUnitComap v u (true, t)) = x (v+u.2) (isUnitComap (v+u.2) u (false, t))
/-- 选取c控制c -/
theorem sumBd38 (fl:G → Equiv.Perm H) (β ld c:ℕ): ∃ c', c ≤ c' ∧ ∀ (𝒜:SmCand) (X X' R Λ:Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε:X' × H ≃ X) (lab:R → Option (ℕ × Bool))
    (V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3) (q:(R → F) → (X → Λ → 𝒜.W) → Prop) (r:X' → (R → F) → ℕ)
    (isUnitComap:H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N':ℕ), 𝒜.SrLam → 𝒜.k < 𝒜.km →
    RelativeEquiv 𝒜.𝓕 𝒜.p (𝒜.P.i₀+𝒜.k) fl β ld → DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V → (∀ o, MonoH 𝒜.Γ c (r o)) →
    (∀ o κ, c'*r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X*𝒜.Γ.logLeRk2 c' ≤ 𝒜.nb →
    (∀ κ, ValH 𝒜.σ₁ lab κ → ∑ o, (r o κ+1) ≤ N') →
    mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V (fun κ a => adjTop (q κ a ∧ ∀ o, AddLeLeft isUnitComap (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ':Type) (_:Fintype R') (_:Fintype Λ') (lab':R' → Option (ℕ × Bool))
      (V':(R' → F) → (𝒜.sm23 → 𝒜.W) → sm3) (ι:R → R') (μ:Λ → Λ') (M:X' → (R' → F) → ℕ)
      (cm:H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R+3*card X*𝒜.z ∧ DepSmDep 𝒜.P (𝒜.k+1) 𝒜.f lab' V' ∧
      (∀ ω, ValH 𝒜.σ₁ lab' ω → ValH 𝒜.σ₁ lab fun i => ω (ι i)) ∧ (∀ o, MonoH 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c'*r o fun i => ω (ι i)) ∧
      (∀ ω, ValH 𝒜.σ₁ lab' ω → ∑ o, M o ω^2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i))*card H*(ld+1))^2+c'*(𝒜.z*𝒜.σ₁)) ∧
      mvP2 (𝒜.next 1) c' (N+c'*N') (ValH 𝒜.σ₁ lab') V' fun ω (a:X → Λ' → 𝒜.W) =>
        adjTop (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, smCompletion (condA fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩: ∃ L, L = card H*(ld+1+4*β*card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩: ∃ n₁, n₁ = card H*(card H*card G*L+4*card H+1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩: ∃ c₁, c₁ = 3*c+2*(card H+(ld+1+2*β*card H))+2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩: ∃ c', c' = c+c₁+4*card H+card (H × G)+20+L+n₁ +
    8*card H*(2*β*card H)^2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε lab V q r isUnitComap N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX:card X = card X'*card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU:card (X' × Fin 𝒜.z × H) = card X*𝒜.z := by simp [hX]; ring
  have hz1Aux:𝒜.z ≤ 𝒜.Γ.logLeRk2 c' := ((pow_one _).ge.trans powBd79).trans (powBdLe (by omega))
  obtain ⟨V', hR', s1⟩ := mvP2.polyE2 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (isUnitComap v u.2 (true, t)) =
      a (ε (u.1, v+u.2.2)) (isUnitComap (v+u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      sm231 (𝓦 := (𝒜.next 1).relativeAt3) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)) s else adjTop (s = none))
    (fun κ a u => encodeBd2 (u.2.1 < r u.1 κ)
      (sm231 (𝓦 := (𝒜.next 1).relativeAt3) fl (A u.2.2) fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)))
    (fun κ a u => by
      by_cases hu:u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using ConstSaturation.sumSmallGt 𝒜.p)
    (fun κ a u s => by convert inlEqBd _ _ s) (fun κ a u b => encodeEqZero _ _) h1
    ((Nat.mul_le_mul_left _ (powBdLe (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ hz1Aux).trans h2)
    (h.congr fun κ a => by simp only [prodId, mul11, AddLeLeft, Prod.forall])
  let prodEvalIdentity:X' → UnifBd 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M:X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i => ω (prodEvalIdentity o i)) i
  have hM: ∀ o ω, M o ω ≤ c'*r o fun i => ω (.inl i) := fun o ω =>
    (cardInlLeCard2 _).trans (Nat.mul_le_mul_right _ (by omega))
  have hMonoEqInl: ∀ o, MonoH 𝒜.Γ c₁ (M o) := fun o => (monoGtSum2 ((hr o).comp Sum.inl) (prodEvalIdentity o)).mono (by omega)
  have s2 := mvP2.opMvP (𝒜 := 𝒜.next 1) (Q := Unit) (en := condA fl) (c₂ := 2*card H+card (H × G)+10)
    (U := (H × G) × Fin 𝒜.z) (C' := UnifBd 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁*N')
    (SmBind := fun ω a => adjTop (q (fun i => ω (.inl i)) a)) ((sr5.inlMemInr (sr5.coeffEqSupp _) sr5.fin).mono (by omega))
    ((sr5.mprA subrCard4 (show sr5 𝒜.z (1+card H+0+1) (Option (Fin 𝒜.z × H)) by
      rw [sr5, Fintype.card_option]
      exact addLePow4 (c := 1+card H) (c' := 0) (sr5.inlMemInr sr5.fin (sr5.coeffEqSupp H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (hMonoEqInl o).map fun m => (∃ c, condA fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ monoGt3 (𝓦 := (𝒜.next 1).relativeAt3) ((hr o).comp Sum.inl) (prodEvalIdentity o) fl A isUnitComap v i)
    (fun _ o ω => cardInlGt (𝓦 := (𝒜.next 1).relativeAt3) fl A hA' isUnitComap (fun i => ω (prodEvalIdentity o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (valGtInl2 hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => valGtInl2,
    fun o => (hMonoEqInl o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (unifLeCard hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [mul11, Unique.forall_iff, id]; rfl
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M29239 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace UnusedVars
variable {𝓦:ZeroSm} {V P Λ Λ' U U₀:Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z:ℕ}
  {en:P → Bool → V} {n:P → ℕ}
omit [Fintype V] [Fintype P] in
/-- 用h4推出ssrMvP -/
lemma elimGt34 {g:(V → Λ → 𝓦.W) → sm3} (h:ssrMvP N en n g) (e:Λ → Λ') :
    ssrMvP N en n fun x:V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  have he: ∀ (x:Λ' → 𝓦.W) (θ:Θ → 𝓦.W), (fun j => Sum.elim x θ (Sum.map e id j)) = Sum.elim (fun l => x (e l)) θ :=
    fun x θ => by ext (j | j) <;> rfl
  exact ⟨Θ, C, _, _, k, h, fun c w => A c fun j => w (j.map e id), h1, h2, fun c => ZeroSm.comp (h3 c) _,
    fun c x θ θ' H => by simp only [he]; exact h4 _ _ _ _ H, fun x => by simp only [he]; exact h5 _⟩
/-- 由sum_equiv推得elimGt36 -/
lemma elimGt36 {W:Type} [Fintype W] (Φ:(V → U ⊕ U₀ → W) → sm3) :
    ∑ y, Φ y = ∑ y:V → U → W, ∑ y':V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)
/-- 选取函数lv满足RelativeRk -/
lemma exCardCompletion {g:(V → Λ ⊕ U₀ → 𝓦.W) → sm3} (h:ssrMvP N en n g) (hn: ∀ p, n p ≤ z) (hN:N ≤ z) (e:U₀ ↪ U)
    (T:(V → U₀ → 𝓦.W) → Prop) {f:(V → Λ → 𝓦.W) → sm3}
    (hf: ∀ x, f x = ∑ y:V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v))*adjTop (T y)) :
    ∃ lv, ∃ op:V → Fin z → _, RelativeRk (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V*(card U₀+N)) f
      (fun w => smCompletion en n (fun v s => w v (.inr (.inr (.inl s)))) ∧ T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (elimGt34 h (Sum.map id e)).matAckMem hn hN
  let ρ:(Λ ⊕ U) ⊕ (P × Fin z ⊕ Fin z) → Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) := Equiv.sumAssoc ..
  refine ⟨fun v => Sum.elim (fun u => ∃ a, e a = u) (lv v), fun v c w => op v c fun l => w (ρ l),
    fun v c => ZeroSm.comp (h1 v c) _, ?_, fun x => ?_⟩
  · rw [mul_add]
    simp only [inl13, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rw [sum_add_distrib]
    refine add_le_add (sum_le_card_nsmul _ _ _ fun v _ => ?_) (le_trans (sum_le_sum fun v _ => ?_) h2)
    · exact (depLePow e fun u ⟨a, h⟩ => ⟨a, trivial, h⟩).trans_eq card67
    · rw [← add_assoc, ← inl13 (lv v)]
      exact Nat.add_le_add_left (candLe fun c hc h => hc (by rw [h]; rfl)) _
  have hi:Function.Injective (Prod.map (id:V → V) e) := Function.injective_id.prodMap e.injective
  rw [hf, ← sum10, ← range6 (0:𝓦.W) _ hi, elimGt36, ← sum10]
  refine sum_congr rfl fun y _ => ?_
  have k := h3 fun v => Sum.elim (x v) fun u => y (v, u)
  have e1:(fun v l => Sum.elim (x v) (fun u => y (v, u)) (Sum.map id e l)) =
      fun v => Sum.elim (x v) fun u => y (Prod.map id e (v, u)) := by ext v (l | l) <;> rfl
  have e2: ∀ (y':V → P × Fin z ⊕ Fin z → 𝓦.W) v, (fun l => Sum.elim (x v) (Sum.elim (fun u => y (v, u)) (y' v))
      (ρ l)) = Sum.elim (Sum.elim (x v) fun u => y (v, u)) (y' v) := fun y' v => by ext ((l | l) | l) <;> rfl
  simp only [e1] at k
  rw [k, sum_mul, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  simp only [e2, Sum.forall, Sum.elim_inl, Sum.elim_inr, ← mul11, prod_mul_distrib, prodId, Prod.forall,
    Prod.exists, Prod.map_apply, id, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring
variable {H G₁:Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁:G₁ → Equiv.Perm H} {d β ld lam:ℕ}
/-- 按两类分支定义prodMapA -/
abbrev prodMapA (z β:ℕ) (H G₁:Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)
/-- 要求存在lv满足各项条件 -/
def Card68 {P₀:Type} [Fintype P₀] (f₁:G₁ → Equiv.Perm H) (flag3:P₀ → Bool → H) (β C:ℕ) (al:P₀ → ℕ) (r:ℕ)
    (be:H × G₁ → ℕ):Prop :=
  ∀ (𝓦:ZeroSm) (Λ:Type) (z:ℕ) (cl:P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C*(∑ p, al p+1) ≤ z →
    ∃ lv, ∃ op:H → Fin z → _, RelativeRk (𝓦 := 𝓦) (U := prodMapA z β H G₁)
      (card H*(2*β*card H+1)*(C*(∑ p, al p+1)))
      (fun x:H → Λ → 𝓦.W => adjTop (∀ p (j:Fin z), j < al p →
        x (flag3 p false) (cl p false j) = x (flag3 p true) (cl p true j)))
      (fun w => smCompletion (condA f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        AddLeLeft (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op
/-- 选取函数C控制r -/
lemma cardBd3 {P₀:Type} [Fintype P₀] {flag3:P₀ → Bool → H} {h:ℕ} (hC:smFld f₁ d β ld lam)
    (hh: ∀ b u, #{p | flag3 p b = u} ≤ h): ∃ C:ℕ, ∀ al:P₀ → ℕ, ∃ (r:ℕ) (be:H × G₁ → ℕ),
    r ≤ C*(∑ p, al p+1) ∧ (∀ p, be p ≤ C*(∑ p, al p+1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i)^2+d*(card H*(d*(r*card H*ld)^2)) ≤
      2*lam*h * ∑ p, al p^2+C ∧ Card68 f₁ flag3 β C al r be := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun al => ?_⟩
  obtain ⟨r, be, h0, h1, h2, h3⟩ := hC (Σ p, Fin (al p)) (flag3 ·.1 false) (flag3 ·.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h0 h1 h3
  refine ⟨r, be, h0, h1, h2.trans ?_, fun 𝓦 Λ z cl hz hz' => ?_⟩
  · have k: ∀ b, ∑ u, sgEval (fun t:Σ p, Fin (al p) => flag3 t.1 b = u)^2 ≤ h * ∑ p, al p^2 := fun b => by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      refine (sum_le_sum fun u _ => (le_of_eq ?_).trans ((sumBd43 (flag3 · b = u) fun p => (al p:ℝ)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hh b u)) (sum_nonneg fun _ _ => by positivity)))).trans
        (le_of_eq ?_)
      · rw [sum17, Fintype.sum_sigma]; simp [apply_ite Finset.card]
      · rw [← mul_sum, sum_comm]; simp
    nlinarith [Nat.mul_le_mul_left lam (add_le_add (k false) (k true))]
  obtain ⟨g, hg, he⟩ := h3 𝓦 Λ (fun t => cl t.1 false (t.2.castLE (hz _))) fun t => cl t.1 true (t.2.castLE (hz _))
  have hr := h0.trans hz'
  obtain ⟨lv, op, k1A, k2A, k3⟩ := exCardCompletion hg (fun p => (h1 p).trans hz') hz'
    (((Fin.castLEEmb hr).prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q:Fin r × H) v t, y v (q, true, t) = y (v+q.2) (q, false, t))
    (f := fun x => adjTop (∀ p (j:Fin z), j < al p → x (flag3 p false) (cl p false j) = x (flag3 p true) (cl p true j)))
    fun x => by
      simp only [prodId] at he
      refine Eq.trans (propextExactsEq ⟨fun h t => ?_, fun h p j hj => ?_⟩) (he x)
      exacts [h _ _ t.2.2, h ⟨p, j, hj⟩]
  refine ⟨lv, op, k1A, k2A.trans ?_, fun x => (k3 x).trans (sum_congr rfl fun y _ => ?_)⟩
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2*β*card H) h0]
  · exact congrArg _ (propextExactsEq (and_congr Iff.rfl
      ⟨fun H u hu => H (⟨u.1, hu⟩, u.2), fun H q => H (q.1.castLE hr, q.2) q.1.2⟩))
/-- 由同余性传递MonoH条件 -/
lemma monoGt4 [Fact (2 ≤ z)] {Γ:RealDep (Fin z) z} {R T α:Type} {c:ℕ} {ν:(R → F) → T} (h:MonoH Γ c ν)
    {p:T → Prop} (hp: ∀ ω, p (ν ω)) (g: ∀ s, p s → α):MonoH Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs:p s then g s hs else g (ν 0) (hp 0)).congr fun ω => by simp [hp ω]
/-- 选取Λ满足mvP2 -/
lemma smCompletionGt {P₀:Type} [Fintype P₀] {flag3:P₀ → Bool → H} {C:ℕ} {ratFuncEqTop:(P₀ → ℕ) → ℕ}
    {be:(P₀ → ℕ) → H × G₁ → ℕ} (hp: ∀ al, Card68 f₁ flag3 β C al (ratFuncEqTop al) (be al)) {𝒜:SmCand} {X X' R Λ:Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε:X' × H ≃ X) {c c₁ N N':ℕ} {FamSym:(R → F) → Prop}
    {V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3} {q:(R → F) → (X → Λ → 𝒜.W) → Prop} {al:X' → (R → F) → P₀ → ℕ}
    (ho: ∀ o, MonoH 𝒜.Γ c₁ (al o)) {cl:X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1: ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2: ∀ o ω, C*(∑ p, al o ω p+1) ≤ 𝒜.z) (hN: ∀ ω, FamSym ω → ∑ o, C*(∑ p, al o ω p+1) ≤ N')
    (h:mvP2 𝒜 c N FamSym V fun ω a => adjTop (q ω a ∧ ∀ o p (j:Fin 𝒜.z), j < al o ω p →
      a (ε (o, flag3 p false)) (cl o p false j) = a (ε (o, flag3 p true)) (cl o p true j))) :
    ∃ (Λ':Type) (_:Fintype Λ') (μ:Λ → Λ') (padicIntDistinct:H → (H × G₁) × Fin 𝒜.z → Λ')
      (isUnitComap:H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      mvP2 𝒜 (c+c₁+(2*card H+2*β+card (H × G₁)+9)) (N+card H*(2*β*card H+1)*N') FamSym V
        fun ω (a:X → Λ' → 𝒜.W) => adjTop ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, smCompletion (condA f₁) (be (al o ω)) fun v s => a (ε (o, v)) (padicIntDistinct v s)) ∧
          ∀ o, AddLeLeft isUnitComap (ratFuncEqTop (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op hg using fun o (s:P₀ → ℕ) (hs:(∀ p, s p ≤ 𝒜.z) ∧ C*(∑ p, s p+1) ≤ 𝒜.z) =>
    hp s 𝒜.relativeAt3 Λ 𝒜.z (cl o) hs.1 hs.2
  have hU:sr5 𝒜.z (card H+2*β+card (H × G₁)+6) (prodMapA 𝒜.z β H G₁) :=
    (sr5.mprA (sr5.inlMemInr (sr5.inlMemInr sr5.fin (sr5.coeffEqSupp H)) (sr5.coeffEqSupp _)) (sr5.mprA (sr5.inlMemInr (sr5.coeffEqSupp _) sr5.fin) sr5.fin)).mono
      (by simp; omega)
  have s := mvP2.opMvP2 (Q := Unit) (SmBind := fun ω a => adjTop (q ω a)) (N' := card H*(2*β*card H+1)*N') hU
    (sr5.fin.mono (by omega)) (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h))
    (fun _ o v u => monoGt4 (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => lv o s hs v u)
    (fun _ o v u => monoGt4 (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => op o s hs v u)
    (fun _ o ω => hg o (al o ω) ⟨h1 o ω, h2 o ω⟩)
    (fun ω hω => by rw [Fintype.sum_unique, ← mul_sum]; exact Nat.mul_le_mul_left _ (hN ω hω))
    (h.congr fun ω a => by simp only [Fintype.prod_unique, prodId, mul11])
  refine ⟨_, _, Sum.inl, fun v s => .inr (((), v), .inr (.inl s)), fun v u t => .inr (((), v), .inl (u, t)),
    (s.mono (by rw [Fintype.card_prod Unit, Fintype.card_unit]; omega) le_rfl).congr fun ω a => ?_⟩
  simp only [mul11, Unique.forall_iff, forall_and, and_assoc]
  rfl
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M75886 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace UnusedVars
variable {H D:Type} [Fintype H] [Fintype D]
/-- 分情形时用card H控制基数 -/
lemma portLeCard (port:D × Bool ↪ H) (b:Bool) (u:H): #{p | condPort port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [condPort] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [condPort] at hp hq; grind)) h
/-- 用和控制和式 -/
lemma sumLeLam2 {X':Type} [Fintype X'] {d h lam C S T:ℕ} {w a M s:X' → ℕ}
    (h1: ∀ o, w o+d*(h*(d*a o^2)) ≤ 2*lam*h*s o+C) (h2: ∑ o, s o = 2*S)
    (h3: ∑ o, M o^2 ≤ 2 * ∑ o, a o^2+T) :
    ∑ o, (w o+d*(h*(d*M o^2))) ≤ 8*lam*h*S+2*C*card X'+d*h*d*T := by
  have k := sum_le_sum fun o (_:o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d*h*d) h3, Nat.zero_le (∑ o, w o)]
/-- 以乘(cF+1)的积约束和 -/
lemma addBd440 (cF subalgebraMatrixOfReal m K:ℕ):cF*((subalgebraMatrixOfReal+11)*(m*(K+1))+1)+(subalgebraMatrixOfReal*(m*(K+1))+11*(m*(K+1))) ≤
    (cF+1)*((subalgebraMatrixOfReal+11)*m+1)*(K+1) := by nlinarith [Nat.zero_le (cF*K)]
/-- 用积控制和 -/
lemma addBd288 (a b c e f g B Y:ℕ):a*(11*B)+(b*(c*(B+Y))+(e*(f*(B+Y))+6*(g*(B+Y)))) ≤
    (a*11+b*c+e*f+6*g)*(B+Y) := by nlinarith [Nat.zero_le (a*Y)]
end UnusedVars
open UnusedVars
/-- 选取c满足GsDist -/
theorem equivEqCard {H G₁ G:Type} [Fintype H] [Fintype G₁] [Fintype G] (D:Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁:G₁ → Equiv.Perm H} (fl:G → Equiv.Perm H) {β ld lam:ℕ} (port:D × Bool ↪ H)
    (hR:smFld f₁ (card G) β (ld+1) lam) (c:ℕ) :
    ∃ c', ∀ (𝒜:SmCand) (X X':Type) [Fintype X] [Fintype X']
    (π:D → Equiv.Perm X) (π':D → Equiv.Perm X') (ε:X' × H ≃ X) v nR N K (B:ℕ) (Ψ:ℝ), Lift π π' ε v →
    𝒜.SrLam → 𝒜.k < 𝒜.km → RelativeEquiv 𝒜.𝓕 𝒜.p (𝒜.P.i₀+𝒜.k) fl β ld → GsDist 𝒜 c nR N (valLtOne3 π) K Ψ → c'*(K+1) < 𝒜.z →
    card X*card D*Ψ ≤ B^2 → nR ≤ 𝒜.nb → c'*(B+card X)*𝒜.Γ.logLeRk2 c' ≤ 𝒜.nb →
    ∃ (pm:elimCard G₁ G → H → Equiv.Perm X') (elimCardEquiv:elimCard G₁ G → Equiv.Perm H) (toAffinePoint_50:ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      GsDist (𝒜.next 1) c' (nR+c'*card X*𝒜.z) (N+c'*(B+card X+𝒜.σ₁))
        (valLtOne3 fun k => equivPerm3 ε (pm k) (elimCardEquiv k)) (c'*(K+1)) toAffinePoint_50 ∧
      card G₁*card G*toAffinePoint_50 ≤ (16*lam+2)*card H*Ψ+c'*card X+c'*(𝒜.z*𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := cardBd3 hR (portLeCard port)
  choose ratFuncEqTop be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩: ∃ c₁, c₁ = card H*(c+2)+c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩: ∃ c₂, c₂ = card ((D × Bool) × H)*(c+2)+c := ⟨_, rfl⟩
  obtain ⟨subalgebraMatrixOfReal, hMulLeJ, hep⟩ := sumBd38 fl β ld (c+c₁+(card D*(2*card H+2)+2*card H+6)+c₂ +
    (2*card H+2*β+card (H × G₁)+9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) subalgebraMatrixOfReal
  obtain ⟨m, hm⟩: ∃ m, m = C*(card ((D × Bool) × H)+1)+card H := ⟨_, rfl⟩
  obtain ⟨tNotMem, hLogBd39⟩: ∃ tNotMem, tNotMem = (2*card H+2)*11+card H*(2*β*card H+1)*(2*C)+subalgebraMatrixOfReal*(2*C+1) +
    6*(1+card (H × (G₁ ⊕ G))*subalgebraMatrixOfReal*(2*C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩: ∃ t, t = (cF+1)*((subalgebraMatrixOfReal+11)*m+1)+tNotMem+subalgebraMatrixOfReal+cF+3+(4*C+card G₁*card G*cF) +
    2*(card G*card H*card G*subalgebraMatrixOfReal) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have ht1Aux:0 < t := by omega
  obtain ⟨K₁, hK₁⟩: ∃ K₁, K₁ = m*(K+1) := ⟨_, rfl⟩
  have hK:cF*((subalgebraMatrixOfReal+11)*K₁+1)+(subalgebraMatrixOfReal*K₁+11*K₁) ≤ t*(K+1) :=
    le_trans (hK₁ ▸ addBd440 ..) (Nat.mul_le_mul_right _ (by omega:(cF+1)*((subalgebraMatrixOfReal+11)*m+1) ≤ t))
  have hX:card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW: ∀ ω, ValH 𝒜.σ₁ lab ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => expLeY (h5 ω hω) hB
  have b1A: ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al:X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (portA π' ε v o p) ω
  have b2A: ∀ o ω, C*(∑ p, al o ω p+1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (addBd81 (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have b3A: ∀ ω, ValH 𝒜.σ₁ lab ω → ∑ o, C*(∑ p, al o ω p+1) ≤ 2*C*(B+card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum170 π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have onePow: ∀ k o, MonoH 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ MonoH.prodSubms fun f => h3 k _
  have powBd: ∀ o, MonoH 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ MonoH.prodSubms fun p:(D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := portGt port hL onePow (fun k o ω => by have := b1A k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, padicIntDistinct, isUnitComap, s2⟩ := smCompletionGt hP ε powBd (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ ht1Aux)).trans hz.le))
    (fun o ω => by have := b2A o ω; omega) b3A s1
  obtain ⟨R', hNonnegativeEqBy, _, _, lab', V', ι, μ₃, M, cm, hR', hV', hG, hMonoEqInl, hM, hM2, s3A⟩ :=
    hep 𝒜 X X' R Λ₂ ε lab V _ (fun o ω => ratFuncEqTop (al o ω)) isUnitComap _ ((2*C+1)*(B+card X)) ok hk hH hV
      (fun o => ((powBd o).map ratFuncEqTop).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (b2A o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ ht1Aux)) (powBdLe (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (b3A ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨hGt_33, hbe⟩: ∃ hGt_33:X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    hGt_33 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have b4A: ∀ o ω p, hGt_33 o ω p ≤ subalgebraMatrixOfReal*(C*(∑ p, al o (fun j => ω (ι j)) p+1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' hNonnegativeEqBy π' ε lab' V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) hGt_33
    (fun u s => s.1.2.elim (fun i => μ₃ (padicIntDistinct u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((subalgebraMatrixOfReal+11)*K₁) _ ((1+card (H × (G₁ ⊕ G))*subalgebraMatrixOfReal*(2*C))*(B+card X))
    ((8*lam+1)*card H*Ψ+(2*C*card X+card G*card H*card G*(subalgebraMatrixOfReal*(𝒜.z*𝒜.σ₁)):ℕ)) hV'
    (fun k o => (((onePow k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (s3A.congr fun ω a => ?_)
    (fun k o ω => (b1A ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (b4A ..).trans (Nat.mul_le_mul (by omega) (b2A ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, elimCardEquiv, hpmAux, key⟩ := key
    refine ⟨pm, elimCardEquiv, _, hpmAux, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega:tNotMem ≤ t) (Nat.le_add_right ..))) _
      exact hLogBd39 ▸ addBd288 ..
    · have hG:(0:ℝ) < card G₁*card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have k1A := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega:4*C+card G₁*card G*cF ≤ t))
      have k2A := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z*𝒜.σ₁) (by omega:2*(card G*card H*card G*subalgebraMatrixOfReal) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at k1A k2A ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((powBd o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ hMonoEqInl o
  · simp only [hbe, hPow7.smCompletion, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, condA]
  · have k1A := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at k1A
    have k2A := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G))*subalgebraMatrixOfReal) (b3A _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2*C)]
    refine add_le_add (k1A.trans (Nat.le_add_right ..)) (le_trans ?_ k2A)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => b4A o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩: ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j))^2 := ⟨_, rfl⟩
    have mvPA:(S:ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have k1A: ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j))^2 ≤ card H*S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ:Finset D)),
        mul_sum (s := (univ:Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have k2A := sumLeLam2 (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum170 π' ε v fun k x => n k x (fun j => ω (ι j))^2) (hM2 ω hω)
    have k3 := (Nat.cast_le (α := ℝ)).2 (add_le_add k1A (k2A.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2*C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine k3.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left mvPA (by positivity:(0:ℝ) ≤ (8*lam+1)*card H)]
end
end APF.DCB.LevelRed
end

/- P.M42591 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {hyp:ZeroSm2 → AMAlgD → ℕ → Prop}
/-- 环化简，将card化为积 -/
lemma card57 (G₁ G:Type) [Fintype G₁] [Fintype G]:card (elimCard G₁ G) = 3*(card G₁*card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [elimCard3]
  ring
/-- 分情形传递SmBd2条件 -/
private lemma cardGtPerm {D Q X X' H:Type} [Fintype X] [Fintype X'] [Fintype H] {prodGe1 s:ℕ}
    {π':D → Equiv.Perm X'} (h:SmBd2 prodGe1 s π') (ε:X' × H ≃ X) {pm:Q → H → Equiv.Perm X'} (fl:Q → Equiv.Perm H)
    (hpmAux: ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i):SmBd2 (card H*prodGe1) s fun q => equivPerm3 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hCommState_2
  · have mem: ∀ u, pm q u ∈ sgEquiv3 e := fun u => by
      rcases hpmAux q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v hvAux using fun u => add146.1 (mem u)
    exact add146.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [hvAux]⟩
/-- 用和控制乘x的积 -/
private lemma mulLeLam9 {x d h c t lam:ℕ} {g y Ψ toAffinePoint_50 Φ toExtA:ℝ} (hΨ:0 ≤ Ψ) (hh:h ≤ 4*d) (hx:x ≤ toExtA)
    (hy0:0 ≤ y) (hy:y ≤ toExtA) (hΦ:x*d*Ψ ≤ Φ) (ht:6*c ≤ t)
    (hMulLeLam:g*toAffinePoint_50 ≤ (16*lam+2)*h*Ψ+c*x+c*y) :
    x*(3*g)*toAffinePoint_50 ≤ (192*lam+24)*Φ+t*toExtA^2 := by
  have hh':(h:ℝ) ≤ 4*d := by exact_mod_cast hh
  have ht':(6*c:ℝ) ≤ t := by exact_mod_cast ht
  have hX:0 ≤ toExtA := hy0.trans hy
  calc x*(3*g)*toAffinePoint_50 = 3*x*(g*toAffinePoint_50) := by ring
    _ ≤ 3*x*((16*lam+2)*h*Ψ+c*x +           c*y) := by gcongr
    _ ≤ 3*x*((16*lam+2)*(4*d)*Ψ+c           * toExtA+c*toExtA) := by gcongr
    _ = (192*lam+24)*(x*d*Ψ)+6*c*(x         * toExtA) := by ring
    _ ≤ (192*lam+24)*Φ+t*(toExtA*toExtA) := by gcongr
    _ = (192*lam+24)*Φ+t*toExtA^2 := by ring
/-- 选取t满足OrderSm -/
lemma exElimLam (D:Type) {G₁ G:Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld:ℕ} (hk:2^k ≤ 4*card D) (port:D × Bool ↪ zMod k) {f₁:G₁ → Equiv.Perm (zMod k)}
    {fl:G → Equiv.Perm (zMod k)} (hh: ∀ 𝓕 p j, hyp 𝓕 p j → RelativeEquiv 𝓕 p j fl β ld)
    (hR:smFld f₁ (card G) β (ld+1) lam) (c:ℕ) :
    ∃ t f, OrderSm hyp D (elimCard G₁ G) 1 (192*lam+24) 1 c t f := by
  obtain ⟨c', h⟩ := equivEqCard D fl port hR c
  obtain ⟨t, hc, hd, h1⟩: ∃ t, 6*c' ≤ t ∧ 4*card D ≤ t ∧ 1 ≤ t :=
    ⟨6*c'+4*card D+1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (zMod k), fun 𝒜 nR N K prodGe1 s B toExtA Φ ok hy injRingHom sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtE⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mulLtPow (by omega))
  have hXB:card X ≤ B := by exact_mod_cast hCommState.trans sd.nodes
  have inl11 := sd.inlLeCard h1
  have hσ:𝒜.σ₁ ≤ B := by
    have hz:0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast inl11.trans sd.nodes)
  have count:c'*(B+card X+𝒜.σ₁) ≤ t*B :=
    calc c'*(B+card X+𝒜.σ₁) ≤ c'*(6*B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*c'*B := by ring
      _ ≤ t*B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, elimCardEquiv, toAffinePoint_50, hpmAux, state', hStateLift⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.addStrictBd2 (by omega)) (contDiffAtE.trans hΦ)
    sd.idxBd (sd.mulBd59 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have hCardEqPow_3:card (zMod k) = 2^k := by simp
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := cardGtPerm sym' ε elimCardEquiv hpmAux
  refine ⟨X, _, ‹_›, _, toAffinePoint_50, by rwa [one_mul], ⟨Y, _, e, hCommState_2.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card57]
  push_cast
  exact mulLeLam9 state.valNonneg3 (hCardEqPow_3 ▸ hk) hCommState (by positivity) inl11 contDiffAtE hc hStateLift
end
end APF.DCB.LevelRed
end

/- P.M71802 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
namespace LatCoord
variable {D X Λ C sm23 W:Type} {z:ℕ} (π:D → Equiv.Perm X) (cl:D → Bool → Fin z → Λ) (m:D → X → ℕ)
  (st:X → Λ → Option (Option sm23)) (op:X → C → (Λ → W) → sm3)
/-- 取值为cond b (π k)⁻¹ 1 -/
def equivPerm11 (k:D) (b:Bool):Equiv.Perm X := cond b (π k)⁻¹ 1
/-- 分情形，将equivPerm11值化为o -/
lemma equivEqO (k:D) (b:Bool) (o:X):equivPerm11 π k b (valLtOne3 π k b o) = o := by cases b <;> simp [equivPerm11, valLtOne3]
/-- 分情形，将valLtOne3值化为v -/
lemma equivEqV (k:D) (b:Bool) (v:X):valLtOne3 π k b (equivPerm11 π k b v) = v := by cases b <;> simp [equivPerm11, valLtOne3]
/-- 按条件分段定义sm250 -/
def sm250 (sm23:Type) (v:X) (i:D × Bool × Fin z) (t:ℕ):Option (Option (sm23 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, equivPerm11 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
/-- 按条件分段定义sm278 -/
def sm278 (W:Type) (i:D × Bool × Fin z) (t:ℕ):(Λ ⊕ D × Bool × Fin z → W) → sm3 :=
  if i.2.2 < t then fun w => adjTop (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
/-- 按左右分支定义sm242 -/
def sm242 (v:X):Λ ⊕ D × Bool × Fin z → Option (Option (sm23 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => sm250 π sm23 v i (m i.1 (equivPerm11 π i.1 i.2.1 v))
/-- 按左右分支定义sm274 -/
def sm274 (v:X):C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → sm3 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => sm278 cl W i (m i.1 (equivPerm11 π i.1 i.2.1 v))
/-- 分类证sm242的等价判据 -/
lemma inrIff4 (v i) (t:D × X × Fin z) (b:Bool):sm242 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valLtOne3 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [sm242, sm250, equivEqO, h]⟩
  rcases i with i | i
  · simp [sm242] at h
  · simp only [sm242, sm250, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [equivEqV]⟩
/-- 用否定刻画量化式 -/
lemma smIff44 (t:D × X × Fin z) :
    (∀ b v i, sm242 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((inrIff4 ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((inrIff4 ..).1 e).1⟩
/-- 由smIff44推得smNeInr -/
lemma smNeInr (t:D × X × Fin z) :
    (∀ b, ∃! p:X × (Λ ⊕ D × Bool × Fin z), sm242 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, sm242 π m st v i ≠ some (some (.inr (t, b))) := by
  rw [smIff44]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (inrIff4 ..).2 ⟨h, rfl⟩, fun p hp => ((inrIff4 ..).1 hp).2⟩
/-- 分情形证使sm242与some相等 -/
lemma smEqInl {o:sm23} (h: ∃! p:X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p:X × (Λ ⊕ D × Bool × Fin z), sm242 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [sm242] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [sm242] using hq)
    rfl
  · simp [sm242, sm250] at hq
variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
/-- 由sum_comm推得equivLeSum -/
lemma equivLeSum: ∑ v, sgEval (fun i:D × Bool × Fin z => i.2.2 < m i.1 (equivPerm11 π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [sum30]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (equivPerm11 π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [depE3, Fin.card_filter_val_lt]; exact min_le_right ..
/-- 反证时用和式控制和 -/
lemma finsuppLeCard:sgEval (fun p:X × _ => sm242 (z := z) π m st p.1 p.2 ≠ none) +
    sgEval (fun p:X × _ => sm274 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (sgEval (st v · ≠ none)+sgEval (op v · ≠ 1))+4 * ∑ k, ∑ o, m k o := by
  have := equivLeSum (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (sgEval (st v · ≠ none)+sgEval (op v · ≠ 1)))).trans (by omega))
  simp only [sum30 (α := X), inl13, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (candLe (by simp [sm242]))
    (candLe fun j => mt fun e => ?_)) (add_le_add (candLe (by simp [sm242, sm250])) (candLe fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [sm274, Sum.elim_inl, e]
  rfl
/-- 用和式控制sgEval -/
lemma smGt26:sgEval (fun p:X × _ => ∃ t, sm242 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (equivLeSum (z := z) π m)
  simp only [sum30 (α := X), inl13]
  exact sum_le_sum fun v _ => (add_le_add ((candLe (by simp [sm242])).trans_eq valEqZero410) le_rfl).trans
    ((zero_add _).trans_le (candLe (by simp +contextual [sm242, sm250])))
variable [Fintype W] [Zero W]
omit [Fintype X] in
/-- 逐项，把求和化为有限和 -/
lemma iteratedPreimage (x:sm23 → W) (y:D × X × Fin z → W) (v:X) :
    ∑ w, adjTop (∀ i, IsSaturatedA (Sum.elim x fun t => y t.1) (sm242 π m st v i) (w i)) * ∏ c, sm274 π cl m op v c w =
      ∑ w, adjTop (∀ i, IsSaturatedA x (st v i) (w i))*(∏ c, op v c w) *
        adjTop (∀ k b (j:Fin z), j < m k (equivPerm11 π k b v) → w (cl k b j) = y (k, equivPerm11 π k b v, j)) := by
  have e1: ∀ s w, IsSaturatedA (Sum.elim x fun t:_ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturatedA x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2: ∀ i t w, IsSaturatedA (Sum.elim x fun t:_ × Bool => y t.1) (sm250 π sm23 v i t) w ↔
      w = if i.2.2 < t then y (i.1, equivPerm11 π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold sm250
    split_ifs <;> rfl
  rw [inlEqSum]
  refine sum_congr rfl fun w _ => ?_
  have e3A: ∀ (g:D × Bool × Fin z → W) (f:_ → sm3), ∑ u:_ → W, adjTop (∀ i, u i = g i)*f u = f g :=
    fun g f => by simp only [← funext_iff, sum4]
  simp only [Sum.forall, sm242, sm274, Sum.elim_inl, Sum.elim_inr, e1, e2, ← mul11, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, e3A]
  refine congrArg _ (congrArg _ ?_)
  rw [propextExactsEq (q := ∀ i:D × Bool × Fin z, i.2.2 < m i.1 (equivPerm11 π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, equivPerm11 π i.1 i.2.1 v, i.2.2)) (by simp), ← prodId]
  refine prod_congr rfl fun i _ => ?_
  unfold sm278
  split_ifs with e <;> simp [e]
omit [Fintype Λ] in
/-- 逐点求W的值 -/
lemma equivPermSm (a:X → Λ → W) :
    ∑ y:D × X × Fin z → W, (adjTop ((∀ t:D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j:Fin z), j < m k (equivPerm11 π k b v) → a v (cl k b j) = y (k, equivPerm11 π k b v, j)):sm3) =
      adjTop (∀ k o (j:Fin z), j < m k o → a (valLtOne3 π k false o) (cl k false j) = a (valLtOne3 π k true o) (cl k true j)) := by
  refine sum19 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (valLtOne3 π k b o) k b j (by rwa [equivEqO])
    rw [k, k, equivEqO, equivEqO]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [equivEqV] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]
/-- 逐项证W对积的封闭性 -/
lemma valueAux (x:sm23 → W) :
    ∑ a:X → Λ → W, (∏ v, adjTop (∀ i, IsSaturatedA x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      adjTop (∀ k o (j:Fin z), j < m k o → a (valLtOne3 π k false o) (cl k false j) = a (valLtOne3 π k true o) (cl k true j)) =
    ∑ y:D × X × Fin z → W, adjTop (∀ t, (∀ b v i, sm242 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, adjTop (∀ i, IsSaturatedA (Sum.elim x fun t => y t.1) (sm242 π m st v i) (w i)) *
        ∏ c, sm274 π cl m op v c w := by
  simp only [iteratedPreimage, smIff44, ← sum8, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← equivPermSm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => adjTop _), prodId, mul_left_comm, mul11]
end LatCoord
/-- 改写得2^I*∑k,∑o,m k o≤B -/
lemma sumLeB4 {D X:Type} [Fintype D] [Fintype X] {m:D → X → ℕ} {Ψ:ℝ} {B I:ℕ}
    (h: ∑ k, ∑ o, (m k o:ℝ)^2 ≤ Ψ) (h':card X*card D*Ψ ≤ (B/2^I)^2) :
    2^I * ∑ k, ∑ o, m k o ≤ B := by
  have k1A:((∑ p:D × X, m p.1 p.2:ℕ):ℝ) ≤ B/2^I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D:ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at k1A
  exact_mod_cast k1A
/-- 推出DecCard e (2^e) ν -/
lemma psIdl.powLeIffRightOneLtTwo {R N:Type} {ν:(R → F) → N} {m S e:ℕ} (h:psIdl m S ν) (h1:m ≤ 2^e) (h2:S ≤ 2^e) :
    DecCard e (2^e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @sm27 Val.aevalEqZero_2 _ _ _ _ c h2⟩
end
end APF.DCB.LevelRed
end

/- P.M74376 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 要求PairComm含two及load -/
structure PairComm (c d a I z:ℕ):Prop where
  two:2 ≤ z
  load: ∀ α ≤ 2^I, c^I*(α+2) ≤ z
  arity:2^I ≤ z
  index:c*I*(d*2)*z ≤ 2^(a*I)
  cells:c^(I+1)*(d*2)*(z+z^c) ≤ 2^(a*I)
  inl11:c*2^I*z ≤ 2^(a*I)
  tags:d*(d*2)*z ≤ 2^(a*I)
  last:c^I*(z+z^c)+1+d*(2*z)+z^2 ≤ 2^(a*I)
/-- 用幂律得c^I≤2^(c*I) -/
lemma powBd127 (c I:ℕ):c^I ≤ 2^(c*I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
/-- 推出PairComm c d a I (2^((c+3)*I)) -/
lemma sqrtBd {c d a I:ℕ} (hI:1 ≤ I) (ha:(c+3)*(2*c+2*d+20) ≤ a) :
    PairComm c d a I (2^((c+3)*I)) := by
  obtain ⟨z, hz⟩: ∃ z, z = 2^((c+3)*I) := ⟨_, rfl⟩
  have e:(c+3)*I = c*I+3*I := add_mul ..
  have zeroMembership_2:2^I ≤ z^1 := by rw [pow_one, hz]; exact sub7 (by omega)
  have zc:c^I ≤ z^1 := by rw [pow_one, hz]; exact (powBd127 c I).trans (sub7 (by omega))
  have z2A:2 ≤ z := le_trans (sub7 hI:2^1 ≤ _) (zeroMembership_2.trans_eq (pow_one z))
  have:Fact (2 ≤ z) := ⟨z2A⟩
  have zzA:z ≤ z^1 := (pow_one z).ge
  have existsEqNegOfNatSmul:I ≤ z^1 := Nat.lt_two_pow_self.le.trans zeroMembership_2
  have cardIdentityEqZero:d*2 ≤ z^(d+2) := castMat2 (aLePow3 _) (aLePow3 _)
  have top: ∀ {t i}, t ≤ z^i → i ≤ 2*c+2*d+20 → t ≤ 2^(a*I) := fun h h' =>
    (h.trans (powBd46 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact sub7 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨z2A, fun α hα => ?_, zeroMembership_2.trans_eq (pow_one z), top (castMat2 (castMat2 (castMat2 (aLePow3 c) existsEqNegOfNatSmul) cardIdentityEqZero) zzA) (by omega),
    top (castMat2 (castMat2 (castMat2 zc (aLePow3 c)) cardIdentityEqZero) (addLePow4 zzA le_rfl)) (by omega),
    top (castMat2 (castMat2 (aLePow3 c) zeroMembership_2) zzA) (by omega), top (castMat2 (castMat2 (aLePow3 d) cardIdentityEqZero) zzA) (by omega),
    top (addLePow4 (addLePow4 (addLePow4 (castMat2 zc (addLePow4 zzA le_rfl)) (aLePow3 1)) (castMat2 (aLePow3 d) (castMat2 (aLePow3 2) zzA))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (powBd127 c I) (le_trans ?_ (sub7 (by omega:I+2 ≤ _)))
  have:0 < 2^I := by positivity
  rw [pow_add]
  omega
/-- 选取s控制乘c^I的积 -/
lemma logBd {c f a I α y T':ℕ} (ha:c+f ≤ a) (hα:3 ≤ α) (hy:1 ≤ y) (h:α^2*y*2^(a*I) ≤ 2^T') :
    ∃ s, T' = s+f*I ∧ c^I*(2*α*y) < 2^s := by
  have h0:0 < α^2*y := by positivity
  have t1:α^2*y*2^(c*I+f*I) ≤ 2^T' :=
    (Nat.mul_le_mul_left _ (sub7 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩: ∃ s, T' = s+f*I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (powBd127 c I)
    (by positivity)
end
end APF.DCB.LevelRed
end

/- P.M66534 -/
section
namespace APF.DCB.LevelRed.LamEquiv
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
/-- 实现projectionType80实例 -/
local instance gi588x11x0:projectionType80 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
variable {J E H:Type} [Fintype J] [Fintype E] [Fintype H]
/-- 用sgEval S+h控制乘h的积 -/
lemma mulLeAdd34 (S:J → Prop) (h i:ℕ):h*sgEval (fun j => S j ∧ rkLeMinpoly S j % h = i) ≤ sgEval S+h := by
  have count: #{j | S j ∧ rkLeMinpoly S j % h = i} ≤ #(range (sgEval S/h+1)) := by
    refine card_le_card_of_injOn (rkLeMinpoly S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS:S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (cardLtFinLt hS).le))
    · obtain ⟨genSubgroupEquiv, aevalMemSubmodule⟩ := (mem_filter.1 ha).2
      obtain ⟨CoeffZero, normLeC⟩ := (mem_filter.1 hb).2
      exact iEqJ genSubgroupEquiv CoeffZero (Nat.ext_div_mod e (aevalMemSubmodule.trans normLeC.symm))
  rw [card_range, ← depE3] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)
/-- 用sum_congr推出sgEval -/
lemma sum272 (S:J → Prop) (b:J → H):sgEval S = ∑ v, sgEval fun j => S j ∧ b j = v := by
  simp only [sum17]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]
/-- 将sgEval化为和 -/
lemma add384 (p:J × Bool → Prop):sgEval p = sgEval (fun j => p (j, true))+sgEval fun j => p (j, false) := by
  simp only [sum17, Fintype.sum_prod_type_right, Fintype.sum_bool]
/-- 用和控制积 -/
private lemma cardBd201 (a b:J → H) (u:H) (i:ℕ) :
    card H*sgEval (fun j => a j = u ∧ rkLeMinpoly (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      sgEval (a · = u)+card H*card H := by
  rw [sum272 _ b, sum272 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (sgEval (fun j => a j = u ∧ b j = v)+card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (candLe ?_)).trans (mulLeAdd34 _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]
/-- 选取函数c控制积 -/
lemma cardBd97 [Nonempty H] (p:J × Bool → H): ∃ c:J → H, ∀ u w,
    card H*sgEval (fun e => p e = u ∧ c e.1 = w) ≤ sgEval (p · = u)+2*(card H*card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨rkLeMinpoly (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := cardBd201 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := cardBd201 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [add384, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega
omit [Fintype H] in
/-- 用外延性证使和与c e相等 -/
lemma cardLeN [AddCommGroup H] {r β:ℕ} {p c:E → H} (h: ∀ u w, sgEval (fun e => p e = u ∧ c e = w) ≤ r*β) :
    ∃ s:E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e+(s e).1.2 = c e := by
  let σ:E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨rkLeMinpoly (fun i => p i = p e ∧ c i = c e) e, (cardLtFinLt ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e-p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc:c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2:σ i = σ j))
  simp only [hp, hc] at hr
  exact iEqJ ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr
/-- 选取r控制乘h的积 -/
lemma vLeSum (M:ℕ) {h β:ℕ} (hh:0 < h) (hβ:0 < β) :
    ∃ r, M ≤ h*(r*β) ∧ h*(r*β) ≤ M+h*β := by
  refine ⟨M/(h*β)+1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
/-- 以乘C^2的积约束乘d的积 -/
lemma powBd360 {h r β d ld C M t:ℕ} (hC:ld*d ≤ C*β) (hr:h*(r*β) ≤ M+t) :
    d*(h*(d*(r*h*ld)^2)) ≤ C^2*(2*(h*M^2)+2*(h*t^2)) :=
  calc _ = h*(r*h*(ld*d))^2 := by ring
    _ ≤ h*(r*h*(C*β))^2 := by gcongr
    _ = C^2*(h*(h*(r*β))^2) := by ring
    _ ≤ C^2*(h*(2*(M^2+t^2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring
/-- 逐项比较两侧和式 -/
lemma condLeSum (a b:J → H): ∑ u, sgEval (fun e:J × Bool => cond e.2 a b e.1 = u)^2 ≤
    2*(∑ u, sgEval (a · = u)^2 + ∑ u, sgEval (b · = u)^2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [add384]
  exact add_sq_le
end
end APF.DCB.LevelRed.LamEquiv
end

/- P.M67856 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LamEquiv
/-- 要求存在pos满足有界条件 -/
private def LocPos2 {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] (g:G → H) (m c₀:ℕ):Prop :=
  ∀ (E:Type) [Fintype E] (loc:E → H), ∃ (pos:ℕ → E → H) (mv:ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i+1) e = pos i e+(mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i:Fin m, sgEval fun e => pos i e = u ∧ mv i e = some o)^2 ≤
      2*(1000 * ∑ u, sgEval (loc · = u)^2+c₀) ∧
    ∀ v, card H*sgEval (pos m · = v)^2 ≤ 1000 * ∑ u, sgEval (loc · = u)^2+c₀
/-- 选取g使LocPos2 g m c₀ -/
private lemma exZLoc {k a:ℕ} (hk:k ≤ a*a) :
    ∃ (g:Fin (2*4^a) → zMod k) (m c₀:ℕ), LocPos2 g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := IntCen.sumLtLtOne a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← depE3] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v
/-- 构造smFld所需见证 -/
private lemma equivGt4 {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] {g:G → H} {m c₀:ℕ}
    (hb:LocPos2 g m c₀) {C d β ld:ℕ} (hβ:0 < β) (hC:ld*d ≤ C*β) :
    smFld (fun o => Equiv.addRight (g o)) d β ld (4000+C^2*4000) := by
  obtain ⟨h, hh⟩: ∃ h, h = card H := ⟨_, rfl⟩
  have h0:0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩: ∃ t, t = 2*(h*h)+h*β := ⟨_, rfl⟩
  refine ⟨(8*m+9)+h*(t+2)+(2*c₀+C^2*(2*c₀+2*(h*t^2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := cardBd97 (pos m)
  obtain ⟨v, -, hvAux⟩ := exists_max_image univ (fun v => sgEval (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := vLeSum (sgEval (pos m · = v)+2*(h*h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := cardLeN (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (hvAux u (mem_univ _)) _).trans r₁)) h0
  have topE: ∀ p:J × Bool → Prop, sgEval p ≤ 2*card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells:h*(h*(r*β)) ≤ h*(t+2)*(card J+1) := by
    have := topE (pos m · = v)
    rw [mul_assoc h (t+2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i:Fin m, sgEval fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl hContEqFin => ?_⟩
  ·
    have:r ≤ h*(h*(r*β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J+1)]
    omega
  ·
    have: ∑ i:Fin m, sgEval (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8*m+9)*(card J+1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => topE _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J+1)] at this ⊢
    omega
  ·
    have dimA := powBd360 hC r₂
    have hQ := condLeSum a b
    have hvAux := top v
    rw [← hh]
    generalize ∑ u, sgEval (a · = u)^2 + ∑ u, sgEval (b · = u)^2 = Z at *
    have := Nat.mul_le_mul_left (C^2) (by omega:2*(h*sgEval (pos m · = v)^2)+2*(h*t^2) ≤
      4000*Z+(2*c₀+2*(h*t^2)))
    rw [mul_add _ (4000*Z)] at this
    rw [add_mul, mul_assoc (C^2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := elimEqAdd4 (start ▸ cardEqPos (𝓦 := 𝓦) g step m) inj hs cl hContEqFin
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have:(4*m+3)*(card J*2)+3*card J ≤ (8*m+9)*(card J+1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J+1)] at this ⊢
    omega
/-- 选取lam满足smFld -/
theorem equivGt:LamEquiv := by
  refine fun C => ⟨4000+C^2*4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := exZLoc hk
  exact ⟨_, equivGt4 hb hβ hC⟩
end
end APF.DCB.LevelRed
end

/- P.M00010 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
section
variable {V K:Type} [CommRing K]
/-- 用向量定义rowCoord -/
def rowCoord (row:Bool) (a b:Bool → V):Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]
/-- 环化简，把连乘化为二重积 -/
lemma prodpairs (row:Bool) (f:Fin 4 → K): ∏ v, f v = ∏ sd, ∏ b, f (condSide row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, condSide] <;> ring
/-- 由cond构造cutCoord -/
def cutCoord (row:Bool) (cut int:Bool → V):Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
/-- 分情形求cutCoord的值 -/
lemma cutapply (row sd b c:Bool) (cut int:Bool → V) :
    cutCoord row cut int (condA2 (condSide row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
/-- 双射换元核对两个和式 -/
lemma sumcoord [Fintype V] (row:Bool) (f:(Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (cutCoord row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q:(Bool → V) × (Bool → V) => cutCoord row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (condA2 (condSide row false !t) !row),
    fun sd => u (condA2 (condSide row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [cutapply]
  · ext e; cases row <;> fin_cases e <;> rfl
/-- 由sum_equiv推得sumassignments -/
lemma sumassignments {A B:Type} [Fintype V] [Fintype A] [Fintype B] (f:V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z:Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl
/-- 反证核对z条件 -/
lemma exencodingassignments {O M:Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (TwoNegPosLieSubalgebraData:O → Prop)
    (h:card {o // TwoNegPosLieSubalgebraData o} = card M): ∃ fractionMap:O → Option M, ∀ f:(O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ TwoNegPosLieSubalgebraData o → z o = 0) → ∑ z, f z = ∑ θ:M → V, f fun o => (fractionMap o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c:TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ:M → V) o => (if c:TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra hNeA
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c:TwoNegPosLieSubalgebraData o
    · simp [c]
    · simp [c, hf z hNeA o c]
/-- 反证，把连乘化为求和 -/
lemma prodsupp {C:Type} [Fintype C] [Fintype V] [Nonempty V] (Φ:C → V → K)
    (h: ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c'): ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e: ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have matLePow4: ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (matLePow4 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => matLePow4 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end
variable [Val] {D j l s:ℕ} {M:Type} [Fintype M] {row:Bool} {ψ:(Fin 4 → Fin 4 → sm6 l) → sm3}
/-- 要求存在B满足各项条件 -/
def ElimRow (D j s:ℕ) (row:Bool) (M:Type) [Fintype M] (ψ:(Fin 4 → Fin 4 → sm6 l) → sm3):Prop :=
  ∃ B:Bool → (Bool × Fin 4 ⊕ M → sm6 l) → sm3, (∀ sd, GateH D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (condSide row sd p.1) p.2) θ)
/-- 推出ElimRow D j s' row M ψ -/
lemma ElimRow.mono {s':ℕ} (h:ElimRow D j s row M ψ) (hs:s ≤ s'):ElimRow D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩
/-- 用exHt推出GateH -/
lemma ElimRow.inlGt (h:ElimRow D j s row M ψ) :
    GateH D j (card M*2^l+2*s) fun a:Fin 4 × Fin 4 → sm6 l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (condSide row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact Elim6.exHt _)
  exact ((GateH.inlMemInr side).mprA.mono (by simp)).congr fun a => h2 _
/-- 推出ElimRow D j (s+8*2^l) row M ψ -/
lemma ElimRow.row3 (h:GateH D j s fun a:Fin 4 × Fin 4 → sm6 l => ψ fun v t => a (v, t)) (hM:card M = 8) :
    ElimRow D j (s+8*2^l) row M ψ := by
  let q:Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z:Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    rowCoord row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (adjTop (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => Elim6.exHt _).mono (by omega)
    · exact (GateH.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum4]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, rowCoord, condSide]
/-- 由Option构造elim6 -/
abbrev elim6 := Option (Fin 4 ⊕ Bool × Fin 5)
/-- 由o.elim构造idealSpan -/
def idealSpan {W:Type} (θ:W) (x:Fin 4 → W) (u:Bool → Fin 5 → W):elim6 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
/-- 取二进循环中的二重和 -/
def isPullbackSpec2 (B:Fin 4 → (elim6 → sm6 l) → sm3) (x:Fin 4 → Fin 4 → sm6 l):sm3 :=
  ∑ θ, ∑ u:Fin 4 → Fin 5 → sm6 l, ∏ v, B v (idealSpan θ (x v) fun c => u (condA2 v c))
/-- 用有限和定义rowSpan -/
def rowSpan (B:Fin 4 → (elim6 → sm6 l) → sm3) (row sd:Bool) (x:Bool × Fin 4 → sm6 l)
    (z:Option (Bool × Fin 5) → sm6 l):sm3 :=
  ∑ i:Fin 5 → sm6 l, ∏ b, B (condSide row sd b)
    (idealSpan (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))
variable {B:Fin 4 → (elim6 → sm6 l) → sm3}
omit [Val] in
/-- 将isPullbackSpec2展开为求和 -/
lemma row12 (row:Bool) (x:Fin 4 → Fin 4 → sm6 l) :
    isPullbackSpec2 B x = ∑ z, ∏ sd, rowSpan B row sd (fun p => x (condSide row sd p.1) p.2) z := by
  simp only [isPullbackSpec2, sumcoord row, prodpairs row, cutapply]
  exact (sumassignments _).trans (sum_congr rfl fun z _ => sum8 fun sd (i:Fin 5 → sm6 l) =>
    ∏ b, B (condSide row sd b) (idealSpan (z none) (x (condSide row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))
omit [Fintype M] in
/-- 用opt推出GateH -/
lemma rowGt3 (hB: ∀ v, GateH D j s (B v)) (fractionMap:Option (Bool × Fin 5) → Option M) (row sd:Bool) :
    GateH D j (5*2^l+2*s) fun a:Bool × Fin 4 ⊕ M → sm6 l =>
      rowSpan B row sd (fun p => a (.inl p)) fun o => (fractionMap o).elim 0 fun m => a (.inr m) := by
  have filterLoc := fun b => (hB (condSide row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => idealSpan ((fractionMap none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (fractionMap (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact Elim6.opt _ _
      · exact Elim6.exHt _
      · by_cases e:c = row <;> simp only [idealSpan, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [Elim6.exHt _, Elim6.opt _ _])
  exact ((GateH.inlMemInr filterLoc).mprA.mono (by simp)).congr fun a => rfl
omit [Val] in
/-- 化简得z (some (t,q))=0 -/
lemma valEqZero653 {evalIff3:Fin 5 → Prop} (h0: ∀ v y, B v y ≠ 0 → ∀ q, ¬ evalIff3 q → y (some (.inr (!row, q))) = 0)
    {x z} (h:rowSpan B row false x z ≠ 0) (t:Bool) {q:Fin 5} (hq: ¬ evalIff3 q):z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [idealSpan] using this
/-- 用valEqZero653推出ElimRow -/
lemma ElimRow.evRange (hB: ∀ v, GateH D j s (B v)) (evalIff3:Fin 5 → Prop)
    (h0: ∀ v y, B v y ≠ 0 → ∀ q, ¬ evalIff3 q → y (some (.inr (!row, q))) = 0)
    (hM:card {o:Option (Bool × Fin 5) // ∀ p ∈ o, evalIff3 p.2} = card M) :
    ElimRow D j (5*2^l+2*s) row M (isPullbackSpec2 B) := by
  obtain ⟨fractionMap, hrd⟩ := exencodingassignments (V := sm6 l) (K := sm3) (M := M)
    (fun o:Option (Bool × Fin 5) => ∀ p ∈ o, evalIff3 p.2) (by convert hM)
  refine ⟨_, rowGt3 hB fractionMap row, fun x => ?_⟩
  rw [row12 row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact valEqZero653 h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)
end
end APF.DCB.LevelRed
end

/- P.M09361 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {D j l s:ℕ} {p:AMAlgD}
/-- 按左右分支定义elimInl16 -/
def elimInl16 (e:Fin (2^l) ≃ zMod l) (a:elim6 → sm6 l) :
    Fin (2^l) ⊕ addSg 4 (2^l) ⊕ Bool × addSg (4+1) (2^l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))
/-- 核验二进循环中的sm6 -/
lemma sum363 (e:Fin (2^l) ≃ zMod l) (f:(Fin (2^l) → F) → sm3) :
    ∑ θ, f θ = ∑ θ:sm6 l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
/-- 化简证明sumEquivGt -/
lemma sumEquivGt (e:Fin (2^l) ≃ zMod l) (f:(Fin 4 → addSg (4+1) (2^l) → F) → sm3) :
    ∑ u, f u = ∑ u:Fin 4 → Fin 5 → sm6 l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp
variable [Val]
/-- 选取函数A满足GateH -/
lemma inrEqElim3 (h:arHeights3 D j p 4 (2^l) s) :
    ∃ (A:Fin 5 → Fin 4 → (elim6 → sm6 l) → sm3) (G:Bool → (Fin 4 → Fin 4 → sm6 l) → sm3),
      (∀ c v, GateH D j s (A c v)) ∧ (∀ b, GateH D j s fun a:Fin 4 × Fin 4 → sm6 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q:Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, ConstSaturation D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, isPullbackSpec2 (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hAuxBnd, real41, cls, zero, triA⟩ := h
  let e:Fin (2^l) ≃ zMod l := Fintype.equivOfCardEq (by simp)
  let X:(Fin 4 → Fin 4 → sm6 l) → Fin 4 × addSg 4 (2^l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (elimInl16 e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => hAuxBnd ..⟩,
    fun b => ⟨smGt5 (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(triA _).epA (some b), real41 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => elimInl16 e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact CompH.exHt _)
  · simpa [elimInl16] using zero c v _ k b (q, e.symm i) hq
  · convert triA (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [sm252, Option.elim_none, isPullbackSpec2, sum363 e, sumEquivGt e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl
/-- 定义evalIff3 -/
def evalIff3 (hi:Bool) (q:Fin 5):Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
/-- 分情形，比较card第1个输入 -/
lemma card91 (hi:Bool) :
    card {o:Option (Bool × Fin 5) // ∀ p ∈ o, evalIff3 hi p.2} = card (Fin (elimRow hi (.inl hi))) := by
  unfold evalIff3
  cases hi
  · convert (by decide:card {o:Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [elimRow]
  · convert (by decide:card {o:Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [elimRow]
/-- 选取函数B满足GateH -/
lemma inrEqElim2 (h:arHeights3 D j p 4 (2^l) s) :
    ∃ (B:Bool → Fin 4 → (elim6 → sm6 l) → sm3) (G:Bool → (Fin 4 → Fin 4 → sm6 l) → sm3),
      (∀ hi v, GateH D j (132+40*s) (B hi v)) ∧
      (∀ b, GateH D j s fun a:Fin 4 × Fin 4 → sm6 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ evalIff3 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, ConstSaturation D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (isPullbackSpec2 (B false) x+isPullbackSpec2 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, triA⟩ := inrEqElim3 h
  refine ⟨fun hi v y => cond hi (∑ c:Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (GateH.add fun c:Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [evalIff3, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low:isPullbackSpec2 (fun v y => ∑ c:Fin 4, A c.castSucc v y) x = ∑ c:Fin 4, isPullbackSpec2 (A c.castSucc) x := by
      simp only [isPullbackSpec2]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prodsupp _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert triA x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl
/-- 选取A满足SmElim3 -/
theorem exRowSide (h:arHeights3 D j p 4 (2^l) s) :
    ∃ A:IsCptIsOpenCond (sm6 l), SmElim3 D j p A ∧ ∀ row st side, GateH D j (1000*(s+2^l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, triA⟩ := inrEqElim2 h
  have hw:0 < 2^l := by positivity
  have good := fun hi => ElimRow.evRange (hB hi) (evalIff3 hi) (zero hi) (card91 hi)
  have mvPIffEval: ∀ row st, ElimRow D j (1000*(s+2^l)) row (Fin (elimRow row st))
      (Sum.elim (fun hi => isPullbackSpec2 (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e:row = hi
      · subst e
        exact (good row).mono (by omega)
      · have:elimRow hi (.inl hi)*2^l ≤ 7*2^l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (ElimRow.row3 (good hi).inlGt (by simp [elimRow, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (ElimRow.row3 (hG b) (by simp [elimRow])).mono (by omega)
  choose A h1 h2 using mvPIffEval
  exact ⟨A, ⟨Sum.elim (fun hi => isPullbackSpec2 (B hi)) G, triA, h2⟩, h1⟩
end
end APF.DCB.LevelRed
end

/- P.M34102 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm.IntStep
variable {K:Type} [Field K] {M:FMS.{0} K} {z:M.F} {r r':ℕ}
/-- 转换数域得z.LowS r -/
theorem exComputableCase (h:IntStep z r):z.LowS r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r:ℤ):ℝ) < a by exact_mod_cast ha)
/-- 阶梯滤过中有IntStep z r -/
theorem lowLeRfl (h: ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW:z.LowS r):IntStep z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩
/-- 由单调性得IntStep z r' -/
theorem lam2 (h:IntStep z r) (le:r ≤ r'):IntStep z r' := lowLeRfl h.1 (h.exComputableCase.mono (Nat.cast_le.2 le))
/-- 把积分化为和式 -/
theorem stepEqIoc (h:IntStep z r) (χ:M.Sub Unit → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r:ℤ)) r, χ (z.step i) := by
  simpa using (suppMonomialIff.2 h).stepEqIoc one_pos χ h₀ h₁ (r := r) (by simp)
/-- 验证APF.RMA.box满足IntStep -/
theorem castBox {y:M.F} (hy:IntStep y r) (hz:IntStep z r'):IntStep (APF.RMA.box y z) (r+r') :=
  suppMonomialIff.1 (Nat.cast_add (R := ℝ) r r' ▸ (suppMonomialIff.2 hy).box one_pos (suppMonomialIff.2 hz))
end BinFm.IntStep
namespace AGG.SmSmH2
variable {A:AGG} {lam:ℕ → ℕ} {c c':ℕ} {y z:ℕ → A.M.F}
end AGG.SmSmH2
end APF
end
end
