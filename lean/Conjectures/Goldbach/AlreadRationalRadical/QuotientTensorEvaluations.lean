import Conjectures.Goldbach.AlreadRationalRadical.RecursiveTensorFamilies
import Conjectures.Goldbach.AlreadRationalRadical.TensorInfimumBounds

/-! 在置换和商结构下组织带标记张量族，比较坐标替换前后的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M41337 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {Ω P:Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G:Flat) (w:Ω → ℚ) (y:P → EuPl)
  {κ:P → Setoid Ω} {σ:Setoid Ω}
omit [Fintype Ω] in
/-- 比较mk第2个输入 -/
private theorem quotient3 {s:Setoid Ω} (h:s ≤ σ) (x:Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))
open Classical in
/-- 构造ratA所需见证 -/
private theorem quotient2 {S:Finset P} (hS:S.Nonempty) (h: ∀ u ∈ S, κ u ≤ σ) (q:P)
    (z: ∀ p, Quotient (κ p) × Quotient σ) :
    ratA S q (fun _ a => Quotient.mk σ a.out) (elimPos w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [ratA, elimPos]
  rw [← sum_const_zero (s := (univ:Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine hqEq ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotient3 (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotient3 (h o ho)]
omit [Fintype P] in
/-- 将g值化为intE y S -/
theorem int15 {S:Finset P} (hS:S.Nonempty):(G.g fun v:S => y v) = intE y S := by
  have := hS.coe_sort
  rw [G.vleftE, vleftEqInt]
/-- 逐项时用和控制polyPos -/
private theorem intIdBd4 {S:Finset P} (hS:S.Nonempty) (h: ∀ u ∈ S, κ u ≤ σ) (q:P) :
    polyPos G w y (setoid8 κ {q} σ) ≤ polyPos G w y κ+(intE y (insert q S)-intE y S)*smCard2 σ := by
  classical
  have tell := G.polyBd (elimPos w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v hvAux => by
      obtain ⟨x, hx⟩ := exExNeZeroNeZeroIteEq hz
      rw [hx u, hx v, quotient3 (h u hu), quotient3 (h v hvAux)]) q
  rw [int15 G y hS, int15 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.rkBd (RatTens.sub' (fun p (a:Quotient (setoid8 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (quotient2 w hS h q _).trans (sum_congr rfl fun x _ => hqEq (forall_congr' fun p => ?_))
  have hz:z p = Quotient.mk _ x ↔ setoid8 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp:p = q
  · rw [setoidE8 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [setoid3 κ σ (notMem_singleton.2 hp)]
    simp [hp]
/-- 用和控制polyPos -/
theorem intBd2 {S:Finset P} (hS:S.Nonempty) (h: ∀ u ∈ S, κ u ≤ σ) (N:Finset P) :
    polyPos G w y (setoid8 κ N σ) ≤ polyPos G w y κ+(intE y (N ∪ S)-intE y S)*smCard2 σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoid12]
  | insert q N _ ih =>
    have step := intIdBd4 G w y (κ := setoid8 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [setoid8, hN]) fun hu => (setoidBd3 ..).trans (h u hu)) q
    rw [setoidE15, insert_union]
    linarith
variable {Γ:Type} [Group Γ] [MulAction Γ Ω]
/-- 要求s (g•x) (g•x') -/
def TellH (Γ:Type) [Group Γ] [MulAction Γ Ω] (s:Setoid Ω):Prop := ∀ (g:Γ) x x', s x x' → s (g • x) (g • x')
/-- 要求存在g使s (g•x) x' -/
def Tell2 (Γ:Type) [Group Γ] [MulAction Γ Ω] (s:Setoid Ω):Prop := ∀ x x', ∃ g:Γ, s (g • x) x'
omit [Fintype Ω] in
/-- 验证素数泛函的TellH -/
theorem setoid11:TellH Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial
omit [Fintype Ω] in
/-- 推出TellH Γ (s⊓s') -/
theorem TellH.degLeN {s s':Setoid Ω} (h:TellH Γ s) (h':TellH Γ s'):TellH Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩
omit [Fintype Ω] [Fintype P] in
/-- 分类得TellH Γ (setoid8 κ N σ p) -/
theorem TellH.setoid8 (h: ∀ p, TellH Γ (κ p)) (hσ:TellH Γ σ) (N:Finset P) (p:P):TellH Γ (setoid8 κ N σ p) := by
  unfold SetoidHull.setoid8
  split_ifs
  exacts [(h p).degLeN hσ, h p]
omit [Fintype Ω] in
/-- 素数泛函中有Tell2 Γ s' -/
theorem Tell2.mono {s s':Setoid Ω} (h:Tell2 Γ s) (hs:s ≤ s'):Tell2 Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg
/-- 由g和a构造mulQuotient -/
abbrev TellH.mulQuotient {s:Setoid Ω} (h:TellH Γ s):MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)
/-- 由letI构造cardLeFac -/
def TellH.cardLeFac {s:Setoid Ω} (h:TellH Γ s):Γ →* Equiv.Perm (Quotient s) :=
  letI := h.mulQuotient
  MulAction.toPermHom Γ (Quotient s)
omit [Fintype Ω] in
/-- 把h.cardLeFac化为Quotient.mk -/
theorem TellH.quotientE {s:Setoid Ω} (h:TellH Γ s) (g:Γ) (x:Ω) :
    h.cardLeFac g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl
variable {w}
/-- 归纳时用polyPos控制和 -/
private theorem intLeSetoid2 (hw: ∀ (g:Γ) x, w (g • x) = w x) (h0:w ≠ 0) (hκ: ∀ p, TellH Γ (κ p))
    (hsep: ∀ x x', (∀ p, κ p x x') → x = x') (hσ:TellH Γ σ) (hσ':Tell2 Γ σ) {S:Finset P}
    (hS: ∀ p ∉ S, κ p = ⊤) {u:P} (hu:u ∈ S) (h:κ u ≤ σ) (q:P) :
    polyPos G w y κ+(intE y (insert q S)-intE y S)*smCard2 σ ≤ polyPos G w y (setoid8 κ {q} σ) := by
  classical
  let := hσ.mulQuotient
  have:MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := polyBd4 G (I := Quotient σ) (fun p => (hκ p).cardLeFac) (elimPos w fun p => Quotient.mk (κ p))
    (elimPosNeZero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [vleftEqInt, vleftEqInt, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.rkBd (elimPos6 w _ (fun p (z:Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (setoidBd3 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle:setoid8 κ {q} σ p ≤ σ := by simp [setoid8, hp]
      exact hle hx'
    · rw [quotient2 w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => hqEq Iff.rfl
  · rw [elimPos, elimPos, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact hqEq (forall_congr' fun p => by rw [← (hκ p).quotientE, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).quotientE, quotient3 h, quotient3 h]
    rfl
/-- 用polyPos控制和 -/
theorem intLeSetoid (hw: ∀ (g:Γ) x, w (g • x) = w x) (h0:w ≠ 0) (hκ: ∀ p, TellH Γ (κ p))
    (hsep: ∀ x x', (∀ p, κ p x x') → x = x') (hσ:TellH Γ σ) (hσ':Tell2 Γ σ) {S:Finset P}
    (hS: ∀ p ∉ S, κ p = ⊤) {u:P} (hu:u ∈ S) (h:κ u ≤ σ) (N:Finset P) :
    polyPos G w y κ+(intE y (N ∪ S)-intE y S)*smCard2 σ ≤ polyPos G w y (setoid8 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoid12]
  | insert q N _ ih =>
    have step := intLeSetoid2 G y (κ := setoid8 κ N σ) hw h0 (TellH.setoid8 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => setoidBd3 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [setoid8, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((setoidBd3 ..).trans h) q
    rw [setoidE15, insert_union]
    linarith
end APF.FlatR.SetoidHull
end
end

/- P.M03961 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {Ω V A C Γ:Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]
/-- 选取ρ控制σ -/
theorem univIff [Nonempty Ω] {σ σ':Setoid Ω} (hσ:TellH Γ σ) (hσ':TellH Γ σ') (ht:Tell2 Γ σ')
    (h:σ ≤ σ'): ∃ ρ:Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ smCard2 ρ+smCard2 σ' ≤ smCard2 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π:Quotient σ → Quotient σ' := Quotient.map id h
  have hπ: ∀ g a, π (hσ.cardLeFac g a) = hσ'.cardLeFac g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have homMove: ∀ b:Quotient σ', ∃ g, hσ'.cardLeFac g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using homMove
  let Fib := {a:Quotient σ // π a = Quotient.mk σ' x₀}
  let r:Quotient σ → Fib := fun a => ⟨hσ.cardLeFac (g (π a)) a, by rw [hπ, hg]⟩
  let back:Quotient σ' × Fib → Quotient σ := fun p => hσ.cardLeFac (g p.1)⁻¹ p.2
  have hback: ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj:Function.Injective back := fun p p' hp => by
    have h1:p.1 = p'.1 := by rw [← hback p, hp, hback]
    refine Prod.ext h1 (Subtype.ext ((hσ.cardLeFac (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1:π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos: ∀ s:Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have:Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [smCard2, smCard2, smCard2, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])
omit [Fintype Ω] in
/-- 改写证smCard2为零 -/
theorem setoidEqZero [Nonempty Ω]:smCard2 (⊤ : Setoid Ω) = 0 := by
  have:Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have:Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [smCard2, Nat.card_unique, Nat.cast_one, Real.log_one]
open Pointwise in
/-- 证明intE保持加法 -/
theorem int18 (y:V → EuPl) (k:A → EuPl) {D:Finset V} {M:Finset A} (hD:D.Nonempty) (hM:M.Nonempty) :
    intE (fun p:V × A => y p.1+k p.2) (D ×ˢ M) = intE y D+intE k M := by
  rw [intE, intE, intE, ← add94 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]
variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
/-- 逐分支定义dAt -/
def dAt (s:V → Setoid Ω) (B:Finset V) (σ:Setoid Ω):V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤
variable (G:Flat) (w:Ω → ℚ) (y:V → EuPl) (k:A ⊕ C → EuPl) {s:V → Setoid Ω} {B:Finset V}
omit [DecidableEq A] [DecidableEq C] in
/-- 推出Vleft (k∘.inl)≤Vleft k -/
theorem vleftBd9:Vleft (k ∘ .inl) ≤ Vleft k :=
  vleftBd _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩
/-- 用外延性估计和的上界 -/
private theorem dAtBd2 [Nonempty Ω] [Nonempty A] {u:V} (hu:u ∈ B) {σ':Setoid Ω} (hs:TellH Γ (s u))
    (hσ':TellH Γ σ') (ht:Tell2 Γ σ') (h:s u ≤ σ') (hnext: ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    polyPos G w (fun p => y p.1+k p.2) (dAt s B (s u))+(Vleft k-Vleft (k ∘ .inl))*smCard2 σ' ≤
      polyPos G w (fun p => y p.1+k p.2) (dAt s B σ')+(Vleft k-Vleft (k ∘ .inl))*smCard2 (s u) := by
  classical
  obtain ⟨ρ, hρ, hLamBd4, hCStrictBd2⟩ := univIff hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD:D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let toLexE:Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have elimPos:toLexE.Nonempty := univ_nonempty.map
  have tell := intBd2 G w (fun p => y p.1+k p.2) (κ := dAt s B σ') (σ := ρ) (hD.product elimPos)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol:intE k toLexE = Vleft (k ∘ .inl) := by
      rw [vleftEqRange, intE, Set.range_comp]
      simp [toLexE]
    have hIntEqVleft:intE k univ = Vleft k := by rw [vleftEqRange, intE, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), int18 y k hD elimPos,
      int18 y k hD (elimPos.mono (subset_univ _)), hvol, hIntEqVleft] at tell
    have:Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have loc2 := inrLe G w (fun p => y p.1+k p.2) (κ := setoid8 (dAt s B σ') (D ×ˢ univ) ρ)
      (κ' := dAt s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left hCStrictBd2 (sub_nonneg.2 (vleftBd9 k))]
    rintro ⟨v, a | c⟩
    · exact setoidBd3 ..
    by_cases hvAux:v ∈ B
    · by_cases hvu:s v ≤ s u
      · rw [setoidE8 _ _ (by simp [D, hvAux, hvu])]
        simp only [dAt, hvAux, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact hLamBd4
      · refine (setoidBd3 ..).trans ?_
        simp only [dAt, hvAux, ite_true, sup_eq_left.2 ((hnext v hvAux).resolve_left hvu)]
        exact le_sup_left
    · simp [dAt, hvAux]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ
/-- 用和控制polyPos -/
theorem dAtBd [Nonempty Ω] [Nonempty A] (hs: ∀ v, TellH Γ (s v)) (ht: ∀ v ∈ B, Tell2 Γ (s v)) (ξ:V → ℝ)
    (hξ: ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u:V} (hu:u ∈ B) :
    polyPos G w (fun p => y p.1+k p.2) (dAt s B (s u)) ≤
      polyPos G w (fun p => y p.1+k p.2) (dAt s B ⊤)+(Vleft k-Vleft (k ∘ .inl))*smCard2 (s u) := by
  classical
  induction hn: #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | hNeA
  · have step := dAtBd2 G w y k hu (hs u) setoid11 ((ht u hu).mono le_top) le_top
      fun v hvAux => .inl (by simpa using filter_eq_empty_iff.1 h0 hvAux)
    rwa [setoidEqZero, mul_zero, add_zero] at step
  · obtain ⟨u', hu', hminAux⟩ := exists_min_image _ ξ hNeA
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu':s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := dAtBd2 G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v hvAux =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v hvAux (hminAux v (mem_filter.2 ⟨hvAux, h⟩))
    have hlt: #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]
end APF.FlatR.SetoidHull
end
end

/- P.M46651 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
/-- 取满足T x≠0的子型 -/
abbrev ElimH (T:(∀ v, X v) → ℚ):Type := {x // T x ≠ 0}
/-- 取evalE2为T x.1 -/
def evalE2 (T:(∀ v, X v) → ℚ) (x:ElimH T):ℚ := T x.1
/-- 将x.1 v代入Setoid.ker -/
def setoidA (T:(∀ v, X v) → ℚ) (v:V):Setoid (ElimH T) := Setoid.ker fun x => x.1 v
variable {T:(∀ v, X v) → ℚ}
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 素数泛函中ElimH T非空 -/
theorem elimH6 (hT:T ≠ 0):Nonempty (ElimH T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 素数泛函中evalE2 T非零 -/
theorem evalIdNeZero (hT:T ≠ 0):evalE2 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 逐点得x=x' -/
theorem xE59 {x x':ElimH T} (h: ∀ v, setoidA T v x x'):x = x' := Subtype.ext (funext h)
/-- 逐点核对elimPos的等式 -/
private theorem elimPosE {P:Type} [Fintype P] (π:P → V) :
    (elimPos (evalE2 T) fun p x => x.1 (π p)) = elimPos T fun p x => x (π p) := by
  classical
  funext z
  rw [elimPos, elimPos, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl
variable (G:Flat)
/-- 逐点，把G.val化为polyPos -/
theorem polyEqEval [Nonempty V] (y:V → EuPl):G.val (labT T y) = polyPos G (evalE2 T) y (setoidA T) := by
  have h:(elimPos T fun v x => x v) = T := funext fun z => by
    rw [elimPos, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← elimPosE fun v => v, polyEqSetoid]
  rfl
/-- 逐项，把G.val化为polyPos -/
theorem polyEqEval2 [Nonempty V] {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] (y:V × A → EuPl) :
    G.val (labT (sa23 T A) y) = polyPos G (evalE2 T) y fun p => setoidA T p.1 := by
  have h:sa23 T A = elimPos T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => hqEq Iff.rfl
  rw [h, ← elimPosE Prod.fst, polyEqSetoid]
  rfl
section chain
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ}
  {ξ:E → ℝ} {Y:ℝ} {Γ:Type} [Group Γ] {ρ: ∀ v, Γ →* Equiv.Perm (X v)}
/-- 推出log26 T v=smCard2 (setoidA T v) -/
theorem logEqCard (T:(∀ v, X v) → ℚ) (v:Bool ⊕ E):log26 T v = smCard2 (setoidA T v) := by
  classical
  rw [log26, smCard2, setoidA, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)
/-- 由x和x构造mulElim -/
abbrev mulElim (h:EquivChain T ξ Y Γ ρ):MulAction Γ (ElimH T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g*g') _ = _; rw [map_mul]; rfl)
omit [Fintype E] [DecidableEq E] [(v : Bool ⊕ E) → Fintype (X v)] in
/-- 比较setoidA第2参数的影响 -/
theorem setoidBd5 (h:EquivChain T ξ Y Γ ρ) (e:E):setoidA T (.inl false) ≤ setoidA T (.inr e) :=
  fun x x' hx => h.zXY x.1 x'.1 x.2 x'.2 hx e
omit [Fintype E] [DecidableEq E] [(v : Bool ⊕ E) → Fintype (X v)] in
/-- 比较setoidA在.inr e和.inr e'处 -/
theorem setoidBd4 (h:EquivChain T ξ Y Γ ρ) {e e':E} (he:ξ e ≤ ξ e'):setoidA T (.inr e) ≤ setoidA T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx
omit [Fintype E] [DecidableEq E] [(v : Bool ⊕ E) → Fintype (X v)] in
/-- 验证素数泛函的letI -/
theorem letI4 (h:EquivChain T ξ Y Γ ρ) (g:Γ) (x:ElimH T) :
    letI := mulElim h; evalE2 T (g • x) = evalE2 T x := h.inv g x.1
omit [Fintype E] [DecidableEq E] [(v : Bool ⊕ E) → Fintype (X v)] in
/-- 由同余性验证letI -/
theorem letI14 (h:EquivChain T ξ Y Γ ρ) (v:Bool ⊕ E):letI := mulElim h; TellH Γ (setoidA T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx
omit [Fintype E] [DecidableEq E] [(v : Bool ⊕ E) → Fintype (X v)] in
/-- 由单调性验证letI -/
theorem letI16 (h:EquivChain T ξ Y Γ ρ) (v:Bool ⊕ E):letI := mulElim h; Tell2 Γ (setoidA T v) := by
  let := mulElim h
  have end': ∀ s, Tell2 Γ (setoidA T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (setoidBd5 h e)]
end chain
end APF.FlatR.SetoidHull
end
end

/- P.M77489 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ}
  {ξ:E → ℝ} {Y:ℝ} {Γ:Type} [Group Γ] {ρ: ∀ v, Γ →* Equiv.Perm (X v)}
/-- 用上确界定义valBd32 -/
private def valBd32 (T:(∀ v, X v) → ℚ) (ξ:E → ℝ) (s:ℝ):ℝ := ⨆ e, if s ≤ ξ e then log26 T (.inr e) else 0
/-- 素数泛函中有0≤log26 T v -/
theorem logNonneg9 (T:(∀ v, X v) → ℚ) (v:Bool ⊕ E):0 ≤ log26 T v := Real.log_natCast_nonneg _
/-- 分类得0≤valBd32 T ξ s -/
private theorem valNonneg (s:ℝ):0 ≤ valBd32 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [logNonneg9 T _, le_rfl]
/-- 反证证valBd32 T ξ反单调 -/
private theorem antitoneValBd:Antitone (valBd32 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, logNonneg9 T _, le_rfl]
/-- 用valBd32控制log26 -/
private theorem logLeBd {s:ℝ} {e:E} (h:s ≤ ξ e):log26 T (.inr e) ≤ valBd32 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then log26 T (.inr e) else 0)
    (Finite.bddAbove_range _) e)
/-- 用积分控制和 -/
private theorem valBdBd10 {m:ℝ} {e:E} (h:m ≤ ξ e) :
    (∫ s in (0:ℝ)..m, valBd32 T ξ s)+(ξ e-m)*log26 T (.inr e) ≤ ∫ s in (0:ℝ)..ξ e, valBd32 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (antitoneValBd (T := T) (ξ := ξ)).intervalIntegrable fun s hs => logLeBd hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) antitoneValBd.intervalIntegrable
    antitoneValBd.intervalIntegrable]
  linarith
/-- 用ioiLog T ξ控制积分 -/
private theorem valLeLog (hξ: ∀ e, ξ e ≤ Y) {m:ℝ} (h0:0 ≤ m) (hm:m ≤ Y) :
    (∫ s in (0:ℝ)..m, valBd32 T ξ s)/2 ≤ ioiLog T ξ := by
  have h1: ∫ s in Set.Ioi (0:ℝ), valBd32 T ξ s = ∫ s in (0:ℝ)..Y, valBd32 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs':Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [valBd32, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2:0 ≤ ∫ s in m..Y, valBd32 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => valNonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) antitoneValBd.intervalIntegrable
    antitoneValBd.intervalIntegrable] at h1
  have h3:ioiLog T ξ = (∫ s in Set.Ioi (0:ℝ), valBd32 T ξ s)/2 := rfl
  linarith
/-- 将Vleft化为商 -/
theorem vleftEqPow2 {L:ℝ} (hL:0 ≤ L) (m:ℝ) :
    Vleft ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L^2+m^2))/2 := by
  rw [vleftEqDist2]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    (add_assoc)]
/-- 分类证EuPl属于convexHull -/
private theorem convexHullMem {L m m':ℝ} (h0:0 ≤ m) (h:m ≤ m') :
    (!₂[m, 0]:EuPl) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0]:EuPl)]) := by
  have e:(!₂[m, 0]:EuPl) = (m/m') • !₂[m', 0] := by
    have:m/m'*m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0:Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2:Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩
/-- 逐分支定义setoidElim -/
private def setoidElim (T:(∀ v, X v) → ℚ) (D:Finset E):Bool ⊕ E → Setoid (ElimH T)
  | .inl false => setoidA T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then setoidA T (.inr e) else ⊤
/-- 分情形时用积控制polyPos -/
private theorem evalLeLog2 (G:Flat) {L:ℝ} (hL:0 ≤ L) :
    polyPos G (evalE2 T) (inlInr23 ξ L) (setoidElim T ∅) ≤ log26 T (.inl false)*L := by
  let κ:Bool ⊕ E → Setoid (ElimH T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := valNonpos9 G (evalE2 T) (inlInr23 ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := intBd2 G (evalE2 T) (inlInr23 ξ L) (κ := κ) (σ := setoidA T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have loc2 := inrLe G (evalE2 T) (inlInr23 ξ L) (κ := setoid8 κ {.inl false} (setoidA T (.inl false)))
    (κ' := setoidElim T ∅) (by rintro ((_ | _) | e) <;> simp [setoid8, κ, setoidElim])
  have h1:intE (inlInr23 ξ L) ({.inl false} ∪ {.inl true}) ≤ Vleft ![0, !₂[0, L], !₂[0, 0]] :=
    intLeVleft fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2:0 ≤ intE (inlInr23 ξ L) {.inl true} := vleftEqInt _ _ ▸ vleftNonneg _
  rw [vleftEqPow2 hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← logEqCard] at tell
  nlinarith [logNonneg9 T (.inl false)]
/-- 分类时用和控制polyPos -/
private theorem evalIdBd4 (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L:ℝ} (hL:0 ≤ L) (D:Finset E) (e:E)
    {u:Bool ⊕ E} {m:ℝ} (hu:inlInr23 ξ L u = !₂[m, 0]) (h0:0 ≤ m) (hm:m ≤ ξ e)
    (hInrBd:setoidElim T D u ≤ setoidA T (.inr e)) :
    polyPos G (evalE2 T) (inlInr23 ξ L) (setoidElim T (insert e D)) ≤ polyPos G (evalE2 T) (inlInr23 ξ L) (setoidElim T D) +
      ((ξ e-m)+(√(L^2+ξ e^2) - √(L^2+m^2)))/2*log26 T (.inr e) := by
  have tell := intBd2 G (evalE2 T) (inlInr23 ξ L) (κ := setoidElim T D) (σ := setoidA T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [setoidBd5 h e, bot_le, hInrBd]) {.inr e}
  have loc2 := inrLe G (evalE2 T) (inlInr23 ξ L) (κ := setoid8 (setoidElim T D) {.inr e} (setoidA T (.inr e)))
    (κ' := setoidElim T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [setoid8, setoidElim]
      · simp [setoid8, setoidElim]
      · by_cases he:e' = e <;> simp [setoid8, setoidElim, he]
  have h1:intE (inlInr23 ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ Vleft ![0, !₂[0, L], !₂[ξ e, 0]] :=
    intLeVleft fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ convexHullMem h0 hm]
  have h2:Vleft ![0, !₂[0, L], !₂[m, 0]] ≤ intE (inlInr23 ξ L) {.inl false, .inl true, u} :=
    vleftLeInt fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [vleftEqPow2 hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [vleftEqPow2 hL, abs_of_nonneg h0] at h2
  rw [← logEqCard] at tell
  nlinarith [logNonneg9 T (.inr e)]
/-- 比较log26第2参数的影响 -/
theorem logBd497 (h:EquivChain T ξ Y Γ ρ) (e:E):log26 T (.inr e) ≤ log26 T (.inl false) := by
  rw [logEqCard, logEqCard]
  exact smBd (setoidBd5 h e)
/-- 选取u满足有界条件 -/
private theorem mLeSetoid (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L:ℝ} (hL:0 ≤ L) (D:Finset E) :
    ∃ (u:Bool ⊕ E) (m:ℝ), inlInr23 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ setoidElim T D u ≤ setoidA T (.inr e)) ∧
      polyPos G (evalE2 T) (inlInr23 ξ L) (setoidElim T D) ≤
        log26 T (.inl false)*(L + √(L^2+m^2))/2+(∫ s in (0:ℝ)..m, valBd32 T ξ s)/2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.valueNonneg_42,
      fun e _ => ⟨(h.range e).1, setoidBd5 h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [evalLeLog2 (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, hInrBd⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' heAux => ?_, ?_⟩
    · have hee' := heAux e (mem_insert_self ..)
      exact ⟨hee', by simpa [setoidElim] using setoidBd4 h hee'⟩
    · have hs: √(L^2+m^2) ≤ √(L^2+ξ e^2) := by gcongr
      nlinarith [evalIdBd4 h G hL D e hu h0 hm hInrBd, valBdBd10 (T := T) hm,
        mul_le_mul_of_nonneg_left (logBd497 h e) (sub_nonneg.2 hs)]
/-- 用和控制G.val -/
theorem polyLeLog4 (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L:ℝ} (hL:0 < L) :
    G.val (labT T (inlInr23 ξ L)) ≤
      L*log26 T (.inl false)+ioiLog T ξ+log26 T (.inl false)*Y^2/(4*L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := mLeSetoid h G hL.le univ
  have loc2 := inrLe G (evalE2 T) (inlInr23 ξ L) (κ := setoidElim T univ) (κ' := setoidA T)
    (by rintro ((_ | _) | e) <;> simp [setoidElim])
  have hs: √(L^2+m^2) ≤ L+Y^2/(2*L) := (powBd105 hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (logNonneg9 T (.inl false))
  have e:log26 T (.inl false)*Y^2/(4*L) = log26 T (.inl false)*(Y^2/(2*L))/2 := by ring
  rw [polyEqEval, e]
  linarith [valLeLog (T := T) (fun e => (h.range e).2) h0 hY]
end APF.FlatR.SetoidHull
end
end

/- P.M31302 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ}
  {ξ:E → ℝ} {Y:ℝ} {Γ:Type} [Group Γ] {ρ: ∀ v, Γ →* Equiv.Perm (X v)}
  {A:Type} [Fintype A] [DecidableEq A] {k:A → EuPl} {q:A} {ϖ L:ℝ}
/-- 要求BoxStart含box及左分量 -/
structure BoxStart (k:A → EuPl) (q:A) (ϖ:ℝ):Prop where
  box: ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left: ∃ a, k a 0 = -ϖ
  right:k q 0 = 0
omit [Fintype A] [DecidableEq A] in
/-- 线性组合得0≤ϖ -/
theorem BoxStart.valNonneg3 (h:BoxStart k q ϖ):0 ≤ ϖ := by linarith [(h.box q).1, h.right]
/-- 按左右分支定义hat -/
private def hat (k:A → EuPl) (ϖ:ℝ):A ⊕ Fin 2 → EuPl := Sum.elim k ![!₂[-ϖ, 0], 0]
omit [DecidableEq A] in
/-- 核对差与ϖ/2-range18 k相等 -/
private theorem vleftEqRange3 (h:BoxStart k q ϖ):Vleft (hat k ϖ)-Vleft k = ϖ/2-range18 k := by
  have h1 := vleftEqRange2 k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0:(!₂[0, 0]:EuPl) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← rangeEqVleft]
  ring
/-- 用和定义surjIffVal -/
private def surjIffVal (ξ:E → ℝ) (L:ℝ) (k:A → EuPl) (ϖ:ℝ) (p:(Bool ⊕ E) × (A ⊕ Fin 2)):EuPl :=
  inlInr23 ξ L p.1+hat k ϖ p.2
/-- 逐分支定义limNe -/
private def limNe (q:A):Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)
omit [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
/-- 分情形得(limNe q v).1=v -/
private theorem vE36 (v:Bool ⊕ E):(limNe q v).1 = v := by rcases v with (_ | _) | e <;> rfl
omit [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
/-- 分类，把surjIffVal化为inlInr23 -/
private theorem add465 (h:BoxStart k q ϖ) (v:Bool ⊕ E) :
    surjIffVal ξ L k ϖ (limNe q v) = inlInr23 ξ (L+k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [surjIffVal, limNe, hat, inlInr23, h.right]
  · exact add_zero _
omit [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
/-- 核验素数泛函中的surjIffVal -/
private theorem inl63:surjIffVal ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _
/-- 反证时用和控制polyPos -/
private theorem evalLePoly (h:EquivChain T ξ Y Γ ρ) (G:Flat) (hk:BoxStart k q ϖ) :
    polyPos G (evalE2 T) (surjIffVal ξ L k ϖ) (dAt (setoidA T) {.inl true}ᶜ (setoidA T (.inl false))) ≤
      G.val (labT (sa23 T A) fun p => inlInr23 ξ L p.1+k p.2)+(ϖ/2-range18 k)*log26 T (.inl false) := by
  let := mulElim h
  have := elimH6 h.ne
  have:Nonempty A := ⟨q⟩
  have chain := dAtBd (Γ := Γ) G (evalE2 T) (inlInr23 ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (letI14 h)
    (fun v _ => letI16 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start:polyPos G (evalE2 T) (surjIffVal ξ L k ϖ) (dAt (setoidA T) {.inl true}ᶜ ⊤) ≤
        polyPos G (evalE2 T) (fun p:(Bool ⊕ E) × A => inlInr23 ξ L p.1+k p.2) fun p => setoidA T p.1 := by
      refine polyImpLe G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [dAt])]
    rw [polyEqEval2, ← vleftEqRange3 hk, logEqCard]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) hvAux ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hvAux)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, setoidBd5 h e', absurd ((h.range e).1.trans hle) (by norm_num), setoidBd4 h hle]
omit [Fintype A] in
/-- 用差控制ϖ/2 -/
private theorem intBd5 (hξ: ∀ e, 0 ≤ ξ e) (hk:BoxStart k q ϖ) (hL:0 ≤ L) :
    ϖ/2 ≤ intE (surjIffVal ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (limNe q)) -
      intE (surjIffVal ξ L k ϖ) (univ.image (limNe q)) := by
  have hH:0 ≤ L+k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := vleft5 (inlInr23 ξ (L+k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [inlInr23, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.valNonneg3])
  have h1:intE (surjIffVal ξ L k ϖ) (univ.image (limNe q)) ≤ Vleft (inlInr23 ξ (L+k q 1)) := intLeVleft fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (add465 hk v).symm⟩
  have h2:Vleft (fun o:Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (inlInr23 ξ (L+k q 1))) ≤
      intE (surjIffVal ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (limNe q)) := vleftLeInt fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, inl63⟩, ⟨limNe q v, by simp, add465 hk v⟩]
  have h3:L+k q 1 ≤ √((L+k q 1)^2+(-ϖ)^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [vleftEqPow2 hH, abs_neg, abs_of_nonneg hk.valNonneg3] at edge
  linarith
/-- 用外延性估计差的上界 -/
private theorem rangeLeInt (hξ: ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY:0 ≤ Y) (hk:BoxStart k q ϖ) (hL:0 < L) :
    range19 k-k q 1-Vleft k*(Y/L)^2-Vleft k*(ϖ/L) ≤
      intE (surjIffVal ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (limNe q))) -
        intE (surjIffVal ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (limNe q)) := by
  have:Nonempty A := ⟨q⟩
  have logDiscr_22:L ≤ L+k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base:Bool ⊕ E → EuPl := Function.update (inlInr23 ξ (L+k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.valNonneg3
  have hAevalIffEval: ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := vleftBd4 base (fun a => k a + -k q) (δ := Vleft k) (hL.trans_le logDiscr_22) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, inlInr23, hϖ, hY, hξ, hAevalIffEval, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, vleftEqRange]
      exact distBd47 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1:intE (surjIffVal ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (limNe q)) ≤
      Vleft fun o:Option (Bool ⊕ E) => o.elim !₂[0, L+k q 1] base := intLeVleft fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, inl63]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [add465 hk]
      by_cases hvAux:v = .inl true
      exacts [⟨none, by rw [hvAux]; rfl⟩, ⟨some v, Function.update_of_ne hvAux ..⟩]
  have h2:Vleft (Sum.elim base fun a => !₂[0, L+k q 1]+(k a + -k q)) ≤
      intE (surjIffVal ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (limNe q))) := vleftLeInt fun i => by
    rcases i with v | a
    · by_cases hvAux:v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [inl63, hvAux]; simp [base]⟩
      · exact ⟨limNe q v, by simp, (add465 hk v).trans (Function.update_of_ne hvAux ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [surjIffVal, hat, inlInr23, hk.right]
      ring
  have hV := vleftNonneg k
  have hH := hL.trans_le logDiscr_22
  have e1:Vleft k*(Y/(L+k q 1))^2 ≤ Vleft k*(Y/L)^2 := by gcongr
  have e2:Vleft k*(ϖ/(L+k q 1)) ≤ Vleft k*(ϖ/L) := by gcongr
  rw [range64, PiLp.neg_apply] at top
  linarith
/-- 分类时用polyPos控制和 -/
private theorem polyLeEval (h:EquivChain T ξ Y Γ ρ) (G:Flat) (hk:BoxStart k q ϖ) (hL:0 < L) :
    G.val (labT T (inlInr23 ξ (L+k q 1)))+ϖ/2*log26 T (.inl false) +
        (range19 k-k q 1-Vleft k*(Y/L)^2-Vleft k*(ϖ/L))*log26 T (.inl true) ≤
      polyPos G (evalE2 T) (surjIffVal ξ L k ϖ) (dAt (setoidA T) {.inl true}ᶜ (setoidA T (.inl false))) := by
  let := mulElim h
  let S:Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (limNe q)
  have hS: ∀ v, limNe q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ:(Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (ElimH T) := fun p => if p ∈ S then setoidA T p.1 else ⊤
  have hκ: ∀ v, κ (limNe q v) = setoidA T v := fun v => (ite_eq_left (hS v)).trans (by rw [vE36])
  have hinv: ∀ p, TellH Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [letI14 h _, setoid11]
  have hsep: ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => xE59 fun v => hκ v ▸ hx (limNe q v)
  have start:polyPos G (evalE2 T) (inlInr23 ξ (L+k q 1)) (setoidA T) ≤ polyPos G (evalE2 T) (surjIffVal ξ L k ϖ) κ :=
    polyImpLe G _ fun v => .inr ⟨limNe q v, add465 hk v, (hκ v).le⟩
  have corner := intLeSetoid G (surjIffVal ξ L k ϖ) (letI4 h) (evalIdNeZero h.ne) hinv hsep
    (letI14 h (.inl false)) (letI16 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := setoid8 κ {(.inl false, .inr 0)} (setoidA T (.inl false))
  have top := intLeSetoid G (surjIffVal ξ L k ϖ) (κ := κ') (letI4 h) (evalIdNeZero h.ne)
    (TellH.setoid8 hinv (letI14 h _) _) (fun x x' hx => hsep x x' fun p => setoidBd3 κ _ _ p (hx p))
    (letI14 h (.inl true)) (letI16 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (setoid3 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((setoidBd3 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := inrLe G (evalE2 T) (surjIffVal ξ L k ϖ) (κ := dAt (setoidA T) {.inl true}ᶜ (setoidA T (.inl false)))
    (κ' := setoid8 κ' (univ.image fun a => (.inl true, .inl a)) (setoidA T (.inl true))) fun p => by
      refine sLeSetoid (sLeSetoid ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp:p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [dAt, limNe, setoidBd5 h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, dAt]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← logEqCard] at corner top
  rw [polyEqEval]
  linarith [mul_le_mul_of_nonneg_right (intBd5 (fun e => (h.range e).1) hk hL.le) (logNonneg9 T (.inl false)),
    mul_le_mul_of_nonneg_right (rangeLeInt h.range h.valueNonneg_42 hk hL) (logNonneg9 T (.inl true))]
/-- 用G.val控制和 -/
theorem polyBd8 (h:EquivChain T ξ Y Γ ρ) (G:Flat) (hk:BoxStart k q ϖ) (hL:0 < L) :
    G.val (labT T (inlInr23 ξ (L+k q 1)))+range18 k*log26 T (.inl false) +
        (range19 k-k q 1-Vleft k*(Y/L)^2-Vleft k*(ϖ/L))*log26 T (.inl true) ≤
      G.val (labT (sa23 T A) fun p => inlInr23 ξ L p.1+k p.2) := by
  linarith [evalLePoly (L := L) h G hk, polyLeEval h G hk hL]
end APF.FlatR.SetoidHull
end
end

/- P.M88801 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
/-- 逐点得PolyVleft G T y c -/
theorem startPoly {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G:Flat} {T:(∀ v, X v) → ℚ} {y:V → EuPl} {c C:ℝ} (hC:0 ≤ C)
    (h: ∀ (A:Type) [Fintype A] [DecidableEq A] [Nonempty A] (k:A → EuPl),
      G.val (labT T y)+c*Vleft k-C*Vleft k^2 ≤ G.val (labT (sa23 T A) fun p => y p.1+k p.2)) :
    PolyVleft G T y c := by
  intro A _ _ _ k
  have start:G.val (labT (sa23 T A) fun p => y p.1) ≤ G.val (labT T y) := by
    rw [polyEqEval2, polyEqEval]
    exact polyImpLe G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key: ∀ τ:ℝ, 0 < τ → τ ≤ 1 → G.val (labT T y)+c*Vleft k ≤
      G.val (labT (sa23 T A) fun p => y p.1+k p.2)+τ*(C*Vleft k^2) := fun τ h0 h1 => by
    have conv := (G.polyGt (sa23 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1+k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e:((1-τ) • fun p:V × A => y p.1)+(τ • fun p:V × A => y p.1+k p.2) =
        fun p => y p.1+τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [vleft4 k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos:0 < C*Vleft k^2+1 := by positivity
  refine (key (min 1 (ε/(C*Vleft k^2+1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε/(C*Vleft k^2+1)))
  linarith [lt_min one_pos (div_pos hε hpos)]
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ}
  {ξ:E → ℝ} {Y:ℝ} {Γ:Type} [Group Γ] {ρ: ∀ v, Γ →* Equiv.Perm (X v)}
/-- 用和控制G.val -/
theorem polyLeLog3 (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L:ℝ} (hL:1 ≤ L) :
    G.val (labT T (inlInr23 ξ L)) ≤ (L-1)*log26 T (.inl true)+log26 T (.inl false)+ioiLog T ξ +
      log26 T (.inl false)*Y^2/4 := by
  classical
  have move := G.move T (inlInr23 ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e:Function.update (inlInr23 ξ 1) (.inl true) !₂[0, L] = inlInr23 ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [inlInr23]
  have hd:dist (inlInr23 ξ 1 (.inl true)) !₂[0, L] = L-1 := by
    simp [inlInr23, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.d_eq_dist, hd] at move
  have hinAux := polyLeLog4 h G one_pos
  unfold log26 at hinAux ⊢
  linarith
/-- 分类时用和控制积 -/
private theorem polyBd35 (G:Flat) {L η:ℝ} (hL:0 < L) (hη:0 ≤ η) :
    (L/2+η)*G.val (labT T (inlInr23 ξ L)) ≤
      η*G.val (labT T (inlInr23 ξ (L/2)))+L/2*G.val (labT T (inlInr23 ξ (L+η))) := by
  have hs:0 < L/2+η := by positivity
  have conv := (G.polyGt T).2 (Set.mem_univ (inlInr23 ξ (L/2))) (Set.mem_univ (inlInr23 ξ (L+η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e:(η/(L/2+η)) • inlInr23 ξ (L/2)+(L/2/(L/2+η)) • inlInr23 ξ (L+η) =
      inlInr23 ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [inlInr23] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith
section sum
variable (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L D δ Q:ℝ} (hL:2 ≤ L)
  (inl59:log26 T (.inl false) ≤ log26 T (.inl true)+δ) (hQ: ∀ s, log26 T (.inl s)*Y^2 ≤ Q)
  (hf:L*log26 T (.inl true)+ioiLog T ξ-D ≤ G.val (labT T (inlInr23 ξ L)))
include h hL hQ hf
include inl59 in
/-- 用G.val控制和 -/
private theorem polyBd53 {η:ℝ} (hη:0 ≤ η) :
    G.val (labT T (inlInr23 ξ L))+(log26 T (.inl true)-2*((D+δ+Q/4)/L))*η ≤
      G.val (labT T (inlInr23 ξ (L+η))) := by
  have hL0Aux:0 < L := by linarith
  have mulReal:G.val (labT T (inlInr23 ξ (L/2))) ≤
      G.val (labT T (inlInr23 ξ L))-L/2*log26 T (.inl true)+L*((D+δ+Q/4)/L) := by
    rw [mul_div_cancel₀ _ hL0Aux.ne']
    linarith [polyLeLog3 h G (L := L/2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos hL0Aux)
  linarith [polyBd35 (T := T) (ξ := ξ) G hL0Aux hη, mul_le_mul_of_nonneg_left mulReal hη]
/-- 用log26控制差 -/
private theorem logBd405 (hAevalGtElim:0 ≤ Q):log26 T (.inl true)-(D+Q/8)/L ≤ log26 T (.inl false) := by
  have hL0Aux:0 < L := by linarith
  have h1:log26 T (.inl false)*Y^2/(4*L) ≤ Q/8 :=
    div_le_div₀ hAevalGtElim (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ hL0Aux]
  linarith [polyLeLog4 h G hL0Aux]
include inl59 in
/-- 用G.val控制和 -/
private theorem polyBd42 (hD:0 ≤ D) (hδ:0 ≤ δ) {A:Type} [Fintype A] [DecidableEq A] {k:A → EuPl} {q:A}
    {ϖ:ℝ} (hk:BoxStart k q ϖ) (hlowAux: ∃ a, k a 1 = 0) :
    G.val (labT T (inlInr23 ξ L))+(log26 T (.inl true)-4*(D+δ+Q)/L)*Vleft k -
        log26 T (.inl true)/L*Vleft k^2 ≤ G.val (labT (sa23 T A) fun p => inlInr23 ξ L p.1+k p.2) := by
  have hL0Aux:0 < L := by linarith
  have hout := logNonneg9 T (.inl true)
  have hAevalGtElim:0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := rangeEqVleft k
  have hupAux := rangeBd15 k q
  have hlowAux:0 ≤ range18 k := by simpa [hlowAux.choose_spec] using rangeBd21 k hlowAux.choose
  have hV := vleftNonneg k
  have hϖ:ϖ ≤ Vleft k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.valNonneg3] at h1
    exact h1.trans (vleftEqRange k ▸ distBd47 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1:(D+δ+Q/4)/L*k q 1 ≤ (D+δ+Q/4)/L*Vleft k := by gcongr; linarith
  have e2:(D+Q/8)/L*range18 k ≤ (D+Q/8)/L*Vleft k := by gcongr; linarith
  have e3A:Vleft k*(Y/L)^2*log26 T (.inl true) ≤ Q/2/L*Vleft k := by
    have:log26 T (.inl true)*Y^2/L/L ≤ Q/2/L := by gcongr; exact hQ true
    calc _ = log26 T (.inl true)*Y^2/L/L*Vleft k := by ring
      _ ≤ _ := by gcongr
  have e4:Vleft k*(ϖ/L)*log26 T (.inl true) ≤ log26 T (.inl true)/L*Vleft k^2 :=
    calc _ ≤ Vleft k*(Vleft k/L)*log26 T (.inl true) := by gcongr
      _ = _ := by ring
  have total:(2*((D+δ+Q/4)/L)+(D+Q/8)/L+Q/2/L)*Vleft k ≤ 4*(D+δ+Q)/L*Vleft k := by
    have:2*((D+δ+Q/4)/L)+(D+Q/8)/L+Q/2/L = (3*D+2*δ+9*Q/8)/L := by ring
    rw [this]
    gcongr
    linarith
  have hVleftEqRange:Vleft k*log26 T (.inl true) = (range19 k+range18 k)*log26 T (.inl true) := by rw [hsplit]
  linarith [polyBd8 h G hk hL0Aux, polyBd53 h G hL inl59 hQ hf hη,
    mul_le_mul_of_nonneg_left (logBd405 h G hL hQ hf hAevalGtElim) hlowAux]
include inl59 in
/-- 用trans推出PolyVleft -/
theorem inlInrLog (hD:0 ≤ D) (hδ:0 ≤ δ) :
    PolyVleft G T (inlInr23 ξ L) (log26 T (.inl true)-4*(D+δ+Q)/L) := by
  refine startPoly (C := log26 T (.inl true)/L) (div_nonneg (logNonneg9 ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c:EuPl := !₂[-k q 0, -k b 1]
  have hk:BoxStart (fun a => k a+c) q (k q 0-k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := polyBd42 h G hL inl59 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.evalE10 (labT (sa23 T A) fun p => inlInr23 ξ L p.1+k p.2) c
  simp only [vleft3, ← add_assoc] at h1
  exact h1.trans h2.le
end sum
end APF.FlatR.SetoidHull
end
end

/- P.M87757 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
section sa23
variable {A:Type} [Fintype A]
open Classical in
/-- 逐点求sa23的值 -/
private theorem sa4 (T:(∀ v, X v) → ℚ) (a₀:A) (z: ∀ p:V × A, X p.1) :
    sa23 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [sa23, sum_eq_single fun v => z (v, a₀)]
  · exact SetoidHull.hqEq Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp
/-- 化简证sa23 T A非零 -/
private theorem saNeZero2 [Nonempty A] {T:(∀ v, X v) → ℚ} (hT:T ≠ 0):sa23 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [sa4 T (Classical.arbitrary A)] using hx
/-- 逐点证sa23与tensKron换序 -/
private theorem sa19 [Nonempty A] (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) :
    sa23 (tensKron S T) A = tensKron (sa23 S A) (sa23 T A) := by
  funext z
  simp only [tensKron, sa4 _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact SetoidHull.hqEq ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩
/-- 逐点证sa23与tensPow换序 -/
private theorem saId23 [Nonempty A] (n:ℕ) (T:(∀ v, X v) → ℚ):sa23 (tensPow n T) A = tensPow n (sa23 T A) := by
  funext z
  simp only [tensPow, sa4 _ (Classical.arbitrary A), prod_ite_zero]
  exact SetoidHull.hqEq ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩
end sa23
/-- 核对连乘与分段式相等 -/
private theorem prod100 {ι:Type} [Fintype ι] {p:ι → Prop} [DecidablePred p] {q:Prop}
    [Decidable q] (h:(∀ i, p i) ↔ q):(∏ i, if p i then (1:ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (SetoidHull.hqEq h)
/-- 线性组合传递PolyVleft条件 -/
theorem PolyVleft.kronMapEqTr {G:Flat} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {y:V → EuPl} {c c':ℝ} (hS:S ≠ 0)
    (hT:T ≠ 0) (h:PolyVleft G S y c) (h':PolyVleft G T y c'):PolyVleft G (tensKron S T) y (c+c') := by
  intro A _ _ _ k
  rw [sa19, G.mul _ _ _ hS hT, G.mul _ _ _ (saNeZero2 hS) (saNeZero2 hT)]
  linarith [h A k, h' A k]
/-- 线性组合传递PolyVleft条件 -/
theorem PolyVleft.rkEqSm {G:Flat} {T:(∀ v, X v) → ℚ} {y:V → EuPl} {c:ℝ} (hT:T ≠ 0) (h:PolyVleft G T y c)
    (n:ℕ):PolyVleft G (tensPow n T) y (n*c) := by
  have _ := hT
  intro A _ _ _ k
  rw [saId23, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]
set_option maxHeartbeats 700000 in
/-- 构造PolyVleft所需见证 -/
theorem logCard6 (G:Flat) {M:Type} [Fintype M] [DecidableEq M] [Nonempty M] {S:Finset V}
    (hS:S.Nonempty) (y:V → EuPl) :
    PolyVleft G (eqTens (A := M) S) y ((1 + #Sᶜ)*Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D:Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD: ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx:V → Option ↥Sᶜ := fun v => if hvAux:v ∈ S then none else some ⟨v, mem_compl.2 hvAux⟩
  have hidx: ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases hvAux:v ∈ S <;> simp [D, idx, hvAux, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ hvAux)
  have block: ∀ i, G.val (labT (eqTens (A := M) (D i ×ˢ univ)) fun p:V × A => y p.1+k p.2) =
      (SetoidHull.intE y (D i)+Vleft k)*Real.log (Fintype.card M) := fun i => by
    rw [G.logCard2, SetoidHull.int15 G (fun p:V × A => y p.1+k p.2) ((hD i).product univ_nonempty),
      SetoidHull.int18 y k (hD i) univ_nonempty, vleftEqRange, ← Set.image_univ, ← coe_univ]
    rfl
  have res:RatTens (intA (X := fun _ _ => M) fun i => eqTens (A := M) (D i ×ˢ (univ:Finset A)))
      (sa23 (eqTens (A := M) S) A) := RatTens.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [intA, sa4 _ a₀, eqTens, ← ite_and]
    have hs : (∀ i, ∀ u ∈ D i ×ˢ (univ:Finset A), ∀ v ∈ D i ×ˢ (univ:Finset A), z u i = z v i) ↔ (∀ (v : V) (a : A), z (v, a) (idx v) = z (v, a₀) (idx v)) ∧
        ∀ u ∈ S, ∀ v ∈ S, z (u, a₀) (idx u) = z (v, a₀) (idx v) := by
      refine ⟨fun h => ⟨fun v a => ?_, fun u hu v hvAux => ?_⟩, fun h i p hp p' hp' => ?_⟩
      · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
      · rw [(hidx none u).1 hu, (hidx none v).1 hvAux]
        exact h none _ (by simpa) _ (by simpa)
      · have hi := (hidx i _).1 (mem_product.1 hp).1
        have hi' := (hidx i _).1 (mem_product.1 hp').1
        have h1 := h.1 p.1 p.2
        have h2 := h.1 p'.1 p'.2
        rw [hi] at h1
        rw [hi'] at h2
        rw [h1, h2]
        rcases i with _ | u
        · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
        · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
    refine Eq.trans ?_ ((prod100 hs).trans ?_)
    · exact Finset.prod_congr rfl fun _ _ => SetoidHull.hqEq Iff.rfl
    · exact SetoidHull.hqEq Iff.rfl
  refine le_trans (le_of_eq ?_) (G.rkBd res _)
  have hnAux: ∀ v, SetoidHull.intE y {v} = 0 := fun v => by rw [SetoidHull.intE, coe_singleton, Set.image_singleton, valEqZero55]
  rw [G.intA _ fun i => neIffArbitrary _, G.logCard2, SetoidHull.int15 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, hnAux, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring
/-- 用PolyVleft G T y c刻画PolyVleft -/
theorem PolyVleft.castEqLast {G:Flat} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {y:V → EuPl} {c:ℝ}
    (e: ∀ v, Y v → X v) (he: ∀ v, Function.Injective (e v)) (h: ∀ z, S (fun v => e v (z v)) = T z)
    (h0: ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)):PolyVleft G S y c ↔ PolyVleft G T y c := by
  classical
  have base := G.congr ⟨MaxH.castEqLast e he h h0, MaxH.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h': ∀ z: ∀ p:V × A, Y p.1, sa23 S A (fun p => e p.1 (z p)) = sa23 T A z := fun z => by
    simp only [sa4 _ a₀, h]
    exact SetoidHull.hqEq (forall₂_congr fun v _ => (he v).eq_iff)
  have h0Aux: ∀ z, sa23 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [sa4 _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have maxIdealId:ProtectedH (sa23 S A) (sa23 T A) := ⟨MaxH.castEqLast (fun p:V × A => e p.1) (fun p => he p.1) h' h0Aux,
    MaxH.sub' (fun p:V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr maxIdealId]
section chain
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T:(∀ v, X v) → ℚ} {ξ:E → ℝ} {Y:ℝ} {Γ:Type} [Group Γ] {ρ: ∀ v, Γ →* Equiv.Perm (X v)}
/-- 用和控制G.val -/
theorem EquivChain.polyLeInl (h:EquivChain T ξ Y Γ ρ) (G:Flat) {L:ℝ} (hL:1 ≤ L) :
    G.val (labT T (inlInr23 ξ L)) ≤ (L-1)*log26 T (.inl true)+log26 T (.inl false)+ioiLog T ξ +
      log26 T (.inl false)*Y^2/4 := SetoidHull.polyLeLog3 h G hL
/-- 验证素数泛函的SecIsSec -/
theorem EquivChain.maxIdealId (h:EquivChain T ξ Y Γ ρ) {L D δ Q:ℝ} (hL:2 ≤ L) (hD:0 ≤ D) (hδ:0 ≤ δ)
    (inl59:log26 T (.inl false) ≤ log26 T (.inl true)+δ) (hQ: ∀ s, log26 T (.inl s)*Y^2 ≤ Q) :
    SecIsSec T (inlInr23 ξ L) (L*log26 T (.inl true)+ioiLog T ξ-D)
      (log26 T (.inl true)-4*(D+δ+Q)/L) := fun G hf => SetoidHull.inlInrLog h G hL inl59 hQ hf hD hδ
end chain
end APF.FlatR
end
end

/- P.M99043 -/
section
open Finset
noncomputable section
namespace APF.FlatR.FinZeroSum
open Flat (Vleft)
variable {V P A B:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
open Classical in
/-- 按定义求sa23的值 -/
theorem sa4 (T:(∀ v, X v) → ℚ) (a₀:A) (z: ∀ p:V × A, X p.1) :
    sa23 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [sa23, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp
/-- 由sa23构造sa35 -/
def sa35 (h:V × A → P) (T:(∀ v, X v) → ℚ) (x:P → ∀ v, X v):ℚ := sa23 T A fun p => x (h p) p.1
/-- 化简证sa35 h T非零 -/
theorem saNeZero [Nonempty A] (h:V × A → P) {T:(∀ v, X v) → ℚ} (hT:T ≠ 0):sa35 h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [sa35, sa4 T (Classical.arbitrary A)] using hx
/-- 逐点，比较val第1参数的影响 -/
theorem polyBd14 {Q:Type} (F:TensVal Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h:V × A → P) (T:(∀ v, X v) → ℚ) (y:P → Q) :
    F.val (labT (sa23 T A) (y ∘ h)) ≤ F.val (labT (sa35 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ: ∀ p v, ∃ s:A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp: ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.rkBd (RatTens.midFldGt (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz: ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (sa23 T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, sa4 T a₀]
    refine ite_eq_right fun hallAux => hz fun p v a ha => ?_
    have h1 := hallAux v a
    have h2 := hallAux v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm
open Pointwise in
/-- 将sinA展开为有限和 -/
theorem sum257 {K:B → Set EuPl} (hK: ∀ b, (K b).Finite) (hNeA: ∀ b, (K b).Nonempty) (s:Finset B) :
    sinA (∑ b ∈ s, K b) = ∑ b ∈ s, sinA (K b) := by
  classical
  have hsum: ∀ s:Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, hNeA b⟩
  induction s using Finset.induction_on with
  | empty => exact valEqZero55 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, add94 (hK b).isBounded (hsum s).1.isBounded (hNeA b) (hsum s).2, ih]
/-- 定义NodeCarrier -/
abbrev NodeCarrier (node:A → B):Type := ∀ b, {a // node a = b}
/-- 素数泛函中NodeCarrier非空 -/
theorem nodeNode {node:A → B} (hn:Function.Surjective node):Nonempty (NodeCarrier node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩
open Pointwise in
/-- 逐项，将Vleft展开为求和 -/
theorem vleftEqOrder [Fintype A] [Fintype B] [DecidableEq B] {node:A → B} (hn:Function.Surjective node)
    (pos:A → EuPl):Vleft (fun a:NodeCarrier node => ∑ b, pos (a b)) = ∑ b, sinA (reduceOrder node pos b) := by
  rw [vleftEqRange, ← sum257 (K := reduceOrder node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg sinA (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩
/-- 用外延性，将G.val化为积 -/
theorem polyA27 (G:Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M:Type} [Fintype M] [DecidableEq M] {node:A → B} (hn:Function.Surjective node) (y:P → EuPl)
    (pos:A → EuPl) (b:B) :
    G.val (labT (eqTens (A := M) (({a | node a = b}:Finset A).map .inr)) (Sum.elim y pos)) =
      sinA (reduceOrder node pos b)*Real.log (Fintype.card M) := by
  have:Nonempty (({a | node a = b}:Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.logCard2, G.vleftE, vleftEqRange]
  congr 2
  ext p
  simp [reduceOrder]
/-- 用和式控制基数 -/
theorem cardLePoly (G:Flat) {ι:Type} [Fintype ι] [Nonempty ι] (T:(∀ v, X v) → ℚ) (y:ι → V → EuPl)
    (o:ι → EuPl) (algebraMapAddApply:V → EuPl) (hm: ∀ v, ∑ i, (y i v-o i) = (Fintype.card ι:ℝ) • algebraMapAddApply v) :
    Fintype.card ι*G.val (labT T algebraMapAddApply) ≤ ∑ i, G.val (labT T (y i)) := by
  have hN:(0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.polyGt T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι:ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have spanUniv_33: ∑ i, (Fintype.card ι:ℝ)⁻¹ • (fun v => y i v + -o i) = algebraMapAddApply := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have htrAux: ∀ i, G.val (labT T fun v => y i v + -o i) = G.val (labT T (y i)) := fun i =>
    G.evalE10 (labT T (y i)) _
  simp only [spanUniv_33, htrAux, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h
end APF.FlatR.FinZeroSum
end
end

/- P.M95056 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {EvalElimCondition Wo:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]
/-- 按条件分段定义castSuccSucc -/
def castSuccSucc {m:ℕ} (q:V → Fin m) (v:V):V → Fin (m+1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ
/-- 按条件筛出LeadInlCarrier -/
abbrev LeadInlCarrier (V:Type) [DecidableEq V] (m:ℕ):Type :=
  {s:(V → Fin (m+1)) × V // ¬ ∃ q:V → Fin m, castSuccSucc q s.2 = s.1}
/-- 用求和定义nodeA2 -/
def nodeA2 (y:V → EuPl) {m:ℕ} (s:(V → Fin (m+1)) × V):EuPl := ∑ u, ((s.1 u:ℕ):ℝ) • y u+y s.2
/-- 用连乘定义fam12 -/
def fam12 (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (m R:ℕ) :
    FamA (V → Fin m) ((∀ v, EvalElimCondition v) × Fin R) (∀ v, Wo v) (LeadInlCarrier V m) fun s => EvalElimCondition s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t:V → Fin (m+1), T fun v =>
    if h: ∃ q:V → Fin m, castSuccSucc q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩
omit [Fintype V] in
/-- 逐点证函数为单射 -/
theorem inj42 {m:ℕ} (v:V):Function.Injective fun q:V → Fin m => castSuccSucc q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv:u = v <;> simpa [castSuccSucc, huv] using hu
omit [Fintype V] in
/-- 选取q使castSuccSucc q v=t -/
private theorem tE42 {m:ℕ} {t:V → Fin (m+1)} {v:V}
    (h: ∀ u, t u ≠ if u = v then Fin.last m else 0): ∃ q:V → Fin m, castSuccSucc q v = t := by
  have hq: ∀ u, ∃ i:Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩
/-- 赋予LeadInlCarrier非空性 -/
instance [Nonempty V] (m:ℕ):Nonempty (LeadInlCarrier V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [castSuccSucc, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩
/-- 反证估计积的上界 -/
theorem cardBd42 (m:ℕ) :
    Fintype.card (LeadInlCarrier V m)*(m+1) ≤ Fintype.card V^2*(m+1)^Fintype.card V := by
  have hu: ∀ s:LeadInlCarrier V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (tE42 (not_exists.1 h))
  choose u hu using hu
  let f:LeadInlCarrier V m × Fin (m+1) → (V × V) × (V → Fin (m+1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf:Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨hvAux, hIdealGtElim⟩, ht⟩ := h
    rw [← hIdealGtElim] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) hvAux)) (by simpa using congrFun ht (u s))
    by_cases hw:w = u s
    · rw [hw, hu s, hvAux, hIdealGtElim, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf
omit [DecidableEq V] in
/-- 以和式控制范数 -/
theorem normLeSum3 (y:V → EuPl) {m:ℕ} (s:(V → Fin (m+1)) × V) :
    ‖nodeA2 y s‖ ≤ (m+1) * ∑ u, ‖y u‖ := by
  have h1: ‖∑ u, ((s.1 u:ℕ):ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)
section node9
open FinZeroSum
variable {m:ℕ} {A:Type} [Fintype A] [DecidableEq A] {node:A → V → Fin m}
/-- 按条件分段定义inrInl42 -/
private def inrInl42 (node:A → V → Fin m) (t:V → Fin (m+1)) (p:V × NodeCarrier node):LeadInlCarrier V m ⊕ A :=
  if h: ∃ q:V → Fin m, castSuccSucc q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩
omit [Fintype A] [DecidableEq A] in
/-- 将inrInl42值化为.inr (a q) -/
private theorem inrInlEqInr3 (q:V → Fin m) (v:V) (a:NodeCarrier node) :
    inrInl42 node (castSuccSucc q v) (v, a) = .inr (a q) := by
  have h: ∃ q':V → Fin m, castSuccSucc q' v = castSuccSucc q v := ⟨q, rfl⟩
  rw [inrInl42, dite_eq_left h, inj42 v h.choose_spec]
omit [Fintype A] [DecidableEq A] in
/-- 将inrInl42值化为.inl s -/
private theorem inrInlEqInl (s:LeadInlCarrier V m) (a:NodeCarrier node):inrInl42 node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2
open Classical in
omit [DecidableEq A] in
/-- 用propext推出S.inrNode -/
private theorem inr18 {B Z W P:Type} {X:P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S:FamA B Z W P X) {node:A → B} (a₀:NodeCarrier node) (x: ∀ p, setoidMem X (fun _:A => Z × W) p) :
    S.inrNode node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [FamA.inrNode, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro inrEqPow hzw
    refine ite_eq_right fun h => hzw ?_
    have hb: ∀ b, x (.inr (a₀ b)) = (inrEqPow.1 b, inrEqPow.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]
/-- 构造RatTens所需见证 -/
private theorem arActGt (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (R:ℕ) (hn:Function.Surjective node) :
    RatTens (tensKron (intA (X := fun _ _ => ∀ v, EvalElimCondition v × Wo v) fun t => sa35 (inrInl42 node t) T)
      (intA (X := fun _ _ => Fin R) fun q => eqTens (({a | node a = q}:Finset A).map .inr)))
      ((fam12 T m R).inrNode node) := by
  classical
  obtain ⟨a₀⟩ := nodeNode hn
  refine RatTens.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (castSuccSucc (node a) v) v).1, x.2 (node a)), fun v => (x.1 (castSuccSucc (node a) v) v).2))
    fun z => ?_
  simp only [inr18 _ a₀, tensKron, intA, sa35, sa4 T a₀, eqTens, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have hValueNeZero_21: ∀ v, (z (.inr a)).1 (castSuccSucc q v) v = (z (.inr (a₀ q))).1 (castSuccSucc q v) v := fun v => by
      simpa only [inrInlEqInr3, Function.update_self] using h.1 (castSuccSucc q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, hValueNeZero_21, h.2 q a ha _ (a₀ q).2]
  · by_cases ht: ∃ q:V → Fin m, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [inrInlEqInr3, inrInlEqInr3]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [inrInlEqInl ⟨(t, v), ht⟩, inrInlEqInl ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht: ∃ q:V → Fin m, castSuccSucc q v = t
    · simp only [inrInl42, dite_eq_left ht, ht.choose_spec]
    · simp only [inrInl42, dite_eq_right ht]
/-- 逐项时用G.val控制对数和 -/
private theorem polyBd50 (G:Flat) {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} (h0:T ≠ 0) (R:ℕ) [Nonempty (Fin R)]
    (hn:Function.Surjective node) (y:LeadInlCarrier V m → EuPl) (pos:A → EuPl) :
    ∑ t, G.val (labT (sa23 T (NodeCarrier node)) (Sum.elim y pos ∘ inrInl42 node t)) +
      (∑ q, sinA (reduceOrder node pos q))*Real.log R ≤ G.val (labT ((fam12 T m R).inrNode node) (Sum.elim y pos)) := by
  have := nodeNode hn
  refine le_trans ?_ (G.rkBd (arActGt T R hn) _)
  rw [G.mul _ _ _ (intNeZero fun t => saNeZero _ h0) (intNeZero fun q => neIffArbitrary _),
    G.intA _ fun t => saNeZero _ h0, G.intA _ fun q => neIffArbitrary _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => polyBd14 _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [polyA27 G hn, Fintype.card_fin]
/-- 逐项，将nodeA2展开为求和 -/
private theorem sum204 (y:V → EuPl) (q:V → Fin m) (v:V) :
    nodeA2 y (castSuccSucc q v, v) = ∑ u, ((q u:ℕ)+1:ℝ) • y u := by
  rw [nodeA2, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [castSuccSucc, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]
omit [Fintype A] [DecidableEq A] in
/-- 由inrInlEqInl推得elimPos9 -/
private theorem elimPos9 (y:V → EuPl) (pos:A → EuPl) (p:V × NodeCarrier node) :
    ∑ t, (Sum.elim (fun s:LeadInlCarrier V m => nodeA2 y s.1) pos (inrInl42 node t p)-nodeA2 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q:V → Fin m, ∑ u, ((q u:ℕ)+1:ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (inj42 p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [inrInlEqInl ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [inrInlEqInr3, sum204, Sum.elim_inr]
/-- 逐项时用和式控制基数 -/
private theorem cardLePoly2 (G:Flat) {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} (y:V → EuPl) {c:ℝ} (intermediateFieldAdjoin_53:PolyVleft G T y c)
    (hn:Function.Surjective node) (pos:A → EuPl) :
    (m+1)^Fintype.card V*G.val (labT T y)+(∑ q, sinA (reduceOrder node pos q))*c ≤ ∑ t,
      G.val (labT (sa23 T (NodeCarrier node)) (Sum.elim (fun s => nodeA2 y s.1) pos ∘ inrInl42 node t)) := by
  have := nodeNode hn
  obtain ⟨N, hN⟩: ∃ N:ℝ, (Fintype.card (V → Fin (m+1)):ℝ) = N := ⟨_, rfl⟩
  have inlInr:0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k:NodeCarrier node → EuPl := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q:V → Fin m, ∑ u, ((q u:ℕ)+1:ℝ) • y u)
  have hk:N*Flat.Vleft k = ∑ q, sinA (reduceOrder node pos q) := by
    rw [vleft4 _ (inv_pos.2 inlInr).le, vleft3, vleftEqOrder hn, mul_inv_cancel_left₀ inlInr.ne']
  refine le_trans ?_ (cardLePoly G _ _ (fun t => ∑ u, ((t u:ℕ):ℝ) • y u) (fun p => y p.1+k p.2) fun p => ?_)
  · rw [← hk, hN, show (m+1:ℝ)^Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (intermediateFieldAdjoin_53 _ k) inlInr.le]
  · rw [hN, smul_add, smul_inv_smul₀ inlInr.ne', ← sub_eq_add_neg, ← elimPos9, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [nodeA2, Function.comp_apply]; abel
end node9
/-- 选取ν满足θ -/
theorem famNeCard (G:Flat) [Nonempty V] {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} (h0:T ≠ 0) (y:V → EuPl) {c:ℝ}
    (intermediateFieldAdjoin_53:PolyVleft G T y c) {R:ℕ} (hR:0 < R)
    (hc: ∑ v, Real.log (Fintype.card (Wo v)) ≤ c+Real.log R) (m:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((fam12 T m R).rkEqSm ν).fderivEqMul u θ ≠ 0 ∧
      ν*((m+1)^Fintype.card V*G.val (labT T y)-ε) ≤
        G.val (labT (((fam12 T m R).rkEqSm ν).fderivEqMul u θ) fun s => nodeA2 y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR':Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hNeA:fam12 T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [fam12] using hx
  refine liE G hNeA _ _ (fun A _ _ node pos hn => ?_) hε
  have diffExp:Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have hReduceOrderEqRange:0 ≤ ∑ q, sinA (reduceOrder node pos q) :=
    sum_nonneg fun q _ => valNonneg37 ((Set.toFinite _).image _).isBounded
  have hLogNonneg_2 := mul_le_mul_of_nonneg_left hc hReduceOrderEqRange
  have hprodA := polyBd50 G h0 R hn (fun s => nodeA2 y s.1) pos
  have hILtBase := cardLePoly2 G y intermediateFieldAdjoin_53 hn pos
  rw [diffExp]
  linarith
end APF.FlatR
end
end

/- P.M72910 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdVars
variable {V A:Type} {Ξ:V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m:ℕ}
  (r:(V → Fin m) → A → ∀ v, Ξ v) (θ:(V → Fin m) → A → ℚ)
/-- 按条件分段定义diteEqRight -/
def diteEqRight (z:(V → Fin m) → A) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) (t:V → Fin (m+1)) (v:V):Ξ v :=
  if h: ∃ q:V → Fin m, castSuccSucc q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩
/-- 用有限和定义detEqUniv -/
def detEqUniv (G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2):ℚ :=
  ∑ z:(V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (diteEqRight r z x t)
omit [Fintype A] in
/-- 将diteEqRight值化为r q (z q) v -/
theorem diteEqLeftEq (z:(V → Fin m) → A) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) (q:V → Fin m) (v:V) :
    diteEqRight r z x (castSuccSucc q v) v = r q (z q) v := by
  have h: ∃ q':V → Fin m, castSuccSucc q' v = castSuccSucc q v := ⟨q, rfl⟩
  rw [diteEqRight, dite_eq_left h, inj42 v h.choose_spec]
omit [Fintype A] in
/-- 将diteEqRight值化为x s -/
theorem diteEqRightEq (z:(V → Fin m) → A) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) (s:LeadInlCarrier V m) :
    diteEqRight r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2
omit [Fintype A] in
/-- 核对update对diteEqRight的影响 -/
theorem update8 (z:(V → Fin m) → A) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) {q:V → Fin m} (a:A)
    {t:V → Fin (m+1)} {v:V} (h:castSuccSucc q v ≠ t) :
    diteEqRight r (Function.update z q a) x t v = diteEqRight r z x t v := by
  by_cases ht: ∃ q':V → Fin m, castSuccSucc q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [diteEqLeftEq, diteEqLeftEq, Function.update_of_ne fun e => h (by rw [e])]
  · rw [diteEqRight, diteEqRight, dite_eq_right ht, dite_eq_right ht]
/-- 用sum_comm推出detEqUniv -/
theorem sumSumGt {ι:Type} [Fintype ι] (G:ι → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ (fun _ => ∑ k, G k) = ∑ c:(V → Fin (m+1)) → ι, detEqUniv r θ fun t => G (c t) := by
  funext x
  simp only [detEqUniv, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm
/-- 逐点证G t非零 -/
theorem valNeZero70 {G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ} (h:detEqUniv r θ G ≠ 0) (t:V → Fin (m+1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]
variable {θ}
/-- 逐项比较验证A -/
theorem castAbsLeAbs (hθ: ∀ q a, θ q a = 0 ∨ θ q a = 1) (G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ)
    (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) :
    |(detEqUniv r θ G x:ℝ)| ≤ ∑ z:(V → Fin m) → A, ∏ t, |(G t (diteEqRight r z x t):ℝ)| := by
  rw [detEqUniv, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]
/-- 选取n实现detEqUniv等式 -/
theorem sum71 (hθ: ∀ q a, θ q a = 0 ∨ θ q a = 1) {G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ} {N:ℕ}
    {e:(V → Fin (m+1)) → ℕ} (hG: ∀ t w, ∃ n:ℤ, G t w = N^e t*n) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) :
    ∃ n:ℤ, detEqUniv r θ G x = N^(∑ t, e t)*n := by
  choose n hn using hG
  have hIcoMem (q a): ∃ k:ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using hIcoMem
  refine ⟨∑ z:(V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (diteEqRight r z x t), ?_⟩
  simp only [detEqUniv, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]
variable {EvalElimCondition Wo:V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] {R ν:ℕ} (T:(∀ v, EvalElimCondition v × Wo v) → ℚ)
  (u:(V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ:(V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ)
omit [(v : V) → Fintype (Wo v)] in
/-- 把fderivEqMul化为detEqUniv -/
theorem sumCongrCommEq:((fam12 T m R).rkEqSm ν).fderivEqMul u θ =
    detEqUniv (Ξ := fun v => Fin ν → EvalElimCondition v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => tensPow ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold diteEqRight
  split_ifs <;> rfl
omit [(v : V) → Fintype (Wo v)] in
/-- 把fderivEqMul化为detEqUniv -/
theorem ordCongrEq (x):((fam12 T m R).rkEqSm ν).fderivEqMul u θ x =
    detEqUniv (Ξ := fun v => (Fin ν → EvalElimCondition v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => ordA ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold diteEqRight
  split_ifs <;> rfl
end APF.FlatR.ProdVars
end
end

/- P.M77803 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdVars
variable {V A:Type} {Ξ:V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m:ℕ}
  (r:(V → Fin m) → A → ∀ v, Ξ v) (θ:(V → Fin m) → A → ℚ) (y:V → EuPl)
/-- 分类，将nodeA2展开为求和 -/
private theorem sum204 (q:V → Fin m) (v:V) :
    nodeA2 y (castSuccSucc q v, v) = ∑ u, (((q u:ℕ):ℝ)+1) • y u := by
  have h (u:V):(((q u:ℕ):ℝ)+1) • y u = ((castSuccSucc q v u:ℕ):ℝ) • y u+if u = v then y u else 0 := by
    unfold castSuccSucc
    split_ifs <;> simp [add_smul]
  simp [nodeA2, h, sum_add_distrib]
/-- 用连乘定义kernelA -/
private def kernelA (G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ) (w: ∀ s:(V → Fin (m+1)) × V, Ξ s.2):ℚ :=
  ∏ t, G t fun v => w (t, v)
/-- 用和式控制F.val -/
private theorem polyBd51 (F:Flat) (G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ) (hG: ∀ t, G t ≠ 0) :
    F.val (labT (kernelA G) (nodeA2 y)) ≤ ∑ t, F.val (labT (G t) y) := by
  let B (t:V → Fin (m+1)) (w: ∀ s:(V → Fin (m+1)) × V, Ξ s.2):ℚ := G t fun v => w (t, v)
  have hB (t):B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.rkBd (T := intA B) (RatTens.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.intA B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.valNonnegNeIffLe (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.evalE10 (labT (G t) y) (∑ u, ((t u:ℕ):ℝ) • y u)]
  exact (congrArg (fun p => F.val (labT (G t) p)) (funext fun v => add_comm ..)).le
open Classical in
/-- 用积定义kernel -/
private def kernel (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2) (w: ∀ s:(V → Fin (m+1)) × V, Ξ s.2):ℚ :=
  (∏ s:LeadInlCarrier V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a*if ∀ v, w (castSuccSucc q v, v) = r q a v then 1 else 0
omit [(v : V) → Fintype (Ξ v)] in
/-- 由同余性验证TensFamVal.Loc -/
private theorem locGtKernel:TensFamVal.Loc (fun s:LeadInlCarrier V m => nodeA2 y s.1) (nodeA2 y) (kernel r θ) := by
  classical
  unfold kernel
  refine TensFamVal.Loc.mul (TensFamVal.Loc.inlMemInr _ fun s _ => TensFamVal.ProdSort.detLog (p := nodeA2 y s.1) fun x x' w w' hx hw => ?_)
    (TensFamVal.Loc.inlMemInr _ fun q _ => TensFamVal.ProdSort.detLog (p := ∑ u, (((q u:ℕ):ℝ)+1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (castSuccSucc q v, v) (sum204 y q v)]
omit [(v : V) → Fintype (Ξ v)] in
omit [Fintype A] in
/-- 逐点证w的等价判据 -/
private theorem iffKernel (z:(V → Fin m) → A) (x: ∀ s:LeadInlCarrier V m, Ξ s.1.2)
    (w: ∀ s:(V → Fin (m+1)) × V, Ξ s.2):(w = fun s:_ × V => diteEqRight r z x s.1 s.2) ↔
      (∀ s:LeadInlCarrier V m, w s.1 = x s) ∧ ∀ q v, w (castSuccSucc q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨diteEqRightEq r z x, diteEqLeftEq r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht: ∃ q:V → Fin m, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, diteEqLeftEq]
    · exact (h1 ⟨(t, v), ht⟩).trans (diteEqRightEq r z x ⟨(t, v), ht⟩).symm
/-- 逐项求detEqUniv的值 -/
private theorem det15 (G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ G = TensFamVal.det4 (kernel r θ) (kernelA G) := by
  classical
  have hK (x w):kernel r θ x w =
      ∑ z:(V → Fin m) → A, (∏ q, θ q (z q))*if w = fun s:_ × V => diteEqRight r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [iffKernel, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [TensFamVal.det4, hK, sum_mul]
  rw [sum_comm]
  simp [detEqUniv, kernelA]
/-- 用和式控制F.val -/
theorem polyBd6 (F:Flat) {G:(V → Fin (m+1)) → (∀ v, Ξ v) → ℚ} (h:detEqUniv r θ G ≠ 0) :
    F.val (labT (detEqUniv r θ G) fun s => nodeA2 y s.1) ≤ ∑ t, F.val (labT (G t) y) := by
  refine le_trans ?_ (polyBd51 y F G (valNeZero70 r θ h))
  rw [det15]
  exact TensFamVal.polyBd3 F.toTensVal (locGtKernel r θ y) _
end APF.FlatR.ProdVars
end
end

/- P.M11587 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdVars
variable {V A:Type} {X:V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)] {m ν:ℕ}
  {Y E:(∀ v, X v) → ℚ} (r:(V → Fin m) → A → ∀ v, Fin ν → X v) {θ:(V → Fin m) → A → ℚ}
variable (Y E θ) in
/-- 由detEqUniv构造pattern -/
def pattern (c:(V → Fin (m+1)) → Fin (ν+1)):(∀ s:LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  detEqUniv (Ξ := fun v => Fin ν → X v) r θ fun t => unifEqRoot Y E ν (c t)
variable (Y E θ) in
/-- 用二重和定义evalEqMul2 -/
def evalEqMul2 (k:ℝ):(∀ s:LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c:(V → Fin (m+1)) → Fin (ν+1), if k ≤ ∑ t, ((c t:ℕ):ℝ) then pattern Y E r θ c else 0
/-- 选取n实现求和等式 -/
private theorem iccLeLog {ι:Type} [Fintype ι] {f:ι → ℚ} {D:ℚ} (h: ∀ i, ∃ n:ℤ, f i = D*n) :
    ∃ n:ℤ, ∑ i, f i = D*n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp only [hn, Int.cast_sum, mul_sum]⟩
section integers
variable (hθ: ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ
omit [(v : V) → Fintype (X v)] in
/-- 分类传递Integral条件 -/
theorem intAux12 (hY:Integral Y) (hE:Integral E) (k:ℝ):Integral (evalEqMul2 Y E r θ k) := fun x => by
  rw [evalEqMul2, Finset.sum_apply]
  refine (iccLeLog (D := 1) fun c => ?_).imp fun n hn => hn.trans (one_mul _)
  split_ifs
  · simpa [pattern] using sum71 r hθ (fun t => pow133 (N := 1) hY (fun w => by simpa using hE w) ν (c t)) x
  · exact ⟨0, by simp⟩
omit [(v : V) → Fintype (X v)] in
/-- 选取n实现差等式 -/
theorem exSumDistrib (hY:Integral Y) {N:ℕ} (hE: ∀ x, ∃ n:ℤ, E x = N*n) {k:ℝ} {e:ℕ}
    (he:e+k ≤ ν*(m+1)^Fintype.card V) (x: ∀ s:LeadInlCarrier V m, Fin ν → X s.1.2) :
    ∃ n:ℤ, detEqUniv (Ξ := fun v => Fin ν → X v) r θ (fun _ => tensPow ν (Y+E)) x-evalEqMul2 Y E r θ k x = N^e*n := by
  rw [addEqSum7, sumSumGt, evalEqMul2, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine iccLeLog fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  obtain ⟨n, hn⟩ := sum71 r hθ (fun t => pow133 hY hE ν (c t)) x
  have hsum:((∑ t, (ν-c t):ℕ):ℝ) = ν*(m+1)^Fintype.card V - ∑ t, ((c t:ℕ):ℝ) := by
    simp [Nat.cast_sub (Nat.le_of_lt_succ (c _).2), mul_comm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e ≤ ∑ t, (ν-c t) from Nat.cast_le (α := ℝ).1 (by linarith))
  exact ⟨N^d*n, by rw [hn, hd]; simp [pow_add, mul_assoc]⟩
omit [(v : V) → Fintype (X v)] in
/-- 分类时用基数控制绝对值 -/
theorem cardBd96 {M:ℝ} (hM: ∀ x, |(Y x:ℝ)| + |(E x:ℝ)| ≤ M) (hM0Aux:0 ≤ M) (k:ℝ)
    (x: ∀ s:LeadInlCarrier V m, Fin ν → X s.1.2): |(evalEqMul2 Y E r θ k x:ℝ)| ≤
      (Fintype.card A:ℝ)^m^Fintype.card V*((2*M)^(m+1)^Fintype.card V)^ν := by
  have one (c): |(pattern Y E r θ c x:ℝ)| ≤ (Fintype.card A:ℝ)^m^Fintype.card V *
      (M^ν)^(m+1)^Fintype.card V := by
    refine (castAbsLeAbs r hθ _ x).trans ((sum_le_sum fun z _ => prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun t _ => sumApplySum hM ν (c t) _).trans_eq ?_)
    simp
  have count:(ν+1:ℝ) ≤ 2^ν := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have term (c) :
      |((if k ≤ ∑ t, ((c t:ℕ):ℝ) then pattern Y E r θ c else 0) x:ℝ)| ≤ |(pattern Y E r θ c x:ℝ)| := by
    split_ifs <;> simp
  rw [evalEqMul2, Finset.sum_apply, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => (term c).trans (one c)).trans ?_)
  rw [← pow_mul (2*M), mul_comm _ ν, pow_mul, mul_pow, mul_pow, nsmul_eq_mul, mul_left_comm]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  gcongr
end integers
/-- 反证时用基数控制F.val -/
theorem polyLeCard3 (F:Flat) (y:V → EuPl) {β η:ℝ} (hη:0 ≤ η) (hY:Y ≠ 0 → F.val (labT Y y) ≤ β-η)
    (hE:E ≠ 0 → F.val (labT E y) ≤ β) {k:ℝ} (h:evalEqMul2 Y E r θ k ≠ 0) :
    F.val (labT (evalEqMul2 Y E r θ k) fun s => nodeA2 y s.1) ≤
      ν*(m+1)^Fintype.card V*(β+F.g y*Real.log 2)-k*η +
        (F.g fun s:LeadInlCarrier V m => nodeA2 y s.1)*((m+1)^Fintype.card V*Real.log (ν+1)) := by
  refine (F.infLeHt _ _ (fun c hc => ?_) h).trans_eq (by simp; rfl)
  split_ifs at hc ⊢ with hk
  · refine (polyBd6 r θ y F hc).trans
      ((sum_le_sum fun t _ => polyLeLog5 F.toTensVal y hY hE (valNeZero70 r θ hc t)).trans ?_)
    rw [sum_sub_distrib, ← sum_mul _ _ η, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (ν:ℝ)]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    gcongr
  · exact absurd rfl hc
/-- 改写得F.g y=Flat.Vleft y -/
theorem flat15 {U:Type} [Fintype U] [DecidableEq U] (F:Flat) (y:U → EuPl):F.g y = Flat.Vleft y := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [TensVal.g, F.const _ _ fun u => hU.elim u, zero_div, Subsingleton.elim y fun _ => 0, vleftEqZero]
  · exact F.vleftE y
end APF.FlatR.ProdVars
end
end

/- P.M91265 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdVars
variable {V A:Type} {Z W:V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Z v)]
  [∀ v, Fintype (W v)] {m:ℕ}
/-- 用求和定义exLogCard -/
private def exLogCard (ord:V → ℕ) (q:V → Fin m):ℕ := ∑ w, q w*ord w
/-- 逐项，把求和化为和 -/
private theorem ordE2 (ord:V → ℕ) (q:V → Fin m) (v:V) :
    ∑ w, castSuccSucc q v w*ord w+ord v = exLogCard ord q + ∑ w, ord w := by
  have h (w:V):castSuccSucc q v w*ord w+(if w = v then ord w else 0) = q w*ord w+ord w := by
    unfold castSuccSucc
    split_ifs <;> simp [add_mul]
  have := sum_congr rfl fun w (_:w ∈ univ) => h w
  simpa [sum_add_distrib, exLogCard] using this
/-- 比较exLogCard在q'和q处 -/
private theorem ordBd {ord:V → ℕ} {q q':V → Fin m} {u v:V} (h:castSuccSucc q' u = castSuccSucc q v)
    (huv:ord u < ord v):exLogCard ord q' < exLogCard ord q := by
  have h1 := ordE2 ord q v
  have h2 := ordE2 ord q' u
  rw [h] at h2
  omega
/-- 由prod_comm推得prodUnivLe -/
private theorem prodUnivLe {f:(V → Fin (m+1)) → V → ℝ} (h0: ∀ t v, 0 ≤ f t v) (h1: ∀ t v, f t v ≤ 1) :
    ∏ t, ∏ v, f t v ≤ ∏ q:V → Fin m, ∏ v, f (castSuccSucc q v) v := by
  rw [prod_comm, prod_comm (s := (univ:Finset (V → Fin m)))]
  refine prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => h0 t v) fun v _ => ?_
  rw [← prod_image (s := univ) (f := fun t => f t v) (inj42 v).injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => h0 t v) fun t _ _ => h1 t v
omit [(v : V) → Fintype (W v)] in
/-- 逐项时用基数控制绝对值 -/
theorem expCard {G:(∀ v, Z v × W v) → ℚ} {ord:V → ℕ} {h c:ℝ} (hG:OrdUpdate G ord h) (hc:0 ≤ c)
    (r:(V → Fin m) → A → ∀ v, Z v × W v) {θ:(V → Fin m) → A → ℚ} (hθ: ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr: ∀ q (f: ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b) (x) :
    |(detEqUniv r θ (fun _ => G) x:ℝ)| ≤ Real.exp h^(m+1)^Fintype.card V*c^m^Fintype.card V := by
  obtain ⟨p, p0, elim38, psum, morMvPolynomialGt⟩ := hG
  have p1 (v w):p v w ≤ 1 := by
    have := single_le_sum (f := fun a => p v (Function.update w v (a, (w v).2))) (fun _ _ => p0 ..) (mem_univ (w v).1)
    rw [Prod.mk.eta, Function.update_eq_self] at this
    exact this.trans (psum v w)
  let P (q:V → Fin m) (z:(V → Fin m) → A):ℝ := ∏ v, p v (diteEqRight r z x (castSuccSucc q v))
  have before {q q':V → Fin m} (hq:exLogCard ord q ≤ exLogCard ord q') (z a v u) (hu:ord u < ord v) :
      diteEqRight r (Function.update z q' a) x (castSuccSucc q v) u = diteEqRight r z x (castSuccSucc q v) u :=
    update8 r z x a fun e => (ordBd e hu).not_ge hq
  have back := sumLeCard9 (exLogCard ord) P hc (fun q z => prod_nonneg fun _ _ => p0 ..)
    (fun q q' z a hNeA hq => prod_congr rfl fun v _ => elim38 v _ _
      (congrArg Prod.fst (update8 r z x a fun e => hNeA (inj42 v e))) (before hq z a v))
    fun q z => by
      let w (v:V) := diteEqRight r z x (castSuccSucc q v)
      have e (a:A):P q (Function.update z q a) = ∏ v, p v (Function.update (w v) v ((r q a v).1, (w v v).2)) :=
        prod_congr rfl fun v _ => elim38 v _ _ (by simp [diteEqLeftEq]) fun u hu => by
          rw [before le_rfl z a v u hu, Function.update_of_ne (ne_of_apply_ne ord hu.ne)]
      rw [sum_congr rfl fun a _ => e a, hr q fun v b => p v (Function.update (w v) v (b, (w v v).2))]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun _ _ => p0 ..) fun v _ => psum v _)
  rw [Fintype.card_fun, Fintype.card_fin] at back
  refine (castAbsLeAbs r hθ _ x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left back (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => morMvPolynomialGt _).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (prodUnivLe (f := fun t v => p v (diteEqRight r z x t)) (fun _ _ => p0 ..)
    fun _ _ => p1 ..) (by positivity)
/-- 由sum_comp推得sumEquivGt -/
theorem sumEquivGt {R ν:ℕ} (f: ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a:Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) = (R:ℝ)^ν * ∏ v, ∑ b, f v b := by
  let e:((∀ v, Fin ν → Z v) × (Fin ν → Fin R)) ≃ (Fin ν → (∀ v, Z v) × Fin R) :=
    { toFun := fun b i => (fun v => b.1 v i, b.2 i)
      invFun := fun a => (fun v i => (a i).1 v, fun i => (a i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.prod_sum, mul_sum]
  simp [e]
end APF.FlatR.ProdVars
end
end

/- P.M38209 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {EvalElimCondition Wo ord9 ord10:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ord9 v)] [∀ v, Fintype (ord10 v)]
omit [(v : V) → Fintype (Wo v)] [(v : V) → Fintype (ord10 v)] in
/-- 推出OrdUpdate (ord3 S T) ord (h+h') -/
theorem OrdUpdate.ord3 {S:(∀ v, EvalElimCondition v × Wo v) → ℚ} {T:(∀ v, ord9 v × ord10 v) → ℚ} {ord:V → ℕ} {h h':ℝ}
    (hS:OrdUpdate S ord h) (hT:OrdUpdate T ord h'):OrdUpdate (ord3 S T) ord (h+h') :=
  ProdVars.ord7 hS hT
omit [(v : V) → Fintype (Wo v)] in
/-- 推出OrdUpdate (ordA n T) ord (n*h) -/
theorem OrdUpdate.ordA {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {ord:V → ℕ} {h:ℝ} (hT:OrdUpdate T ord h) (n:ℕ) :
    OrdUpdate (ordA n T) ord (n*h) :=
  ProdVars.ord5 hT n
/-- 推出OrdUpdate T ord h -/
theorem ord2 {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {ord:V → ℕ} (hordAux:Function.Injective ord) (t:V)
    (ht: ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW: ∀ v ≠ t, Subsingleton (Wo v)) {h:ℝ}
    (hh: ∀ a, open Classical in ∑ x with x t = a, |(T x:ℝ)| ≤ Real.exp h):OrdUpdate T ord h :=
  ProdVars.ord2 hordAux t ht hW hh
variable {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν:ℕ}
  {u:(V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ:(V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ}
omit [(v : V) → Fintype (Wo v)] in
/-- Integral对fderivEqMul的封闭性 -/
theorem intAux10 (hT:Integral T) (hθ: ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((fam12 T m R).rkEqSm ν).fderivEqMul u θ) := fun x => by
  rw [ProdVars.sumCongrCommEq]
  simpa using ProdVars.sum71 (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.rkEqSm ν w) x
omit [(v : V) → Fintype (Wo v)] in
/-- 用基数控制绝对值 -/
theorem expBd62 {ord:V → ℕ} {h:ℝ} (hT:OrdUpdate T ord h) (hR:0 < R)
    (hθ: ∀ b z, θ b z = 0 ∨ θ b z = 1) (x): |((((fam12 T m R).rkEqSm ν).fderivEqMul u θ x:ℚ):ℝ)| ≤
      Real.exp (ν*(m+1)^Fintype.card V*(h+Real.log R)) := by
  have hR':(1:ℝ) ≤ R := by exact_mod_cast hR
  rw [ProdVars.ordCongrEq]
  refine (ProdVars.expCard (hT.ordA ν) (by positivity) _ hθ (fun _ => ProdVars.sumEquivGt) _).trans ?_
  have nodes:((R:ℝ)^ν)^m^Fintype.card V ≤ (R^ν)^(m+1)^Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl
/-- 选取H满足Integral -/
theorem polyLeCard2 (F:Flat) (y:V → EuPl) (_hT:Integral T) (_h0:T ≠ 0) {Y:(∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hY:Integral Y) {N:ℕ} (hN: ∀ x, ∃ n:ℤ, T x-Y x = N*n) {η κ:ℝ} (hη:0 ≤ η) (hκ:κ ∈ Set.Icc 0 1)
    (hF:Y ≠ 0 → F.val (labT Y y) ≤ F.val (labT T y)-η) (m R:ℕ) :
    ∃ H:ℝ, ∀ (ν:ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a:(∀ s:LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x:ℝ)| ≤ Real.exp (H*ν)) ∧
        (∀ x, ∃ n:ℤ, ((fam12 T m R).rkEqSm ν).fderivEqMul u θ x-a x =
          N ^ ⌊(1-κ)*(ν*(m+1)^Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (labT a fun s => nodeA2 y s.1) ≤
          ν*(m+1)^Fintype.card V*(F.val (labT T y)+Flat.Vleft y*Real.log 4-κ*η) +
            (Flat.Vleft fun s:LeadInlCarrier V m => nodeA2 y s.1)*((m+1)^Fintype.card V*Real.log (ν+1))) := by
  set E := T-Y with hE
  have zeroRe:T = Y+E := (add_sub_cancel Y T).symm
  have hIsIntEqBy13:Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N*n, by simpa [hE] using hn⟩
  let M:ℝ := ∑ x, (|(Y x:ℝ)| + |(E x:ℝ)|)
  have hM (x): |(Y x:ℝ)| + |(E x:ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x:ℝ)| + |(E x:ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C:ℝ := Fintype.card ((∀ v, EvalElimCondition v) × Fin R)
  let D:ℝ := C^m^Fintype.card V*(2*M)^(m+1)^Fintype.card V
  refine ⟨Real.log (D+1), fun ν u θ hθ => ⟨ProdVars.evalEqMul2 Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ*(ν*(m+1)^Fintype.card V)), ProdVars.intAux12 _ hθ hY hIsIntEqBy13 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (ProdVars.cardBd96 _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν:ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [ProdVars.sumCongrCommEq, show tensPow ν T = tensPow ν (Y+E) from congrArg _ zeroRe]
    refine ProdVars.exSumDistrib _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1-κ)*(ν*(m+1)^Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg:0 ≤ F.g y*Real.log 2 := mul_nonneg (F.valNonneg17 y) (Real.log_nonneg one_le_two)
    refine (ProdVars.polyLeCard3 _ F y (β := F.val (labT T y)+F.g y*Real.log 2) hη (fun h => by linarith [hF h])
      (ProdVars.polyBd15 F.toTensVal y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [ProdVars.flat15, ProdVars.flat15, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring
end APF.FlatR
end
end

/- P.M73519 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.IntFlat
variable {V:Type} {EvalElimCondition Wo:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]
/-- 定义FlatCarrier -/
abbrev FlatCarrier (EvalElimCondition Wo:V → Type) (m ν:ℕ):Type := (∀ s:LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ
/-- 取flat3为nodeA2 y s.1 -/
abbrev flat3 (y:V → EuPl) (m:ℕ) (s:LeadInlCarrier V m):EuPl := nodeA2 y s.1
/-- 要求存在u满足各项条件 -/
def Fam2 (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (m R ν:ℕ) (a:FlatCarrier EvalElimCondition Wo m ν):Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((fam12 T m R).rkEqSm ν).fderivEqMul u θ
variable {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν n:ℕ} {ι:Type}
/-- 用trans定义detGtBlocks -/
def detGtBlocks (A:Type) (n ν:ℕ):(Fin (n*ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)
omit [∀ v, Fintype (Wo v)] in
/-- 用prod_congr推出Fam2 -/
theorem mulGt61 {a:ι → FlatCarrier EvalElimCondition Wo m ν} (h: ∀ i, Fam2 T m R ν (a i)) (w:Fin n → ι) :
    Fam2 T m R (n*ν) fun x => flat4 a w fun s => detGtBlocks _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hIcoMem, h'⟩ := (fam12 T m R).mulEqEquiv n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', hIcoMem, funext fun x => ?_⟩
  rw [h', flat4]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl
/-- 选取a满足Fam2 -/
theorem Fam2.eval21 {a:FlatCarrier EvalElimCondition Wo m ν} (h:Fam2 T m R ν a) (h0:a ≠ 0) (n:ℕ) :
    ∃ a':FlatCarrier EvalElimCondition Wo m (n*ν), Fam2 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G:Flat) (p:LeadInlCarrier V m → EuPl), G.val (labT a' p) = n*G.val (labT a p) := by
  have e:ProtectedH (fun x => flat4 (fun _:Unit => a) (fun _:Fin n => ()) fun s => detGtBlocks _ n ν (x s))
      (tensPow n a) := ProtectedH.ofisomorphic (fun _ => detGtBlocks _ n ν) fun _ => rfl
  exact ⟨_, mulGt61 (fun _ => h) _, e.2.rkBd.lamNeZero (valNeZero8 h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩
/-- 选取r控制0 -/
theorem spaceNeZero [Nonempty V] (h0:T ≠ 0) (y:V → EuPl) {c s:ℝ} (hR:0 < R)
    (hc: ∑ v, Real.log (Fintype.card (Wo v)) ≤ c+Real.log R) {K:Set Flat} (hK:IsCompact K)
    (intermediateFieldAdjoin_53: ∀ G ∈ K, PolyVleft G T y c) (hs: ∀ G ∈ K, s < G.val (labT T y)) (m:ℕ) :
    ∃ (r mes22:ℕ), 0 < mes22 ∧ ∀ ν, mes22 ∣ ν → ∃ a:Fin r → FlatCarrier EvalElimCondition Wo m ν, (∀ i, Fam2 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν*(m+1)^Fintype.card V*s ≤ G.val (labT (a i) (flat3 y m)) := by
  have one (G:K): ∃ ν > 0, ∃ a:FlatCarrier EvalElimCondition Wo m ν, Fam2 T m R ν a ∧ a ≠ 0 ∧
      ν*(m+1)^Fintype.card V*s < G.1.val (labT a (flat3 y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, hvAux⟩ := famNeCard G h0 y (intermediateFieldAdjoin_53 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ hvAux⟩
    have hB:(1:ℝ) ≤ (m+1)^Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a hclAux ha hvAux using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G:K => {G':Flat | ν G*(m+1)^Fintype.card V*s < G'.val (labT (a G) (flat3 y m))})
    (fun G => isOpen_lt continuous_const (Flat.contGt2 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, hvAux ⟨G, hG⟩⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G:t): ∃ a':FlatCarrier EvalElimCondition Wo m ν', (Fam2 T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G':Flat,
      ν G*(m+1)^Fintype.card V*s < G'.val (labT (a G) (flat3 y m)) →
      ν'*(m+1)^Fintype.card V*s ≤ G'.val (labT a' (flat3 y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (hclAux G).eval21 (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G:ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩
omit [(v : V) → Fintype (Wo v)] in
/-- 用基数控制绝对值 -/
theorem expCard2 {a:ι → FlatCarrier EvalElimCondition Wo m ν} (ha: ∀ i, Fam2 T m R ν (a i)) {ord:V → ℕ} {h:ℝ}
    (hT:OrdUpdate T ord h) (hR:0 < R) (w:Fin n → ι) (z) :
    |(flat4 a w z:ℝ)| ≤ Real.exp (n*ν*(m+1)^Fintype.card V*(h+Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := mulGt61 ha w
  have := expBd62 (u := u) hT hR hθ fun s => (detGtBlocks _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this
/-- 选取H满足SuccH -/
theorem exFlatVleft2 (F:Flat) (y:V → EuPl) (hT:Integral T) (h0:T ≠ 0) {Y:(∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hY:Integral Y) {N:ℕ} (hN: ∀ x, ∃ n:ℤ, T x-Y x = N*n) {η κ:ℝ} (hη:0 ≤ η) (hκ:κ ∈ Set.Icc 0 1)
    (hF:Y ≠ 0 → F.val (labT Y y) ≤ F.val (labT T y)-η) (m R:ℕ) :
    ∃ H:ℝ, ∀ (ν n:ℕ) (ε:ℝ), Flat.Vleft (flat3 y m)*Real.log ((n*ν:ℕ)+1) ≤ ε*(n*ν:ℕ) →
      ∀ {ι:Type} (a:ι → FlatCarrier EvalElimCondition Wo m ν), (∀ i, Fam2 T m R ν (a i)) → ∀ w:Fin n → ι,
      ∃ B, SuccH F (flat3 y m) (flat4 a w) B (N ^ ⌊(1-κ)*((n*ν:ℕ)*(m+1)^Fintype.card V)⌋₊)
        (H*ν*n) (ν*(m+1)^Fintype.card V*(F.val (labT T y)+Flat.Vleft y*Real.log 4-κ*η+ε)*n) := by
  obtain ⟨H, hH⟩ := polyLeCard2 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := mulGt61 ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n*ν) u θ hθ
  have res:RatTens (fun z => A fun s => (detGtBlocks _ n ν).symm (z s)) A :=
    RatTens.sub' (fun _ => (detGtBlocks _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (detGtBlocks _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun hNeA => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (detGtBlocks _ n ν).symm (z s)
  · refine (F.rkBd res _).trans ((h4 (res.lamNeZero hNeA)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity:(0:ℝ) ≤ (m+1)^Fintype.card V)
    push_cast at this ⊢
    linarith
end APF.FlatR.IntFlat
end
end

/- P.M63383 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.IntFlat
variable {V:Type} {EvalElimCondition Wo:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]
variable {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {ord:V → ℕ} {h:ℝ}
omit [∀ v, Fintype (Wo v)] in
/-- 用Real.exp h控制绝对值 -/
theorem expBd114 (hh:OrdUpdate T ord h) (x): |(T x:ℝ)| ≤ Real.exp h := by
  classical
  obtain ⟨p, hp, -, hsum, hT⟩ := hh
  refine (hT x).trans (mul_le_of_le_one_right (Real.exp_pos h).le
    (prod_le_one₀ (fun v _ => hp v x) fun v _ => le_trans ?_ (hsum v x)))
  simpa using single_le_sum (f := fun a:EvalElimCondition v => p v (Function.update x v (a, (x v).2))) (fun a _ => hp v _)
    (mem_univ (x v).1)
/-- 逐项，把幂乘积化为指数 -/
theorem infEqExp {S:Finset ℕ} (hS: ∀ ℓ ∈ S, ℓ.Prime) (b:ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ:ℝ)^b ℓ = Real.exp (∑ ℓ ∈ S, b ℓ*Real.log ℓ) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun ℓ hℓ => by rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (hS ℓ hℓ).pos)]
omit [∀ v, Fintype (Wo v)] in
/-- 用h控制对数和 -/
theorem logLeH (hT:Integral T) (h0:T ≠ 0) (hh:OrdUpdate T ord h) {S:Finset ℕ} (hS: ∀ ℓ ∈ S, ℓ.Prime)
    {b:ℕ → ℕ} (hb: ∀ ℓ ∈ S, ∀ x, ∃ n:ℤ, T x = ℓ^b ℓ*n): ∑ ℓ ∈ S, b ℓ*Real.log ℓ ≤ h := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨k, hk⟩ := hT x
  have hdvd: ∏ ℓ ∈ S, (ℓ:ℤ)^b ℓ ∣ k := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun ℓ hℓ => ?_
    · exact (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)).pow
    · obtain ⟨n, hn⟩ := hb ℓ hℓ x
      exact ⟨n, by exact_mod_cast hk.symm.trans hn⟩
  have hle := Int.le_of_dvd (abs_pos.2 (by rintro rfl; exact hx (by simpa using hk))) ((dvd_abs _ _).2 hdvd)
  have habs := expBd114 hh x
  rw [hk, Rat.cast_intCast] at habs
  rw [← Real.exp_le_exp, ← infEqExp hS]
  exact le_trans (by exact_mod_cast hle) habs
/-- 以对数和定义logCard10 -/
def logCard10 (EvalElimCondition Wo:V → Type) [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]:ℝ :=
  ∑ v, Real.log (Fintype.card (EvalElimCondition v × Wo v))+1
omit [DecidableEq V] in
/-- logCard10不小于一 -/
theorem oneLeLogCard:1 ≤ logCard10 EvalElimCondition Wo :=
  le_add_of_nonneg_left (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
variable {m R ν r:ℕ}
/-- 由hcard推得poly30 -/
theorem poly30 (a:Fin r → FlatCarrier EvalElimCondition Wo m ν) (hr:r ≤ ν) (p:LeadInlCarrier V m → EuPl) :
    (labT (sumSm (X := fun _ s => Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) a) p).SuppLE
      (Fintype.card (LeadInlCarrier V m)*(ν*logCard10 EvalElimCondition Wo)) := by
  refine (LabTens.univUniv _).mono ((sum_le_card_nsmul _ _ _ fun s _ => ?_).trans_eq (nsmul_eq_mul _ _))
  have hvAux := single_le_sum (f := fun v => Real.log (Fintype.card (EvalElimCondition v × Wo v)))
    (fun _ _ => Real.log_natCast_nonneg _) (mem_univ s.1.2)
  have hcard:Fintype.card (Σ _:Fin r, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) =
      r*Fintype.card (EvalElimCondition s.1.2 × Wo s.1.2)^ν := by simp
  have diffExp:Real.log r ≤ ν := (Real.log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hmul := mul_le_mul_of_nonneg_left hvAux ν.cast_nonneg
  change Real.log (Fintype.card (Σ _:Fin r, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2)) ≤ _
  rw [hcard, Nat.cast_mul, Nat.cast_pow, logCard10]
  by_cases hz:(r:ℝ)*(Fintype.card (EvalElimCondition s.1.2 × Wo s.1.2):ℝ)^ν = 0
  · rw [hz, Real.log_zero]
    exact mul_nonneg ν.cast_nonneg (zero_le_one.trans oneLeLogCard)
  · rw [Real.log_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), Real.log_pow]
    linarith
/-- 选取ν满足有界条件 -/
theorem logStrictBd (A:ℝ) {ε:ℝ} (hε:0 < ε) {mes22:ℕ} (h0:0 < mes22) (r:ℕ) :
    ∃ ν:ℕ, mes22 ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A*Real.log ((n:ℕ)+1) ≤ ε*n := by
  have h1:(fun n:ℕ => A*Real.log (n+1)) =o[atTop] fun n:ℕ => (n:ℝ)+1 :=
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.def (half_pos hε))
  have hgeAux:n₀+r+1 ≤ mes22*(n₀+r+1) := Nat.le_mul_of_pos_left _ h0
  refine ⟨mes22*(n₀+r+1), dvd_mul_right _ _, by omega, by omega, fun n hn => ?_⟩
  have h2 := (le_abs_self _).trans (hn₀ n (by omega))
  have h3:(1:ℝ) ≤ n := by exact_mod_cast (by omega:1 ≤ n)
  rw [Real.norm_of_nonneg (by positivity)] at h2
  nlinarith
/-- 选取H满足所列等式 -/
theorem exPoly2 [Nonempty V] {F:Flat} (hF:F.IsPoslyHomog) (hT:Integral T) (h0:T ≠ 0) (y:V → EuPl)
    (hh:OrdUpdate T ord h) (hR:0 < R) {S:Finset ℕ} (hS: ∀ ℓ ∈ S, ℓ.Prime) {U:ℕ → (∀ v, EvalElimCondition v × Wo v) → ℚ}
    {b:ℕ → ℕ} {η κ:ℝ} (hU: ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n:ℤ, T x-U ℓ x = ℓ^b ℓ*n) ∧
      (U ℓ ≠ 0 → F.val (labT (U ℓ) y) ≤ F.val (labT T y)-η)) (hη:0 ≤ η) (hκ:κ ∈ Set.Icc 0 1)
    {a:Fin r → FlatCarrier EvalElimCondition Wo m ν} (ha: ∀ i, Fam2 T m R ν (a i)) {ε t c:ℝ} (ht:0 ≤ t)
    (hε: ∀ n ≥ ν, Flat.Vleft (flat3 y m)*Real.log ((n:ℕ)+1) ≤ ε*n)
    (hc:ν*(m+1)^Fintype.card V*(h+Real.log R)+c + ∑ ℓ ∈ S, b ℓ*Real.log ℓ ≤
      (1-κ)*(ν*(m+1)^Fintype.card V) * ∑ ℓ ∈ S, b ℓ*Real.log ℓ) :
    ∃ H, F.HasSAdicApproxs (labT (sumSm (X := fun _ s => Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) a) fun s => t • flat3 y m s) S
      (t*(ν*(m+1)^Fintype.card V*(F.val (labT T y)+Flat.Vleft y*Real.log 4-κ*η+ε) +
        Flat.Vleft (flat3 y m)*Real.log (Fintype.card (Fin r)))) H c := by
  choose! H hH using fun ℓ hℓ => exFlatVleft2 F y hT h0 (hU ℓ hℓ).1 (N := ℓ^b ℓ)
    (by simpa only [Nat.cast_pow] using (hU ℓ hℓ).2.1) hη hκ (hU ℓ hℓ).2.2 m R
  refine ⟨(∑ ℓ ∈ S, |H ℓ|)*ν, poly28 hF _ a ht S
    (fun n ℓ => b ℓ * ⌊(1-κ)*((n*ν:ℕ)*(m+1)^Fintype.card V)⌋₊) (fun n hn ℓ hℓ w => ?_)
    fun n hn w z => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ := hH ℓ hℓ ν n ε (hε _ (Nat.le_mul_of_pos_left ν hn)) a ha w
    refine ⟨B, h1, fun z => (h2 z).trans ?_, by simpa only [Nat.cast_pow, pow_mul] using h3, h4⟩
    have := (le_abs_self _).trans (single_le_sum (f := fun ℓ => |H ℓ|) (fun _ _ => abs_nonneg _) hℓ)
    gcongr
  · refine (mul_le_mul_of_nonneg_right (expCard2 ha hh hR w z) (Real.exp_pos _).le).trans ?_
    have hRangeFilterMem := (Nat.lt_floor_add_one ((1-κ)*((n*ν:ℕ)*(m+1)^Fintype.card V:ℝ))).le
    generalize ⌊(_:ℝ)⌋₊ = k at hRangeFilterMem ⊢
    have hsum: ∑ ℓ ∈ S, ((b ℓ*k:ℕ):ℝ)*Real.log ℓ = k * ∑ ℓ ∈ S, b ℓ*Real.log ℓ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [infEqExp hS, hsum, ← Real.exp_add, Real.exp_le_exp]
    have hpos:0 ≤ ∑ ℓ ∈ S, b ℓ*Real.log ℓ :=
      sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
    have h1 := mul_le_mul_of_nonneg_right hRangeFilterMem hpos
    have h2 := mul_le_mul_of_nonneg_left hc n.cast_nonneg
    have h3 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn) hpos
    push_cast at h1
    linarith
end APF.FlatR.IntFlat
end
end

/- P.M31534 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {EvalElimCondition Wo:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]
/-- 化简证条件集紧 -/
private theorem isCptLeAdd (C:LiouvilleCertificate) (L:List (LabTens EuPl)) (δ:ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l+δ} := by
  change IsCompact (C.K ∩ {G:Flat | ∀ l ∈ L, G.val l ≤ C.F.val l+δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.contGt2 l) continuous_const
omit [DecidableEq V] in
/-- 推出0<1+∑u,‖y u‖ -/
private theorem sumPos4 (y:V → EuPl):0 < 1 + ∑ u, ‖y u‖ := by positivity
/-- 由单调性证范数不超过一 -/
private theorem sumLeOne9 (y:V → EuPl) (m:ℕ) (s:LeadInlCarrier V m) :
    ‖(((m:ℝ)+1)*(1 + ∑ u, ‖y u‖))⁻¹ • IntFlat.flat3 y m s‖ ≤ 1 := by
  have hρ := sumPos4 y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (normLeSum3 y s.1).trans (by gcongr; linarith)
/-- 以乘(1-κ)的积约束和 -/
private theorem logBd172 {M B φ D n₁ ν C σ γ a κ:ℝ} (hM:0 < M) (ext2:M ≤ B) (hφ:φ*M ≤ D*B) (hConstEqZero:0 ≤ φ)
    (hn:0 ≤ n₁) (hν:1 ≤ ν) (hσ:0 ≤ σ) (hγ:a+γ = (1-κ)*σ) (hm: |C| * D*n₁+σ ≤ γ*M) :
    ν*B*a+C*(φ*(ν*n₁))+σ ≤ (1-κ)*(ν*B)*σ := by
  have real32:0 ≤ ν := zero_le_one.trans hν
  have hB:0 ≤ B := hM.le.trans ext2
  have h1:C*(φ*(ν*n₁)) ≤ |C| * (φ*(ν*n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity:0 ≤ |C| * (ν*n₁))
  have h3 := mul_le_mul_of_nonneg_right (ext2.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg real32 hB)
  have h5: |C| * (φ*(ν*n₁))+σ ≤ ν*B*γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1-κ), ← hγ]
  linarith
/-- 由not_le推得mulLeMax7 -/
private theorem mulLeMax7 {A f completionE ε e e':ℝ} (hA:0 < A) (hε:0 < ε) (hMatBd:8*ε ≤ completionE) (hf:completionE ≤ f)
    (he:e ≤ ε*A) (heAux:e' ≤ ε*A): ¬A*(f-2*ε)-e ≤ max (A*(f-completionE+ε)+e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left hMatBd hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith
/-- 反证时用h+Real.log R控制对数 -/
theorem logBd135 (C:LiouvilleCertificate) [Nonempty V] {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} (hT:Integral T) (h0:T ≠ 0)
    (y:V → EuPl) {ord:V → ℕ} {h:ℝ} (hh:OrdUpdate T ord h) {specCommRingCat_9 c:ℝ} (hValueNonneg_4:0 < specCommRingCat_9)
    (intermediateFieldAdjoin_53:SecIsSec T y (C.F.val (labT T y)-specCommRingCat_9) c) {R:ℕ} (hR:0 < R)
    (hc: ∑ v, Real.log (Fintype.card (Wo v)) ≤ c+Real.log R)
    (S:Finset ℕ) (hS: ∀ ℓ ∈ S, ℓ.Prime) (U:ℕ → (∀ v, EvalElimCondition v × Wo v) → ℚ) (b:ℕ → ℕ) {η κ:ℝ}
    (hU: ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n:ℤ, T x-U ℓ x = ℓ^b ℓ*n) ∧
      (U ℓ ≠ 0 → C.F.val (labT (U ℓ) y) ≤ C.F.val (labT T y)-η))
    (hκ:κ ∈ Set.Ioo (0:ℝ) 1) (hη:Flat.Vleft y*Real.log 4 < κ*η) :
    (1-κ) * ∑ ℓ ∈ S, b ℓ*Real.log ℓ ≤ h+Real.log R := by
  have hσ:0 ≤ ∑ ℓ ∈ S, b ℓ*Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases hallAux: ∀ ℓ ∈ S, U ℓ = 0
  · have := IntFlat.logLeH hT h0 hh hS fun ℓ hℓ x => by simpa [hallAux ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg:0 ≤ Flat.Vleft y*Real.log 4 := mul_nonneg (vleftNonneg y) (Real.log_nonneg (by norm_num))
  have hValueNonneg_21:0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf:κ*η-Flat.Vleft y*Real.log 4 ≤ C.F.val (labT T y) := by
    obtain ⟨ℓ, hℓ, hNeA⟩ := by simpa only [not_forall] using hallAux
    linarith [(hU ℓ hℓ).2.2 hNeA, C.F.valNonneg3 (labT (U ℓ) y), mul_le_of_le_one_left hValueNonneg_21.le hκ.2.le]
  obtain ⟨ε, hε, hPow72, hMatBd⟩: ∃ ε > 0, ε ≤ specCommRingCat_9 ∧ 8*ε ≤ κ*η-Flat.Vleft y*Real.log 4 :=
    ⟨min specCommRingCat_9 ((κ*η-Flat.Vleft y*Real.log 4)/8), lt_min hValueNonneg_4 (by linarith), min_le_left _ _,
      by linarith [min_le_right specCommRingCat_9 ((κ*η-Flat.Vleft y*Real.log 4)/8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.subBd25 (labT T y) hε
  have hρ := sumPos4 y
  have hn₁ := IntFlat.oneLeLogCard (EvalElimCondition := EvalElimCondition) (Wo := Wo)
  have hd:(0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε/(Fintype.card V^2*(1 + ∑ u, ‖y u‖)*IntFlat.logCard10 EvalElimCondition Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V^2*IntFlat.logCard10 EvalElimCondition Wo + ∑ ℓ ∈ S, b ℓ*Real.log ℓ) /
    ((1-κ) * ∑ ℓ ∈ S, b ℓ*Real.log ℓ-(h+Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, mes22, hDivPos3, hcov⟩ := IntFlat.spaceNeZero h0 y hR hc (isCptLeAdd C L δ) (s := C.F.val (labT T y)-2*ε)
    (fun G hG => intermediateFieldAdjoin_53 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, diffExp⟩ := IntFlat.logStrictBd (Flat.Vleft (IntFlat.flat3 y m)) hε hDivPos3 r
  obtain ⟨a, ha, hvalAux⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := hvalAux C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM:(0:ℝ) < m+1 := by positivity
  have ext2:(m+1:ℝ) ≤ (m+1)^Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have onePoint_30:(1:ℝ) ≤ ν := by exact_mod_cast hν
  have hφ:(Fintype.card (LeadInlCarrier V m):ℝ)*(m+1) ≤ Fintype.card V^2*(m+1)^Fintype.card V := by
    exact_mod_cast cardBd42 (V := V) m
  have hφ1:(1:ℝ) ≤ Fintype.card (LeadInlCarrier V m) := by exact_mod_cast Fintype.card_pos
  set t:ℝ := ((m+1)*(1 + ∑ u, ‖y u‖))⁻¹ with ht
  have ht0Aux:0 < t := by positivity
  obtain ⟨H, happ⟩ := IntFlat.exPoly2 (C.homogeneous _ C.mem) hT h0 y hh hR hS hU hValueNonneg_21.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) ht0Aux.le diffExp (logBd172 (C := C₀) hM ext2 hφ (by positivity) (by positivity) onePoint_30 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t*ν*(m+1)^Fintype.card V*(C.F.val (labT T y)-2*ε)) _ _ S
    (Integral.sumSm fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ intAux10 hT hθ)
    ((MaxH.sub44 a i₀).rkBd.lamNeZero (ha i₀).2) (sumLeOne9 y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le onePoint_30 hn₁)) (IntFlat.poly30 a hr _) hS
    (fun G hG logMax_19 => by
      obtain ⟨i, hi⟩ := hvalAux G ⟨hG, logMax_19⟩
      refine le_trans ?_ (C.homogeneous G hG (labT (sumSm a) (IntFlat.flat3 y m)) t ht0Aux.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν:ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.isEmptyBdLe a _ i)) ht0Aux.le) happ
  refine mulLeMax7 (A := t*ν*(m+1)^Fintype.card V) (by positivity) hε hMatBd hf ?_
    (e' := t*(Flat.Vleft (IntFlat.flat3 y m)*Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity:0 ≤ ε*ν*IntFlat.logCard10 EvalElimCondition Wo/(m+1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1:Real.log (Fintype.card (Fin r)) ≤ Real.log (ν+1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (vleftNonneg _)).trans (diffExp ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity:0 ≤ ε*ν) (le_trans (by simp) ext2)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) ht0Aux.le).trans_eq (by ring)
end APF.FlatR
end
end

/- P.M67531 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TypeLeSurj
/-- 由carrier和x构造sgEquiv14 -/
def sgEquiv14 {V:Type} {X:V → Type} (T:(∀ v, X v) → ℚ):Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm
/-- 以映射复合构造sgEquivEquiv -/
def sgEquivEquiv {V:Type} {X:V → Type} (T:(∀ v, X v) → ℚ) (v:V):sgEquiv14 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (sgEquiv14 T).subtype
/-- 逐项，比较zRange第5个输入 -/
theorem typeGt {V:Type} {X Λ:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c: ∀ v, X v → Λ v} {T:(∀ v, X v) → ℚ} {n:ℕ} {τ: ∀ v, Λ v → ℕ} (σ:Equiv.Perm (Fin n))
    (e:Fin n → ∀ v, X v → X v) (hT: ∀ k z, T (fun v => e k v (z v)) = T z) (hc: ∀ k v a, c v (e k v a) = c v a)
    (z: ∀ v, Fin n → X v):zRange c T n τ (fun v k => e k v (z v (σ k))) = zRange c T n τ z := by
  have hcnt (v:V):logLeRk (c v) (fun k => e k v (z v (σ k))) = logLeRk (c v) (z v) := by
    rw [← cardEquivGt (c v) (z v) σ]
    exact funext fun _ => cardEquivEquivEq fun k => by rw [hc]
  by_cases h: ∀ v, logLeRk (c v) (z v) = τ v
  · rw [iteEqLeftEq _ _ h, iteEqLeftEq _ _ fun v => (hcnt v).trans (h v), tensPow, tensPow,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [valEqZero70 _ _ h, valEqZero70 _ _ fun h' => h fun v => (hcnt v).symm.trans (h' v)]
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {j n:ℕ}
  {s:FCS BinIdx ρ κ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
/-- 用prodCongr定义equivPerm30 -/
def equivPerm30 (g:Equiv.Perm (Fin (2^j))):Equiv.Perm (MoveCarrier2 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))
omit [Fintype ρ] [Fintype κ] in
/-- 把equivPerm30化为inlLab -/
theorem equivEqInlLab (g:Equiv.Perm (Fin (2^j))) (r:ρ) (i:κ) (ω:DyadSample I j) (v:MoveCarrier E) :
    equivPerm30 g (inlLab s I E j r i ω v) = inlLab s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl
/-- 逐项，比较limNe第5个输入 -/
theorem equivPerm12 (g:Equiv.Perm (Fin (2^j))) (z:MoveCarrier E → MoveCarrier2 ρ κ I j) :
    limNe s I E j (fun v => equivPerm30 g (z v)) = limNe s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h:z = inlLab s I E j r i ω ↔ (fun v => equivPerm30 g (z v)) = inlLab s I E j r i (g • ω) := by
    simp only [funext_iff, ← equivEqInlLab, Equiv.apply_eq_iff_eq]
  by_cases hz:z = inlLab s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm
/-- 用trans定义move -/
def move (σ:Equiv.Perm (Fin n)) (g:Fin n → Equiv.Perm (Fin (2^j))):Equiv.Perm (Fin n → MoveCarrier2 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => equivPerm30 (g k))
/-- 按定义证move σ g属于sgEquiv14 -/
theorem moveEquiv (σ:Equiv.Perm (Fin n)) (g:Fin n → Equiv.Perm (Fin (2^j))) :
    (fun _ => move σ g) ∈ sgEquiv14 (moveCarrier s I E j n τ) :=
  typeGt σ (fun k _ => equivPerm30 (g k)) (fun k => equivPerm12 (g k)) fun _ _ _ => rfl
omit [Fintype ρ] [Fintype κ] in
/-- 逐点，把move化为evalE2 -/
theorem moveEqEval (σ:Equiv.Perm (Fin n)) (g:Fin n → Equiv.Perm (Fin (2^j))) (r:Fin n → ρ) (i:Fin n → κ)
    (ω:Fin n → DyadSample I j) (v:MoveCarrier E):move σ g (evalE2 s E r i ω v) =
      evalE2 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => equivEqInlLab ..
/-- 选取σ实现move等式 -/
theorem zModE3 (b:Bool) {x x':MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j} (hx:moveCarrier s I E j n τ x ≠ 0)
    (hx':moveCarrier s I E j n τ x' ≠ 0): ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := evalId5 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := evalId5 hx'
  obtain ⟨σ, hσ⟩ := exEquivPerm2 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2^j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (moveEqEval ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [comapNe] at hk <;> simp only [evalE2, inlLab, hg, hk]
omit [Fintype ρ] [Fintype κ] in
/-- 逐点得i=i'∧ω=ω' -/
theorem iId3 {r r':Fin n → ρ} {i i':Fin n → κ} {ω ω':Fin n → DyadSample I j}
    (h:evalE2 s E r i ω (.inl false) = evalE2 s E r' i' ω' (.inl false)):i = i' ∧ ω = ω' := by
  simp only [funext_iff, evalE2, inlLab, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => DyadSample.injProps (funext (h k).2)⟩
omit [Fintype ρ] [Fintype κ] in
/-- 逐点得r=r'∧ω=ω' -/
theorem rId {r r':Fin n → ρ} {i i':Fin n → κ} {ω ω':Fin n → DyadSample I j}
    (h:evalE2 s E r i ω (.inl true) = evalE2 s E r' i' ω' (.inl true)):r = r' ∧ ω = ω' := by
  simp only [funext_iff, evalE2, inlLab, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => DyadSample.injProps (funext (h k).2)⟩
/-- 素数泛函中有0<derivW j -/
theorem valPos10 (j:ℕ):0 < derivW j := Real.sqrt_pos.2 (by positivity)
/-- 逐点，把inlInr8化为inlInr23 -/
theorem inlInr4 (E:Finset ℝ) (j:ℕ) (L:ℝ):inlInr8 E j L = inlInr23 (fun e:E => e*derivW j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl
/-- 构造EquivChain所需映射 -/
theorem sgEquivGt (hmono: ∀ i, Monotone (s.x i)) {M:ℝ} (hM0Aux:0 ≤ M) (hM: ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h:moveCarrier s I E j n τ ≠ 0):EquivChain (moveCarrier s I E j n τ) (fun e:E => e*derivW j) (M*derivW j)
      (sgEquiv14 (moveCarrier s I E j n τ)) (sgEquivEquiv _) where
  ne := h
  valueNonneg_42 := mul_nonneg hM0Aux (valPos10 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (valPos10 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (valPos10 j).le⟩
  zXY x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := evalId5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalId5 hx'
    obtain ⟨rfl, rfl⟩ := iId3 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := evalId5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalId5 hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi:i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [evalE2, inlLab, ← hi]
    rw [DyadSample.lab7 (hmono _ (le_of_mul_le_mul_right hee (valPos10 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := zModE3 b hx hx'
    ⟨⟨_, moveEquiv σ g⟩, hg⟩
end APF.FlatR.TypeLeSurj
end
end
