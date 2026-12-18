import Conjectures.Goldbach.AlreadRationalRadical.ChartWeights
import Conjectures.Goldbach.AlreadRationalRadical.WittSupportDecomposition
import Conjectures.Goldbach.AlreadRationalRadical.GroupedMatrixTests

/-! 通过列缩放与有限坐标限制建立积分列秩在给定素数集上的局部条件。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType112 {T:Sort*} (_:T) := T

/- P.M73540 -/
section
open Finset
noncomputable section
namespace APF.FlatR.HsNeIffTh
open ArbitraryCat
variable {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E:Finset ℝ} {I:Finset BinIdx} {j:ℕ}
  (φ:GNonnegNonneg (MoveCarrier E))
/-- 由φ.sSup2构造sSupInl -/
abbrev sSupInl (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (j:ℕ):ℝ :=
  φ.sSup2 (limNe s I E j) (inl12 s I E j)
/-- 推出∃u,(cInlLab s I E j).c u≠0 -/
theorem pderivEqEval3 {s:FCS BinIdx ρ κ} (h:s.v ≠ 0) (hj: #I ≤ j): ∃ u, (cInlLab s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (DyadSample.nonempPushforward hj).some), Int.cast_ne_zero.2 hi⟩
/-- 素数泛函中limNe非零 -/
theorem valNeZero129 {s:FCS BinIdx ρ κ} (h:s.v ≠ 0) (hj: #I ≤ j):limNe s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := pderivEqEval3 (E := E) h hj
  exact Function.ne_iff.2 ⟨inlLab s I E j r i ω, (TypeLeSurj.inlLabE r i ω).symm ▸ hu⟩
omit [Fintype ρ] [Fintype κ] in
/-- 化简证s.v非零 -/
theorem valNeZero123 [DecidableEq ρ] [Nonempty ρ] {s:FCS BinIdx ρ κ} {Q:PathP BinIdx → Prop} (hs:s.IsAdmissible Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r
/-- 反证证σ换成s不改变sSupInl -/
theorem castEq {s:FCS BinIdx ρ κ} {σ:FCS BinIdx ρ' κ'} {f:ρ → ρ'} {g:κ → κ'} (hf:Function.Injective f)
    (hg:Function.Injective g) (hvAux: ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0: ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx: ∀ i, σ.x (g i) = s.x i)
    (hβ: ∀ i, σ.β (g i) = s.β i) (hs:s.v ≠ 0) (hj: #I ≤ j):sSupInl φ σ I j = sSupInl φ s I j := by
  rw [sSupInl, sSupInl, ← inlEqSup, ← inlEqSup]
  refine (InjCat.injectiveInjEq (N := cInlLab σ I E j) (N' := cInlLab s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (hvAux _ _)) ?_ (pderivEqEval3 hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra hNeA
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 hNeA)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [cInlLab, inlLab, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [cInlLab, inlLab, inl12, hx, hβ]
/-- 按分块矩阵组合数据 -/
def detGtBlocks (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (v:Matrix ρ κ ℤ) (v':Matrix ρ' κ' ℤ) :
    FCS BinIdx (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.directSum s').x, (s.directSum s').β⟩
/-- 核对detGtBlocks对sSupInl的影响 -/
theorem castEqInlInjEq {s:FCS BinIdx ρ κ} (s':FCS BinIdx ρ' κ') (hs:s.v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ (detGtBlocks s s' s.v 0) I j = sSupInl φ s I j := by
  refine castEq φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [detGtBlocks]
/-- 核对detGtBlocks对sSupInl的影响 -/
theorem castEqInrInjEq (s:FCS BinIdx ρ κ) {s':FCS BinIdx ρ' κ'} (hs:s'.v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ (detGtBlocks s s' 0 s'.v) I j = sSupInl φ s' I j := by
  refine castEq φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [detGtBlocks]
/-- 逐项，将limNe化为和 -/
private theorem add503 (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') :
    limNe (s.directSum s') I E j = limNe (detGtBlocks s s' s.v 0) I E j+limNe (detGtBlocks s s' 0 s'.v) I E j := by
  funext z
  simp only [limNe, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h:z = inlLab (s.directSum s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [detGtBlocks, FCS.directSum, FCS.blockTriangular]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]
omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
/-- 推出(s.directSum s').v≠0 -/
theorem rangeNeZero {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (h:s.v ≠ 0 ∨ s'.v ≠ 0):(s.directSum s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)
/-- 化简证证exp对直和次可加 -/
theorem expBd66 {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.v ≠ 0) (hs':s'.v ≠ 0) (hj: #I ≤ j)
    (hG:0 < φ.G):Real.exp (sSupInl φ (s.directSum s') I j/φ.G) ≤
      Real.exp (sSupInl φ s I j/φ.G)+Real.exp (sSupInl φ s' I j/φ.G) := by
  classical
  set T:Bool → _ := fun b => if b then limNe (detGtBlocks s s' s.v 0) I E j else limNe (detGtBlocks s s' 0 s'.v) I E j
  have hT: ∑ b, T b = limNe (s.directSum s') I E j := by simp [T, add503]
  have h := φ.expNe T (inl12 (s.directSum s') I E j) le_rfl hG (hT ▸ valNeZero129 (rangeNeZero (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← castEqInlInjEq φ s' hs hj, ← castEqInrInjEq φ s hs' hj]
  rfl
/-- 把val化为和 -/
theorem inlEqLog {M:Type} [Fintype M] {S:Finset (MoveCarrier E)} (ho: .inl false ∈ S) (m₀:M)
    {s:FCS BinIdx ρ κ} (hs:s.v ≠ 0) (hj: #I ≤ j) :
    (injInjGt ho m₀ (cInlLab s I E j)).val φ (.inl false) (fun a => inl12 s I E j (.inl false) a.1) =
      sSupInl φ s I j+φ.g S*Real.log (Fintype.card M) :=
  (log35 φ ho m₀ (pderivEqEval3 hs hj) _).trans (congrArg (· + _) (inlEqSup φ s))
/-- 反证，将sSupInl化为和 -/
theorem univ17 {s:FCS BinIdx ρ κ} (hs:s.v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ (s.directSum s) I j = sSupInl φ s I j+φ.g univ*Real.log 2 := by
  have h := inlEqLog φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, sSupInl, ← inlEqSup]
  refine (InjCat.injectiveInjEq (N := cInlLab (s.directSum s) I E j) (N' := injInjGt (mem_univ _) false (cInlLab s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((pderivEqEval3 hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [injInjGt, cInlLab, inlLab, FCS.directSum, FCS.blockTriangular]
  · rintro ⟨u, _ | _⟩ <;> rfl
/-- 逐分支定义inlInr96 -/
private def inlInr96:MoveCarrier E → MoveCarrier2 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0
/-- 比较sSupInl第2参数的影响 -/
theorem inlInrTypeLe (s:FCS BinIdx ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS BinIdx ρ' κ') (hs:(s.directSum s').v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ (s.directSum s') I j ≤ sSupInl φ (s.blockTriangular u s') I j := by
  refine sSupBd10 φ inlInr96 1 (fun x hx => ?_) (fun x => ?_) (valNeZero129 hs hj) _
  · obtain ⟨r, i, ω, rfl, hvAux⟩ := TypeLeSurj.zEqInlLab hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, inlInr96, inlLab, FCS.blockTriangular] at hvAux ⊢
  by_cases hx: ∃ r i ω, x = inlLab (s.directSum s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [TypeLeSurj.inlLabE, show limNe (s.blockTriangular u s') I E j (inlLab (s.directSum s') I E j r i ω) = _ from
      TypeLeSurj.inlLabE r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, inlInr96, inlLab, FCS.directSum, FCS.blockTriangular]
  · have h0 (w:Matrix ρ κ' ℤ):limNe (s.blockTriangular w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := TypeLeSurj.zEqInlLab h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0
end APF.FlatR.HsNeIffTh
end
end

/- P.M76029 -/
section
open Finset
noncomputable section
namespace APF.FlatR.HsNeIffTh
open ArbitraryCat
variable {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E:Finset ℝ} {I:Finset BinIdx} {j:ℕ}
  (φ:GNonnegNonneg (MoveCarrier E))
open Classical in
/-- 逐分支定义inlInr83 -/
private def inlInr83 (p:Matrix ρ' ρ ℤ) (q:Matrix κ κ' ℤ) :
    MoveCarrier E → MoveCarrier2 ρ' κ' I j → MoveCarrier2 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0
omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
set_option maxHeartbeats 650000 in
/-- 反证，把分段连乘化为和式 -/
private theorem inlInrEqInlLab {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (p:Matrix ρ' ρ ℤ) (q:Matrix κ κ' ℤ)
    (hq: ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀:κ') (r:ρ) (i:κ) (ω:DyadSample I j) (m:κ')
    (x:MoveCarrier E → MoveCarrier2 ρ' κ' I j) :
    ∏ v, inlInr83 p q v (x v) (inlLab s I E j r i ω v, if v ∈ algMap E then m else m₀) =
      ∑ r', if x = inlLab s' I E j r' m ω then p r' r*q i m else 0 := by
  have ho:inlInr83 p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.lab ⊥), m) =
      if x (.inl false) = (.inl m, ω.lab ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [inlLab, algMap, ho, h0])]
    simp [h0]
  by_cases hx: ∃ r', x = inlLab s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    rw [sum_eq_single r']
    · simp [Fintype.prod_sum_type, inlLab, algMap, inlInr83, hq i m h0]
    · intro r'' _ h
      exact ite_eq_right fun e => h (TypeLeSurj.injGtInlLab e).1.symm
    · simp
  · have hnone : ∀ r', x ≠ inlLab s' I E j r' m ω := fun r' e => hx ⟨r', e⟩
    simp only [ite_eq_right (hnone _), sum_const_zero]
    by_contra hNeA
    have h := fun v => prod_ne_zero_iff.1 hNeA v (mem_univ v)
    obtain ⟨r', hr'⟩: ∃ r', x (.inl true) = (.inr r', ω.lab ⊥) := by
      have ht := h (.inl true)
      rcases hx':x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', inlLab, inlInr83] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [inlLab, algMap, ho] using h (.inl false):_ ∧ _).1
    · exact hr'
    · simpa [inlLab, algMap, inlInr83, hq i m h0] using h (.inr a)
/-- 逐项时用基数控制sSupInl -/
theorem logBd144 {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (p:Matrix ρ' ρ ℤ) (q:Matrix κ κ' ℤ)
    (hvAux:s'.v = p*s.v*q) (hq: ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs:s.v ≠ 0)
    (hs':s'.v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ s' I j ≤ sSupInl φ s I j+φ.g (algMap E)*Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := pderivEqEval3 (E := E) hs' hj
  rw [← inlEqLog φ inlMem2 m₀ hs hj, sSupInl, ← inlEqSup]
  refine mulIteLe (N := injInjGt inlMem2 m₀ (cInlLab s I E j)) (N' := cInlLab s' I E j) φ _ (inlInr83 p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1*q u.1.2.1 u.2 else 0)
    ?_ ?_ (pderivEqEval3 hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (inlInrEqInlLab p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [cInlLab]
  · rintro ⟨r', m, ω⟩
    have h:s'.v r' m = ∑ r, ∑ i, p r' r*q i m*s.v r i := by
      simp only [hvAux, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [cInlLab, injInjGt, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (ioiUniv · I j) h3).le
/-- 由card_bij推得univ22 -/
private theorem univ22 {A B:Type} [Fintype A] [DecidableEq B] (e:A ≃ A) {f g:A → B}
    (h: ∀ a b, f (e a) = f (e b) ↔ g a = g b): #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm:f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩
/-- x.move g换成x不改变ioiUniv -/
theorem move24 {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) (x:PathP BinIdx) :
    ioiUniv (x.move g) I j = ioiUniv x I j := by
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  simp only [ioiUniv, logUniv2, PathP.move, univ22 e (he _)]
/-- 化简证映射后sSupInl不变 -/
theorem move21 (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I)
    (hs:s.v ≠ 0 ∨ s'.v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ ((s.mapLabels (PathP.move g)).directSum s') I j = sSupInl φ (s.directSum s') I j := by
  have := DyadSample.nonempPushforward hj
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  have hNeA:(∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cInlLab s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => pderivEqEval3 h hj
  rw [sSupInl, sSupInl, sSupEqInl φ s s' hj hNeA, sSupEqInl φ (s.mapLabels _) s' hj hNeA]
  simp only [FCS.mapLabels, move24 hg]
  refine (RealDep.matDepE _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..
section scaleColumn
variable [DecidableEq κ] (s:FCS BinIdx ρ κ) (i:κ) (a:ℤ) (c:ℝ)
open Classical in
/-- 逐项，将limNe化为积 -/
private theorem inl77 (z:MoveCarrier E → MoveCarrier2 ρ κ I j) :
    limNe (s.scaleColumn i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a:ℚ) else 1)*limNe s I E j z := by
  simp only [limNe, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h:z = inlLab s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi:i' = i <;> simp [FCS.scaleColumn, inlLab, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]
/-- 逐点，将moveCarrier化为数乘 -/
private theorem inlInr7 (n:ℕ) (τ:MoveCarrier E → κ ⊕ ρ → ℕ) :
    moveCarrier (s.scaleColumn i a c) I E j n τ = (a:ℚ)^inlInr17 τ i • moveCarrier s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz: ∀ v, logLeRk (fun a:MoveCarrier2 ρ κ I j => a.1) (z v) = τ v
  · rw [moveCarrier, moveCarrier, iteEqLeftEq _ _ hz, iteEqLeftEq _ _ hz, inlInr17, ← hz]
    simp only [tensPow, inl77, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, logLeRk]
    congr
  · rw [moveCarrier, moveCarrier, valEqZero70 _ _ hz, valEqZero70 _ _ hz, mul_zero]
/-- 分类，将gNonneg化为和 -/
private theorem inlInlInr2 (τ:MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inl20 (s.scaleColumn i a c) I E j) τ =
      gNonneg (Λ := fun _ => κ ⊕ ρ) (inl20 s I E j) τ+c*inlInr17 τ i := by
  have h (i':κ):(s.scaleColumn i a c).β i' = s.β i'+if i' = i then c else 0 := by
    by_cases hi:i' = i <;> simp [FCS.scaleColumn, hi]
  have hx:(s.scaleColumn i a c).x = s.x := rfl
  simp [gNonneg, Fintype.sum_sum_type, inl20, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]
/-- 核对scaleColumn对sSupInl的影响 -/
theorem haNeZeroEq (ha:a ≠ 0)
    (h: ∀ {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a:ℚ) • T) = φ.val T-1) (hs:s.v ≠ 0) (hs':(s.scaleColumn i a 1).v ≠ 0) (hj: #I ≤ j) :
    sSupInl φ (s.scaleColumn i a 1) I j = sSupInl φ s I j := by
  have ha':(a:ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNeA (n τ):moveCarrier (s.scaleColumn i a 1) I E j n τ ≠ 0 ↔ moveCarrier s I E j n τ ≠ 0 := by
    rw [inlInr7, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have hvalAux (n τ) (hτ:moveCarrier s I E j n τ ≠ 0) :
      φ.val (moveCarrier (s.scaleColumn i a 1) I E j n τ)+gNonneg (Λ := fun _ => κ ⊕ ρ) (inl20 (s.scaleColumn i a 1) I E j) τ =
        φ.val (moveCarrier s I E j n τ)+gNonneg (Λ := fun _ => κ ⊕ ρ) (inl20 s I E j) τ := by
    rw [inlInr7, inlInlInr2, powEqSub φ ha' h hτ]
    ring
  rw [sSupInl, sSupInl, inl17, inl17]
  exact le_antisymm
    (sSupLeB φ _ _ _ _ (valNeZero129 hs' hj) fun n τ hτ =>
      ⟨(hNeA n τ).1 hτ, (hvalAux n τ ((hNeA n τ).1 hτ)).le⟩)
    (sSupLeB φ _ _ _ _ (valNeZero129 hs hj) fun n τ hτ => ⟨(hNeA n τ).2 hτ, (hvalAux n τ hτ).ge⟩)
end scaleColumn
end APF.FlatR.HsNeIffTh
end
end

/- P.M13825 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open HsNeIffTh ArbitraryCat
variable {F:Flat} {I:Finset BinIdx} {E:Finset ℝ}
/-- 推出LocAux I E (x.move g) -/
theorem LocAux.move {x:PathP BinIdx} (hx:LocAux I E x) {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) :
    LocAux I E (x.move g) := locMove hx hg
section aux
variable {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
/-- 用基数控制cardSup -/
private theorem cardBd173 {φ:GNonnegNonneg (MoveCarrier E)} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {j:ℕ} {L c:ℝ}
    (hc:Fintype.card ρ' = Fintype.card ρ) (h:Nonempty ρ → sSupInl φ s' I j ≤ sSupInl φ s I j+c) :
    cardSup φ s' I j L ≤ cardSup φ s I j L+Fintype.card ρ*c := by
  rw [cardSup, cardSup, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)
/-- 化简证s'换成s不改变cardSup -/
private theorem isEmptyNonempEq {φ:GNonnegNonneg (MoveCarrier E)} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {j:ℕ} {L:ℝ}
    (hc:Fintype.card ρ' = Fintype.card ρ) (h:Nonempty ρ → sSupInl φ s' I j = sSupInl φ s I j) :
    cardSup φ s' I j L = cardSup φ s I j L := by
  rw [cardSup, cardSup, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _*(a-_)) (h hρ)
/-- 将sSupInl化为和 -/
private theorem card80 [Nonempty ρ] (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (j:ℕ) (L:ℝ):sSupInl φ s I j =
    cardSup φ s I j L/Fintype.card ρ+L*(Real.log (Fintype.card ρ)+smFunc I j) := by
  rw [cardSup, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]
variable [DecidableEq ρ] [DecidableEq ρ'] (Φ:FlatUF F I E)
/-- 化简得Φ.q s=0 -/
private theorem FlatUF.valEqZero641 [IsEmpty ρ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)):Φ.q s = 0 :=
  aEqB28 (Φ.tendstoGtUF hs) tendsto_const_nhds (.of_forall fun _ => by simp [cardSup])
/-- 将q值化为Φ.q s+Φ.q s' -/
private theorem FlatUF.add542 {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible (LocAux I E))
    (hs':s'.IsAdmissible (LocAux I E)) (h:IsEmpty ρ ∨ IsEmpty ρ'):Φ.q (s.directSum s') = Φ.q s+Φ.q s' := by
  rcases h with h | h
  · rw [Φ.valEqZero641 hs, zero_add]
    refine aEqB28 (Φ.tendstoGtUF (adm3 hs hs')) (Φ.tendstoGtUF hs')
      ((valPos37 #I).mono fun p hp => isEmptyNonempEq (by simp) fun _ => ?_)
    rw [← castEqInrInjEq _ s (valNeZero123 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.valEqZero641 hs', add_zero]
    refine aEqB28 (Φ.tendstoGtUF (adm3 hs hs')) (Φ.tendstoGtUF hs)
      ((valPos37 #I).mono fun p hp => isEmptyNonempEq (by simp) fun _ => ?_)
    rw [← castEqInlInjEq _ s' (valNeZero123 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl
end aux
namespace FlatUF
variable (Φ:FlatUF F I E)
/-- 由单调性得MatAdm I E Φ.q -/
theorem hsCard:MatAdm I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' hvAux hq
  have hc:Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have:IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.valEqZero641 hs').trans (Φ.valEqZero641 hs).symm).le
  have:Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := mulBd80 Φ (ePos3 hs)
  refine aLeB16 (Φ.tendstoGtUF hs') (Φ.tendstoGtUF hs) (Fintype.card ρ*(Real.log (Fintype.card κ')*K)) 0
    ((valPos37 #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine cardBd173 hc fun _ => (logBd144 _ p q hvAux hq (valNeZero123 hs) (valNeZero123 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]
/-- 由单调性得MatAdm2 I E Φ.q -/
theorem hsLeTendsto:MatAdm2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := adm3 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendstoGtUF hsum) (Φ.tendstoGtUF hu)
    (((valPos37 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using cardBd173 (c := 0) rfl fun _ =>
    (inlInrTypeLe (Φ.Φ p) s u s' (valNeZero123 hsum) hp.2).trans_eq (add_zero _).symm
/-- 构造EquivPerm6所需映射 -/
theorem hsMove:EquivPerm6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm:(s.mapLabels (PathP.move g)).IsAdmissible (LocAux I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine aEqB28 (Φ.tendstoGtUF (adm3 hm hs')) (Φ.tendstoGtUF (adm3 hs hs'))
    ((valPos37 #I).mono fun p hp => isEmptyNonempEq rfl fun hρ => move21 _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (valNeZero123 hs), .inr (valNeZero123 hs')]
/-- 分类得AdmLocal3 I E Φ.q -/
theorem matGt4:AdmLocal3 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ:IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.add542 hs hs' hρ).le
  obtain ⟨_, _⟩:Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := addBd218 Φ (ePos3 hs)
  set B:ℝ := Fintype.card ρ+Fintype.card ρ'
  have hb:(1:ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb':(1:ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB:0 ≤ B*Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine aLeB16 (Φ.tendstoGtUF (adm3 hs hs')) ((Φ.tendstoGtUF hs).add (Φ.tendstoGtUF hs'))
    (B*Real.log B*C) (2*max K K'^2) ?_
  filter_upwards [valPos37 #I, hK, hK', tendstoGtFilter.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have hL0Aux:(0:ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := expBd66 (Φ.Φ p) (valNeZero123 hs) (valNeZero123 hs') hp.2 (hL0Aux.trans_le hG)
  rw [card80 _ s _ p.1, card80 _ s' _ p.1] at h
  have h3 := logBd178 hL0Aux hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [cardSup, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]
/-- 双向比较得AdmLocal4 I E Φ.q -/
theorem leMatGt:AdmLocal4 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.matGt4 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.add542 hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := addBd218 Φ (ePos3 hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendstoGtUF hs).const_mul 2) (Φ.tendstoGtUF (adm3 hs hs))
    (((valPos37 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb:(0:ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := univ17 (Φ.Φ p) (valNeZero123 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [sSupInl, sSupInl, univE21 Φ hp.1] at h
  simp only [cardSup, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith
/-- 由单调性得AdmLocal5 I E Φ.q ℓ -/
theorem hsMono {ℓ:ℕ} (hℓ:ℓ ≠ 0)
    (h: ∀ p:ℕ × ℕ, 0 < p.1 → ∀ {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ:ℚ) • T) = (Φ.Φ p).val T-1):AdmLocal5 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact aEqB28 (Φ.tendstoGtUF hs') (Φ.tendstoGtUF hs) ((valPos37 #I).mono fun p hp =>
    isEmptyNonempEq rfl fun _ => haNeZeroEq _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (valNeZero123 hs)
      (valNeZero123 hs') hp.2)
end FlatUF
end APF.FlatR
end
end

/- P.M13137 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.NegTop
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {s:FCS BinIdx ρ κ}
/-- 用logCard8控制和式 -/
theorem PosTopCurryIff.sumBd96 [Nonempty ρ] {φ:GNonnegNonneg (MoveCarrier E)} {j n:ℕ} {L K:ℝ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
    (h:PosTopCurryIff φ s I j L n τ) (hL:1 ≤ L) (hK: -K ≤ cardSup φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logCard8 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exNeIffZeroApply h.ne
  have h1 := (hπ.unfoldSupp h.pos h.ne).sumBd60 s.β
  simp only [hπ.sum165] at h1
  have hb:(1:ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2:1/L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3:Fintype.card ρ * -|K| ≤
      Fintype.card ρ*(logCard8 φ s I j L n τ + ∑ i, inlInr17 τ i/n*s.β i+1/L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]
/-- 选取K控制logCard8 -/
theorem logBd254 (hs:s.IsAdmissible (LocAux I E)): ∃ K:ℝ, ∀ (F:Flat) (j n:ℕ) (L:ℝ) τ (π:ρ → κ → ℕ),
    Finset.card I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 → MatCurryIff s.v τ π →
    logCard8 (polyNonneg F.toTensVal (inlInr8 E j L)) s I j L n τ ≤
      K-L*(Real.log (Fintype.card ρ)-negLog (algMap17 π n)) := by
  classical
  obtain ⟨K, hK⟩ := polyNe hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn':(0:ℝ) < n := by exact_mod_cast hn
  rw [logCard8, hπ.negMulLogE, sub_le_iff_le_add, div_le_iff₀' hn', polyNonnegEqPoly]
  linarith [hK F j n L τ hj hL hn h0]
/-- 选取矩阵满足IsRowAllocation -/
theorem primesLeInt [Nonempty ρ] (F:Flat) (hs:s.IsAdmissible (LocAux I E)) (Φ:ℕ × ℕ → GNonnegNonneg (MoveCarrier E))
    (hΦ: ∀ p {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (labT T (inlInr8 E p.2 p.1)))
    (J:ColFunct BinIdx)
    (hJA: ∀ β, Tendsto (fun p => cardSup (Φ p) (s.withShifts β) I p.2 p.1) ufA (𝓝 (J (s.withShifts β))))
    {n:ℕ × ℕ → ℕ} {τ:ℕ × ℕ → MoveCarrier E → κ ⊕ ρ → ℕ} {π:ℕ × ℕ → ρ → κ → ℕ}
    (h: ∀ᶠ p in ufA, PosTopCurryIff (Φ p) s I p.2 p.1 (n p) (τ p) ∧ MatCurryIff s.v (τ p) (π p)) :
    ∃ w:Matrix ρ κ ℝ, IsRowAllocation s.v (fun i => ∑ r, w r i) w ∧ IsShiftSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ*(logEntropy s.v (algMap17 (π p) (n p))-negLog (algMap17 (π p) (n p)))) ufA
        (𝓝 (logEntropy s.v w)) := by
  obtain ⟨K, hK⟩ := logBd254 hs
  have hJs:Tendsto (fun p => cardSup (Φ p) s I p.2 p.1) ufA (𝓝 (J s)) := hJA s.β
  obtain ⟨w, hw, hcol, hLogNonneg_2⟩ := tendstoGt16 (v := s.v) ufA (π := fun p => algMap17 (π p) (n p))
    (tendstoGtFilter.mono_left filterBd3) (K := K+(|1-J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, filterBd3 (filter16 (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hlowAux
      refine ⟨hπ.unfoldSupp ht.pos ht.ne, ?_⟩
      have h1 := ht.sumBd96 (K := 1-J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3:logCard8 (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          logCard8 (polyNonneg F.toTensVal (inlInr8 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (intAux9 _ (intAux8 s p.2) (n p) (τ p)) ht.ne
        simp only [logCard8, polyNonnegEqPoly]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, hLogNonneg_2⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i-s.β i))).sub
    ((tendstoGt12 1).const_mul (Fintype.card ρ:ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hJA β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := cardBd85 (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum165, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith
/-- 选取K控制对数和 -/
theorem flatE5 [Nonempty ρ] (C:LiouvilleCertificate) (hs:s.IsAdmissible (LocAux I E)) (K₀:ℝ) :
    ∃ K:ℝ, ∀ (j:ℕ) (L:ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ cardSup (polyNonneg C.F.toTensVal (inlInr8 E j L)) s I j L →
      ∃ n τ π, PosTopCurryIff (polyNonneg C.F.toTensVal (inlInr8 E j L)) s I j L n τ ∧ MatCurryIff s.v τ π ∧
        ∀ (P:Finset ℕ) (ψ:ℕ → GNonnegNonneg (MoveCarrier E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T:(MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j) → ℚ,
            (ψ ℓ).val T = sInfPoly C.F.toTensVal ℓ (Flat.Vleft (inlInr8 E j L)) T (inlInr8 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ*(cardSup (polyNonneg C.F.toTensVal (inlInr8 E j L)) s I j L-cardSup (ψ ℓ) s I j L) ≤
            Fintype.card ρ*(logEntropy s.v (algMap17 π n)-negLog (algMap17 π n)) +
              Fintype.card ρ*(K + ∑ ℓ ∈ P, Real.log ℓ)/L := by
  classical
  obtain ⟨K, hK⟩ := inlInr2 C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0:0 ≤ D := by positivity
  refine ⟨1+K*(D+1), fun j L hj hL hlowAux => ?_⟩
  have hL0Aux:0 < L := by linarith
  obtain ⟨n, τ, ht, diffExp⟩ := logBd82 (polyNonneg C.F.toTensVal (inlInr8 E j L)) hs hj hL0Aux K
  have hn:(0:ℝ) < n := by exact_mod_cast ht.pos
  have nonnegativeLeMax := ht.sumBd96 (by linarith) hlowAux
  rw [logCard8, le_sub_iff_add_le, le_div_iff₀' hn, polyNonnegEqPoly] at nonnegativeLeMax
  obtain ⟨π, h1, h2, h3, hdefAux⟩ := hK j n L (n*D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ:MatCurryIff s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := moveCarrier s I E j n τ
  have honeA (ℓ:ℕ) (hℓ:ℓ ∈ P) :
      cardSup (polyNonneg C.F.toTensVal (inlInr8 E j L)) s I j L-cardSup (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (labT x (inlInr8 E j L)) -
          sInfPoly C.F.toTensVal ℓ (Flat.Vleft (inlInr8 E j L)) x (inlInr8 E j L))/n+1/L) := by
    have a1 := ht.top
    have a2:_ ≤ cardSup (ψ ℓ) s I j L := cardBd85 (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [logCard8, polyNonnegEqPoly, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((hdefAux P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right diffExp _) _)
    (c := n*(logEntropy s.v (algMap17 π n)-negLog (algMap17 π n)+(1+K*(D+1))/L)) (by
      rw [hπ.negMulLogE]
      simp only [logEntropy, algMap17]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (honeA ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ:ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith
end APF.FlatR.NegTop
end
end

/- P.M96901 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open NegTop
variable {F:Flat} {I:Finset BinIdx} {E:Finset ℝ}
/-- 选取sh满足IsRowAllocation -/
private theorem FlatUF.eNNRealBd5 (Φ:FlatUF F I E) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)): ∃ sh w, IsRowAllocation s.v sh w ∧ IsShiftSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β:κ → ℝ):Φ.q (s.withShifts β) = 0 :=
      tendsto_nhds_unique (Φ.tendstoGtUF (adm8 hs β)) (by simp only [cardSupEqZero, tendsto_const_nhds])
    have hs0:Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h: ∀ᶠ p in ufA, ∃ x:ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      PosTopCurryIff (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ MatCurryIff s.v x.2.1 x.2.2 := by
    filter_upwards [filterBd3 (filter16 (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := logBd82 (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := exNeIffZeroApply ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, hsh, -⟩ := primesLeInt F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendstoGtUF (adm8 hs β)) hx
  exact ⟨_, w, hw, hsh⟩
/-- 推出(s.directSum s').IsAdmissible Q -/
private theorem isAdmissibleInProof_3P903 {ρ κ ρ' κ':Type} [DecidableEq ρ] [DecidableEq ρ'] {Q:PathP BinIdx → Prop}
    {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible Q) (hs':s'.IsAdmissible Q):(s.directSum s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
/-- 将求和化为Fintype.card ρ -/
private theorem inlEqCard {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {sh w} (h:IsRowAllocation (s.directSum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r:ρ') (i:κ):w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r:ρ) (i:κ'):w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r:ρ): ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]
/-- 用Φ.q控制基数 -/
private theorem FlatUF.cardLeAdd10 (Φ:FlatUF F I E) {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (c:ℝ)
    (hs:s.IsAdmissible (LocAux I E)) (hs':s'.IsAdmissible (LocAux I E)) :
    Φ.q (s.directSum s')+Fintype.card ρ*c ≤ Φ.q ((s.withShifts fun i => s.β i+c).directSum s') := by
  obtain ⟨sh, w, hw, hsh⟩ := Φ.eNNRealBd5 (isAdmissibleInProof_3P903 hs hs')
  refine le_of_eq_of_le ?_ (hsh (Sum.elim (fun i => s.β i+c) s'.β))
  simp [FCS.directSum, FCS.blockTriangular, ← sum_mul, inlEqCard hw]
/-- 双向比较得AdmLocal7 I E Φ.q -/
theorem FlatUF.hsLeAntisymm (Φ:FlatUF F I E):AdmLocal7 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.cardLeAdd10 c hs hs')
  have h := Φ.cardLeAdd10 (-c) (adm8 hs fun i => s.β i+c) hs'
  have e:((s.withShifts fun i => s.β i+c).withShifts fun i => (s.withShifts fun i => s.β i+c).β i + -c) = s := by
    simp [FCS.withShifts]
  rw [e] at h
  linarith
/-- 验证超滤极限的AdmLocal6 -/
theorem FlatUF.diagonalLePow (Φ:FlatUF F I E) (Z:FlatMove F):AdmLocal6 I E Φ.q (integratedColRank Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendstoGtUF hs) ((Z.link s I E hs).mono_left filterBd3) ?_
  filter_upwards [filterBd3 (filter16 (I := I))] with p hp
  exact isEmptyLeNonnegLe hs hp.2 _ (Φ.le p)
variable (C:LiouvilleCertificate) {ℓ:ℕ} (hℓ:ℓ.Prime)
/-- 按条件分段定义flatVleft -/
def flatVleft (E:Finset ℝ) (p:ℕ × ℕ):GNonnegNonneg (MoveCarrier E) :=
  if h:0 < Flat.Vleft (inlInr8 E p.2 p.1) then C.vleftLeRfl hℓ _ h else polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)
/-- 分类，把G化为Flat.Vleft -/
theorem flatEqFlat (p:ℕ × ℕ):(flatVleft C hℓ E p).G = Flat.Vleft (inlInr8 E p.2 p.1) := by
  unfold flatVleft; split_ifs
  · rfl
  · exact C.F.vleftE _
/-- 分类，将g写作C.F.g值 -/
theorem flatEqInlInr (p:ℕ × ℕ) (S:Finset (MoveCarrier E)) :
    (flatVleft C hℓ E p).g S = C.F.g fun v:S => inlInr8 E p.2 p.1 v := by
  unfold flatVleft; split_ifs <;> rfl
/-- 分类估计val的上界 -/
theorem flatLePoly (p:ℕ × ℕ) {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ) (hT:Integral T)
    (h0:T ≠ 0):(flatVleft C hℓ E p).val T ≤ C.F.val (labT T (inlInr8 E p.2 p.1)) := by
  unfold flatVleft; split_ifs with h
  · exact polyBd17 (F := C.F.toTensVal) (y := inlInr8 E p.2 p.1) hℓ h (powDvdIdeal C hℓ _ le_rfl h) hT h0
  · exact le_rfl
/-- 分类得0<Flat.Vleft (inlInr8 E j L) -/
private theorem flatPos (F:Flat) (j:ℕ) {L:ℝ} (hL:0 < L):0 < Flat.Vleft (inlInr8 E j L) := by
  have h1:F.g ![(0:EuPl), !₂[0, L]] ≤ F.g (inlInr8 E j L) := F.isEmptyZeroDivLe <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2:0 < dist (0:EuPl) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.d_eq_dist _ _ ▸ h2).trans_le (h1.trans_eq (F.vleftE _))
/-- 按定义，把val化为sInfPoly -/
private theorem flatEqFlat2 (p:ℕ × ℕ) (hp:0 < p.1) {X:MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T:(∀ v, X v) → ℚ):(flatVleft C hℓ E p).val T =
      sInfPoly C.F.toTensVal ℓ (Flat.Vleft (inlInr8 E p.2 p.1)) T (inlInr8 E p.2 p.1) := by
  rw [flatVleft, dite_eq_left (flatPos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl
/-- 把val化为差 -/
theorem flatVleftE (p:ℕ × ℕ) (hp:0 < p.1) {X:MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T:(∀ v, X v) → ℚ) (h0:T ≠ 0) :
    (flatVleft C hℓ E p).val ((ℓ:ℚ) • T) = (flatVleft C hℓ E p).val T-1 := by
  have h := flatPos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [flatEqFlat2 C hℓ p hp, flatEqFlat2 C hℓ p hp]
  exact subE60 (F := C.F.toTensVal) (y := inlInr8 E p.2 p.1) hℓ h (powDvdIdeal C hℓ _ le_rfl h) h0
/-- 选取函数K控制对数和 -/
private theorem polyNonnegLeCard (Z:FlatMove C.F) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)) {P:Finset ℕ} (hP: ∀ ℓ ∈ P, ℓ.Prime)
    (ψ:ℕ → ℕ × ℕ → GNonnegNonneg (MoveCarrier E)) (hψ: ∀ ℓ (h:ℓ ∈ P), ψ ℓ = flatVleft C (hP ℓ h) E) :
    ∃ K:ℝ, ∀ᶠ p in filter2, ∃ x:ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (PosTopCurryIff (polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ MatCurryIff s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ*(cardSup (polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)) s I p.2 p.1 -
          cardSup (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ*(logEntropy s.v (algMap17 x.2.2 x.1)-negLog (algMap17 x.2.2 x.1))+K/p.1 := by
  obtain ⟨K, hK⟩ := flatE5 C hs (1-integratedColRank Z.F s)
  refine ⟨Fintype.card ρ*(K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filter16 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ hlowAux
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, flatEqFlat2 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]
/-- 选取K控制绝对值 -/
theorem filterLeK (Z:FlatMove C.F) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ)
    (hs:s.IsAdmissible (LocAux I E)): ∃ K:ℝ, ∀ᶠ p in filter2, |cardSup (flatVleft C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [cardSupEqZero]⟩
  obtain ⟨K, hK⟩ := polyNonnegLeCard C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => flatVleft C hℓ E)
    fun hMap_8 h => by obtain rfl := mem_singleton.1 h; rfl
  have diffExp:0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B:ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i:ℝ)|)+1) + |K|
  refine ⟨|integratedColRank Z.F s| + 1 + |B/Real.log ℓ|, ?_⟩
  filter_upwards [hK, filter16 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ hlowAux hupAux
  have h1 := isEmptyLeNonnegLe (ψ := polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)) hs hj p.1 (flatLePoly C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.unfoldSupp ht.pos ht.ne).unifLeCard (Nat.cast_nonneg (Fintype.card ρ))
  have h3:K/p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' diffExp).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B/Real.log ℓ), abs_nonneg (B/Real.log ℓ), le_abs_self (integratedColRank Z.F s),
      neg_abs_le (integratedColRank Z.F s)]
/-- 由Φ和eval6构造flatSingle -/
def flatSingle (Z:FlatMove C.F) (I:Finset BinIdx) (E:Finset ℝ):FlatUF C.F I E where
  Φ := flatVleft C hℓ E
  single14 p _ := flatEqFlat C hℓ p
  eval6 := flatEqInlInr C hℓ
  le := flatLePoly C hℓ
  bdd := filterLeK C hℓ Z
open Classical in
/-- 按条件分段定义mat360 -/
def mat360 (Z:FlatMove C.F) (I:Finset BinIdx) (E:Finset ℝ) (ℓ:ℕ):ColFunct BinIdx :=
  if h:ℓ.Prime then (flatSingle C h Z I E).q else fun _ => 0
/-- 核对mat360与FlatUF.q相等 -/
theorem mat345 (Z:FlatMove C.F): @mat360 C Z I E ℓ = @FlatUF.q _ _ _ (flatSingle C hℓ Z I E) := by
  funext ρ κ s
  simp only [mat360, hℓ, dite_true]
/-- 构造AdmLocal2所需见证 -/
theorem matA345 (Z:FlatMove C.F) (P:Finset ℕ) (hP: ∀ ℓ ∈ P, ℓ.Prime) :
    AdmLocal2 I E (integratedColRank Z.F) P (mat360 C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ:ℕ → ℕ × ℕ → GNonnegNonneg (MoveCarrier E) := fun ℓ p =>
    if h:ℓ.Prime then flatVleft C h E p else polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)
  have hψ (ℓ:ℕ) (h:ℓ ∈ P):ψ ℓ = flatVleft C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have hJA (β:κ → ℝ) := (Z.link _ I E (adm8 hs β)).mono_left filterBd3
  have hlim:Tendsto (fun p:ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (cardSup (polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1)) s I p.2 p.1-cardSup (ψ ℓ p) s I p.2 p.1)) ufA
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ*(integratedColRank Z.F s-mat360 C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((hJA s.β).sub ?_).const_mul _
    rw [hψ ℓ h, mat345 C (hP ℓ h)]
    exact (flatSingle C (hP ℓ h) Z I E).tendstoGtUF hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β:κ → ℝ):integratedColRank Z.F (s.withShifts β) = 0 :=
      tendsto_nhds_unique (hJA β) (by simp only [cardSupEqZero, tendsto_const_nhds])
    have hs0:integratedColRank Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [cardSupEqZero])]
    simpa [logEntropy] using hε.le
  obtain ⟨K, hK⟩ := polyNonnegLeCard C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono filterBd3).choice
  obtain ⟨w, hw, hsh, hLogNonneg_2⟩ := primesLeInt C.F hs (fun p => polyNonneg C.F.toTensVal (inlInr8 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integratedColRank Z.F) hJA (hx.mono fun _ h => h.1)
  refine ⟨_, w, hsh, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (hLogNonneg_2.add (tendstoGt12 K)) (hx.mono fun _ h => h.2)
  linarith
end APF.FlatR
end
end

/- P.M58270 -/
section
open Finset
noncomputable section
namespace APF.FlatR.AddBelow
variable {ρ κ ρ' κ':Type} {I:Finset BinIdx} {E:Finset ℝ} {q J:ColFunct BinIdx} {ℓ:ℕ}
section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s:FCS BinIdx ρ κ}
  {s':FCS BinIdx ρ' κ'}
/-- 用h推出ValSMon -/
theorem idealHs (hq:MatAdm I E q) (hs:s.IsAdmissible (LocAux I E)) (hs':s'.IsAdmissible (LocAux I E)) {c:ℝ}
    (h: ∀ {ρ₁ κ₁:Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t:FCS BinIdx ρ₁ κ₁), t.IsAdmissible (LocAux I E) →
      q (s.directSum t) ≤ q (s'.directSum t)+c):ValSMon (quotientOutA q) (idlInc hs) (idlInc hs') c := fun u => by
    induction u using MvPSr.adjTop
    rename_i ht
    rw [idealInc5, idealInc5, quotientOutE hq, quotientOutE hq]
    exact h _ ht
/-- 选取函数x满足ValSMon -/
theorem tendstoBd2 (hs:s.IsAdmissible (LocAux I E)): ∃ (x:ρ → PathP BinIdx) (β:ρ → ℝ) (hx: ∀ j, LocAux I E (x j)),
    ∀ q:ColFunct BinIdx, MatAdm I E q → ValSMon (quotientOutA q) (idlInc (admA hx β)) (idlInc hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => idealHs hq _ _ fun t ht => ?_⟩
  have h:StepSubmSysCond (FCS.idSys (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact StepSubmSysCond.le hq (adm3 (admA (fun j => hs.1 _) _) ht) (adm3 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.mprA (StepSubmSysCond.reflA t))
/-- 用hm推出ValSMon -/
theorem relBd11 (hq:MatAdm I E q) (hs:s.IsAdmissible (LocAux I E)) (hs':s'.IsAdmissible (LocAux I E)) {p:Matrix ρ' ρ ℤ}
    {p':Matrix ρ ρ' ℤ} {m:Matrix κ κ' ℤ} (h₁:p*p' = 1) (h₂:p'*p = 1) (hvAux:s'.v = p*s.v*m)
    (hm: ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i):ValSMon (quotientOutA q) (idlInc hs') (idlInc hs) 0 := by
  classical
  refine idealHs hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.directSum t) (s'.directSum t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (adm3 hs ht) (adm3 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [FCS.directSum, FCS.blockTriangular, Matrix.fromBlocks_multiply, hvAux]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl:i = i' := by
        by_contra hNeA
        exact hi (Matrix.one_apply_ne hNeA)
      exact ⟨rfl, le_rfl⟩
/-- 用htriAux推出ValSMon -/
theorem idealAdm (hq:MatAdm I E q) (htriAux:MatAdm2 I E q) (hs:s.IsAdmissible (LocAux I E)) (hs':s'.IsAdmissible (LocAux I E))
    {u:Matrix ρ κ' ℤ} (hu:(s.blockTriangular u s').IsAdmissible (LocAux I E)) :
    ValSMon (quotientOutA q) (idlInc (adm3 hs hs')) (idlInc hu) 0 := by
  refine idealHs hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso:StepSubmSysCond ((s.blockTriangular u s').directSum t) (s.blockTriangular (Matrix.fromCols u 0) (s'.directSum t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have hvAux:(s.blockTriangular (Matrix.fromCols u 0) (s'.directSum t)).IsAdmissible (LocAux I E) := by
    refine ⟨(adm3 hs (adm3 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (adm3 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (ssrDepS s s' t).eq hq (adm3 (adm3 hs hs') ht) (adm3 hs (adm3 hs' ht)),
    depSR.eq hq (adm3 hu ht) hvAux ⟨_, _, hiso⟩]
  exact htriAux _ _ _ hs (adm3 hs' ht) hvAux
/-- 用外延性，比较q第1个输入 -/
theorem inlHprimeEq [DecidableEq κ] (hprime:AdmLocal5 I E q ℓ) (hs:s.IsAdmissible (LocAux I E))
    (hs':s'.IsAdmissible (LocAux I E)) {i:κ} (hi:(s.scaleColumn i ℓ 1).IsAdmissible (LocAux I E)) :
    q ((s.scaleColumn i ℓ 1).directSum s') = q (s.directSum s') := by
  classical
  have e:(s.scaleColumn i ℓ 1).directSum s' = (s.directSum s').scaleColumn (.inl i) ℓ 1 := by
    simp only [FCS.directSum, FCS.blockTriangular, FCS.scaleColumn]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (adm3 hs hs') (e ▸ adm3 hi hs')
end rel
variable {Δ:MvPSr I E →+ ℝ} (hΔ: ∀ a b c, ValSMon (quotientOutA q) a b c → Δ a ≤ Δ b+c)
/-- 改写得AdmLocal I E (mat282 Δ) -/
theorem hsReduce (Δ:MvPSr I E →+ ℝ):AdmLocal I E (mat282 Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [matEqInc _ (adm3 hs hs'), matEqInc _ hs, matEqInc _ hs', ← idealInc5, map_add]
include hΔ
/-- 推出mat282 Δ s₁=mat282 Δ s₂+c -/
theorem mat162 (hq:MatAdm I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂:FCS BinIdx ρ κ}
    (h₁:s₁.IsAdmissible (LocAux I E)) (h₂:s₂.IsAdmissible (LocAux I E)) {c:ℝ}
    (h: ∀ {ρ₁ κ₁:Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t:FCS BinIdx ρ₁ κ₁), t.IsAdmissible (LocAux I E) →
      q (s₁.directSum t) = q (s₂.directSum t)+c):mat282 Δ s₁ = mat282 Δ s₂+c := by
  have h₃ := hΔ _ _ _ (idealHs hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (idealHs hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [matEqInc _ h₁, matEqInc _ h₂]
  linarith
/-- 将mat282化为和 -/
theorem add559 (hq:MatAdm I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (h₁:s₁.IsAdmissible (LocAux I E)) (h₂:s₂.IsAdmissible (LocAux I E))
    (hs':s'.IsAdmissible (LocAux I E)) {c:ℝ}
    (h: ∀ {ρ₁ κ₁:Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t:FCS BinIdx ρ₁ κ₁), t.IsAdmissible (LocAux I E) →
      q (s₁.directSum t) = q (s₂.directSum t)+c):mat282 Δ (s₁.directSum s') = mat282 Δ (s₂.directSum s')+c := by
  have e₁:mat282 Δ (s₁.directSum s') = mat282 Δ s₁+mat282 Δ s' := hsReduce Δ _ _ h₁ hs'
  have e₂:mat282 Δ (s₂.directSum s') = mat282 Δ s₂+mat282 Δ s' := hsReduce Δ _ _ h₂ hs'
  rw [e₁, e₂, mat162 hΔ hq h₁ h₂ h, add_right_comm]
/-- 对u归纳得mat282 Δ s≤q s -/
theorem idealZeroAddLe (hq:MatAdm I E q) (hsub:AdmLocal3 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)):mat282 Δ s ≤ q s := by
  have h:ValSMon (quotientOutA q) (idlInc hs) 0 (q s) := fun u => by
    induction u using MvPSr.adjTop
    rename_i ht
    rw [zero_add, idealInc5, quotientOutE hq, quotientOutE hq, add_comm]
    exact hsub _ _ hs ht
  rw [matEqInc _ hs]
  simpa using hΔ _ _ _ h
/-- 化简得MonoUF I E (mat282 Δ) J ℓ -/
theorem monoHs2 (hq:MonoUF I E q J ℓ) (hsub:AdmLocal3 I E q):MonoUF I E (mat282 Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ hvAux hm := by
    beta_reduce
    rw [matEqInc _ hs, matEqInc _ hs']
    simpa using hΔ _ _ _ (relBd11 hq.mono hs hs' h₁ h₂ hvAux hm)
  triA s u s' hs hs' hu := by
    beta_reduce
    rw [matEqInc _ (adm3 hs hs'), matEqInc _ hu]
    simpa using hΔ _ _ _ (idealAdm hq.mono hq.triA hs hs' hu)
  prime s i hs hi := by
    simpa using mat162 hΔ hq.mono hi hs (c := 0) fun t ht => by rw [inlHprimeEq hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have hvAux:(s.mapLabels (PathP.move g)).IsAdmissible (LocAux I E) := ⟨fun i => locMove (hs.1 i) hg, hs.2⟩
    simpa using add559 hΔ hq.mono hvAux hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have hvAux:(s.mapLabels fun x => x.add x').IsAdmissible (LocAux I E) := ⟨fun i => localA (hs.1 i) hx, hs.2⟩
    simpa using add559 hΔ hq.mono hvAux hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    add559 hΔ hq.mono (s₁ := s.withShifts fun i => s.β i+c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (idealZeroAddLe hΔ hq.mono hsub hs).trans (hq.le s hs)
end APF.FlatR.AddBelow
end
end

/- P.M10205 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open AddBelow in
/-- 选取函数Δ满足AdmLocal2 -/
theorem exLogPos (I:Finset BinIdx) (E:Finset ℝ) (J:ColFunct BinIdx) (haddAux:AdmLocal I E J)
    (hdiag:LocalVec I E J) (P:Finset ℕ) (hP: ∀ ℓ ∈ P, ℓ.Prime) (q:ℕ → ColFunct BinIdx)
    (hq: ∀ ℓ ∈ P, MonoUF I E (q ℓ) J ℓ ∧ AdmLocal3 I E (q ℓ) ∧ AdmLocal4 I E (q ℓ)) (hstar:AdmLocal2 I E J P q) :
    ∃ Δ:ℕ → ColFunct BinIdx, (∀ ℓ ∈ P, MonoUF I E (Δ ℓ) J ℓ ∧ AdmLocal I E (Δ ℓ) ∧ LocalVec I E (Δ ℓ)) ∧
      AdmLocal2 I E J P Δ := by
  classical
  have hw: ∀ ℓ:P, 0 < Real.log (ℓ:ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW: ∑ ℓ:P, Real.log (ℓ:ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono: ∀ ℓ:P, MatAdm I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have torsionPoints: ∀ {ρ:Type} [Fintype ρ] [DecidableEq ρ] {x:ρ → PathP BinIdx} (hx: ∀ j, LocAux I E (x j)) (β:ρ → ℝ),
      (AddBelow.idlInc (admA hx β), (∑ ℓ:P, Real.log (ℓ:ℕ)) * ∑ j, β j) ∈
        addSMon7 haddAux hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ:P, q ℓ (FCS.idSys x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨admA hx β⟩, rfl, hW ▸ belowVec hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (admA hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := sumBd47 (B := addSMon7 haddAux hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => quotientOutA (q ℓ))
    (fun ℓ a b => by
      induction a using MvPSr.adjTop
      rename_i hs
      induction b using MvPSr.adjTop
      rename_i ht
      rw [idealInc5, quotientOutE (hmono ℓ), quotientOutE (hmono ℓ), quotientOutE (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => by
      induction a using MvPSr.adjTop
      rename_i hs
      rw [idealInc5, quotientOutE (hmono ℓ), quotientOutE (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => by
      induction a using MvPSr.adjTop
      rename_i hs
      obtain ⟨x, β, hx, h⟩ := AddBelow.tendstoBd2 hs
      exact ⟨_, _, (torsionPoints hx β).1, fun ℓ => (quotientOutE (hmono ℓ) _).trans_le ((torsionPoints hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (rLeLog.1 hstar _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [quotientOutE (hmono ℓ)])
  let D':ℕ → MvPSr I E →+ ℝ := fun ℓ => if h:ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD: ∀ ℓ:P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => mat282 (D' ℓ), fun ℓ hℓ => ?_, rLeLog.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨monoHs2 (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, hsReduce _, fun x β hx => ?_⟩
    refine (matEqInc _ (admA hx β)).trans (rId3 hw (fun ℓ => ?_) (hB _ (torsionPoints hx β).1) _)
    rw [← matEqInc (D ℓ) (admA hx β)]
    exact (idealZeroAddLe (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (admA hx β)).trans ((torsionPoints hx β).2 ℓ)
  · refine (hB (AddBelow.idlInc hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, matEqInc _ hs]
end APF.FlatR
end
end

/- P.M12917 -/
section
noncomputable section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
open MvPolynomial APF.PPM.WCP
namespace SubsetMonomialMul2
variable {K:Type} [Field K] {m:ℕ}
/-- 以(v为首项构造elimInr7 -/
def elimInr7 {m:ℕ} (v:Fin 3) (w:inrE (depA 2 (m+1))):inrE fun _:Fin 3 => m+1 :=
  ⟨(v, w.1.2), w.2⟩
/-- 指定变量的代数求值 -/
def homLE (m:ℕ) (j:Fin 2) (v:Fin 3):psIdl K (depA 2 (m+1)) →ₐ[K] psIdl K fun _ :
    Fin 3 => m+1 :=
  aeval fun w => if w.1.1 = j then X (elimInr7 v w) else 0
/-- 分类核对ev的等式 -/
theorem singleEqCoord {p:ℕ} [Fact p.Prime] {S:Type} [CommRing S] [Algebra K S] (j:Fin 2)
    (v:Fin 3) (y:Pt p (Fin 3) S)
    (Q:psIdl K (depA 2 (m+1))) :
    ev K (depA 2 (m+1)) (Pi.single j (y v):Pt p (Fin 2) S) Q =
      ev K (fun _:Fin 3 => m+1) y (homLE m j v Q) := by
  have h:(ev K (depA 2 (m+1)) (Pi.single j (y v):Pt p (Fin 2) S)) =
      (ev K (fun _:Fin 3 => m+1) y).comp (homLE m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, depEqCoeff, homLE, aeval_X, Pi.single_apply]
    by_cases hw:w.1.1 = j
    · simp only [hw, ↓reduceIte, depEqCoeff]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q
/-- 对I归纳证homLE属于smDep2 -/
theorem homOfLEAuxL (p:ℕ) [Fact p.Prime] (j:Fin 2) (v:Fin 3)
    (I:ProjH (depA 2 (m+1))) :
    homLE (K := K) m j v (monomial I 1) ∈ smDep2 p (fun _:Fin 3 => m+1) K 1 (idlEqP p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show idlEqP p 1 (0:ProjH (depA 2 (m+1))) = 0 from map_zero _]
    simpa using powDep2 (p := p) (ω := (1:Fin 3 → ℝ)) (γ := 0)
        (Q := (0:psIdl K fun _:Fin 3 => m+1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, mLeAdd, SigDep.finsuppEqMul]
    refine mulDep3 ?_ ih
    rw [homLE, aeval_X]
    split_ifs with hw
    · have h := SigDep.depDep2 (p := p) (K := K) (ω := (1:Fin 3 → ℝ))
        (elimInr7 v w) n
      have hRangeNotMem:natBd p (elimInr7 v w) = natBd p w := rfl
      simpa [hRangeNotMem] using h
    · rw [zero_pow hn]
      exact zero_mem _
end SubsetMonomialMul2
open SubsetMonomialMul2
/-- 构造PrDep3所需见证 -/
theorem outPr10:Ar16 := by
  classical
  intro hparA hdegAux p _ K _ r m N G k v e g P hk hP hvAux hg
  obtain ⟨ψ, hMvP11, hNatDeg9, hMvP5⟩ := hparA p K r m v e
  obtain ⟨hMinpoly2, hNatEqDeg⟩ := hdegAux p K r m
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  have hN:(0:ℝ) ≤ N := Nat.cast_nonneg N
  have hr:(0:ℝ) ≤ r := Nat.cast_nonneg r
  have he:((((e:ℕ)+1:ℕ):ℝ)+1) ≤ r+1 := by
    have := e.isLt
    exact_mod_cast (by omega:(e:ℕ)+1+1 ≤ r+1)
  have hValueEqZero_15:((r:ℝ)+2)^3*(N+1) ≤ k := by exact_mod_cast hk
  have integer15:(N:ℝ) ≤ k := by
    have h:N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound:((r:ℝ)^2+1)*(((((e:ℕ)+1:ℕ):ℝ)+1)*N) +
      ((r:ℝ)^2+1)*1 ≤ k := by
    have h1:((r:ℝ)^2+1)*(((((e:ℕ)+1:ℕ):ℝ)+1)*N) ≤ ((r:ℝ)^2+1) *
        ((r+1)*N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono: ∀ {Q:psIdl K fun _:EncodingVar r => m+1} {γ γ':ℝ}, Q ∈ smDep p _ K 1 γ → γ ≤ γ' →
      Q ∈ smDep p _ K 1 γ' := fun h hγ => depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
  have hI0: ∀ I:ProjH (depA 2 (m+1)), 0 ≤ idlEqP p 1 I := fun I => degNonneg
      (fun _ => zero_le_one) I
  rw [hMvP5 P, eval10 _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← sfE ψ, singleEqCoord (![0, 1, 0] v) v (placeCarrier p K r m)]
  have poly117:D p K I P ∈ smDep p _ K 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp.1 (depMem I hP) a ha).trans (by linarith [hI0 I])
  have hAevalEqMulLeMulRight := hMinpoly2 v ((e:ℕ)+1) N (D p K I P) hN poly117
  have hBeq := homOfLEAuxL (K := K) p (![0, 1, 0] v) v I
  by_cases h1:1 ≤ idlEqP p 1 I
  · by_cases hIN:idlEqP p 1 I ≤ N
    · have mvP1019:ev K _ (placeCarrier p K r m) (homLE m (![0, 1, 0] v) v (monomial I 1)) ∈
          sm15 p K (m+1) k (placeCarrier p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (placeCarrier p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact depIffSupp3.2 fun a ha => (depIffSupp2.1 hBeq a ha).symm ▸ h1
        · refine depIffSupp.2 fun a ha => ?_
          rw [depIffSupp2.1 hBeq a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right mvP1019)
        (mono (hNatDeg9 _ _ (by positivity) hAevalEqMulLeMulRight) (by nlinarith))
    · have hz:D p K I P = 0 := by
        by_contra hNeA
        obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
        have h2 := depIffSupp.1 (depMem I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM: ∀ a ∈ (ev K _ (sigA p K m v ((e:ℕ)+1)) (D p K I P)).support,
        p^m*G ≤ a (succPos m) := by
      intro a ha
      have h2:g-((((e:ℕ)+1:ℕ):ℝ)+m+1)*idlEqP p 1 I ≤ (a (succPos m):ℝ)/(p:ℝ)^m :=
        smIffSig.1 hvAux I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3:(G:ℝ) ≤ g-((((e:ℕ)+1:ℕ):ℝ)+m+1)*idlEqP p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4:((p^m*G:ℕ):ℝ) ≤ a (succPos m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := SigDep.powDvdA2 hM
    have hDegLeMul:R ∈ smDep p _ K 1 (((((e:ℕ)+1:ℕ):ℝ)+1)*N) := by
      refine depIffSupp.2 fun b hb => ?_
      have hs:Finsupp.single (succPos m) (p^m*G)+b ∈
          (ev K _ (sigA p K m v ((e:ℕ)+1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := depIffSupp.1 hAevalEqMulLeMulRight _ hs
      rw [mLeAdd] at h5
      linarith [degNonneg (p := p) (dep := depA 3 (m+1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (succPos m) (p^m*G))]
    have hBle:ev K _ (placeCarrier p K r m) (homLE m (![0, 1, 0] v) v (monomial I 1)) ∈
        smDep p _ K 1 (((r:ℝ)^2+1)*1) :=
      hNatEqDeg 1 _ zero_le_one (depIffSupp.2 fun a ha => (depIffSupp2.1 hBeq a ha).le.trans h1.le)
    have hU:grpOver p (fun _:EncodingVar r => m+1) K (X (.inr (.inr (v, e))))^G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩^(p^m*G) := by
      rw [pow_mul, grpOver, aeval_X]
      simp [aevalId, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, hMvP11, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mulDep (hNatDeg9 _ R (by positivity) hDegLeMul) hBle) hbound)
end ExpBd.EffIneq.RationalAbc
end
end

/- P.M63695 -/
section
open scoped BigOperators
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 清分母合并商与差的条件 -/
private lemma oneLeAdd3 (v r:ℕ) (hvAux:0 < v) (hr:0 < r) :
    1 ≤ v/((v+r-1)/r) ∧ v/((v+r-1)/r) ≤ r ∧
      (v+r-1)/r*(v/((v+r-1)/r)) ≤ v ∧
      (1-2/(r:ℝ))*v-1 ≤
        ((v/((v+r-1)/r)-1:ℕ):ℝ)*((v+r-1)/r:ℕ) := by
  set q := (v+r-1)/r with hq
  set k := v/q with hk
  have hq1Aux:1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hr]; omega
  have hqv:q ≤ v := by
    have h1:v-1 ≤ r*(v-1) := Nat.le_mul_of_pos_left _ hr
    have h2:r*(v-1)+r = r*v := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hq]; apply Nat.div_le_of_le_mul
    omega
  have hrq:r*q ≤ v+r-1 := by
    rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
  have polynomialAeval_26:v ≤ r*q := by
    have := Nat.lt_mul_div_succ (v+r-1) hr
    rw [← hq, Nat.mul_succ] at this
    omega
  have hk1Aux:1 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hMulNonneg:k ≤ r := by
    rw [hk]; apply Nat.div_le_of_le_mul; linarith
  have hEquiv2:q*k ≤ v := by
    rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hlt:v < q*(k+1) := Nat.lt_mul_div_succ v (by omega)
  refine ⟨hk1Aux, hMulNonneg, hEquiv2, ?_⟩
  have hrR:(0:ℝ) < r := by exact_mod_cast hr
  have hlt':(v:ℝ)+1 ≤ q*(k+1) := by exact_mod_cast hlt
  have hMulEqLeMulOfOneLeLeft_14:(r:ℝ)*q+1 ≤ v+r := by
    have:r*q+1 ≤ v+r := by omega
    exact_mod_cast this
  rw [Nat.cast_sub hk1Aux, Nat.cast_one]
  have e1:(1-2/(r:ℝ))*v-1 = ((r-2)*v-r)/r := by
    field_simp
  rw [e1, div_le_iff₀ hrR]
  nlinarith [mul_le_mul_of_nonneg_left hlt' hrR.le]
/-- 选取w满足Pairwise -/
theorem groupbd:PrBd := by
  intro x r hx hr
  classical
  set S := x.primeFactors with hS
  set v := x.factorization with hvAux
  set q:ℕ → ℕ := fun p => (v p+r-1)/r with hq
  set k:ℕ → ℕ := fun p => v p/q p with hk
  set c:ℕ → Fin r := fun p => ⟨min (k p-1) (r-1), by omega⟩ with hc
  set u:Fin r → ℕ := fun e => ∏ p ∈ S with c p = e, p^q p with hu
  set w:ℕ := ∏ p ∈ S, p^(v p-q p*k p) with hw
  have hpos: ∀ p ∈ S, 0 < v p := fun p hp =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  have hprime: ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactA: ∀ p ∈ S, 1 ≤ k p ∧ k p ≤ r ∧ q p*k p ≤ v p ∧
      (1-2/(r:ℝ))*v p-1 ≤ ((k p-1:ℕ):ℝ)*(q p:ℝ) :=
    fun p hp => oneLeAdd3 (v p) r (hpos p hp) hr
  have hcp: ∀ p ∈ S, ((c p:Fin r):ℕ) = k p-1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hfactA p hp
    simp only [hc]
    omega
  refine ⟨w, u, ?_, ?_, ?_⟩
  ·
    have hU: ∏ e:Fin r, u e^((e:ℕ)+1) = ∏ p ∈ S, p^(q p*k p) := by
      calc ∏ e:Fin r, u e^((e:ℕ)+1)
          = ∏ e:Fin r, ∏ p ∈ S with c p = e, p^(q p*(((c p:Fin r):ℕ)+1)) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [hu, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2, pow_mul]
        _ = ∏ p ∈ S, p^(q p*(((c p:Fin r):ℕ)+1)) := Finset.prod_fiberwise S c _
        _ = ∏ p ∈ S, p^(q p*k p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [hcp p hp, Nat.sub_add_cancel (hfactA p hp).1]
    rw [hU, hw, ← Finset.prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne']
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.sub_add_cancel (hfactA p hp).2.2.1]
  ·
    intro e e' hee'
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp1.1) (hprime p' hp2.1)).2 ?_)
    rintro rfl
    exact hee' (hp1.2.symm.trans hp2.2)
  ·
    have hLogEqLogNonneg_2: ∀ p ∈ S, (p:ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (hprime p hp).ne_zero
    have hLog8:Real.log x = ∑ p ∈ S, (v p:ℝ)*Real.log p := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    have hLogEqLogExp:Real.log (AbcStatement.naturalRadical x) = ∑ p ∈ S, Real.log p := by
      rw [AbcStatement.naturalRadical, Nat.cast_prod, Real.log_prod hLogEqLogNonneg_2]
    have logNumberField_4: ∀ e, Real.log (u e) = ∑ p ∈ S with c p = e, (q p:ℝ)*Real.log p := by
      intro e
      rw [hu, Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (hLogEqLogNonneg_2 p (Finset.mem_filter.mp hp).1)
    have hsum: ∑ e:Fin r, ((e:ℕ):ℝ)*Real.log (u e) =
        ∑ p ∈ S, ((k p-1:ℕ):ℝ)*((q p:ℝ)*Real.log p) := by
      calc ∑ e:Fin r, ((e:ℕ):ℝ)*Real.log (u e)
          = ∑ e:Fin r, ∑ p ∈ S with c p = e,
              (((c p:Fin r):ℕ):ℝ)*((q p:ℝ)*Real.log p) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [logNumberField_4, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ S, (((c p:Fin r):ℕ):ℝ)*((q p:ℝ)*Real.log p) :=
            Finset.sum_fiberwise S c _
        _ = ∑ p ∈ S, ((k p-1:ℕ):ℝ)*((q p:ℝ)*Real.log p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hcp p hp]
    rw [hsum, hLog8, hLogEqLogExp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hl:0 ≤ Real.log p := Real.log_natCast_nonneg p
    have := mul_le_mul_of_nonneg_right (hfactA p hp).2.2.2 hl
    nlinarith
end ExpBd.EffIneq.RationalAbc
end

/- P.M94397 -/
section
open MvPolynomial
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 线性组合得Arithmetic.intHt x≤2 -/
private lemma mulBd123 {x:ℤ} (hx: |x| ≤ 3):Arithmetic.intHt x ≤ 2 := by
  have h1:(0:ℝ) < max 1 |(x:ℝ)| := lt_max_of_lt_left one_pos
  have h2:max 1 |(x:ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h:((|x| : ℤ):ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold Arithmetic.intHt
  linarith
/-- 线性组合得CharZeroH k Q J F -/
private lemma mulLeNonnegLeftBd {ι:Type} {k Q:ℕ} {J:ℝ} {F:MvPolynomial ι ℤ} (hQ:2*(Q:ℝ) ≤ J)
    (hd:F.totalDegree ≤ k) (hc: ∀ a, |F.coeff a| ≤ 3):CharZeroH k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (mulBd123 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith
/-- 分类证绝对值不超过一 -/
private lemma mvPLeOne14 {ι:Type} (i:ι) (a:ι →₀ ℕ)
    : |(X i:MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp
/-- 分类得|(abcFm r v).coeff a|≤2 -/
private lemma coeffBd21 (r:ℕ) (v:Fin 3)
    (a:EncodingVar r →₀ ℕ): |(abcFm r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (mvPLeOne14 _ a).trans (by norm_num)
  · exact (mvPLeOne14 _ a).trans (by norm_num)
  · show |(X (Sum.inl 0)+X (Sum.inl 1):MvPolynomial (EncodingVar r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0)+X (Sum.inl 1):MvPolynomial (EncodingVar r) ℤ).coeff a =
      (X (Sum.inl 0):MvPolynomial (EncodingVar r) ℤ).coeff a +
          (X (Sum.inl 1):MvPolynomial (EncodingVar r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [mvPLeOne14 (Sum.inl 0:EncodingVar r) a,
                                       mvPLeOne14 (Sum.inl 1:EncodingVar r) a])
/-- 分类得(abcFm r v).totalDegree≤1 -/
private lemma totalLeOne3 (r:ℕ) (v:Fin 3):(abcFm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [abcFm, totalDegree_X]
  · simp [abcFm, totalDegree_X]
  · simp only [abcFm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])
/-- 选取s实现积等式 -/
private lemma inrEqMonomial (r:ℕ) (v:Fin 3): ∃ s, (X (.inr (.inl v)) *
    ∏ e:Fin r, X (.inr (.inr (v, e)))^((e:ℕ)+1):MvPolynomial (EncodingVar r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩: ∃ s, (∏ e:Fin r, X (.inr (.inr (v, e)))^((e:ℕ)+1):MvPolynomial
      (EncodingVar r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s+t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1+s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩
/-- 用r^2+1控制连乘 -/
private lemma inrLePow2 (r:ℕ) (v:Fin 3):(X (.inr (.inl v)) *
    ∏ e:Fin r, X (.inr (.inr (v, e)))^((e:ℕ)+1):MvPolynomial (EncodingVar r) ℤ).totalDegree ≤
        r^2+1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h:(∏ e:Fin r, X (.inr (.inr (v, e)))^((e:ℕ)+1):MvPolynomial
      (EncodingVar r) ℤ).totalDegree ≤
      r*r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e:Fin r => (e:ℕ)+1) r
      (fun e _ => e.isLt)
  nlinarith
/-- 由stageFac推得hQLeLeRight -/
theorem hQLeLeRight:Ar62 := by
  intro r k Q J hk hQ
  have hQ':2*(Q:ℝ) ≤ J := hQ
  have hk1Aux:1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => mulLeNonnegLeftBd hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalLeOne3 r v).trans hk1Aux) ?_)
    exact (inrLePow2 r v).trans hk
  · obtain ⟨s, hs⟩ := inrEqMonomial r v
    classical
    rw [factorizationRelation, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := coeffBd21 r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact mulLeNonnegLeftBd hQ' (by simpa [stageFac, totalDegree_X] using hk1Aux)
        fun a => (mvPLeOne14 _ a).trans (by norm_num)
    · exact mulLeNonnegLeftBd hQ' (by simp [stageFac]) fun a => by
        classical
        simp only [stageFac, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact mulLeNonnegLeftBd hQ' (by simp [stageFac]) fun a => by
        classical
        simp only [stageFac, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact mulLeNonnegLeftBd hQ' ((totalLeOne3 r _).trans hk1Aux)
        fun a => (coeffBd21 r _ a).trans (by norm_num)
end ExpBd.EffIneq.RationalAbc
end

/- P.M10113 -/
section
open MvPolynomial
open APF.PPM.WCP
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 将idlEqP化为和 -/
private theorem add536 (p:ℕ) [Fact p.Prime] (n:ℕ) (ω:Fin 2 → ℝ) (x:ProjH (depA 2 n)) :
    idlEqP p ω x = ω 0*idlEqP p (valLtOne2 {0}) x+ω 1*idlEqP p (valLtOne2 {1}) x := by
  simp [depE, Fin.sum_univ_two, valLtOne2]
/-- 多项式估算估计和的上界 -/
private theorem addBd381 {t₀ t₁ x₀ x₁ D N:ℝ} (ht₀:0 ≤ t₀) (hLe_111:t₀ ≤ 1/4) (ht₁:0 ≤ t₁)
    (hLe_132:t₁ ≤ 1/4) (hx₀:x₀ ≤ N-D) (hx₁:x₁ ≤ N-D) (hx:x₀+x₁ ≤ N) (hDN:2*D ≤ N) :
    t₀*x₀+t₁*x₁ ≤ (t₀+t₁)*D+(N-2*D)/4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hLe_132) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hLe_111) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hLe_111) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hLe_132)
      (sub_nonneg.2 h₁)]
/-- 用差控制和 -/
private theorem powLeAdd {e m D:ℕ} (hm:1 ≤ m) (he:1 ≤ e)
    (hG:4*(m+1)^2*(e+1) ≤ e*D) :
    ((e*D-4*(m+1)^2*(e+1):ℕ):ℝ)+(e+m+2) ≤
      (((e+1:ℕ):ℝ)-1)*D-(((e+1:ℕ):ℝ)+m+1)*(4*m+3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm':(1:ℝ) ≤ m := by exact_mod_cast hm
  have heAux:(1:ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' heAux zero_le_one (by linarith)]
/-- 用addBd381推出PrResolution -/
theorem rkLePosLeft:Ar3 := by
  intro presheaf2 hdAux p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [sm171, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, hPv⟩ := hP
  have hk':(r+2)^3*(N+1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have integer15:(N:ℝ) ≤ k := by
    have:N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N+1) (by positivity))) hk'
    exact_mod_cast this
  have real53:mvP118 p K r m P ∈ smDep p _ K 1 k :=
    depIffSupp.2 fun a ha => (depIffSupp.1 ((presheaf2 p K r m).1 1 N P hPN) a ha).trans integer15
  have hScEqBy_3:mvP118 p K r m P ∈ smDep p _ K τ (stageBd D N κ τ 0) := by
    refine (presheaf2 p K r m).1 τ _ P (depIffSupp.2 fun a ha => ?_)
    have h1 := depIffSupp.1 hPN a ha
    have h0 := depIffSupp.1 (hPi 0) a ha
    have h1Aux := depIffSupp.1 (hPi 1) a ha
    rw [add536] at h1 ⊢
    rw [stageBd]
    exact addBd381 (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h1Aux)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨real53, hScEqBy_3⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0:stageMult r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (mvP118 p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) real53
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG:4*(m+1)^2*((e:ℕ)+1) ≤ (e:ℕ)*D := by
    simp only [stageMult] at h0; omega
  have he:1 ≤ (e:ℕ) := by
    rcases Nat.eq_zero_or_pos (e:ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have hvAux := hPv v ((e:ℕ)+1) (by omega) (by omega)
  have hdivAux := hdAux p K r m N (stageMult r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN hvAux
    (by simpa [stageMult] using powLeAdd hm he hG)
  simpa [stageFac] using hdivAux
end ExpBd.EffIneq.RationalAbc
end

/- P.M58921 -/
section
open MvPolynomial
noncomputable section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
open APF.PPM.WCP
open APF.ResGeo (PFC)
/-- 改写得P∈sm122 p K m v e g' -/
private theorem pMemSm3 {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {m:ℕ} {v:Fin 3}
    {e:ℕ} {g g':ℝ}
    {P:psIdl K (depA 2 (m+1))} (h:P ∈ sm122 p K m v e g) (hg:g' ≤ g) :
        P ∈ sm122 p K m v e g' := by
  refine smIffSig.2 fun I => ?_
  have hI := smIffSig.1 h I
  rw [sm101, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)
/-- 推出D p K I P∈sm171 p K r m d N -/
private theorem zeroLeOneHiMem {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {r m d i N:ℕ}
    {P:psIdl K (depA 2 (m+1))} (hr:r < p) (hi:1 ≤ i) (hPN:P ∈ smDep2 p _ K 1 N)
    (hPj: ∀ j:Fin 2, P ∈ smDep p _ K (valLtOne2 {j}) (N-d-i))
    (hPv: ∀ (v:Fin 3) (e:ℕ), ¬ p ∣ e → P ∈ sm122 p K m v e ((e-1)*d))
    {I:ProjH (depA 2 (m+1))} (hI:idlEqP p 1 I ≤ 4*m+3) :
        D p K I P ∈ sm171 p K r m d N := by
  have h1:0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hi':(1:ℝ) ≤ i := by exact_mod_cast hi
  simp only [sm171, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he torsionPoints_2 => ?_⟩
  · have hD := depMem I (depIffSupp.2 fun a ha => (depIffSupp2.1 hPN a ha).le)
    exact depIffSupp.2 fun a ha => (depIffSupp.1 hD a ha).trans (by linarith)
  · have hj:0 ≤ idlEqP p (valLtOne2 {j}) I := degNonneg
      (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    have hD := depMem I (hPj j)
    exact depIffSupp.2 fun a ha => (depIffSupp.1 hD a ha).trans (by linarith)
  · have hpe: ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine pMemSm3 (smMem31 (hPv v e hpe) I) ?_
    have:(0:ℝ) ≤ e+m+1 := by positivity
    nlinarith
/-- 构造CardFac所需见证 -/
theorem szVal:CardH := by
  intro aux elim r m d i N T hT hm hi hN hAddLeFoldl p _ hr hκ
  obtain ⟨P, hP0, hPN, hPj, hPv⟩ := aux p (PFC p) m d i N T hT hm hi hAddLeFoldl
  obtain ⟨h, δ, listLog, hh, hδ, hI⟩ := elim p (PFC p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, listLog, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (rMemSm hPN (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (zeroLeOneHiMem hr hi hPN hPj hPv ?_) hA
  push_cast at hIc
  linarith
end ExpBd.EffIneq.RationalAbc
end
end

/- P.M65465 -/
section
noncomputable section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open MvPolynomial APF.PPM.WCP
open APF.PPM.WCP.SigDep (elimInrDep2 evalEqRename wittEqEval renameSmDep)
section
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m:ℕ)
omit [Fact p.Prime] in
/-- 把mvP118化为重标号 -/
private theorem mvPRename7 :
    mvP118 p K r m = rename (elimInrDep2 (Sum.inl:Fin 2 → EncodingVar r)
      (natural37 := depA 2 (m+1)) (dep := fun _:EncodingVar r => m+1) fun _ => rfl) :=
  evalEqRename (p := p) _
/-- 把维特映射化为aevalId -/
private theorem wittEqEval5 (i:Fin 2) :
    WittVector.map (mvP118 p K r m).toRingHom (aevalId p (depA 2 (m+1)) K i) =
      aevalId p (fun _:EncodingVar r => m+1) K (.inl i) := by
  rw [mvPRename7]
  exact wittEqEval _ i
/-- 按定义，把mvP118化为grpOver -/
private theorem mvPEqOver (f:MvPolynomial (Fin 2) K) :
    mvP118 p K r m (grpOver p _ K f) = grpOver p _ K (rename Sum.inl f) := by
  have key:(mvP118 p K r m).comp (grpOver p (depA 2 (m+1)) K) =
      (grpOver p (fun _:EncodingVar r => m+1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittEqEval5 p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f
omit [Fact p.Prime] in
/-- 改写证mvP118属于smDep -/
private theorem mvPDep5 (τ:EncodingVar r → ℝ) (γ:ℝ) (P:psIdl K (depA 2 (m+1)))
    (hP:P ∈ smDep p _ K (fun i => τ (.inl i)) γ):mvP118 p K r m P ∈ smDep p _ K τ γ := by
  rw [mvPRename7]
  exact renameSmDep (ω := τ) _ hP
end
/-- 构造ar103的见证 -/
theorem ar103:PrCarrier2 := fun p _ K _ r m =>
  ⟨mvPDep5 p K r m, mvPEqOver p K r m⟩
end ExpBd.EffIneq.RationalAbc
end
end

/- P.M77618 -/
section
open MvPolynomial
open APF.PPM.WCP
noncomputable section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 用向量定义mvP450 -/
private def mvP450 (r:ℕ) (v:Fin 3) (e:Fin r):Fin 3 → MvPolynomial (EncodingVar r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e')))^((e':ℕ)+1)]
/-- 分类时用r^2+1控制总次 -/
private theorem mvPLePow10 (r:ℕ) (v:Fin 3) (e:Fin r) (l:Fin 3) :
    (mvP450 r v e l).totalDegree ≤ r^2+1 := by
  have hX: ∀ x:EncodingVar r, (X x:MvPolynomial (EncodingVar r) ℤ).totalDegree ≤ r^2+1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2: ∑ e':Fin r, ((e':ℕ)+1) ≤ r^2 := by
    calc ∑ e':Fin r, ((e':ℕ)+1) ≤ ∑ cplx28:Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r^2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1:(∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))):MvPolynomial (EncodingVar r) ℤ)^((e':ℕ)+1)).totalDegree ≤
          ∑ e':Fin r, ((e':ℕ)+1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega
/-- 选取ψ满足有界条件 -/
theorem evalIdEval2:PrCarrier := by
  intro p _ K _ r m v e
  set U := aevalId p (fun _:EncodingVar r => m+1) K
  set z:Pt p (Fin 3) (psIdl K fun _:EncodingVar r => m+1) := fun l => aeval U
      (mvP450 r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [depEqCoeff]
    simp [hz, mvP450, U, aevalId, succPos]
  · intro γ Q _ hQ
    have hzI: ∀ l, WVD.AnalyticAtH (dep4 p (fun _:EncodingVar r => m+1) K (m+1) Finset.univ)
        ((r^2+1:ℕ):ℤ) m (z l) := by
      intro l
      have hu: ∀ i, WVD.AnalyticAtH (dep4 p (fun _:EncodingVar r => m+1) K
          (m+1) Finset.univ) 1 m (U i) :=
        fun i => (depMem3 Finset.univ i m).ofeqA (by simp)
      have h := ArFm.totalEval SigDep.monotoneDep zero_le_one hu
          (mvPLePow10 r v e l)
      simpa using h
    have := SigDep.depMemDep (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (evalId5L fun i => ?_) P
    have hmapAux: ∀ l:Fin 3, WittVector.truncate (m+1)
        (WittVector.map (ev K (depA 3 (m+1)) z:psIdl K (depA 3 (m+1)) →+* _)
            (aevalId p (depA 3 (m+1)) K l)) =
          WittVector.truncate (m+1) (z l) := fun l => wittVecE2 (K := K)
              (dep := depA 3 (m+1)) z l
    have hR:aeval U ((X (.inr (.inl v)):MvPolynomial (EncodingVar r) ℤ) *
        ∏ e':Fin r, X (.inr (.inr (v, e')))^((e':ℕ)+1)) =
        z 1^((e:ℕ)+1)*z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)):MvPolynomial (EncodingVar r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e')))^((e':ℕ)+1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e':Fin r => (X (.inr (.inr (v, e'))):MvPolynomial (EncodingVar r) ℤ) ^
              ((e':ℕ)+1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel:WittVector.truncate (m+1) (placeCarrier p K r m v) =
        WittVector.truncate (m+1) (aeval U (abcFm r v)) -
          WittVector.truncate (m+1) (z 1)^((e:ℕ)+1)*WittVector.truncate
              (m+1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0:z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, mvP450]
    show WittVector.truncate (m+1) (U (.inl i)) = WittVector.truncate (m+1) _
    simp only [Pi.add_apply, Pt.map, sigA]
    fin_cases v <;> fin_cases i <;> simp [APF.PPM.sig] <;> simp only
        [hmapAux, h0] <;> simp_all [abcFm]
end ExpBd.EffIneq.RationalAbc
end
end

/- P.M41035 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
open MvPolynomial APF.PPM.WCP
/-- 分类时用r^2+1控制总次 -/
private theorem totalLePow (r:ℕ) (v:Fin 3) :
    (factorizationRelation r v).totalDegree ≤ r^2+1 := by
  have hform:(abcFm r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [abcFm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have hprodA:(∏ e:Fin r, (X (.inr (.inr (v, e))):MvPolynomial (EncodingVar r) ℤ) ^
      ((e:ℕ)+1)).totalDegree
      ≤ r^2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e:Fin r, ((X (.inr (.inr (v, e))):MvPolynomial (EncodingVar r) ℤ) ^
        ((e:ℕ)+1)).totalDegree
        ≤ ∑ _e:Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r^2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (hform.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega
section Prime
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (m:ℕ)
omit [Fact (Nat.Prime p)] in
/-- 化简验证WVD.AnalyticAtH -/
private theorem univGt {ι:Type} [Fintype ι] [DecidableEq ι] (i:ι) :
    WVD.AnalyticAtH (dep4 p (fun _:ι => m+1) K (m+1) Finset.univ) 1 m
        (aevalId p (fun _:ι => m+1) K i) :=
  (depMem3 (p := p) (K := K) (dep := fun _:ι => m+1)
      (n := m+1) Finset.univ i m).ofeqA (by simp)
/-- 用add推出WVD.AnalyticAtH -/
private theorem univSig (v:Fin 3) (e:ℕ) (l:Fin 2) :
    WVD.AnalyticAtH (dep4 p (depA 3 (m+1)) K (m+1) Finset.univ) ((e+1:ℕ):ℤ) m
        (sigA p K m v e l) := by
  set z := aevalId p (depA 3 (m+1)) K
  have hm := SigDep.monotoneDep (p := p) (dep := depA 3 (m+1)) (K := K) (n := m+1)
      (T := Finset.univ)
  have hA:WVD.AnalyticAtH (dep4 p (depA 3 (m+1)) K (m+1) Finset.univ) ((e+1:ℕ):ℤ) m
      (z 1^e*z 2) :=
    (((univGt p K m 1).pow e).mul (univGt p K m 2)).ofeqA (by push_cast; ring)
  have hB:WVD.AnalyticAtH (dep4 p (depA 3 (m+1)) K (m+1) Finset.univ) ((e+1:ℕ):ℤ) m (z 0) :=
    (univGt p K m 0).mono hm (by omega)
  have hC:WVD.AnalyticAtH (dep4 p (depA 3 (m+1)) K (m+1) Finset.univ) ((e+1:ℕ):ℤ) m
      (z 1^e*z 2-z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.exAlgClos
  have hxo:sigA p K m v e l = ![![z 1^e*z 2, z 0, z 1^e*z 2-z 0] v,
      ![z 0, z 1^e*z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB
/-- 环化简验证WVD.AnalyticAtH -/
private theorem univGt7 (r:ℕ) (v:Fin 3) :
    WVD.AnalyticAtH (dep4 p (fun _:EncodingVar r => m+1) K (m+1) Finset.univ) ((r^2+1:ℕ):ℤ) m
      (placeCarrier p K r m v) :=
  (ArFm.totalEval (SigDep.monotoneDep) zero_le_one (univGt p K m)
      (totalLePow r v)).ofeqA
    (by push_cast; ring)
end Prime
/-- 化简证ev属于smDep -/
theorem leSig:PrDep4 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := SigDep.depMemDep (fun _ => le_rfl) (fun l => univSig p K m v e l) hP
    simpa using h
  · have h := SigDep.depMemDep (fun _ => le_rfl) (fun l => univGt7 p K m r l) hQ
    simpa using h
end ExpBd.EffIneq.RationalAbc
end

/- P.M34862 -/
section
noncomputable section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
open MvPolynomial APF.PPM.WCP
open APF.ResGeo (PFC)
section Lemmas
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {ι:Type} {dep:ι → ℕ}
omit [Fact (Nat.Prime p)] in
/-- 改写证x*y属于积 -/
private theorem mulDep2 {S:Submodule K (psIdl K dep)} {γ γ':ℝ} {x y:psIdl K dep}
    (hx:x ∈ S*smDep p dep K 1 γ) (hy:y ∈ smDep p dep K 1 γ') :
    x*y ∈ S*smDep p dep K 1 (γ+γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mulDep hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂
/-- 比较smDep在γ和γ'处 -/
private theorem depBd9 {γ γ':ℝ} (h:γ ≤ γ'):smDep p dep K 1 γ ≤ smDep p dep K 1 γ' :=
  fun _ hx => SuppWt.qMemDep2 (fun _ => le_rfl) h hx
/-- 显式界中有M*N≤P*Q -/
private theorem mulBd120 {M N P Q:Submodule K (psIdl K dep)} (h₁:M ≤ P) (h₂:N ≤ Q) :
    M*N ≤ P*Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
end Lemmas
/-- 用qDep推出PrCarrier3 -/
theorem hkLePow:Ar11 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk':r+4*κ+2 ≤ k := by
    have h1:r+2 ≤ (r+2)^3 := Nat.le_self_pow (by norm_num) _
    have h2:(r+2)^3 ≤ (r+2)^3*(N+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minSize at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have hDepPos_3: ∀ l:EncodingVar r, 1 ≤ (fun _:EncodingVar r => m+1) l := fun _ => Nat.le_add_left 1 m
  set T:psIdl (PFC p) (fun _:EncodingVar r => m+1) :=
    grpOver p _ (PFC p) ((X (.inl 1)*(X (.inl 0)+X (.inl 1)))^(2*κ+1)) with hT
  have cofNorm:T ∈ smDep p _ (PFC p) 1 ((2*(2*κ+1):ℕ):ℝ) := by
    have hl:(X (.inl 1)*(X (.inl 0)+X (.inl 1)):MvPolynomial (EncodingVar r)
        (PFC p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact SuppWt.qDep (grpDep (p := p) (K := PFC p) hDepPos_3 (hl.pow (2*κ+1)))
  have ncard5:T ∈ smDep p _ (PFC p) 1 k :=
    SuppWt.qMemDep2 (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega:2*(2*κ+1) ≤ k)) cofNorm
  have hLe_103:T ∈ smDep p _ (PFC p) τ ((2*κ+1)/2) := by
    refine depIffSupp.2 fun a ha => ?_
    have h1 := suppLeSumLe (p := p) (ω' := fun _ => (1/4:ℝ)) (fun l => (hτ l).2) a
    rw [SuppWt.mul103] at h1
    have h2 := depIffSupp.1 cofNorm a ha
    push_cast at h2
    linarith
  have key: ∀ (ℓ:MvPolynomial (Fin 2) (PFC p)) (q₁ q₂:MvPolynomial (Fin 2) (PFC p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2*(2*κ+1)-δ) → q₂.IsHomogeneous
          (2*(2*κ+1)-(3*κ+2)) →
      (X 1*(X 0+X 1))^(2*κ+1) = h*q₁+ℓ^(3*κ+2)*q₂ →
      ∀ V, V = grpOver p _ (PFC p) (rename Sum.inl ℓ)^(3*κ+2) →
      T ∈ (Submodule.span (PFC p) {V} ⊔ sm15 p (PFC p) (m+1) k (placeCarrier p (PFC p) r m) ⊔
        sm89 p (PFC p) r m D N κ k τ 1)*smDep p _ (PFC p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have hTe:T = mvP118 p (PFC p) r m (grpOver p _ (PFC p) h)*grpOver p _ (PFC p) (rename Sum.inl q₁) +
        V*grpOver p _ (PFC p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => grpOver p (fun _:EncodingVar r => m+1) (PFC p) (rename Sum.inl f)) e
      rw [hV, (hU p (PFC p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA:mvP118 p (PFC p) r m (grpOver p _ (PFC p) h) ∈
        sm89 p (PFC p) r m D N κ k τ 1*smDep p _ (PFC p) 1 (δ:ℝ) := by
      have := Submodule.mem_map_of_mem (f := (mvP118 p (PFC p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine mulBd120 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (PFC p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (PFC p) r m).1 1 δ P hP
    have real85:grpOver p _ (PFC p) (rename Sum.inl q₁) ∈ smDep p _ (PFC p) 1
        ((2*(2*κ+1)-δ:ℕ):ℝ) :=
      SuppWt.qDep (grpDep hDepPos_3 (hq₁.rename_isHomogeneous))
    have hGrpOver8:grpOver p _ (PFC p) (rename Sum.inl q₂) ∈ smDep p _ (PFC p) 1 k :=
      SuppWt.qMemDep2 (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega:2*(2*κ+1) -
                                                            (3*κ+2) ≤ k))
        (SuppWt.qDep (grpDep hDepPos_3 (hq₂.rename_isHomogeneous)))
    rw [hTe]
    refine add_mem ?_ ?_
    · refine mulBd120 le_sup_right (depBd9 ?_) (mulDep2 hA real85)
      have:δ+(2*(2*κ+1)-δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) hGrpOver8
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨ncard5, hLe_103⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [stageMult] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1:psIdl (PFC p) fun _:EncodingVar r => m+1)))) ncard5
  · have hPowEqInvMulCancel:δ ≤ 2*κ+1 := by omega
    have hAdd120:δ+(3*κ+2) ≤ 2  * (2*κ+1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   SuppWt.isHomEqPow2 h0 hh hPowEqInvMulCancel hAdd120
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [stageFac, stageMult, abcFm])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   SuppWt.isHomEqPow3 h0 hh hPowEqInvMulCancel hAdd120
      exact key (X 0+X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [stageFac, stageMult, abcFm])
end ExpBd.EffIneq.RationalAbc
end
end

/- P.M64596 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable (T:Arithmetic.FinRules)
/-- 取Pt为T.V×Bool -/
def Pt:Type := T.V × Bool
/-- 赋予Pt T零元 -/
instance:Zero (Pt T) := ⟨(T.o, false)⟩
/-- 由G.DepTight构造RelativeAt -/
abbrev RelativeAt:Type := G.DepTight T.dep (Pt T)
/-- 定义SrLam -/
def RelativeAt.SrLam (m:ℕ) (a:RelativeAt T):Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1/2 ≤ a.s β ∨ 1/2 ≤ a.t β) ∧
  |a.β| ≤ 2*(m:ℝ)^3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
/-- 要求a.y=0∧a.s≤a.t -/
def RelativeAt.DistH (a:RelativeAt T):Prop := a.y = 0 ∧ a.s ≤ a.t
/-- 逐分支定义relativeAt2 -/
def RelativeAt.relativeAt2:Option T.V → RelativeAt T → Prop
  | some z, a => a.y = (z, true) ∨ RelativeAt.DistH T a
  | none, a => a.y.2 = false
/-- 由x.accCard构造up -/
def up (s:UFRep) (b:Bool) (x:sm6 (Arithmetic.IhCases T.ι T.V)):sm6 (RelativeAt T) :=
  x.accCard fun a => G.UFRep.S T.dep s (G.ptA (fun v => ((v, b):Pt T)) a)
/-- RelativeAr含𝔏及rk -/
structure RelativeAr (s:UFRep) (m:ℕ) (dp:T.V → T.ι → ℝ) (w:ℕ) (ε:ℝ):Type 1 where
  𝔏:Type
  [rk:CRL 𝔏]
  val:RelativeAt T → 𝔏
  Ψ:Option T.V → 𝔏 → ℝ
  io:𝔏 → 𝔏 → ℝ
  ixA:Arithmetic.SmRules T.ι T.V → Arithmetic.MatAct T.ι T.V → 𝔏 → 𝔏 → ℝ
  hEvalNonneg: ∀ x x':sm6 (RelativeAt T), 0 ≤ io (x.eval val) (x'.eval val)
  finBd2: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', ixA r f S S' ≤ dp r.z f.ϖ*(f.g*s.N)*RLat.rel S S'
  addBd25: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', ixA r f S S'' ≤ ixA r f S S'+ixA r f S' S''
  valLeAdd2: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x':sm6 (RelativeAt T)) S, ixA r f (x.eval val ⊔ x'.eval val) S ≤
    ixA r f (x.eval val) S+ixA r f (x'.eval val) S+io (x.eval val) (x'.eval val)
  valLeAdd: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x':sm6 (RelativeAt T)) S, ixA r f S (x.eval val ⊓ x'.eval val) ≤
    ixA r f S (x.eval val)+ixA r f S (x'.eval val)+io (x.eval val) (x'.eval val)
  top: ∀ v (x:sm6 (RelativeAt T)), x.ForAllA (RelativeAt.SrLam T m) → saMvP2 x ≤ w → Ψ v (x.eval val) ≤ ε
  fromColsBound: ∀ v (x x':sm6 (RelativeAt T)), Ψ v (x.eval val)+Ψ v (x'.eval val)+io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val)+Ψ v (x.eval val ⊓ x'.eval val)+ε
  valuationPrimesMulVecLin: ∀ v a, RelativeAt.SrLam T m a → RelativeAt.relativeAt2 T v a → -ε ≤ Ψ v (val a)
  con: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ixA r f (val (G.UFRep.opTgt T.dep s ((r.z, true):Pt T) {f.ϖ} r.θ))
    (val (G.UFRep.opTgt T.dep s (0:Pt T) {f.ϖ} (f.g+r.θ))) ≤ ε
  bLeFinrank: ∀ r ∈ T.rules, ∀ x x':sm6 (RelativeAt T), x.ForAllA (RelativeAt.SrLam T m) → x'.ForAllA (RelativeAt.SrLam T m) → x.ForAllA (RelativeAt.relativeAt2 T (some r.z)) →
    x'.ForAllA (RelativeAt.relativeAt2 T none) → saMvP2 x+saMvP2 x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ*(f.g*s.N)).sum-r.γ*s.N)*RLat.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => ixA r f (x.eval val) (x'.eval val)).sum-Ψ (some r.z) (x.eval val)-Ψ none (x'.eval val)+ε
/-- 定义gi38x48x0 -/
instance gi38x48x0:projectionType112 @RelativeAr.rk := @RelativeAr.rk
/-- 用saMvP2 x*ε控制绝对值 -/
def RelativeAr.DepAll2 {s:UFRep} {m:ℕ} {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ} (L:RelativeAr T s m dp w ε)
    (𝒲:List (sm6 (RelativeAt T))) {p:ℕ} [Fact p.Prime] [NeZero p]
    {W:ResGeo.ResGG p} (ζ:Ultralimits.BotCases W T.n) (σ:ℝ) (E:G.mat2 T.dep → ResGeo.MSS → ZMod (p^T.n))
    (submoduleZMod_12:T.V → T.ι → ZMod (p^T.n)):Prop :=
  ∀ x ∈ 𝒲, |RLat.val (x.eval L.val) -
    RLat.val ((x.map (G.DepTight.map fun v:Pt T => submoduleZMod_12 v.1)).eval (G.prodGt2 ζ E σ))| ≤ saMvP2 x*ε
variable {T}
/-- 要求组合wf与tau等条件 -/
structure OrderHypotheses (T:Arithmetic.FinRules) (s:UFRep) (m:ℕ):Prop where
  wf:T.ArBd
  tau: ∀ l, T.τ l ≤ 1
  k:T.k ≤ m
  A:s.A ≤ m
  e:s.ε ≤ 1
  N:s.N ≤ 1
  subsetAdjoinInlMem:1 ≤ m*s.N
variable (T)
/-- 用求值定义ev -/
def RelativeAr.ev {s:UFRep} {m:ℕ} {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ} (L:RelativeAr T s m dp w ε) (b:Bool)
    (x:sm6 (Arithmetic.IhCases T.ι T.V)):L.𝔏 :=
  (up T s b x).eval L.val
end Arithmetic.E.AtomRulesTh
end
end

/- P.M62161 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
/-- 分情形估计求值的上界 -/
private theorem depBd30 (T:Arithmetic.FinRules) (s:UFRep) {𝔏:Type} [Lattice 𝔏]
    (val:RelativeAt T → 𝔏) (a:Arithmetic.IhCases T.ι (Pt T)) :
    (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s:sm6 (RelativeAt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20, G.UFRep.psIdl, sm6.eval20]
    exact sup_le inf_le_left inf_le_left
/-- 对x归纳估计求值的上界 -/
theorem evalLeDep (T:Arithmetic.FinRules) (s:UFRep) {𝔏:Type} [Lattice 𝔏]
    (val:RelativeAt T → 𝔏) (b:Bool) (x:sm6 (Arithmetic.IhCases T.ι T.V)) :
    (up T s b x).eval val ≤ (G.UFRep.M T.dep s:sm6 (RelativeAt T)).eval val := by
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBd30 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
/-- 分情形时用val控制求值 -/
theorem depLeSingle (T:Arithmetic.FinRules) (s:UFRep) {𝔏:Type} [Lattice 𝔏]
    (val:RelativeAt T → 𝔏) (β:G.InrD T.dep) :
    (G.UFRep.M T.dep s:sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have hDep5 (β:G.InrD T.dep) :
      (G.UFRep.dep7 T.dep s β:sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
    exact inf_le_right
  unfold G.UFRep.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (hDep5 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((sm6.smIffEval2 val).1 le_rfl).1
    · exact ((sm6.smIffEval2 val).1 le_rfl).2 _ (List.mem_map_of_mem hm)
/-- 由eval20推得atomLeEval -/
theorem atomLeEval (T:Arithmetic.FinRules) (s:UFRep) {𝔏:Type} [Lattice 𝔏]
    (val:RelativeAt T → 𝔏) (r:Arithmetic.SmRules T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, sm6.evalId8]
  refine ⟨((sm6.smIffEval _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← sm6.eval20]
  exact ((sm6.smIffEval _).1 le_rfl).2 _ (List.mem_map_of_mem hf)
end ExpBd.DepSmall
end
end

/- P.M66795 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable (T:Arithmetic.FinRules)
/-- 取ExpCarrier8为T.V×Bool -/
def ExpCarrier8:Type := T.V × Bool
/-- 赋予ExpCarrier8 T零元 -/
instance:Zero (ExpCarrier8 T) := ⟨(T.o, false)⟩
/-- 由G.DepTight构造DepCarrier -/
abbrev DepCarrier:Type := G.DepTight T.dep (ExpCarrier8 T)
/-- 定义NatAbsMin -/
def DepCarrier.NatAbsMin (m:ℕ) (a:DepCarrier T):Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1/2 ≤ a.s β ∨ 1/2 ≤ a.t β) ∧
    |a.β| ≤ 2*(m:ℝ)^3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
/-- 要求a.y=0∧a.s≤a.t -/
def DepCarrier.DistH (a:DepCarrier T):Prop := a.y = 0 ∧ a.s ≤ a.t
/-- 逐分支定义depCarrier -/
def DepCarrier.depCarrier:Option T.V → DepCarrier T → Prop
  | some z, a => a.y = (z, true) ∨ DepCarrier.DistH T a
  | none, a => a.y.2 = false
/-- 由x.accCard构造smCarrier -/
def smCarrier (s:UFRep) (b:Bool) (x:sm6 (Arithmetic.IhCases T.ι T.V)):sm6 (DepCarrier T) :=
  x.accCard fun a => G.UFRep.S T.dep s (G.ptA (fun v => ((v, b):ExpCarrier8 T)) a)
/-- NumRed含carrier及value -/
structure NumRed (s:UFRep) (m:ℕ) (dp:T.V → T.ι → ℝ) (w:ℕ) (ε:ℝ):Type 1 where
  carrier:Type
  [liouville86:CRL carrier]
  value:DepCarrier T → carrier
  slope:Option T.V → carrier → ℝ
  carrier8:carrier → carrier → ℝ
  arithmeticCarrier:Arithmetic.SmRules T.ι T.V → Arithmetic.MatAct T.ι T.V → carrier → carrier → ℝ
  hCarrierNonneg: ∀ x x':sm6 (DepCarrier T), 0 ≤ carrier8 (x.eval value) (x'.eval value)
  rules2: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    arithmeticCarrier r f S S' ≤ dp r.z f.ϖ*(f.g*s.N)*RLat.rel S S'
  hSMemL: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    arithmeticCarrier r f S S'' ≤ arithmeticCarrier r f S S'+arithmeticCarrier r f S' S''
  hSmMem2: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x':sm6 (DepCarrier T)) S,
    arithmeticCarrier r f (x.eval value ⊔ x'.eval value) S ≤
      arithmeticCarrier r f (x.eval value) S+arithmeticCarrier r f (x'.eval value) S +
        carrier8 (x.eval value) (x'.eval value)
  hSmMem: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x':sm6 (DepCarrier T)) S,
    arithmeticCarrier r f S (x.eval value ⊓ x'.eval value) ≤
      arithmeticCarrier r f S (x.eval value)+arithmeticCarrier r f S (x'.eval value) +
        carrier8 (x.eval value) (x'.eval value)
  maxLeAdd: ∀ v (x:sm6 (DepCarrier T)), x.ForAllA (DepCarrier.NatAbsMin T m) → saMvP2 x ≤ w →
    slope v (x.eval value) ≤ ε
  submoduleDepCarrier_2: ∀ v (x x':sm6 (DepCarrier T)),
    slope v (x.eval value)+slope v (x'.eval value)+carrier8 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value)+slope v (x.eval value ⊓ x'.eval value)+ε
  hSlopeBd: ∀ v a, DepCarrier.NatAbsMin T m a → DepCarrier.depCarrier T v a → -ε ≤ slope v (value a)
  rulesA: ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    arithmeticCarrier r f (value (G.UFRep.opTgt T.dep s ((r.z, true):ExpCarrier8 T) {f.ϖ}
        r.θ))
      (value (G.UFRep.opTgt T.dep s (0:ExpCarrier8 T) {f.ϖ} (f.g+r.θ))) ≤ ε
  liouville: ∀ r ∈ T.rules, ∀ x x':sm6 (DepCarrier T), x.ForAllA (DepCarrier.NatAbsMin T m) →
    x'.ForAllA (DepCarrier.NatAbsMin T m) → x.ForAllA (DepCarrier.depCarrier T (some r.z)) →
    x'.ForAllA (DepCarrier.depCarrier T none) → saMvP2 x+saMvP2 x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.UFRep.evRange T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ*(f.g*s.N)).sum-r.γ*s.N) *
        RLat.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => arithmeticCarrier r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value)-slope none (x'.eval value)+ε
/-- 定义gi2011x71x0 -/
instance gi2011x71x0:projectionType112 @NumRed.liouville86 := @NumRed.liouville86
/-- 要求ArVal含valueAux2及oneBd60 -/
structure ArVal (T:Arithmetic.FinRules) (s:UFRep) (m:ℕ):Prop where
  valueAux2:T.ArBd
  oneBd60: ∀ l, T.τ l ≤ 1
  submoduleMatrixBound:T.k ≤ m
  powBdA5:s.A ≤ m
  cardDepLe:s.ε ≤ 1
  expBd3:s.N ≤ 1
  hOneLeMul:1 ≤ m*s.N
/-- 用求值定义sub57 -/
def NumRed.sub57 {s:UFRep} {m:ℕ} {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ}
    (L:NumRed T s m dp w ε) (b:Bool) (x:sm6 (Arithmetic.IhCases T.ι T.V)):L.carrier :=
  (smCarrier T s b x).eval L.value
/-- 验证层级的r.S.ForAllA -/
def ArRules5:Prop := ∀ (T:Arithmetic.FinRules), T.ArBd → ∀ k':ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.ForAllA (IhCases.SrLam k') ∧ (r.K T.o).ForAllA (IhCases.SrLam k') ∧ saMvP2 (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (IhCases.SrLam k') ∧ saMvP2 f.P ≤
      T.k ∧
    (sm6.atom (IhCases.t r.z {f.ϖ} r.θ):sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA
        (IhCases.SrLam k')
/-- 用7*m^2*saMvP2 x控制saMvP2 -/
def ArSm3:Prop := ∀ (T:Arithmetic.FinRules) (s:UFRep) (m:ℕ), ArVal T s m →
  ∀ (b:Bool) (x:sm6 (Arithmetic.IhCases T.ι T.V)), saMvP2 (smCarrier T s b x) ≤ 7*m^2*saMvP2 x
/-- 验证和满足saMvP2 -/
def ArRules4:Prop := ∀ (T:Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1+(r.pl.map fun f => saMvP2 f.P+1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (IhCases.t T.o {f.ϖ} (f.g+r.θ):Arithmetic.IhCases T.ι
        T.V).SrLam T.k
/-- 定义ArSm2 -/
def ArSm2:Prop := ∀ (T:Arithmetic.FinRules) (s:UFRep) (m:ℕ), ArVal T s m →
  ∀ x:sm6 (Arithmetic.IhCases T.ι T.V), x.ForAllA
      (fun a => a.SrLam T.k ∧ a.saA T.small) →
    (smCarrier T s false x).ForAllA (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T none a)
/-- 定义ArAtom -/
def ArAtom:Prop := ∀ (T:Arithmetic.FinRules) (s:UFRep) (m:ℕ), ArVal T s m →
  ∀ (z:T.V) (U:Finset T.ι) (θ:ℝ), (IhCases.t z U θ:Arithmetic.IhCases T.ι
      T.V).SrLam T.k →
    (smCarrier T s true (.atom (.t z U θ))).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T (some z) a)
end ExpBd.DepSmall
end
end

/- P.M59619 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF Arithmetic.E
variable {T:FinRules} {s:PPM.UFRep} {m:ℕ}
/-- 推出ExpBd.DepSmall.ArVal T s m -/
theorem explBds69 (h:AtomRulesTh.OrderHypotheses T s m):ExpBd.DepSmall.ArVal T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.subsetAdjoinInlMem⟩
/-- 由rk和val构造carrierVal -/
def carrierVal {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ}
    (L:ExpBd.DepSmall.NumRed T s m dp w ε):AtomRulesTh.RelativeAr T s m dp w ε where
  𝔏 := L.carrier
  rk := L.liouville86
  val := L.value
  Ψ := L.slope
  io := L.carrier8
  ixA := L.arithmeticCarrier
  hEvalNonneg := L.hCarrierNonneg
  finBd2 := L.rules2
  addBd25 := L.hSMemL
  valLeAdd2 := L.hSmMem2
  valLeAdd := L.hSmMem
  top := L.maxLeAdd
  fromColsBound := L.submoduleDepCarrier_2
  valuationPrimesMulVecLin := L.hSlopeBd
  con := L.rulesA
  bLeFinrank := L.liouville
/-- 由carrier和value构造expBd85 -/
def expBd85 {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ}
    (L:AtomRulesTh.RelativeAr T s m dp w ε):ExpBd.DepSmall.NumRed T s m dp w ε where
  carrier := L.𝔏
  liouville86 := L.rk
  value := L.val
  slope := L.Ψ
  carrier8 := L.io
  arithmeticCarrier := L.ixA
  hCarrierNonneg := L.hEvalNonneg
  rules2 := L.finBd2
  hSMemL := L.addBd25
  hSmMem2 := L.valLeAdd2
  hSmMem := L.valLeAdd
  maxLeAdd := L.top
  submoduleDepCarrier_2 := L.fromColsBound
  hSlopeBd := L.valuationPrimesMulVecLin
  rulesA := L.con
  liouville := L.bLeFinrank
end Arithmetic.AbcPoly
end
end

/- P.M02721 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6 UFRep)
open scoped NNReal
variable {T:Arithmetic.FinRules} {s:UFRep} {m:ℕ}
/-- 用m控制1:ℝ -/
private theorem mBd27 (h:ArVal T s m):(1:ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.valueAux2.card.2.2.trans_le h.submoduleMatrixBound)
/-- 用2*(m:ℝ)^3控制绝对值 -/
private theorem powBd1420 (h:ArVal T s m) {x:ℝ} (h₁: -(m:ℝ) ≤ x)
    (h₂:x ≤ (m:ℝ)^3+m): |x| ≤ 2*(m:ℝ)^3 := by
  have hm := mBd27 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith
/-- 层级中(m:ℝ)^3不小于一 -/
private theorem oneLePow26 (h:ArVal T s m):1 ≤ (m:ℝ)^3 :=
  one_le_pow₀ (mBd27 h)
/-- 选取β实现submatId等式 -/
private theorem submatIdEqL2 (h:T.ArBd) (l:T.ι): ∃ β:G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩
/-- 化简得G.sgEval T.dep U≤T.k^2 -/
private theorem depLePow12 (h:T.ArBd) (U:Finset T.ι):G.sgEval T.dep U ≤ T.k^2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k^2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1
/-- 推出DepCarrier.NatAbsMin T m a -/
private theorem hlevel2 (h:ArVal T s m) {a:DepCarrier T} (hy:a.y = 0)
    (hle: ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (hExpBd9: ∃ β, 1/2 ≤ a.s β ∨ 1/2 ≤ a.t β)
    (hlevel: |a.β| ≤ 2*(m:ℝ)^3):DepCarrier.NatAbsMin T m a :=
  ⟨hle, hExpBd9, hlevel, fun _ => hy ▸ h.valueAux2.zero⟩
/-- 分情形证Pi.single不超过一 -/
private theorem singleDep (β β':G.InrD T.dep) :
    (Pi.single β (1:ℝ≥0):G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA <;> simp [*]
/-- 由intE推得intDep -/
private theorem intDep (h:ArVal T s m) (β:G.InrD T.dep) {α:ℝ}
    (hα: |α| ≤ 2*(m:ℝ)^3) :
    DepCarrier.NatAbsMin T m (G.UFRep.intE T.dep β α) ∧ DepCarrier.DistH T (G.UFRep.intE T.dep β α) :=
  ⟨hlevel2 h rfl (fun β' => ⟨singleDep β β', singleDep β β'⟩)
    ⟨β, .inl (by simp [G.UFRep.intE])⟩ hα, rfl, le_rfl⟩
/-- 按定义证明singleDist -/
private theorem singleDist (h:ArVal T s m) (β:G.InrD T.dep) :
    DepCarrier.NatAbsMin T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      DepCarrier.DistH T (⟨0, 0, Pi.single β 1, 0⟩:DepCarrier T) :=
  ⟨hlevel2 h rfl (fun β' => ⟨zero_le_one, singleDep β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩
/-- 由powBd1420推得depDist -/
private theorem depDist (h:ArVal T s m) {ω:T.ι → ℝ≥0} {γ:ℝ} (hω: ∀ l, ω l ≤ 1)
    (hExpBd9: ∃ l, 1/2 ≤ ω l) (linkA2:0 ≤ γ) (hγ:γ ≤ m) :
    DepCarrier.NatAbsMin T m (G.UFRep.evRange T.dep s ω γ) ∧
      DepCarrier.DistH T (G.UFRep.evRange T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := hExpBd9
  obtain ⟨β, rfl⟩ := submatIdEqL2 h.valueAux2 l
  refine ⟨hlevel2 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have:γ*s.N ≤ γ := mul_le_of_le_one_right linkA2 h.expBd3
  have := oneLePow26 h
  exact powBd1420 h (x := γ*s.N) (by nlinarith [s.valPos7]) (by linarith)
/-- 由powBd1420推得dep118 -/
private theorem dep118 (h:ArVal T s m) {y:ExpCarrier8 T} {U:Finset T.ι} {θ:ℝ}
    (hU:U.Nonempty) (hθ₀:0 ≤ θ) (hθ:θ ≤ m) (hy:y.2 = false → y.1 ∈ T.small) :
    DepCarrier.NatAbsMin T m (G.UFRep.opTgt T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := submatIdEqL2 h.valueAux2 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.UFRep.opTgt]
    split_ifs <;> simp
  · simp [G.UFRep.opTgt, hl]
  have hnb:(G.sgEval T.dep U:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (depLePow12 h.valueAux2 U).trans (Nat.pow_le_pow_left h.submoduleMatrixBound 2)
  have hA:(G.sgEval T.dep U:ℝ)*s.A ≤ (m:ℝ)^2*m :=
    mul_le_mul hnb h.powBdA5 s.cartanMatrixPosDef.le (sq_nonneg _)
  have:θ*s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.expBd3
  have := mul_nonneg (Nat.cast_nonneg (G.sgEval T.dep U)) s.cartanMatrixPosDef.le
  have := mul_nonneg hθ₀ s.valPos7.le
  exact powBd1420 h (by simp only [G.UFRep.opTgt]; linarith)
    (by simp only [G.UFRep.opTgt]; nlinarith)
/-- 展开证线性组合证明depGtDist2 -/
private theorem depGtDist2 (h:ArVal T s m) :
    (G.UFRep.M T.dep s:sm6 (DepCarrier T)).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.DistH T a) := by
  have := oneLePow26 h
  have hβ (β:G.InrD T.dep):(G.UFRep.dep7 T.dep s β:sm6 (DepCarrier T)).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.DistH T a) :=
    ⟨intDep h β (powBd1420 h (by linarith [s.cartanMatrixPosDef])
      (by linarith [h.powBdA5])), singleDist h β⟩
  obtain ⟨l⟩ := h.valueAux2.ne
  obtain ⟨β₀, -⟩ := submatIdEqL2 h.valueAux2 l
  unfold G.UFRep.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (sm6.smIffAll ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩
/-- 由powBd1420推得depGtDist3 -/
private theorem depGtDist3 (h:ArVal T s m) :
    (G.UFRep.psIdl T.dep s:sm6 (DepCarrier T)).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.DistH T a) := by
  have hm := mBd27 h
  obtain ⟨l⟩ := h.valueAux2.ne
  have:s.ε*s.N ≤ 1 := by nlinarith [h.cardDepLe, h.expBd3, s.ε_pos, s.valPos7]
  have := oneLePow26 h
  refine ⟨depGtDist2 h, (sm6.forAllD ..).2 ⟨depDist h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => intDep h β ?_⟩⟩
  exact powBd1420 h (by nlinarith [s.cartanMatrixPosDef, s.ε_pos, s.valPos7])
    (by linarith [h.powBdA5])
/-- 由accCard推得distMono -/
theorem distMono:ArSm2 := by
  intro T s m h x hx
  have hk:(T.k:ℝ) ≤ m := by exact_mod_cast h.submoduleMatrixBound
  have hfix (a:DepCarrier T) (ha:DepCarrier.NatAbsMin T m a ∧ DepCarrier.DistH T a) :
      DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (depGtDist2 h).mono hfix
  have hO := (depGtDist3 h).mono hfix
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, dep118 h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, hExpBd9, linkA2, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (depDist h hω hExpBd9 linkA2 (hγ.trans hk))⟩, hO⟩
/-- 由单调性证明distInr -/
theorem distInr:ArAtom := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a:DepCarrier T) (ha:DepCarrier.NatAbsMin T m a ∧ DepCarrier.DistH T a) :
      DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(depGtDist2 h).mono hfix, dep118 h hU hθ₀ (hθ.trans (by exact_mod_cast h.submoduleMatrixBound))
    nofun, .inl rfl⟩, (depGtDist3 h).mono hfix⟩
end ExpBd.DepSmall
end
end

/- P.M01451 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用ForAllA刻画(a⊓b).ForAllA q -/
private theorem forAllIff2 {α:Type} (q:α → Prop) (a b:sm6 α) :
    (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q :=
  Iff.rfl
/-- 归纳时用c*saMvP2 x控制saMvP2 -/
private theorem accLeMul {α β:Type} (g:α → sm6 β) (c:ℕ) (hg: ∀ a, saMvP2 (g a) ≤ c)
    (x:sm6 α):saMvP2 (x.accCard g) ≤ c*saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2, Nat.mul_add]
    exact Nat.add_le_add ih ih'
/-- 对l归纳，将saMvP2化为和 -/
private theorem sumIdentity_49P2036 {α:Type} (x₀:sm6 α) (l:List (sm6 α)) :
    saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀+(l.map saMvP2).sum := by
  induction l with
  | nil => simp [sm6.sm45]
  | cons a l ih =>
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 对l归纳，将saMvP2化为和 -/
private theorem smEqSum5 {α:Type} (x₀:sm6 α) (l:List (sm6 α)) :
    saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀+(l.map saMvP2).sum := by
  induction l with
  | nil => simp [sm6.sm118]
  | cons a l ih =>
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 对l归纳，把和化为长度 -/
private theorem sm124 {α β:Type} (f:β → α) (l:List β) :
    ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, saMvP2]
    omega
section UFRep
variable {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (s:UFRep) {V:Type} [Zero V]
/-- 用基数控制saMvP2 -/
private theorem depLeMax :
    saMvP2 (G.UFRep.M dep s:sm6 (G.DepTight dep V)) ≤ 2*max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ:Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [smEqSum5, List.map_map]
    have hfunAux:(saMvP2 ∘ G.UFRep.dep7 dep s (V := V):G.InrD dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [hfunAux, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2:saMvP2 (G.UFRep.dep7 dep s β:sm6 (G.DepTight dep V)) = 2 := rfl
    omega
/-- 整数运算，将saMvP2化为和 -/
private theorem depE56:saMvP2 (G.UFRep.psIdl dep s:sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s:sm6 (G.DepTight dep V))+1+Fintype.card (G.InrD dep) := by
  have h := sumIdentity_49P2036 (sm6.atom (G.UFRep.evRange dep s 1 1:G.DepTight dep V))
    ((Finset.univ:Finset (G.InrD dep)).toList.map
      fun β => sm6.atom (G.UFRep.intE dep β (s.A+s.ε*s.N)))
  rw [sm124, Finset.length_toList, Finset.card_univ] at h
  change saMvP2 (G.UFRep.M dep s:sm6 (G.DepTight dep V))+saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega
/-- 分情形，将saMvP2化为和 -/
private theorem depE70 (a:Arithmetic.IhCases ι V):saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s:sm6 (G.DepTight dep V))+1+saMvP2 (G.UFRep.psIdl dep s:sm6 (G.DepTight dep V)) := by
  cases a <;> rfl
/-- 用基数控制saMvP2 -/
private theorem depLeMax2 (a:Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5*max (Fintype.card (G.InrD dep)) 1+2 := by
  have := depLeMax dep s (V := V)
  have := le_max_left (Fintype.card (G.InrD dep)) 1
  rw [depE70, depE56]
  omega
end UFRep
/-- 用Fintype.card ι*n控制基数 -/
theorem cardBd46 {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n:ℕ)
    (h: ∀ l, dep l ≤ n):Fintype.card (G.InrD dep) ≤ Fintype.card ι*n := by
  have hc:Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc
/-- 以乘7的积约束saMvP2 -/
theorem cardOneLePow:ArSm3 := by
  intro T s m h b x
  have hk := h.valueAux2.card
  have hm:1 ≤ m^2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.submoduleMatrixBound)
  have hAddBd18:Fintype.card (G.InrD T.dep) ≤ m^2 :=
    (cardBd46 T.dep T.n fun l => (h.valueAux2.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.submoduleMatrixBound) (hk.2.1.trans h.submoduleMatrixBound)
  refine accLeMul _ _ (fun a => ?_) x
  have := depLeMax2 (V := ExpCarrier8 T) T.dep s (G.ptA (fun v => ((v, b):ExpCarrier8 T)) a)
  have := max_le hAddBd18 hm
  omega
/-- 验证和满足saMvP2 -/
theorem ruleUnfold2:ArRules4 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK ⊢
  rw [sm6.forAllD] at hK
  refine ⟨by rw [sumIdentity_49P2036, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (forAllIff2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩
end ExpBd.DepSmall
end
end

/- P.M33973 -/
section
noncomputable section
section
namespace ExpBd.DepSmall
end ExpBd.DepSmall
open ExpBd
open ExpBd.DepSmall
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T:Arithmetic.FinRules} {s:UFRep} {m:ℕ} {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ}
/-- 由单调性传递x.ForAllA条件 -/
private theorem APF.PPM.sm6.ForAllA.linMapGt {v:Option T.V} {x:sm6 (DepCarrier T)}
    (hx:x.ForAllA (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T v a)) :
    x.ForAllA (DepCarrier.NatAbsMin T m) :=
  hx.mono fun _ h => h.1
/-- 归纳时用L.slope控制相反数 -/
theorem ExpBd.DepSmall.NumRed.mulLeSlope (L:NumRed T s m dp w ε) (v:Option T.V)
    (x:sm6 (DepCarrier T))
    (hx:x.ForAllA (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T v a))
    (hw:saMvP2 x ≤ w) :
    -((3*(saMvP2 x:ℝ)-2)*ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.hSlopeBd v a hx.1 hx.2
    simp only [saMvP2, sm6.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw':saMvP2 x+saMvP2 y ≤ w := hw
    have := L.maxLeAdd v (x ⊓ y) ⟨hx.linMapGt, hy.linMapGt⟩ hw'
    have := L.submoduleDepCarrier_2 v x y
    have := L.hCarrierNonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [saMvP2, sm6.eval, sm6.eval20] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw':saMvP2 x+saMvP2 y ≤ w := hw
    have := L.maxLeAdd v (x ⊔ y) ⟨hx.linMapGt, hy.linMapGt⟩ hw'
    have := L.submoduleDepCarrier_2 v x y
    have := L.hCarrierNonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [saMvP2, sm6.eval, sm6.eval23] at *
    push_cast
    linarith
/-- 用3*w*ε控制L.carrier8 -/
theorem ExpBd.DepSmall.NumRed.evalLeMul3 (L:NumRed T s m dp w ε) (hε:0 ≤ ε) (v:Option T.V)
    (x x':sm6 (DepCarrier T))
    (hx:x.ForAllA (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T v a))
    (hx':x'.ForAllA (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T v a))
    (hw:saMvP2 x+saMvP2 x' ≤ w) :
    L.carrier8 (x.eval L.value) (x'.eval L.value) ≤ 3*w*ε := by
  have hsup := L.maxLeAdd v (x ⊔ x') ⟨hx.linMapGt, hx'.linMapGt⟩ hw
  have hinf := L.maxLeAdd v (x ⊓ x') ⟨hx.linMapGt, hx'.linMapGt⟩ hw
  have := L.submoduleDepCarrier_2 v x x'
  have := L.mulLeSlope v x hx (by omega)
  have := L.mulLeSlope v x' hx' (by omega)
  have:((saMvP2 x:ℝ)+saMvP2 x')*ε ≤ w*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [sm6.eval23, sm6.eval20] at hsup hinf
  nlinarith
end
end
end

/- P.M43649 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 转换数域得a.SrLam k' -/
private theorem ar268 {ι V:Type} {k k':ℕ} (h:k ≤ k') :
    ∀ a:Arithmetic.IhCases ι V, a.SrLam k → a.SrLam k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, hSc4, h0, hγ⟩ => ⟨hω, hSc4, h0, hγ.trans (by exact_mod_cast h)⟩
/-- 按定义，将saMvP2化为和 -/
private theorem add123 {α:Type} (x y:sm6 α):saMvP2 (x ⊓ y) = saMvP2 x+saMvP2 y := rfl
/-- 对l归纳，将saMvP2化为和 -/
private theorem sumIdentity_49P2015 {α:Type} (x₀:sm6 α) (l:List (sm6 α)) :
    saMvP2 (sm6.sm45 x₀ l) = (l.map saMvP2).sum+saMvP2 x₀ := by
  induction l with
  | nil => simp [sm6.sm45]
  | cons y l ih =>
    change saMvP2 y+saMvP2 (sm6.sm45 x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]
/-- 构造r.S.ForAllA所需见证 -/
theorem ruleHsize:ArRules5 := by
  intro T hT k' hk r hr
  have hValueEqZero_15:(T.k:ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize:saMvP2 (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have hForAll:(r.K T.o).ForAllA (IhCases.SrLam T.k) := hK.mono fun _ ha => ha.1
  rw [SmRules.K, sm6.forAllD] at hForAll
  obtain ⟨⟨-, -, hValueNonneg_24, hγ⟩, hSumBd3⟩ := hForAll
  have hHsizeE := hsize
  rw [SmRules.K, sumIdentity_49P2015] at hHsizeE
  have hθ:r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k:ℝ) := hS
  refine ⟨hS.mono (ar268 hk), hK.mono fun a ha => ar268 hk a ha.1, hsize, hValueNonneg_24,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ sm6.atom (IhCases.t T.o {f.ϖ} (f.g+r.θ))).map saMvP2)
      (by simp [PPM.WittGeo.oneBd17])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f:Arithmetic.MatAct T.ι T.V =>
      f.P ⊓ sm6.atom (IhCases.t T.o {f.ϖ} (f.g+r.θ))) hf
    obtain ⟨hP, -, -, hPUnitAlgEquiv⟩ := hSumBd3 _ hmem
    have hLeSumOfMemE := List.le_sum_of_mem (List.mem_map_of_mem (f := saMvP2) hmem)
    rw [add123] at hLeSumOfMemE
    exact ⟨(hg f hf).2, by linarith, hP.mono (ar268 hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩⟩
end ExpBd.DepSmall
end
end

/- P.M15269 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 高斯模型中MatMat非空 -/
theorem hFFlat {F:Flat} (hF:F.IsPoslyHomog) {r:CardMono (PathP BinIdx) (PathP BinIdx)} (h:TagMat4 F r) (h0:MatTag r)
    {I I':Finset BinIdx} (hd:Disjoint I I'):Nonempty (MatMat r I I') := by
  obtain ⟨F', hF', hm⟩ := exFlat F hF
  exact SizedPr.IndepH.hFFlat ⟨hm, hF, hF', h, h0⟩ hd
end APF.FlatR
end
end
