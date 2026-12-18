import Conjectures.Goldbach.AlreadRationalRadical.WeightedCoefficientSupport

/-! 用有限群上的置换与有限标记描述降层过程，控制约束的个数和各坐标的负载。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType76 {T:Sort*} (_:T) := T

/- P.M05497 -/
section
namespace APF.DCB.GalIsDom
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType76实例 -/
local instance gi680x12x0:projectionType76 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι X J:Type} [Fintype X] [Fintype J]
/-- 用基数定义aId -/
def aId (f:X → ℕ) (x:X):ℕ := #{y | f y < f x}
/-- 推出aId f x≤card X -/
lemma aLeCard (f:X → ℕ) (x:X):aId f x ≤ card X := card_le_univ _
/-- 用外延性得aId f x=q x -/
lemma aIdL {f:X → ℕ} {m:ℕ} (q:X ≃ Fin m) (h:StrictMono fun i => f (q.symm i)) (x:X):aId f x = q x := by
  rw [aId, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]
/-- 选取q满足StrictMono -/
lemma strictMonoGt2 {f:X → ℕ} (hf:f.Injective) {m:ℕ} (hm:card X = m) :
    ∃ q:X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩
/-- 推出a*W+e<b*W+e'↔a<b∨a=b∧e<e' -/
lemma lexStrictBd {a b e e' W:ℕ} (h:e < W) (h':e' < W):a*W+e < b*W+e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
omit [Fintype X] in
/-- 整数运算证函数为单射 -/
lemma injGtAdd4 {k e:X → ℕ} {W:ℕ} (he:e.Injective) (hW: ∀ x, e x < W) :
    Function.Injective fun x => k x*W+e x := fun x y h => by
  have a := lexStrictBd (a := k x) (b := k y) (hW x) (hW y)
  have b := lexStrictBd (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)
/-- 用sm40推出SmVal -/
lemma cardGtA {h w:ℕ} (hX:card X < 2^w) {e:X → ℕ} (he:e.Injective) (hw: ∀ z, e z < 2^w)
    {k:(ι → F) → X → Fin h → F} {p:(ι → F) → X → Fin w → F} (hk: ∀ z i, CompH (k · z i))
    (hp: ∀ z i, CompH (p · z i)):SmVal (3000*card X*(h+2*w+1)*(w+2)^2) fun x =>
      adjTop (∀ z, fldNorm (p x z) = aId (fun z => fldNorm (k x z)*2^w+e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact sm40 oneGt fun x => by simp
  obtain ⟨n, hn⟩: ∃ n, card X = n+1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => strictMonoGt2 (injGtAdd4 (k := fun z => fldNorm (k x z)) he hw) hn
  have v: ∀ t, CompH fun x:ι ⊕ Fin (n+1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => CompH.exHt _
  have finsuppStrictBd:0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have:Nonempty (ι ⊕ Fin (n+1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, finsuppStrictBd⟩)⟩
  let val:(ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (valLeOne w (e z))
  refine sm27 (smGt6 (smGt3 (smGt3
    (smGt fun z => DCB.smSmGt5.smGt7 w (fun i => (hp z i).suppAlg Sum.inl) (fun i => .const (valLeOne w (n+1) i)) (.const 0)
      (.const 1))
    (smGt fun i:Fin n => sm14.xLeExp2 (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (consMvP _ (X ⊕ Fin (n+1)) (Fin w) (Fin h ⊕ Fin w) (w+1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => valLeOne w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).suppAlg Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).suppAlg Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a:(n+1)*(h+2*w+1)*1 ≤ (n+1)*(h+2*w+1)*(w+2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n*h), Nat.zero_le (n*w)]
  have hKId: ∀ i:Fin (n+1), fldNorm (valLeOne w i) = i := fun i => kId (by omega)
  have psA: ∀ q':X ≃ Fin (n+1), (StrictMono fun i => fldNorm (k x (q'.symm i))*2^w+e (q'.symm i)) →
      ∀ z, aId (fun z => fldNorm (k x z)*2^w+e z) z = q' z := fun q' a z => aIdL q' a z
  have ideal6: ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← kId (hw z), ← kId (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    kId (show n+1 < 2^w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA: ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (aId2 rfl)
    let q':X ≃ Fin (n+1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => ideal6 z z' (by rw [hA, hA, show (⟨_, h1 z⟩:Fin _) = _ from a]), by simp [hn]⟩)
    have hA': ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono:StrictMono fun i => fldNorm (k x (q'.symm i))*2^w+e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, kId (hw _)] using h2 i
    have qq:q' = q x := Equiv.ext fun z => Fin.ext ((psA q' mono z).symm.trans (psA _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (psA _ mono z).symm⟩
  · subst h1
    simp only [psA _ (hq x)] at h2
    have hp': ∀ z, p x z = valLeOne w (q x z) := fun z => aId2 (h2 z)
    have inj: ∀ i j:Fin (n+1), valLeOne w i = valLeOne w j → i = j := fun i j a => Fin.ext (by rw [← hKId, a, hKId])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, kId (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]
/-- 用外延性证使i与j相等 -/
lemma algMap69 (k:J → ℕ) {e:J × Bool → ℕ} {W:ℕ} (he:e.Injective) (hW: ∀ z, e z < W)
    (hb: ∀ i j, e (i, false) < e (j, true)): ∃ σ:J × Bool → J × Bool,
    (∀ x y, aId (fun z => k z.1*W+e z) x/2 = aId (fun z => k z.1*W+e z) y/2 ∧
      aId (fun z => k z.1*W+e z) x % 2 ≠ aId (fun z => k z.1*W+e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := strictMonoGt2 (injGtAdd4 (k := fun z => k z.1) he hW) (m := card J*2) (by simp)
  have lt: ∀ x y, (q x:ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← lexStrictBd (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even: ∀ x y, (q y:ℕ) = q x+1 → (q x:ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have:aId (fun z => k z.1*W+e z) y = #(({j | k j ≤ k x.1}:Finset J) ×ˢ (univ:Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, lexStrictBd (hW z) (hW y)]
        omega)
    rw [aIdL q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ:J × Bool → J × Bool := fun x => q.symm ⟨if (q x:ℕ) % 2 = 0 then q x+1 else q x-1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ: ∀ x, (q (σ x):ℕ) = if (q x:ℕ) % 2 = 0 then (q x:ℕ)+1 else q x-1 := fun x => by simp [σ]
  have key: ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [aIdL q hq, aIdL q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up: ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false):ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_):(i, false) = (j, false))
    split_ifs at h1 h2 <;> omega
end
end APF.DCB.GalIsDom
end

/- P.M08076 -/
section
namespace APF.DCB.GalIsDom
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType76实例 -/
local instance gi692x13x0:projectionType76 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι X smEnd sr43:Type} [Fintype X]
/-- 取值为Fintype.equivFin X z -/
def ixA (z:X):ℕ := Fintype.equivFin X z
/-- 用外延性证明inj18 -/
lemma inj18:(ixA:X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
/-- 二进循环中有ixA z<card X -/
lemma cardStrictBd3 (z:X):ixA z < card X := Fin.is_lt _
/-- 通过epsilon构造epsilon3 -/
def epsilon3 (ρ:X → X):X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ComplIsRev (ixA y) (a (ρ y)) (a y)
/-- 对n归纳得ρ.SameCycle y z -/
lemma iffCard (ρ:Equiv.Perm X):(∀ y i, epsilon3 ρ y i < card X) ∧
    (∀ b:X → Fin 3 → ℕ, (∀ y, ComplIsRev (ixA y) (b (ρ y)) (b y)) ↔ b = epsilon3 ρ) ∧
    ∀ y z, epsilon3 ρ y 0 = epsilon3 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := exEquivPerm ρ⁻¹ ixA inj18 cardStrictBd3
  have a4A: ∀ b:X → Fin 3 → ℕ, (∀ y, ComplIsRev (ixA y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => ComplIsRev (ixA (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (a4A a).2 rfl
  obtain rfl:epsilon3 ρ = a := (a4A _).1
    (Classical.epsilon_spec (p := fun a:X → Fin 3 → ℕ => ∀ y, ComplIsRev (ixA y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start: ∀ n y, epsilon3 ρ y 1 = n → ∃ u, epsilon3 ρ u 1 = 0 ∧ epsilon3 ρ u 0 = epsilon3 ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold ComplIsRev at this
      obtain ⟨u, u1, primrecGtUnpair, wittVec⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, wittVec.of_apply_right⟩
  refine ⟨a1, a4A, fun y z h => ?_⟩
  obtain ⟨u, u1, primrecGtUnpair, wittVec⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact wittVec.symm.trans v3
omit [Fintype X] in
/-- 对n归纳得(μ∘σ)^[n] z≠μ z -/
lemma powNe9 {μ σ:X → X} (hμ:μ.Involutive) (hZDistinct_2: ∀ z, μ z ≠ z) (hZDistinct: ∀ z, σ z ≠ z) (hσ:σ.Involutive)
    (n:ℕ): ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hZDistinct_2 z h.symm
  | one => exact fun z h => hZDistinct z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]
/-- 给出二进循环条件 -/
def resultantIffRoots (μ σ:X → X) (z:X):F := adjTop (epsilon3 (μ ∘ σ) z 0 < epsilon3 (μ ∘ σ) (μ z) 0)
/-- 验证和满足resultantIffRoots -/
lemma add253 {μ σ:X → X} (hμ:μ.Involutive) (hZDistinct_2: ∀ z, μ z ≠ z) (hσ:σ.Involutive) (hZDistinct: ∀ z, σ z ≠ z)
    (z:X):resultantIffRoots μ σ (μ z) = resultantIffRoots μ σ z+1 ∧ resultantIffRoots μ σ (σ z) = resultantIffRoots μ σ z+1 := by
  obtain ⟨-, a2, a3⟩ := iffCard (hμ.toPerm*hσ.toPerm)
  have pre: ∀ y, epsilon3 (μ ∘ σ) (μ (σ y)) 0 = epsilon3 (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne:epsilon3 (μ ∘ σ) z 0 ≠ epsilon3 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact powNe9 hμ hZDistinct_2 hZDistinct hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [resultantIffRoots, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]
/-- 化简证整数运算验证SmVal -/
lemma smEqPow [Nonempty ι] {w e:ℕ} (he:e < 2^w) {a b:(ι → F) → Fin 3 × Fin w → F} (ha: ∀ i, CompH (a · i))
    (hb: ∀ i, CompH (b · i)):SmVal (400*(w+1)) fun x =>
      adjTop (ComplIsRev e (fun i => fldNorm fun t => b x (i, t)) fun i => fldNorm fun t => a x (i, t)) := by
  have v:CompH fun z:ι ⊕ Unit → F => z (.inr ()) := .exHt _
  have z: ∀ i:Fin w, CompH fun _:ι ⊕ Unit → F => (0:Fin w → F) i := fun _ => .const _
  have c: ∀ i:Fin w, CompH fun _:ι ⊕ Unit → F => valLeOne w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).suppAlg (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).suppAlg (κ := ι ⊕ Unit) Sum.inl
  have test := sm8 v (smGt3 (smGtAdd w (B 1) z (A 1) (.const 1)) (smGtAdd w (A 2) z (B 2) (.const 1)))
    (smGt3 (smGtAdd w c z (A 0) (.const 0)) (smGt3 (smGtAdd w z z (A 1) (.const 0)) (smGtAdd w z z (B 2) (.const 0))))
  simp only [sm163] at test
  refine sm27 (smGt6 (smGt3 (smGt3 (smGtAdd w (B 0) z (A 0) (.const 0)) (DCB.smSmGt5.smGt7 w (A 0) c (.const 0) v)) test)
    (fun x _ => adjTop (fldNorm (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0:fldNorm (0:Fin w → F) = 0 := by simp [sumE]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, kId he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, iffAE, ComplIsRev]
  eta_reduce
  generalize (fldNorm fun t => a x (0, t)) = a0, (fldNorm fun t => a x (1, t)) = a1, (fldNorm fun t => a x (2, t)) = a2,
    (fldNorm fun t => b x (0, t)) = b0A, (fldNorm fun t => b x (1, t)) = b1A, (fldNorm fun t => b x (2, t)) = b2A, (u () = 1) = g
  clear test
  grind
/-- 逐点证多项式估算求SMS的值 -/
lemma sms17 [Fintype smEnd] [Fintype sr43] {w:ℕ} (hX:card X < 2^w) {T:(ι → F) → X → smEnd → F}
    {S:(ι → F) → X → sr43 → F} {r r' o:(ι → F) → X → F} (hT: ∀ z k, CompH (T · z k)) (hS: ∀ z k, CompH (S · z k))
    (hr: ∀ z, CompH (r · z)) (hr': ∀ z, CompH (r' · z)) (ho: ∀ z, CompH (o · z)) (μ σ:(ι → F) → X → X) :
    SMS (fun x => FlipH (T x) (r x) (μ x) ∧ FlipH (S x) (r' x) (σ x))
      (20000*card X*(card smEnd+card sr43+w+1)*(w+2)^2) fun x => ∀ z, o x z = resultantIffRoots (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, oneGt, fun x _ => by simp⟩
  have:Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n:Fin 3) (x:ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u: ∀ n z i, CompH (U n · z i) := fun _ _ _ => .exHt _
  have f1 := sms21 hX.le (fun z k => (hT z k).suppAlg Sum.inl) (fun z => (hr z).suppAlg Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := sms21 hX.le (fun z k => (hS z k).suppAlg Sum.inl) (fun z => (hr' z).suppAlg Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have f3A := smGt fun z => smGt3 (smEqPow ((cardStrictBd3 z).trans hX) (u 0 z) (u 2 z))
    (DCB.smSmGt5.smGt7 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).suppAlg Sum.inl))
  refine (SMS.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).depGt ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).depGt (SMS.srMap f3A fun _ _ => .rfl))) (fun x t => valLeOne w (epsilon3 (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card smEnd = k, card sr43 = k'
    have a:n*(w+1)*1 ≤ n*(w+1)*(w+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n*w), Nat.zero_le (n*k*(w+2)^2), Nat.zero_le (n*k'*(w+2)^2),
      Nat.zero_le (n*w*(w+2)^2), Nat.zero_le (n*(w+2)^2)]
  obtain ⟨a1, a2, -⟩ := iffCard (Function.Involutive.toPerm _ h.1.xE14*Function.Involutive.toPerm _ h.2.xE14)
  have ext123: ∀ y i, fldNorm (valLeOne w (epsilon3 (μ x ∘ σ x) y i)) = epsilon3 (μ x ∘ σ x) y i := fun y i => kId ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, resultantIffRoots, iffAE]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1: ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2: ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0: ∀ z i, fldNorm (fun t => b (0, z, i, t)) = epsilon3 (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => fldNorm fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (aId2 (e0 z i)) t, (e1 ..).trans (congrFun (aId2 (e0 _ i)) t),
      (e2 ..).trans (congrFun (aId2 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, ext123]
    exact ⟨(a2 _).2 rfl z, h2 z⟩
end
end APF.DCB.GalIsDom
end

/- P.M67552 -/
section
namespace APF.DCB.GalIsDom
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType76实例 -/
local instance gi684x14x0:projectionType76 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J smEnd Kg:Type} [Fintype J]
/-- 按条件分段定义inlH3 -/
def inlH3 (d:J → Bool ⊕ smEnd → F) (π:J → J) (z:J × Bool):J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
/-- 按条件分段定义inlH2 -/
def inlH2 (d:J → Bool ⊕ smEnd → F) (z:J × Bool):F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
/-- 按左右分支定义elimInr60 -/
def elimInr60 (w:ℕ) (d:J → Bool ⊕ smEnd → F) (z:J × Bool):smEnd ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then valLeOne w (cond z.2 1 0) i else valLeOne w (ixA z.1+2) i
/-- 用iff_of_false推出FlipH -/
lemma elimInrInl {w:ℕ} (hw:card J+2 ≤ 2^w) {d:J → Bool ⊕ smEnd → F} {π:J → J} (h:IsAlgInlIdCond d π) :
    FlipH (elimInr60 w d) (inlH2 d) (inlH3 d π) := by
  have ideal6: ∀ a b, a < card J+2 → b < card J+2 → ((fun i => valLeOne w a i) = (fun i => valLeOne w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← kId (ha.trans_le hw), show valLeOne w a = valLeOne w b from e, kId (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small: ∀ b:Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := cardStrictBd3 i; have := cardStrictBd3 j; have := small a; have := small b
  simp only [elimInr60, inlH2, inlH3, Sum.elim_eq_iff]
  by_cases hi:d i (.inl true) = 1 <;> by_cases hj:d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [ideal6 _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [InlInrH, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, inj18.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp
omit [Fintype J] in
/-- 改写证整数运算验证FlipH -/
lemma succGt3 {X:Type} {w:ℕ} {p:X → Fin (w+1) → F} {n:X → ℕ} {σ:X → X} (hp: ∀ z, fldNorm (p z) = n z)
    (h: ∀ x y, n x/2 = n y/2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    FlipH (fun z (i:Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, succ6, succ6, ← injA.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega
omit [Fintype J] in
/-- 用基数控制积 -/
lemma disjointEqPolyIff {A C:Finset J} {σ:J × Bool → J × Bool} {s:J × Bool → F} {v:F} (hσ:σ.Injective)
    (hs: ∀ z, s (σ z) = s z+1) (hC: ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1: ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA: ∀ j ∈ A, j ∈ C ∧ s (j, false) = v):2 * #A ≤ #C+1 := by
  have fst: ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c: #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d: #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨j1A, j2A⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j j1A).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j j2A, hs, (hA j j1A).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_:(i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega
variable [Fintype smEnd] [Fintype Kg]
/-- 通过c构造centerInv -/
def centerInv (c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F) (j:J) (i:Fin (card (Bool ⊕ Kg))):F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype smEnd] in
/-- 化简证fldNorm的等价判据 -/
lemma centerIffInl2 (c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F) (i j:J):fldNorm (centerInv c i) = fldNorm (centerInv c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [injA.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [centerInv]
/-- 用和定义condCard -/
def condCard (z:J × Bool):ℕ := cond z.2 (card J) 0+ixA z.1
/-- 由condCard推得condInj -/
lemma condInj:(condCard:J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := cardStrictBd3 i; have := cardStrictBd3 j
  cases a <;> cases b <;> simp only [condCard, cond] at h
  exacts [by rw [inj18 (show ixA i = ixA j by omega)], by omega, by omega, by rw [inj18 (show ixA i = ixA j by omega)]]
/-- 整数运算得condCard z<2*card J -/
lemma condLtCard (z:J × Bool):condCard z < 2*card J := by
  have := cardStrictBd3 z.1
  unfold condCard
  cases z.2 <;> simp only [cond] <;> omega
/-- 推出2*n<2^(σ+2)∧n+2≤2^(σ+2) -/
lemma logBd {n σ:ℕ} (h:n ≤ 2^σ):2*n < 2^(σ+2) ∧ n+2 ≤ 2^(σ+2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega
/-- 由单调性，把SMS化为和 -/
lemma inlEqInlH {σ:ℕ} (hJA:card J ≤ 2^σ) (π:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J → J)
    (ν:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν: ∀ c x y, aId (fun z => fldNorm (centerInv c z.1)*2^(σ+2)+condCard z) x/2 =
      aId (fun z => fldNorm (centerInv c z.1)*2^(σ+2)+condCard z) y/2 ∧
      aId (fun z => fldNorm (centerInv c z.1)*2^(σ+2)+condCard z) x % 2 ≠
      aId (fun z => fldNorm (centerInv c z.1)*2^(σ+2)+condCard z) y % 2 ↔ y = ν c x) :
    SMS (fun x:J × ((Bool ⊕ smEnd) ⊕ Kg) ⊕ J → F => IsAlgInlIdCond (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5*10^6*card J*(card smEnd+card Kg+σ+1)^3) fun x => (fun j => x (.inr j)) = fun j =>
      resultantIffRoots (inlH3 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, oneGt, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ smEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ+2))
  let c := fun (x:ι → F) i => x (.inl (.inl i))
  let d := fun (x:ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x:ι → F) z k => x (.inr (z, k))
  have hX:card (J × Bool) < 2^(σ+2) := by simpa [mul_comm] using (logBd hJA).1
  have hd: ∀ z:J × Bool, condCard z < 2^(σ+2) := fun z => (condLtCard z).trans (logBd hJA).1
  have f1:SmVal _ fun x => adjTop (∀ z, u x z (.inl false) = inlH2 (d x) z) := smGt fun z =>
    smGt2 (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.exHt _) (.exHt _) (.exHt _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := cardGtA hX condInj hd (k := fun x z => centerInv (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .exHt _) fun _ _ => .exHt _
  have f3A := sms17 hX (T := fun x => elimInr60 (σ+2) (d x)) (S := fun x z (i:Fin (σ+1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.exHt _, CompH.map (Φ := (d · z.1 (.inl true))) (.exHt _) fun a => if a = 1 then _ else _])
    (fun _ _ => .exHt _) (fun _ => .exHt _) (fun _ => .exHt _) (fun _ => .exHt _)
    (fun x => inlH3 (d x) (π (c x))) fun x => ν (c x)
  have f4:SmVal _ fun x:ι → F => adjTop (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true)+d x j (.inl false)) :=
    smGt fun j => smGt2 (.exHt _) (.exHt _) (.exHt _) fun o a r => o = a+r
  refine (SMS.elim ((SMS.srMap (smGt3 f1 f2) fun _ _ => .rfl).depGt ((f3A.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).depGt (SMS.srMap f4 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (resultantIffRoots (inlH3 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (inlH2 (fun j k => x (.inl (j, .inl k))) t.1))
      (valLeOne (σ+2) (aId (fun z => fldNorm (centerInv (fun i => x (.inl i)) z.1)*2^(σ+2)+condCard z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact elimInrInl (logBd hJA).2 h.1
  · exact succGt3 h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card smEnd = k, card Kg = g
    obtain ⟨β, hβ⟩: ∃ β, β = k+g+σ+1 := ⟨_, rfl⟩
    have a1:3000*(n*2)*(2+g+2*(σ+2)+1)*(σ+2+2)^2 ≤
        3000*(n*2)*(7*β)*(4*β)^2 := by gcongr <;> omega
    have a2:20000*(n*2)*(k+(σ+2)+(σ+1)+(σ+2)+1)*(σ+2+2)^2 ≤
        20000*(n*2)*(6*β)*(4*β)^2 := by gcongr <;> omega
    have a3:n*(σ+1) ≤ n*β^3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n*σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (aId2 (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => kId ((aLeCard _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩
/-- 选取t满足sm4 -/
lemma inlBd {σ:ℕ} (hJA:card J ≤ 2^σ): ∃ t:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J → F,
    sm4 (10^8*card J*(card smEnd+card Kg+σ+1)^3) t ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
      (∀ i j, InlInrH (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ:Kg → F) (ρ v:F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k}+1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, sm40 oneGt fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F => fderivE fun j k => c (j, .inl k)
  choose ν hNe2 hLeLeft hPow77 using fun c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F => algMap69 (fun j => fldNorm (centerInv c j)) condInj
    (W := 2^(σ+2)) (fun z => (condLtCard z).trans (logBd hJA).1) fun i j => by
      have := cardStrictBd3 i
      simp only [condCard, cond]; omega
  have vandermondeEqProd:SmVal _ fun c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F => adjTop (rangeRenaming fun j k => c (j, .inl k)) :=
    sm40 (smGt5 (sm126 (Kv := Empty) le_rfl hJA le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [PrA]
  have inlGt := SMS.disjointUnionA (g := fun c j => resultantIffRoots (inlH3 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) vandermondeEqProd ((inlEqInlH hJA π ν hNe2).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, sm198 inlGt ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card smEnd = k, card Kg = g at *
    obtain ⟨β, hβ⟩: ∃ β, β = k+g+σ+1 := ⟨_, rfl⟩
    have a1:n*(k+0+2*σ+4)*(σ+1)^2 ≤ n*(4*β)*β^2 := by gcongr <;> omega
    have a2:n*1 ≤ n*β^3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := elimInrInl (logBd hJA).2 (hπ c hc)
  have prodEqMul := succGt3 (w := σ+1) (fun z => kId ((aLeCard _ z).trans_lt
    (by simpa [mul_comm] using (logBd hJA).1))) (hNe2 c)
  have fl := add253 m1.xE14 m1.evalIffFilter prodEqMul.xE14 prodEqMul.evalIffFilter
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [inlH3, ite_eq_left m.1] at this
    have two: ∀ s a b:F, a ≠ b → s+a = s+1+b := by decide
    exact this ▸ two _ _ _ r
  · refine disjointEqPolyIff (v := v-ρ) (Function.Involutive.injective prodEqMul.xE14) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (centerIffInl2 c _ _).1 (hLeLeft c (j, false))
      simpa only [this.1, this.2] using h
    · refine hPow77 c i j ((centerIffInl2 c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩
end
end APF.DCB.GalIsDom
end

/- P.M80739 -/
section
namespace APF.DCB.GalIsDom
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType76实例 -/
local instance gi682x12x0:projectionType76 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J smEnd Kg:Type} [Fintype J] [Fintype smEnd] [Fintype Kg]
/-- 由p.2.elim构造zMod8 -/
def zMod8 {L:Type} (c:J × ((Bool ⊕ smEnd) ⊕ Kg) → F) (y:J × L → F) (p:J × ((Bool ⊕ smEnd) ⊕ Kg ⊕ L)):F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))
/-- 选取col满足sm4 -/
lemma inlStrictBd {σ:ℕ} (hJA:card J ≤ 2^σ) (η:ℕ): ∃ col:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J × Fin η → F,
    sm4 (η*(10^8*card J*(card smEnd+card Kg+η+σ+1)^3)) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
      (∀ i j, InlInrH (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ:Kg → F) (m:Fin η → F) (ρ:F),
        2^η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t}+2^η := by
  induction η with
  | zero => exact ⟨0, sm40 oneGt fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, inlGt, hcol⟩ := ih
    obtain ⟨bit, hBitInlBd, pr33⟩ := inlBd (smEnd := smEnd) (Kg := Kg ⊕ Fin η) hJA
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (zMod8 c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine sm40 (sm27 (smGt3 (smGt5 inlGt (Sum.map id fun p => (p.1, p.2.succ))) (smGt5 hBitInlBd (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => propextExactsEq ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e:(fun p:J × ((Bool ⊕ smEnd) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          zMod8 (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨b1A, b2A⟩ := pr33 (zMod8 c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨b1A i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := b2A (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [zMod8, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2^η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega
/-- 以乘10^12的积约束乘η的积 -/
lemma powBd345 {n k σ η:ℕ} (hη:η ≤ σ) :
    η*(10^8*n*(k+η+σ+1)^3) ≤ 10^12*n*(k+σ+1)^5 := by
  obtain ⟨β, hβ⟩: ∃ β, β = k+σ+1 := ⟨_, rfl⟩
  have a:η*(10^8*n*(k+η+σ+1)^3) ≤ β*(10^8*n*(2*β)^3) := by gcongr <;> omega
  have b:n*β^4 ≤ n*β^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n*β^5)]
end
end APF.DCB.GalIsDom
end

/- P.M57404 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- ZeroSm2含W及i1A -/
structure ZeroSm2 where
  W:Type
  [i1A:Fintype W] [i2A:Zero W]
  RelativeAt:ℕ → ∀ Λ:Type, ((Λ → W) → sm3) → Prop
  suppAlg: ∀ {i Λ Λ' f}, RelativeAt i Λ f → ∀ r:Λ → Option Λ', RelativeAt i Λ' fun a => f fun j => (r j).elim 0 a
  eq: ∀ {i Λ} (j k:Λ), RelativeAt i Λ fun a => adjTop (a j = a k)
  coeffEqSupp: ∀ {i Λ} (c:sm3), c = 0 ∨ c = 1 → RelativeAt i Λ fun _ => c
  mono: ∀ {i i' Λ f}, i ≤ i' → RelativeAt i Λ f → RelativeAt i' Λ f
  D:ℕ
  finsuppAntidiagIffDegree:ℕ
  lw:ℕ
  epA: ∀ {i Λ f}, RelativeAt i Λ f → ∀ a, CoeffSupp 0 i (f a)
  idealEqLog: ∀ {i Λ f}, RelativeAt i Λ f → ∀ a, idealEqLog D (f a) ≤ 2^finsuppAntidiagIffDegree
  card:card W ≤ 2^lw
/-- 为@ZeroSm2.i1A给出projectionType76 -/
instance gi620x30x0:projectionType76 @ZeroSm2.i1A := @ZeroSm2.i1A
/-- 为@ZeroSm2.i2A给出projectionType76 -/
instance gi620x30x1:projectionType76 @ZeroSm2.i2A := @ZeroSm2.i2A
/-- 给出二进循环条件 -/
abbrev ZeroSm2.at (𝓕:ZeroSm2) (i:ℕ):ZeroSm := ⟨𝓕.W, 𝓕.RelativeAt i, 𝓕.suppAlg, 𝓕.eq, 𝓕.coeffEqSupp⟩
/-- SmCand含𝓕及sm23 -/
structure SmCand where
  𝓕:ZeroSm2
  sm23:Type
  [fin:Fintype sm23]
  z:ℕ
  [hz:Fact (2 ≤ z)]
  Γ:RealDep (Fin z) z
  P:FrameNorm
  p:AMAlgD
  k:ℕ
  km:ℕ
  σ₁:ℕ
  nb:ℕ
  f:(sm23 → 𝓕.W) → sm3
/-- 为@SmCand.hz给出projectionType76 -/
instance gi620x47x0:projectionType76 @SmCand.hz := @SmCand.hz
/-- 为@SmCand.fin给出projectionType76 -/
instance gi620x47x1:projectionType76 @SmCand.fin := @SmCand.fin
/-- 由𝒜.𝓕.at构造relativeAt3 -/
abbrev SmCand.relativeAt3 (𝒜:SmCand):ZeroSm := 𝒜.𝓕.at (𝒜.P.i₀+𝒜.k)
/-- 取W为𝒜.𝓕.W -/
abbrev SmCand.W (𝒜:SmCand) := 𝒜.𝓕.W
/-- 定义RelativeAt -/
abbrev SmCand.RelativeAt (𝒜:SmCand) := 𝒜.𝓕.RelativeAt (𝒜.P.i₀+𝒜.k)
/-- 定义up -/
abbrev SmCand.up (𝒜:SmCand) (c:ℕ):SmCand := { 𝒜 with Γ := 𝒜.Γ.up c }
/-- 定义next -/
abbrev SmCand.next (𝒜:SmCand) (e:ℕ):SmCand := { 𝒜 with k := 𝒜.k+e }
/-- 验证和满足𝒜.𝓕.D -/
def SmCand.SrLam (𝒜:SmCand):Prop := 𝒜.𝓕.D = 𝒜.P.frameA.D ∧ 𝒜.P.frameA.Flat 𝒜.P.i₀ (𝒜.P.i₀+𝒜.km) 𝒜.P.h ∧
  𝒜.P.c+𝒜.P.Q*𝒜.nb*(𝒜.𝓕.lw+𝒜.𝓕.finsuppAntidiagIffDegree+𝒜.p.m+3)+𝒜.P.frameA.s ≤ 𝒜.P.h ∧ 𝒜.p.SignVec 𝒜.P.h (𝒜.P.Q*𝒜.nb) 𝒜.P.σ
/-- 要求logLeRk lab κ j≤σ₁ -/
def ValH {R:Type} [Fintype R] (σ₁:ℕ) (lab:R → Option (ℕ × Bool)) (κ:R → F):Prop := ∀ j, logLeRk lab κ j ≤ σ₁
variable {𝒜:SmCand} {X X' R R' Λ:Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N':ℕ}
/-- 要求存在C满足有界条件 -/
def mvP2 (𝒜:SmCand) (c N:ℕ) (FamSym:(R → F) → Prop) (V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3)
    (SmBind:(R → F) → (X → Λ → 𝒜.W) → sm3):Prop :=
  ∃ (C:Type) (_:Fintype C) (st:X → Λ → (R → F) → Option (Option 𝒜.sm23))
    (op:X → C → (R → F) → (Λ → 𝒜.W) → sm3), card Λ ≤ 𝒜.Γ.logLeRk2 c ∧ card C ≤ 𝒜.Γ.logLeRk2 c ∧
    (∀ v i, srNumbers 𝒜.Γ c (st v i)) ∧ (∀ v j, srNumbers 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.RelativeAt _ (op v j κ)) ∧
    (∀ κ, FamSym κ → ∑ v, (sgEval (st v · κ ≠ none)+sgEval (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p:X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a:X → Λ → 𝒜.W,
      (∏ v, adjTop (∀ i, IsSaturatedA x (st v i κ) (a v i)) * ∏ j, op v j κ (a v))*SmBind κ a
variable {SmBind:(R → F) → (X → Λ → 𝒜.W) → sm3} {FamSym:(R → F) → Prop} {V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3}
omit [Fintype R] in
/-- 推出mvP2 𝒜 c' N' FamSym V SmBind -/
lemma mvP2.mono (h:mvP2 𝒜 c N FamSym V SmBind) (hc:c ≤ c') (hN:N ≤ N'):mvP2 𝒜 c' N' FamSym V SmBind := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Aux, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (powBdLe hc), h2.trans (powBdLe hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (h6Aux κ hκ).trans hN, h7⟩
omit [Fintype R] in
/-- 化简传递mvP2条件 -/
lemma mvP2.up (h:mvP2 𝒜 c N FamSym V SmBind):mvP2 (𝒜.up c) 0 N FamSym V SmBind := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [RealDep.up, RealDep.logLeRk2]), h2.trans (by simp [RealDep.up, RealDep.logLeRk2]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
omit [Fintype R] in
/-- 改写得mvP2 𝒜 c N FamSym V rk30 -/
lemma mvP2.congr (h:mvP2 𝒜 c N FamSym V SmBind) {rk30} (e: ∀ ω a, rk30 ω a = SmBind ω a):mvP2 𝒜 c N FamSym V rk30 := by
  rwa [funext₂ e]
/-- 化简比较logLeRk的取值 -/
lemma labLeElim (lab:R → Option (ℕ × Bool)) (lab':R' → Option (ℕ × Bool)) (ω:R ⊕ R' → F) (j:ℕ × Bool) :
    logLeRk lab (fun r => ω (.inl r)) j ≤ logLeRk (Sum.elim lab lab') ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
/-- 二进循环中传递ValH条件 -/
lemma ValH.fromColsGt {σ₁:ℕ} {lab:R → Option (ℕ × Bool)} {lab':R' → Option (ℕ × Bool)} {ω:R ⊕ R' → F}
    (h:ValH σ₁ (Sum.elim lab lab') ω):ValH σ₁ lab fun r => ω (.inl r) :=
  fun j => (labLeElim lab lab' ω j).trans (h j)
/-- 化简得ValH σ₁ lab 0 -/
lemma ValH.aevalIff (σ₁:ℕ) (lab:R → Option (ℕ × Bool)):ValH σ₁ lab 0 := fun j => by simp [logLeRk]
omit [Fintype Λ] in
/-- 用2的幂控制连乘 -/
private lemma prodLeCard8 {𝓕:ZeroSm2} {i:ℕ} {C:Type} [Fintype C] (t:X → Prop) (q:Prop)
    (op:X → C → (Λ → 𝓕.W) → sm3) (h: ∀ v j, 𝓕.RelativeAt i _ (op v j)) (a:X → Λ → 𝓕.W) :
    idealEqLog 𝓕.D ((∏ v, adjTop (t v) * ∏ j, op v j (a v))*adjTop q) ≤ 2^(card X*card C*𝓕.finsuppAntidiagIffDegree) := by
  have node: ∀ v, idealEqLog 𝓕.D (adjTop (t v) * ∏ j, op v j (a v)) ≤ 2^(card C*𝓕.finsuppAntidiagIffDegree) := fun v =>
    calc _ ≤ idealEqLog 𝓕.D (adjTop (t v))*idealEqLog 𝓕.D (∏ j, op v j (a v)) := mulLeCard
      _ ≤ 1 * ∏ j, idealEqLog 𝓕.D (op v j (a v)) :=
        mul_le_mul (oneBd3 _) (prodBd ..) (valNN ..) zero_le_one
      _ ≤ 1 * ∏ _j:C, (2:ℝ)^𝓕.finsuppAntidiagIffDegree :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => valNN ..) fun j _ => 𝓕.idealEqLog (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ idealEqLog 𝓕.D (∏ v, adjTop (t v) * ∏ j, op v j (a v))*idealEqLog 𝓕.D (adjTop q) := mulLeCard
    _ ≤ (∏ v, idealEqLog 𝓕.D (adjTop (t v) * ∏ j, op v j (a v)))*1 :=
      mul_le_mul (prodBd ..) (oneBd3 _) (valNN ..) (prod_nonneg fun _ _ => valNN ..)
    _ ≤ (∏ _v:X, (2:ℝ)^(card C*𝓕.finsuppAntidiagIffDegree))*1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => valNN ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]
/-- 用2的幂控制积 -/
private lemma cardBd139 (𝓕:ZeroSm2) :
    card (R → F)*card (X → Λ → 𝓕.W) ≤ 2^(card R+card X*card Λ*𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)
/-- 选取V满足DepSmDep -/
theorem mvP2.polyE2 {U B:Type} [Fintype U] [Fintype B] {lab:R → Option (ℕ × Bool)} (ok:𝒜.SrLam) (hk:𝒜.k < 𝒜.km)
    (hR:DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V) (q:(R → F) → (X → Λ → 𝒜.W) → Prop) (I:(R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g:(R → F) → (X → Λ → 𝒜.W) → U → amAlg → sm3) (g':(R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → sm3)
    (hg: ∀ κ a u, ConstSaturation 𝒜.P.frameA.D (𝒜.P.i₀+𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg': ∀ κ a u s, g κ a u s = ∑ b:Bool ⊕ B → F, adjTop (∀ c, b (.inl c) = adjTop (s = some c))*g' κ a u b)
    (hz: ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1:card R ≤ 𝒜.nb) (h2:card X*𝒜.Γ.logLeRk2 c ≤ 𝒜.nb) (h3:card U ≤ 𝒜.nb)
    (h:mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V fun κ a => adjTop (q κ a) * ∏ u, adjTop (I κ a u)) :
    ∃ V', DepSmDep 𝒜.P (𝒜.k+1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim lab fun r => r.2.elim (fun c => some (𝒜.P.i₀+𝒜.k, c)) fun _ => none) V' ∧
      mvP2 (𝒜.next 1) c N (ValH 𝒜.σ₁ (Sum.elim lab fun r:U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀+𝒜.k, c)) fun _ => none)) V'
        fun ω a => adjTop (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, onePow, powBd, isInt181, hN, hPowBd161, hV⟩ := h
  obtain ⟨hD, hF, hc, elimSym_2⟩ := ok
  let M:(R → F) → (𝒜.sm23 → 𝒜.W) → (X → Λ → 𝒜.W) → sm3 := fun κ x a =>
    (∏ v, adjTop (∀ i, IsSaturatedA x (st v i κ) (a v i)) * ∏ j, op v j κ (a v))*adjTop (q κ a)
  have hep: ∀ κ x a, CoeffSupp 0 (𝒜.P.i₀+𝒜.k) (M κ x a) := fun κ x a =>
    (CoeffSupp.inlMemInr fun v _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun j _ => 𝒜.𝓕.epA (isInt181 v j κ) _)).mul (SignExacts.adjTop _).epA
  have hCardEqMulLeMulLeft_2:card X*card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC:card X*card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have sqrtLog_7: ∀ x, ∑ κ, ∑ a, idealEqLog 𝒜.P.frameA.D (M κ x a) ≤ 2^(𝒜.nb*(1+𝒜.𝓕.lw+𝒜.𝓕.finsuppAntidiagIffDegree)) := fun x =>
    calc _ ≤ ∑ _κ:R → F, ∑ _a:X → Λ → 𝒜.W, (2:ℝ)^(card X*card C*𝒜.𝓕.finsuppAntidiagIffDegree) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ prodLeCard8 _ _ (op · · κ) (isInt181 · · κ) a
      _ = (card (R → F)*card (X → Λ → 𝒜.W):ℕ)*2^(card X*card C*𝒜.𝓕.finsuppAntidiagIffDegree) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2^(card R+card X*card Λ*𝒜.𝓕.lw)*2^(card X*card C*𝒜.𝓕.finsuppAntidiagIffDegree) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast cardBd139 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ hCardEqMulLeMulLeft_2)) (Nat.mul_le_mul_right _ hXC))
  have hF':𝒜.P.frameA.Flat 𝒜.P.i₀ (𝒜.P.i₀+𝒜.k+1) 𝒜.P.h := hF.midFldGt le_rfl (by omega) (by omega)
  refine ⟨_, hR.polyE2 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep sqrtLog_7 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) elimSym_2, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => psIdl.comp (onePow v i) Sum.inl,
    fun v j => psIdl.comp (powBd v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (isInt181 ..),
    fun ω hω => hN _ hω.fromColsGt, fun ω => hPowBd161 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]
/-- 将sgEval p展开为求和 -/
lemma sum30 {α β:Type} [Fintype α] [Fintype β] (p:α × β → Prop):sgEval p = ∑ a, sgEval fun b => p (a, b) := by
  simp only [sum17, Fintype.sum_prod_type]
/-- 将sgEval化为和 -/
lemma inl13 {α β:Type} [Fintype α] [Fintype β] (p:α ⊕ β → Prop) :
    sgEval p = sgEval (fun a => p (.inl a))+sgEval fun b => p (.inr b) := by simp only [sum17, Fintype.sum_sum_type]
/-- 按定义得sgEval p≤sgEval q -/
lemma candLe {α:Type} [Fintype α] {p q:α → Prop} (h: ∀ a, p a → q a):sgEval p ≤ sgEval q :=
  depLePow id fun a ha => ⟨a, h a ha, rfl⟩
/-- 由ite_eq_left推得mvPIffVal -/
lemma mvPIffVal {Y S U:Type} [Fintype Y] [Fintype S] [Fintype U] {W:Type} [Fintype W] [Inhabited W] (d:W)
    (pl:Y → X × S) (hi:pl.Injective) (T:Y → (U → W) → sm3) (T':X × S → (U → W) → sm3)
    (h1: ∀ y, T' (pl y) = T y) (h2: ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = adjTop (∀ u, w u = d))
    (G:(Y → U → W) → sm3): ∑ a:Y → U → W, (∏ y, T y (a y))*G a = ∑ a:X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u))*G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sumEquivEquivGt, ← range6 (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prodId,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
/-- 改写得∑x,∑s,m' x s≤∑y,m y -/
lemma sumLeCard10 {Y S:Type} [Fintype Y] [Fintype S] (pl:Y → X × S) (hi:pl.Injective) (m:Y → ℕ)
    (m':X → S → ℕ) (h1: ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2: ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y
omit [Fintype R] in
/-- 用add_le_add推出mvP2 -/
lemma mvP2.surjIffVal {S:Type} [Fintype S] (h:mvP2 𝒜 c N FamSym V SmBind) (pl:(R → F) → X → X' × S)
    (cand:X' × S → X) (hc: ∀ ω x, cand (pl ω x) = x) (ho: ∀ y, MonoH 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    mvP2 𝒜 (card S+c+2*c'+414) N FamSym V fun ω (a:X' → S × Λ → 𝒜.W) =>
      SmBind ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Aux, h7, h8Aux⟩ := h
  have hi: ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k: ∀ m, m ≤ 𝒜.Γ.logLeRk2 c → card S*m ≤ 𝒜.Γ.logLeRk2 (card S+c+2*c'+414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((monomialLeK _).trans (powBdLe (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).computableGt2 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).computableGt2 (ho (v, j.1))
      (fun f (a:S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (h6Aux κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [ZeroSm.comp (𝓦 := 𝒜.relativeAt3) (h5 ..) _, 𝒜.𝓕.coeffEqSupp 1 (.inr rfl)]
  ·
    simp only [sum30, ← sum_add_distrib]
    refine sumLeCard10 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (candLe fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have:Inhabited 𝒜.W := ⟨0⟩
    rw [h8Aux, mvPIffVal 0 _ (hi κ) (fun v w => adjTop (∀ i, IsSaturatedA x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => adjTop (∀ i,
      IsSaturatedA x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturatedA]]
    simp only [prod_mul_distrib, prodId, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]
variable {Q valSr14 FinrankCondition P:Type} [Fintype Q] [Fintype valSr14] [Fintype FinrankCondition] [Fintype P] {en:P → Bool → FinrankCondition} {c₁ c₂:ℕ}
/-- 要求连乘保持𝓦.W -/
def RelativeRk {𝓦:ZeroSm} {Λ U C:Type} [Fintype U] [Fintype C] (N:ℕ) (g:(FinrankCondition → Λ → 𝓦.W) → sm3)
    (g':(FinrankCondition → Λ ⊕ U → 𝓦.W) → Prop) (lv:FinrankCondition → U → Prop) (op:FinrankCondition → C → (Λ ⊕ U → 𝓦.W) → sm3):Prop :=
  (∀ v c, 𝓦.RelativeAt _ (op v c)) ∧ ∑ v, (sgEval (lv v)+sgEval (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y:FinrankCondition → U → 𝓦.W, (∏ v, adjTop (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v)))*adjTop (g' fun v => Sum.elim (x v) (y v))
omit [Fintype R] in
/-- 逐项证映射保持mvP2 -/
lemma mvP2.opMvP2 {U C':Type} [Fintype U] [Fintype C'] (hU:sr5 𝒜.z c₂ U) (hC:sr5 𝒜.z c₂ C')
    (wittVec6:Q → FinrankCondition → valSr14 → X) (hvAux: ∀ q v, (wittVec6 q v).Injective)
    {g:Q → valSr14 → (R → F) → (FinrankCondition → Λ → 𝒜.W) → sm3} {g':Q → valSr14 → (R → F) → (FinrankCondition → Λ ⊕ U → 𝒜.W) → Prop}
    {m:Q → valSr14 → (R → F) → ℕ}
    {lv:Q → valSr14 → (R → F) → FinrankCondition → U → Prop} {op':Q → valSr14 → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → sm3}
    (onePow: ∀ q o v u, MonoH 𝒜.Γ c₁ (lv q o · v u)) (powBd: ∀ q o v u, MonoH 𝒜.Γ c₁ (op' q o · v u))
    (hg: ∀ q o ω, RelativeRk (𝓦 := 𝒜.relativeAt3) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm: ∀ ω, FamSym ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h:mvP2 𝒜 c N FamSym V fun ω a => SmBind ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVec6 q v o)) :
    mvP2 𝒜 (c+card (Q × FinrankCondition)+c₁+c₂+2) (N+N') FamSym V
      fun ω (a:X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SmBind ω (fun x l => a x (.inl l)) *
        adjTop (∀ q o, g' q o ω fun v l => a (wittVec6 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Aux, h7, h8Aux⟩ := h
  let pl:(Q × valSr14) × FinrankCondition → X × Q × FinrankCondition := fun s => (wittVec6 s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi:pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩:wittVec6 q v o = wittVec6 q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [hvAux _ _ h]
  have k: ∀ (A B:Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.logLeRk2 c → sr5 𝒜.z c₂ B →
      card (A ⊕ (Q × FinrankCondition) × B) ≤ 𝒜.Γ.logLeRk2 (c+card (Q × FinrankCondition)+c₁+c₂+2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (addBd80 a (le_trans ((sr5.coeffEqSupp _).inlMemInr b) powBd79)).trans (powBdLe (by omega))
  obtain ⟨L, L1, L2⟩: ∃ L:X × Q × FinrankCondition → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → sm3),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have SubmoduleFinrankCondition: ∀ y, (∀ u, MonoH 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, MonoH 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.RelativeAt _ ((L y ω).2 u) := fun y => by
    by_cases e: ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨onePow _ _ _, powBd _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => MonoH.const _, fun _ => MonoH.const _, fun _ _ => 𝒜.𝓕.coeffEqSupp 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × FinrankCondition) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((SubmoduleFinrankCondition _).1 _).map fun p => if p then some none else none).optionLeftEqPoly.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [srNumbers.mono (psIdl.map (h4 ..) fun f (a:_ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((SubmoduleFinrankCondition _).2.1 _).map fun f (a:_ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).optionLeftEqPoly.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [ZeroSm.comp (𝓦 := 𝒜.relativeAt3) (h5 ..) _, ZeroSm.comp (𝓦 := 𝒜.relativeAt3) ((SubmoduleFinrankCondition _).2.2 _ _) _]
  ·
    simp only [inl13, sum30 (α := Q × FinrankCondition), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (candLe fun j => mt fun e => by rw [e]; rfl)) (h6Aux κ hκ)) (le_trans (sumLeCard10 pl hi (fun s =>
      sgEval (lv s.1.1 s.1.2 κ s.2)+sgEval (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (candLe (by simp)) (candLe fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1: ∀ G:(X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) → sm3,
      ∑ a, G a = ∑ a:X → Λ → 𝒜.W, ∑ y:X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h8Aux, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q:Q) (o:valSr14) => _), ← sum8, ← sum10]
  have:Inhabited 𝒜.W := ⟨0⟩
  have := mvPIffVal 0 pl hi _ (fun s w => adjTop (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s:Q × valSr14, adjTop (g' s.1 s.2 ω fun v => Sum.elim (a (wittVec6 s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × valSr14), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2: ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have e3A: ∀ (p:Prop) w, IsSaturatedA x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturatedA]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, e3A, ← mul11, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × FinrankCondition), Prod.forall (α := Q × FinrankCondition), ← prodId (X := Q × FinrankCondition),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := valSr14), ← prodId (X := Q), ← prodId (X := valSr14), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => adjTop (g' q o ω w))
    (funext fun v => e2 (wittVec6 q v o) (q, v))]
  ring
omit [Fintype P] in
omit [Fintype R] in
/-- mvP2对积的封闭性 -/
lemma mvP2.opMvP {U C':Type} [Fintype U] [Fintype C'] (hU:sr5 𝒜.z c₂ U) (hC:sr5 𝒜.z c₂ C')
    (wittVec6:Q → FinrankCondition → valSr14 → X) (hvAux: ∀ q v, (wittVec6 q v).Injective) (cl:P × Fin 𝒜.z → U)
    {g:Q → valSr14 → (R → F) → (FinrankCondition → Λ → 𝒜.W) → sm3} {ld:Q → valSr14 → (R → F) → P → ℕ} {m:Q → valSr14 → (R → F) → ℕ}
    {lv:Q → valSr14 → (R → F) → FinrankCondition → U → Prop} {op':Q → valSr14 → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → sm3}
    (onePow: ∀ q o v u, MonoH 𝒜.Γ c₁ (lv q o · v u)) (powBd: ∀ q o v u, MonoH 𝒜.Γ c₁ (op' q o · v u))
    (hg: ∀ q o ω, RelativeElim (𝓦 := 𝒜.relativeAt3) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm: ∀ ω, FamSym ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h:mvP2 𝒜 c N FamSym V fun ω a => SmBind ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVec6 q v o)) :
    mvP2 𝒜 (c+card (Q × FinrankCondition)+c₁+c₂+2) (N+N') FamSym V
      fun ω (a:X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SmBind ω (fun x l => a x (.inl l)) *
        adjTop (∀ q o, smCompletion en (ld q o ω) fun v s => a (wittVec6 q v o) (.inr ((q, v), cl s))) :=
  mvP2.opMvP2 (g' := fun q o ω w => smCompletion en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC wittVec6 hvAux onePow powBd hg hm h
/-- 反证证mvP2对积的封闭性 -/
lemma mvP2.rw {T:Type} (wittVec6:Q → FinrankCondition → valSr14 → X) (hvAux: ∀ q v, (wittVec6 q v).Injective)
    {ν:Q → valSr14 → (R → F) → T} (hν: ∀ q o, MonoH 𝒜.Γ c₁ (ν q o))
    (g:Q → T → (FinrankCondition → Λ → 𝒜.W) → sm3) (ld:Q → T → P → ℕ) (m:Q → T → ℕ)
    (hg: ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      ssrMvP (𝓦 := 𝒜.relativeAt3) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm: ∀ ω, FamSym ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h:mvP2 𝒜 c N FamSym V fun ω a => SmBind ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (wittVec6 q v o)) :
    mvP2 𝒜 (c+card (Q × FinrankCondition)+c₁+card P+5) (N+card FinrankCondition*N') FamSym V
      fun ω (a:X → Λ ⊕ (Q × FinrankCondition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => SmBind ω (fun x l => a x (.inl l)) *
        adjTop (∀ q o, smCompletion en (ld q (ν q o ω)) fun v s => a (wittVec6 q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op:FinrankCondition → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      RelativeElim (𝓦 := 𝒜.relativeAt3) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card FinrankCondition*m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn: ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.matAckMem (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact mvP2.opMvP (((sr5.coeffEqSupp P).inlMemInr sr5.fin).mprA sr5.fin) (sr5.fin.mono (by omega)) wittVec6 hvAux _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end APF.DCB.LevelRed
end

/- P.M61141 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {X valSr14:Type} [Fintype X] [Fintype valSr14]
/-- 要求存在R满足有界条件 -/
def GsDist {D:Type} [Fintype D] (𝒜:SmCand) (c nR N:ℕ) (en:D → Bool → valSr14 → X) (K:ℕ) (Ψ:ℝ):Prop :=
  ∃ (R Λ:Type) (_:Fintype R) (_:Fintype Λ) (cl:D → Bool → Fin 𝒜.z → Λ)
    (n:D → valSr14 → (R → F) → ℕ) (lab:R → Option (ℕ × Bool)) (V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3), card R ≤ nR ∧
    DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V ∧
    mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V (fun ω (a:X → Λ → 𝒜.W) => adjTop (∀ k o (j:Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, MonoH 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, ValH 𝒜.σ₁ lab ω → ∑ k, ∑ o, (n k o ω:ℝ)^2 ≤ Ψ
/-- 要求存在置换满足有界条件 -/
def sm10 (𝒜:SmCand) (c:ℕ) (D:Type) [Fintype D] (nR N K prodGe1 s:ℕ) (toExtA Φ:ℝ):Prop :=
  ∃ (X:Type) (_:Fintype X) (_:Nonempty X) (π:D → Equiv.Perm X) (Ψ:ℝ),
    card X ≤ toExtA ∧ SmBd2 prodGe1 s π ∧ GsDist 𝒜 c nR N (valLtOne3 π) K Ψ ∧ card X*card D*Ψ ≤ Φ
/-- 由cond构造condSide -/
def condSide (row side b:Bool):Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
/-- 由s.elim构造elimRow -/
def elimRow (row:Bool) (s:Bool ⊕ Bool):ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
/-- 给出二进循环条件 -/
abbrev IsCptIsOpenCond (W:Type) := ∀ (row:Bool) (s:Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (elimRow row s) → W) → sm3
/-- 要求存在ψ满足各项条件 -/
def SmElim3 {W:Type} [Fintype W] (D j:ℕ) (p:AMAlgD) (A:IsCptIsOpenCond W):Prop :=
  ∃ ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → sm3,
    (∀ x, ConstSaturation D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x+ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ)
/-- 要求存在A满足各项条件 -/
def smZMod (𝓕:ZeroSm2) (p:AMAlgD) (j:ℕ):Prop :=
  ∃ A:IsCptIsOpenCond 𝓕.W, SmElim3 𝓕.D j p A ∧ ∀ row s side, 𝓕.RelativeAt (j+1) _ (A row s side)
/-- 用积定义elimCard5 -/
def elimCard5 (h β ld:ℕ) (s:amAlg):ℕ := s.elim (ld+1) fun _ => 2*β*h
/-- 定义LogHt -/
abbrev LogHt (W H G:Type) [Fintype H] (β ld:ℕ) :=
  ∀ s:amAlg, H → (Bool × Fin β ⊕ (Bool × G) × Fin (elimCard5 (card H) β ld s) → W) → sm3
/-- 验证二进循环的ConstSaturation -/
def ElimCardCard {W H G:Type} [Fintype W] [Fintype H] [Fintype G] (D j:ℕ) (p:AMAlgD) (fl:G → Equiv.Perm H) {β ld:ℕ}
    (π:H → H) (A:LogHt W H G β ld):Prop :=
  ∀ x:H → Bool × Fin β → W, ConstSaturation D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ:H × G → Fin (elimCard5 (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
/-- 要求存在A满足各项条件 -/
def RelativeEquiv (𝓕:ZeroSm2) (p:AMAlgD) (j:ℕ) {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl:G → Equiv.Perm H)
    (β ld:ℕ):Prop := ∀ q:H, ∃ A:LogHt 𝓕.W H G β ld, ElimCardCard 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.RelativeAt (j+1) _ (A s v)
/-- 由cond构造condA -/
def condA {H G:Type} (fl:G → Equiv.Perm H) (p:H × G) (b:Bool):H := cond b (fl p.2 p.1) p.1
/-- 要求存在c满足有界条件 -/
def smFld {H G₁:Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁:G₁ → Equiv.Perm H) (d β ld lam:ℕ):Prop :=
  ∃ c, ∀ (J:Type) [Fintype J] (a b:J → H), ∃ (r:ℕ) (n:H × G₁ → ℕ), r ≤ c*(card J+1) ∧
    (∀ p, n p ≤ c*(card J+1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g)^2+d*(card H*(d*(r*card H*ld)^2))
      ≤ lam*(∑ u, sgEval (a · = u)^2 + ∑ u, sgEval (b · = u)^2)+c ∧
    ∀ (𝓦:ZeroSm) (Λ:Type) (cl hContEqFin:J → Λ), ∃ g:(H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → sm3,
      ssrMvP (c*(card J+1)) (condA f₁) n g ∧ ∀ x:H → Λ → 𝓦.W, adjTop (∀ j, x (a j) (cl j) = x (b j) (hContEqFin j)) =
        ∑ y:H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q:Fin r × H, adjTop (∀ v t, y v (q, true, t) = y (v+q.2) (q, false, t))
/-- 要求存在lam满足有界条件 -/
def LamEquiv:Prop := ∀ C, ∃ lam, ∀ (k a d β ld:ℕ), k ≤ a*a → 0 < β → ld*d ≤ C*β →
  ∃ f₁:Fin (2*4^a) → Equiv.Perm (zMod k), smFld f₁ d β ld lam
/-- 要求hyp 𝒜.𝓕 𝒜.p j -/
def SmCand.OrderHypotheses (𝒜:SmCand) (hyp:ZeroSm2 → AMAlgD → ℕ → Prop):Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀+𝒜.km → hyp 𝒜.𝓕 𝒜.p j
/-- 要求存在c满足有界条件 -/
def SgSm (hyp:ZeroSm2 → AMAlgD → ℕ → Prop) (D D':Type) [Fintype D] [Fintype D'] (e:ℕ) (l w:ℝ):Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜:SmCand) nR N K prodGe1 s (B:ℕ) (toExtA Φ:ℝ), 𝒜.SrLam → 𝒜.OrderHypotheses hyp → 𝒜.k+e ≤ 𝒜.km →
    c'*(K+1) < 𝒜.z → c'*prodGe1 < 2^s → toExtA ≤ B → Φ ≤ B^2 → nR+c'*B*𝒜.z ≤ 𝒜.nb →
    c'*B*𝒜.Γ.logLeRk2 c' ≤ 𝒜.nb → (c'*(𝒜.z*𝒜.σ₁):ℕ) ≤ toExtA → sm10 𝒜 c D nR N K prodGe1 (s+f) toExtA Φ →
    sm10 (𝒜.next e) c' D' (nR+c'*B*𝒜.z) (N+c'*B) (c'*(K+1)) (c'*prodGe1) s (w*toExtA) (l*Φ+c'*toExtA^2)
/-- 要求存在Γ满足有界条件 -/
def InjNat (hyp:ZeroSm2 → AMAlgD → ℕ → Prop) (D:Type) [Fintype D] (C f e:ℕ):Prop :=
  ∀ I (𝒜:SmCand) (nR N K prodGe1 s B:ℕ), 𝒜.SrLam → 𝒜.OrderHypotheses hyp → 𝒜.k+e*I ≤ 𝒜.km → C^I*(K+2) ≤ 𝒜.z →
    C^I*prodGe1 < 2^s → nR+C*I*B*𝒜.z ≤ 𝒜.nb → C^(I+1)*B*(𝒜.Γ.S+𝒜.z^C) ≤ 𝒜.nb →
    C*2^I*(𝒜.z*𝒜.σ₁) ≤ B → sm10 𝒜 0 D nR N K prodGe1 (s+f*I) B (B^2) →
    ∃ Γ:RealDep (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C^I*(𝒜.Γ.S+𝒜.z^C) ∧
      sm10 { 𝒜.next (e*I) with Γ := Γ } 0 D (nR+C*I*B*𝒜.z) (N+C*I*B) (𝒜.z-1) (C^I*prodGe1) s
        (B/2^I) ((C*B/2^I)^2)
/-- 要求存在n满足有界条件 -/
def EquivPerm3:Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G:Type) [Fintype G] (fl:G → Equiv.Perm (zMod k))
  (β ld:ℕ), 0 < card G → card G^n ≤ 2^k → 0 < β → (ld+1)*card G ≤ C*β →
  ∃ (D:Type) (_:Fintype D) (c f e:ℕ), 4 ≤ card D ∧
    InjNat (fun 𝓕 p j => smZMod 𝓕 p j ∧ RelativeEquiv 𝓕 p j fl β ld) D c f e
end
end APF.DCB.LevelRed
end

/- P.M27888 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace UnusedVars
section equivFin7
variable {I:Type} [Fintype I] {w:I → ℕ} {i i':I} {k k' s:ℕ}
/-- 用有限和定义exMvPEval -/
def exMvPEval (w:I → ℕ) (i:I):ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0
/-- 逐项，将和展开为有限和 -/
lemma addEqFin (w:I → ℕ) (i:I) :
    exMvPEval w i+w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have:w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, exMvPEval, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e:j = i
  · simp [e]
  · have:Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]
/-- 反证时用exMvPEval控制和 -/
lemma addBd259 (h:Fintype.equivFin I i < Fintype.equivFin I i'):exMvPEval w i+w i ≤ exMvPEval w i' := by
  rw [addEqFin, exMvPEval]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]
/-- 分类得exMvPEval w i+w i≤∑i,w i -/
lemma addLeSum2 (w:I → ℕ) (i:I):exMvPEval w i+w i ≤ ∑ i, w i := by
  rw [addEqFin]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]
/-- 整数运算得i=i' -/
lemma iId7 (hk:k < w i) (hk':k' < w i') (h:exMvPEval w i+k = exMvPEval w i'+k'):i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := addBd259 (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := addBd259 (w := w) e; omega
/-- 选取i控制k -/
lemma addEqS (hs:s < ∑ i, w i): ∃ i k, k < w i ∧ exMvPEval w i+k = s := by
  let f:(Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨exMvPEval w a.1+a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (addLeSum2 w a.1)⟩
  have hf:f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h:exMvPEval w i+k = exMvPEval w i'+k' := congrArg Fin.val h
    obtain rfl := iId7 k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end equivFin7
variable {𝓦:ZeroSm} {V P E I S Λ U C:Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N:ℕ} {en:P → Bool → V}
/-- 按条件分段定义cardBd -/
def cardBd (en:P → Bool → V) (sl:S → Fin z) (θ:S → P → 𝓦.W) (v:V) (s:P × Fin z):𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0
omit [Fintype V] [Fintype P] [Fintype S] in
/-- 将cardBd值化为θ a p -/
lemma cardBdE {sl:S → Fin z} (hi:sl.Injective) (θ:S → P → 𝓦.W) {v:V} {p:P} (h: ∃ b, en p b = v)
    (a:S):cardBd en sl θ v (p, sl a) = θ a p := by
  simp only [cardBd, ite_eq_left h, hi.extend_apply]
/-- 反证证𝓦.W对积的封闭性 -/
lemma smCompletionE {sl:S → Fin z} (hi:sl.Injective) (hr: ∀ s:Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ:(V → P × Fin z → 𝓦.W) → sm3): ∑ θ:S → P → 𝓦.W, Φ (cardBd en sl θ) =
      ∑ y:V → P × Fin z → 𝓦.W, adjTop (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0)*Φ y *
        adjTop (smCompletion en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (cardBd (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← cardBdE (en := en) hi θ ⟨true, rfl⟩, h, cardBdE hi θ' ⟨true, rfl⟩]
  · by_contra hNeA
    have b1A := prodIndep (right_ne_zero_of_mul hNeA)
    have b2A := prodIndep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeA))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ:(∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [cardBdE hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(b1A p _ hQ.2).symm, rfl]
    · rw [b2A v (p, s) hQ, cardBd]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [one2, one2, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [cardBdE hi _ ⟨false, rfl⟩, cardBdE hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [cardBd]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl
variable [hz:Fact (2 ≤ z)]
/-- 以n % z为首项构造evalEqUniv -/
def evalEqUniv (z:ℕ) [hz:Fact (2 ≤ z)] (n:ℕ):Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
/-- 将evalEqUniv值化为n -/
lemma row6 {n:ℕ} (h:n < z):(evalEqUniv z n:ℕ) = n := Nat.mod_eq_of_lt h
/-- 按条件分段定义sm188 -/
def sm188 (eg:V → E → P) {m:ℕ} (A:V → (Λ ⊕ E × Fin m → 𝓦.W) → sm3) (on:Prop) (o:ℕ) (v:V)
    (w:Λ ⊕ P × Fin z → 𝓦.W):sm3 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, evalEqUniv z (o+q.2))) else 1
omit [Fintype V] [Fintype P] in
/-- 分类传递𝓦.RelativeAt条件 -/
lemma relativeSm (eg:V → E → P) {m:ℕ} {A:V → (Λ ⊕ E × Fin m → 𝓦.W) → sm3} (hA: ∀ v, 𝓦.RelativeAt _ (A v)) (on:Prop)
    (o:ℕ) (v:V):𝓦.RelativeAt (Λ ⊕ P × Fin z) (sm188 eg A on o v) := by
  unfold sm188
  by_cases h:on
  · simpa only [h, ite_true] using ZeroSm.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.coeffEqSupp 1 (.inr rfl)
/-- 用hi推出RelativeElim -/
lemma smGt27 (eg:V → E → P) (equivFin5: ∀ v e, ∃ b, en (eg v e) b = v) (on:I → Prop) (m:I → ℕ)
    (A: ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → sm3) (hA: ∀ i v, 𝓦.RelativeAt _ (A i v)) {wd:I → ℕ}
    (hw: ∀ i, wd i = if on i then m i else 0) (hM:M = ∑ i, wd i) (card128:M ≤ z) :
    RelativeElim (card V*(card P*M+sgEval on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ:P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id:P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => sm188 eg (A i) (on i) (exMvPEval wd i) v := by
  refine ⟨fun v i => relativeSm eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (candLe fun i hi => ?_), fun x => ?_⟩
  · rw [sum30]
    refine sum_le_card_nsmul _ _ _ fun p _ => (candLe fun s h => h.2).trans ?_
    simp [depE3, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl:(Σ i:{i // on i}, Fin (m i)) → Fin z := fun a => evalEqUniv z (exMvPEval wd a.1+a.2)
  have lt: ∀ a:Σ i:{i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have hAdd318: ∀ a:Σ i:{i // on i}, Fin (m i), exMvPEval wd a.1+a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ addLeSum2 wd a.1)
  have val: ∀ a, (sl a:ℕ) = exMvPEval wd a.1+a.2 := fun a => row6 ((hAdd318 a).trans_le card128)
  have hi:sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (iId7 (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl:i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr: ∀ s:Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ hAdd318 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := addEqS (hM ▸ hs)
    have ho:on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prodId, id]
  rw [← smCompletionE hi hr fun y => ∏ v, ∏ i, sm188 eg (A i) (on i) (exMvPEval wd i) v (Sum.elim (x v) (y v))]
  have sub: ∀ T:I → sm3, (∏ i, if on i then T i else 1) = ∏ i:{i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm: ∀ i, ∑ θ:P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ:Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, sm188, ← prodEqSum_2]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (cardBdE hi θ (equivFin5 v e) ⟨i, k⟩).symm
omit [Fintype P] hz in
/-- 用h1推出RelativeElim -/
lemma RelativeElim.guard [Nonempty V] {n:P → ℕ} {g:(V → Λ → 𝓦.W) → sm3} {cl:P × Fin z → U} {lv:V → U → Prop}
    {op:V → C → (Λ ⊕ U → 𝓦.W) → sm3} (h:RelativeElim N en n g cl lv op) (suppLeLog:I → Prop) :
    RelativeElim (N+card V*sgEval suppLeLog) en n (fun x => adjTop (∀ i, ¬ suppLeLog i)*g x) cl lv
      fun v (c:C ⊕ I) => c.elim (op v) fun i _ => adjTop (¬ suppLeLog i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.coeffEqSupp _ (by by_cases h:suppLeLog i; exacts [.inl (valEqZero9 (not_not.2 h)), .inr (one2 h)])
  · simp only [inl13, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => candLe fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => one2 h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prodId,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M59532 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace UnusedVars
/-- 按左右分支定义elimEncodeBd -/
def elimEncodeBd:Bool ⊕ Unit → amAlg := Sum.elim some fun _ => none
/-- 要求存在s使b t=1↔t=s -/
def EncodeAct (b:Bool ⊕ Unit → F):Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
/-- 用积定义encodeBd2 -/
def encodeBd2 (act:Prop) (g:amAlg → sm3) (b:Bool ⊕ Unit → F):sm3 :=
  adjTop ((act → EncodeAct b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (elimEncodeBd t) else 1
/-- 分类得encodeBd2 act g b=0 -/
lemma encodeEqZero (act:Prop) (g:amAlg → sm3) {b:Bool ⊕ Unit → F} (h0:b (.inl false) = 1)
    (h1:b (.inl true) = 1):encodeBd2 act g b = 0 := by
  rw [encodeBd2, valEqZero9, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha:act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0
/-- 用sum_univ_two推出F -/
lemma inlEqBd (act:Prop) (g:amAlg → sm3) (s:amAlg):(if act then g s else adjTop (s = none)) =
    ∑ b:Bool ⊕ Unit → F, adjTop (∀ c, b (.inl c) = adjTop (s = some c))*encodeBd2 act g b := by
  have two: ∀ Φ:(Unit → F) → sm3, ∑ v, Φ v = Φ (fun _ => 0)+Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a:F => Φ fun _ => a
  rw [inlEqSum]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum4]
  rw [two]
  by_cases ha:act <;> rcases s with _ | _ | _ <;>
    simp [encodeBd2, EncodeAct, ha, elimEncodeBd, Fintype.prod_sum_type, indep5]
variable {H G Λ:Type} [Fintype H] [Fintype G] {z β ld r:ℕ} {𝓦:ZeroSm}
/-- 按两类分支定义UnifBd -/
abbrev UnifBd (z:ℕ) (H:Type) := (Fin z × H) × (Bool ⊕ Unit)
/-- 按条件分段定义cardInl -/
def cardInl (β ld r:ℕ) (b:UnifBd z H → F) (i:UnifBd z H):ℕ :=
  if i.1.1 < r ∧ b i = 1 then elimCard5 (card H) β ld (elimEncodeBd i.2) else 0
/-- 由sgEval构造inl11 -/
def inl11 (r:ℕ) (b:UnifBd z H → F):ℕ := sgEval fun p:(Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1
/-- 以乘r的积约束sgEval -/
lemma cardBd62 (T:Type) [Fintype T]:sgEval (fun p:(Fin z × H) × T => p.1.1 < r) ≤ r*card H*card T := by
  have:sgEval (fun i:Fin z => i < r) ≤ r := by simp [depE3, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [sum17, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
/-- 化简得inl11 r b≤r*card H*2 -/
lemma inlLeCard (b:UnifBd z H → F):inl11 r b ≤ r*card H*2 :=
  (candLe fun _ h => h.1).trans ((cardBd62 Bool).trans_eq (by simp))
/-- 反证时用和控制基数和 -/
lemma cardInlLeCard (b:UnifBd z H → F) :
    ∑ i, cardInl β ld r b i ≤ r*card H*(ld+1)+2*β*card H*inl11 r b := by
  have e: ∑ i, cardInl β ld r b i = ∑ p:(Fin z × H) × Bool, cardInl β ld r b (p.1, .inl p.2) +
      ∑ p:(Fin z × H) × Unit, cardInl β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((cardBd62 (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [sum17, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [cardInl]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [inl11, sum17, mul_sum]
    exact sum_congr rfl fun p _ => by simp [cardInl, elimEncodeBd, elimCard5]
/-- 用积控制基数和 -/
lemma cardInlLeCard2 (b:UnifBd z H → F): ∑ i, cardInl β ld r b i ≤ card H*(ld+1+4*β*card H)*r :=
  (cardInlLeCard b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (inlLeCard b)) _).trans_eq (by ring))
/-- 由cond构造cardGt3 -/
def cardGt3 (fl:G → Equiv.Perm H) (v:H) (q:Bool × G):H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
omit [Fintype H] [Fintype G] in
/-- 选取b实现condA等式 -/
lemma cardGtEqV (fl:G → Equiv.Perm H) (v:H) (q:Bool × G): ∃ b, condA fl (cardGt3 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [condA, cardGt3]⟩]
/-- 用有限和定义sm231 -/
def sm231 (fl:G → Equiv.Perm H) (A:LogHt 𝓦.W H G β ld) (x:H → Bool × Fin β → 𝓦.W) (s:amAlg):sm3 :=
  ∑ θ:H × G → Fin (elimCard5 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (cardGt3 fl v q.1) q.2)
/-- 逐分支定义suppLeLog -/
def suppLeLog (r:ℕ) (b:UnifBd z H → F):Option (Fin z × H) → Prop
  | none => #{i:UnifBd z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ EncodeAct fun t => b (j, t)
/-- 分类时用1+r*card H控制sgEval -/
lemma cardBd170 (b:UnifBd z H → F):sgEval (suppLeLog r b) ≤ 1+r*card H := by
  rw [sum17, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← sum17 fun j => suppLeLog r b (some j)]
  refine (depLePow (q := fun p:(Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using cardBd62 (z := z) (H := H) (r := r) Unit
/-- 用量化式刻画suppLeLog -/
lemma iffNotNotEqZero (b:UnifBd z H → F):(∀ i, ¬ suppLeLog r b i) ↔
    ∀ j:Fin z × H, (j.1 < r → EncodeAct fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, suppLeLog, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩
variable [Fact (2 ≤ z)]
/-- 由c.elim构造sm276 -/
def sm276 (fl:G → Equiv.Perm H) (A:H → LogHt 𝓦.W H G β ld) (isUnitComap:H → Fin z × H → Bool × Fin β → Λ)
    (r:ℕ) (b:UnifBd z H → F) (v:H) (c:UnifBd z H ⊕ Option (Fin z × H)):(Λ ⊕ (H × G) × Fin z → 𝓦.W) → sm3 :=
  c.elim (fun i => sm188 (cardGt3 fl) (fun v w => A i.1.2 (elimEncodeBd i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (i.1.1 < r ∧ b i = 1) (exMvPEval (cardInl β ld r b) i) v) fun i _ => adjTop (¬ suppLeLog r b i)
/-- 构造RelativeElim所需见证 -/
lemma cardInlGt [Nonempty H] (fl:G → Equiv.Perm H) (A:H → LogHt 𝓦.W H G β ld) (hA: ∀ q s v, 𝓦.RelativeAt _ (A q s v))
    (isUnitComap:H → Fin z × H → Bool × Fin β → Λ) (b:UnifBd z H → F) (hz: ∑ i, cardInl β ld r b i ≤ z) :
    RelativeElim (card H*(card H*card G*(card H*(ld+1+4*β*card H))+4*card H+1)*(r+1)) (condA fl)
      (fun _ => ∑ i, cardInl β ld r b i)
      (fun x => ∏ j:Fin z × H, encodeBd2 (j.1 < r) (sm231 fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => b (j, t))
      (id:(H × G) × Fin z → _) (fun v s => (∃ c, condA fl s.1 c = v) ∧ s.2 < ∑ i, cardInl β ld r b i)
      (sm276 fl A isUnitComap r b) := by
  obtain ⟨h1, h2, h3⟩ := RelativeElim.guard (smGt27 (Λ := Λ) (cardGt3 fl) (cardGtEqV fl) (fun i:UnifBd z H => i.1.1 < r ∧ b i = 1)
    (fun i => elimCard5 (card H) β ld (elimEncodeBd i.2)) (fun i v w => A i.1.2 (elimEncodeBd i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (fun i v => ZeroSm.comp (hA ..) _) (wd := cardInl β ld r b) (fun i => by rw [cardInl]; congr) rfl hz) (suppLeLog r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have k1A:sgEval (fun i:UnifBd z H => i.1.1 < r ∧ b i = 1) ≤ r*card H*3 :=
      (candLe fun _ h => h.1).trans ((cardBd62 _).trans_eq (by simp))
    have k2A := Nat.mul_le_mul_left (card H*card G) (cardInlLeCard2 (β := β) (ld := ld) (r := r) b)
    have k3 := cardBd170 (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H*(ld+1+4*β*card H) = L at *
    nlinarith [Nat.zero_le (card H*card G*L)]
  · have e: ∀ (j:Fin z × H) (v:H) (m:ℕ) (θ:(Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (isUnitComap v j) id l)) = Sum.elim (fun t => x v (isUnitComap v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [encodeBd2, prod_mul_distrib, prodId, iffNotNotEqZero, e, sm231, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!
end UnusedVars
end
end APF.DCB.LevelRed
end

/- P.M41421 -/
section
namespace APF.DCB.LevelRed.DualNum
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {D IsSymmSubCondition:Type} [Fintype D] [Fintype IsSymmSubCondition]
/-- 定义numSpan -/
def numSpan (b:Bool) (p:Fin 5) (g:FamSym D IsSymmSubCondition):FamSym D IsSymmSubCondition :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 分类证numSpan为对合 -/
lemma involutive2 (b p):Function.Involutive (numSpan (D := D) (IsSymmSubCondition := IsSymmSubCondition) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
/-- 用向量定义sd -/
def sd (b:Bool):Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
/-- 定义sm69 -/
abbrev sm69 := (ℕ × ℕ) × (Bool → ℕ)
/-- 取toAffPt为min s.1 s.2/4 -/
def toAffPt (s:ℕ × ℕ) := min s.1 s.2/4
/-- 用向量定义valLtOne5 -/
def valLtOne5 (b:Bool) (s:sm69):Fin 5 → ℕ := ![toAffPt s.1*4, toAffPt s.1*4, s.2 (!b), s.1.1-toAffPt s.1*4, s.1.2-toAffPt s.1*4]
/-- 用求和定义appendEquivA -/
def appendEquivA (μ:FamSym D IsSymmSubCondition → sm69) (b:Bool) (g:FamSym D IsSymmSubCondition):ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else valLtOne5 b (μ (numSpan b p g)) p:ℕ):ℝ)
/-- 用求和定义dimA -/
def dimA (μ:FamSym D IsSymmSubCondition → sm69) (b:Bool):ℝ := ∑ g, appendEquivA μ b g^2
/-- 由decide构造opt -/
def opt (μ:FamSym D IsSymmSubCondition → sm69):Bool := decide (dimA μ true < dimA μ false)
/-- 推出toAffPt s*4≤min s.1 s.2 -/
lemma mulLeMin (s:ℕ × ℕ):toAffPt s*4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
/-- 分类得dimA μ (opt μ)≤dimA μ b -/
lemma dimBd21 (μ:FamSym D IsSymmSubCondition → sm69) (b:Bool):dimA μ (opt μ) ≤ dimA μ b := by
  by_cases h:dimA μ true < dimA μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith
/-- 线性组合估计和的上界 -/
lemma elimBd4 {c J w s:ℝ} (hJA:0 ≤ J) (hc:J ≤ c) (hw:0 ≤ w) (hs:0 ≤ s) (h:s ≤ 4 ∨ w ≤ 4) :
    316*(8*c-J+w+s)^2+17/2*((4*c)^2+(3*c+5*J)^2+16*(w^2+s^2)) ≤
      1279/2*((4*c+w)^2+(4*c+s)^2)+10240 := by
  have h0:0 ≤ c := by linarith
  have a1:(8*c-J+w+s)^2 ≤ (8*c+w+s)^2-12*c*J := by
    nlinarith [mul_nonneg hJA (by linarith:0 ≤ 4*c+2*(w+s)-J)]
  have a2:(3*c+5*J)^2 ≤ 12*c^2+64*c*J := by
    nlinarith [mul_nonneg hJA (sub_nonneg.2 hc), mul_nonneg hJA h0]
  have a3:2*(w*s) ≤ (w^2+s^2)/2+32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w-2*s), sq_nonneg (s-2*w)]
  nlinarith [mul_nonneg h0 hJA, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]
/-- 用和式控制乘4的积 -/
lemma dimLeSum (μ:FamSym D IsSymmSubCondition → sm69):4*dimA μ true ≤ ∑ g, 17/2*((valLtOne5 true (μ g) 1:ℝ)^2 +
    ((valLtOne5 true (μ g) 2:ℝ)^2+16*(valLtOne5 true (μ g) 3:ℝ)^2)+16*(valLtOne5 true (μ g) 4:ℝ)^2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (involutive2 true 2).bijective.sum_comp (fun g => _+_),
    ← (involutive2 true 4).bijective.sum_comp (fun g => _*_)]
  simp only [← sum_add_distrib, mul_sum, dimA, appendEquivA]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, numSpan]
  generalize (valLtOne5 _ _ 1:ℝ) = x, (valLtOne5 _ _ 2:ℝ) = y, (valLtOne5 _ _ 3:ℝ) = u, (valLtOne5 _ _ 4:ℝ) = v
  nlinarith [sq_nonneg (x-y), sq_nonneg (u-v),
    sq_nonneg (x-16*u), sq_nonneg (x-16*v), sq_nonneg (y-16*u), sq_nonneg (y-16*v)]
/-- 用和式控制商 -/
lemma unifLeCard (μ:FamSym D IsSymmSubCondition → sm69) (h: ∀ g, ∃ J:ℕ, J ≤ toAffPt (μ g).1 ∧ (μ g).2 true+J = 8*toAffPt (μ g).1 ∧
    (μ g).2 false = 3*toAffPt (μ g).1+5*J):dimA μ (opt μ)/1279 ≤
      (∑ g, ((μ g).1.1:ℝ)^2 + ∑ g, ((μ g).1.2:ℝ)^2)/640+card (FamSym D IsSymmSubCondition) := by
  have h2:316*dimA μ false+4*dimA μ true ≤
      ∑ g, (1279/2*(((μ g).1.1:ℝ)^2+((μ g).1.2:ℝ)^2)+10240) := by
    refine (add_le_add_right (dimLeSum μ) _).trans ?_
    rw [dimA, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, j1A, j2A, hValGtPS⟩ := h g
    have hEqIffAddEq:((μ g).2 true:ℝ) = 8*toAffPt (μ g).1-J := by rw [eq_sub_iff_add_eq]; exact_mod_cast j2A
    have k1A := mulLeMin (μ g).1
    have k2A:min _ _ < toAffPt (μ g).1*4+4 := Nat.lt_div_mul_add (by omega)
    simp [appendEquivA, Fin.sum_univ_five, sd, numSpan, valLtOne5, hEqIffAddEq, hValGtPS]
    generalize toAffPt (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩: ∃ w, a = c*4+w := ⟨a-c*4, by omega⟩
    obtain ⟨s, rfl⟩: ∃ w, b = c*4+w := ⟨b-c*4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [elimBd4 J.cast_nonneg (Nat.cast_le.2 j1A) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have:(0:ℝ) ≤ card (FamSym D IsSymmSubCondition) := by positivity
  linarith [dimBd21 μ false, dimBd21 μ true]
/-- 由s.1构造rowH -/
def rowH (s:sm69) (f:ℕ):sm69 := (s.1, fun row => cond row (s.2 true) (s.2 false-5*f))
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 用和控制appendEquivA -/
lemma rowBd (μ:FamSym D IsSymmSubCondition → sm69) (f:FamSym D IsSymmSubCondition → ℕ) (b g) :
    appendEquivA μ b g ≤ appendEquivA (fun g => rowH (μ g) (f g)) b g+5*f (numSpan b 2 g) := by
  unfold appendEquivA
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, valLtOne5, rowH]; omega
/-- 清分母时用和控制(a+b)平方 -/
lemma powBd215 {δ a b:ℝ} (hδ:0 < δ):(a+b)^2 ≤ (1+δ)*a^2+(1+δ⁻¹)*b^2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ*a-b))
  have e:δ⁻¹*(δ*a-b)^2 = δ*a^2-2*a*b+δ⁻¹*b^2 := by field_simp; ring
  linarith
/-- 用和式控制商 -/
lemma dimLeCard {δ:ℝ} (hδ:0 < δ) (μ:FamSym D IsSymmSubCondition → sm69) (f:FamSym D IsSymmSubCondition → ℕ)
    (h: ∀ g, ∃ J:ℕ, J ≤ toAffPt (μ g).1 ∧ (μ g).2 true+J = 8*toAffPt (μ g).1 ∧
      (μ g).2 false = 3*toAffPt (μ g).1+5*J+5*f g):dimA μ (opt μ)/1279 ≤
      (1+δ)*((∑ g, ((μ g).1.1:ℝ)^2 + ∑ g, ((μ g).1.2:ℝ)^2)/640+card (FamSym D IsSymmSubCondition)) +
        (1+δ⁻¹) * ∑ g, (f g:ℝ)^2 := by
  obtain ⟨μ', hμ'⟩: ∃ μ':FamSym D IsSymmSubCondition → sm69, μ' = fun g => rowH (μ g) (f g) := ⟨_, rfl⟩
  have h1 := unifLeCard μ' fun g => by
    obtain ⟨J, j1A, j2A, hValGtPS⟩ := h g
    exact ⟨J, by simpa [hμ', rowH] using j1A, by simpa [hμ', rowH] using j2A, by simp [hμ', rowH, hValGtPS]⟩
  have h2:dimA μ (opt μ') ≤ (1+δ)*dimA μ' (opt μ')+(1+δ⁻¹)*(25 * ∑ g, (f g:ℝ)^2) := by
    rw [← (involutive2 (opt μ') 2).bijective.sum_comp fun g => (f g:ℝ)^2]
    simp only [dimA, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ rowBd μ f _ g) 2) ((powBd215 hδ).trans (le_of_eq (by ring)))
  have h3:0 ≤ (1+δ⁻¹) * ∑ g, (f g:ℝ)^2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity:0 ≤ 1+δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [dimBd21 μ (opt μ')]
end
end APF.DCB.LevelRed.DualNum
end

/- P.M25355 -/
section
namespace APF.DCB.LevelRed.DualNum
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 取dualNum为Bool ⊕ Unit→F -/
abbrev dualNum := Bool ⊕ Unit → F
/-- 按条件分段定义encodeBd2 -/
def encodeBd2 (b:dualNum):Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
/-- 定义valid -/
def valid (b:dualNum):Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
/-- 定义ActValid -/
def ActValid (act:Prop) (b:dualNum):Prop := (act → valid b) ∧ (¬ act → b = 0)
/-- 将求和化为f 0+f 1 -/
lemma sumEqAdd4 {K:Type} [AddCommMonoid K] (f:F → K): ∑ t, f t = f 0+f 1 := Fin.sum_univ_two f
/-- 由sum_equiv推得sumEqElim4 -/
lemma sumEqElim4 {K:Type} [AddCommMonoid K] (f:dualNum → K) :
    ∑ b, f b = ∑ u:F, ∑ v:F, ∑ w:F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl
variable (ψ:Bool ⊕ Bool → sm3) (act:Prop)
/-- 按条件分段定义matA30 -/
def matA30 (s:amAlg):sm3 :=
  if act then s.elim (ψ (.inl false)+ψ (.inl true)) fun b => ψ (.inr b) else adjTop (s = none)
/-- 用积定义sm41 -/
def sm41 (b:dualNum):sm3 := adjTop (ActValid act b)*if act then ψ (encodeBd2 b) else 1
variable {ψ act}
/-- 分类传递ConstSaturation条件 -/
lemma actMat {D i:ℕ} {p:AMAlgD} {I:Prop}
    (h:ConstSaturation D i p I fun s => s.elim (ψ (.inl false)+ψ (.inl true)) fun b => ψ (.inr b)) :
    ConstSaturation D i p (act → I) (matA30 ψ act) := by
  unfold matA30
  by_cases ha:act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using ConstSaturation.sumSmallGt p
/-- 将matA30 ψ act s展开为求和 -/
lemma matEqInl5 (s:amAlg) :
    matA30 ψ act s = ∑ b:dualNum, adjTop (∀ c, b (.inl c) = adjTop (s = some c))*sm41 ψ act b := by
  rw [sumEqElim4]
  by_cases ha:act <;> rcases s with _ | _ | _ <;>
    simp [sumEqAdd4, matA30, sm41, ActValid, valid, encodeBd2, ha, funext_iff]
/-- 分类得sm41 ψ act b=0 -/
lemma submEqZero6 {b:dualNum} (h0:b (.inl false) = 1) (h1:b (.inl true) = 1):sm41 ψ act b = 0 := by
  have: ¬ ActValid act b := fun h => by
    by_cases ha:act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [sm41, this]
/-- 分类传递b条件 -/
lemma inl33 {b:dualNum} (h:(encodeBd2 b).isRight):b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold encodeBd2 at h; split_ifs at h <;> simp_all
end
end APF.DCB.LevelRed.DualNum
end

/- P.M62709 -/
section
namespace APF.DCB.LevelRed.DualNum
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType76实例 -/
local instance gi624x15x0:projectionType76 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {𝓦:ZeroSm} {Λ:Type} {z:ℕ} [hz:Fact (2 ≤ z)]
/-- 分情形得elimRow row s≤8 -/
lemma elimRowBd (row s):elimRow row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [elimRow]
/-- 验证二进循环的t.1 -/
def RowSm (row:Bool) (c:ℕ) (st:Fin z → Bool ⊕ Bool) (t:Fin z × Fin 8):Prop :=
  t.1 < c ∧ t.2 < elimRow row (st t.1)
/-- 取smRow为x v (cl v (r+4*j)) -/
def smRow {W:Type} (cl:Fin 4 → ℕ → Λ) (j:ℕ) (x:Fin 4 → Λ → W) (v r:Fin 4):W := x v (cl v (r+4*j))
/-- 用积定义mul50 -/
def mul50 (ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → sm3) (c:ℕ) (cl:Fin 4 → ℕ → Λ) (st:Fin z → Bool ⊕ Bool)
    (ok:Prop) (x:Fin 4 → Λ → 𝓦.W):sm3 :=
  adjTop ok * ∏ j:Fin z, if j < c then ψ (st j) (smRow cl j x) else 1
/-- 按条件分段定义sm262 -/
def sm262 (A:IsCptIsOpenCond 𝓦.W) (row:Bool) (c:ℕ) (cl:Fin 4 → ℕ → Λ) (v:Fin 4) (j:Fin z) (s:Bool ⊕ Bool)
    (ρ:Fin 8 → ℕ) (w:Λ ⊕ Bool × Fin z → 𝓦.W):sm3 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2+4*j))) (.inr (false, .ofNat z (p.2+4*j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (elimRowBd ..)))))
  else 1
/-- 定义LenH -/
def LenH (c len:ℕ) (v:Fin 4) (u:Bool × Fin z):Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c*4)
/-- 要求二进循环中核对w的等式 -/
def SideRowH {W:Type} (row:Bool) (c len:ℕ) (cl:Fin 4 → ℕ → Λ) (w:Fin 4 → Λ ⊕ Bool × Fin z → W):Prop :=
  (∀ s (p:Fin z), p < c*4 →
    w (condSide row s true) (.inr (false, p)) = w (condSide row s false) (.inl (cl (condSide row s false) p))) ∧
  ∀ p:Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))
variable {row:Bool} {c:ℕ} {st:Fin z → Bool ⊕ Bool}
omit hz in
/-- 逐项，将sgEval展开为有限和 -/
lemma rowEqRow:sgEval (RowSm row c st) = ∑ j:Fin z, if j < c then elimRow row (st j) else 0 := by
  rw [sum30]
  refine sum_congr rfl fun j _ => ?_
  have := elimRowBd row (st j)
  split_ifs with h
  · simp [RowSm, h, depE3, Fin.card_filter_val_lt, this]
  · simp [RowSm, h]
omit hz in
/-- 把有限和化为积 -/
lemma sumEqMul4 (hc:c ≤ z) (m:ℕ):(∑ j:Fin z, if j < c then m else 0) = m*c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
omit hz in
/-- 推出sgEval (RowSm row c st)≤8*c -/
lemma rowLeMul (hc:c ≤ z):sgEval (RowSm row c st) ≤ 8*c := by
  rw [rowEqRow, ← sumEqMul4 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [elimRowBd .., le_rfl]
omit hz in
/-- 选取J控制J -/
lemma addEqIsRight (hc:c ≤ z) (st:Fin z → Bool ⊕ Bool): ∃ J:ℕ, J ≤ c ∧ sgEval (RowSm true c st)+J = 8*c ∧
    sgEval (RowSm false c st) = 3*c+5*J+5*sgEval fun j:Fin z => j < c ∧ (st j).isRight := by
  refine ⟨sgEval fun j:Fin z => j < c ∧ st j = .inl true,
    (candLe fun _ h => h.1).trans (by simp [depE3, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [rowEqRow]
    simp only [sum17, ← sumEqMul4 hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h:j < c <;> rcases st j with (_ | _) | _ <;> simp [elimRow, h]
variable (row c st) in
/-- 通过Σ构造ValLex -/
abbrev ValLex := Σ j:{j:Fin z // j < c}, Fin (elimRow row (st j))
/-- 定义evalEqUniv -/
def evalEqUniv (t:ValLex row c st):Fin z := .ofNat z (rkLeMinpoly (RowSm row c st) (t.1, t.2.castLE (elimRowBd ..)))
/-- 构造evalEqUniv所需见证 -/
lemma row6 (hc:8*c ≤ z) (t:ValLex row c st) :
    evalEqUniv t = rkLeMinpoly (RowSm row c st) (t.1, t.2.castLE (elimRowBd ..)) ∧ evalEqUniv t < sgEval (RowSm row c st) := by
  have h1:_ < sgEval _ := cardLtFinLt (S := RowSm row c st) (j := (t.1, t.2.castLE (elimRowBd ..))) ⟨t.1.2, t.2.2⟩
  have h2 := rowLeMul (row := row) (c := c) (st := st) (by omega)
  simp only [evalEqUniv, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
/-- 用外延性证明rowInj -/
lemma rowInj (hc:8*c ≤ z):(evalEqUniv:ValLex row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := iEqJ (S := RowSm row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((row6 hc _).1.symm.trans ((congrArg _ H).trans (row6 hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
/-- 用p刻画量化式 -/
lemma rowIff (hc:8*c ≤ z) (p:Fin z):(∃ t:ValLex row c st, evalEqUniv t = p) ↔ p < sgEval (RowSm row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (row6 hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := nId5 h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((row6 hc _).1.trans b)⟩⟩
/-- 按条件分段定义inlCone -/
def inlCone (cl:Fin 4 → ℕ → Λ) (x:Fin 4 → Λ → 𝓦.W) (θ:ValLex row c st → 𝓦.W) (v:Fin 4) (u:Bool × Fin z):𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend evalEqUniv θ 0 u.2)
      (if u.2 < c*4 then x (condSide row (v = 2) false) (cl (condSide row (v = 2) false) u.2) else 0)
  else 0
variable {cl:Fin 4 → ℕ → Λ} {x:Fin 4 → Λ → 𝓦.W}
/-- 由congrFun₂推得rowInj2 -/
lemma rowInj2 (hc:8*c ≤ z):(inlCone cl x:(ValLex row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [inlCone, (rowInj hc).extend_apply] using congrFun₂ H 0 (true, evalEqUniv t)
/-- 分类得inlCone cl x θ v u=0 -/
lemma valEqZero536 (hc:8*c ≤ z) (θ:ValLex row c st → 𝓦.W) (v u) (h: ¬ LenH c (sgEval (RowSm row c st)) v u) :
    inlCone cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a:v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0:Fin z → 𝓦.W) _ fun h' => h ⟨a, (rowIff hc p).1 h'⟩]
/-- 用ite_eq_left推出SideRowH -/
lemma rowGtElim (θ:ValLex row c st → 𝓦.W) :
    SideRowH row c (sgEval (RowSm row c st)) cl fun v => Sum.elim (x v) (inlCone cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
/-- 选取θ使inlCone cl x θ=y -/
lemma expGtMat (hc:8*c ≤ z) {y:Fin 4 → Bool × Fin z → 𝓦.W}
    (matLePow4: ∀ v u, ¬ LenH c (sgEval (RowSm row c st)) v u → y v u = 0)
    (mulGeSt:SideRowH row c (sgEval (RowSm row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ:ValLex row c st → 𝓦.W, inlCone cl x θ = y := by
  refine ⟨fun t => y 0 (true, evalEqUniv t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [inlCone]
  by_cases hvAux:v = 0 ∨ v = 2
  swap; · rw [ite_eq_right hvAux, matLePow4 _ _ fun h => hvAux h.1]
  rw [ite_eq_left hvAux]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases hvAux with rfl | rfl
      exacts [(mulGeSt.1 false p hp).symm, (mulGeSt.1 true p hp).symm]
    · exact (matLePow4 _ _ fun h => hp h.2).symm
  · by_cases hp: ∃ t:ValLex row c st, evalEqUniv t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (rowInj hc).extend_apply]
      rcases hvAux with rfl | rfl
      exacts [rfl, mulGeSt.2 _ (row6 hc t).2]
    · rw [matLePow4 v (true, p) fun h => hp ((rowIff hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0:Fin z → 𝓦.W) _ hp
variable {A:IsCptIsOpenCond 𝓦.W} {ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → sm3}
/-- 由val_ofNat推得smEqSide -/
lemma smEqSide (hc:8*c ≤ z) (θ:ValLex row c st → 𝓦.W) (j:{j:Fin z // j < c}) :
    ∏ v, sm262 A row c cl v j (st j) (fun i => rkLeMinpoly (RowSm row c st) (j, i)) (Sum.elim (x v) (inlCone cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => smRow cl j x (condSide row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt: ∀ r:Fin 4, (r:ℕ)+4*j.1 < c*4 := fun r => by have := r.2; have := j.2; omega
  have copy: ∀ r v:Fin 4, (if (Fin.ofNat z (r+4*j.1):ℕ) < c*4 then
      x v (cl v (Fin.ofNat z (r+4*j.1))) else 0) = x v (cl v (r+4*j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega:c*4 ≤ z)), lt, ite_true]
  have pass := fun i => (rowInj hc).extend_apply θ 0 ⟨j, i⟩
  simp only [sm262, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]
/-- 由j.elim构造sm256 -/
def sm256 (A:IsCptIsOpenCond 𝓦.W) (row:Bool) (c:ℕ) (cl:Fin 4 → ℕ → Λ) (st:Fin z → Bool ⊕ Bool) (ok:Prop) (v:Fin 4)
    (j:Option (Fin z)):(Λ ⊕ Bool × Fin z → 𝓦.W) → sm3 :=
  j.elim (fun _ => adjTop ok) fun j => sm262 A row c cl v j (st j) fun i => rkLeMinpoly (RowSm row c st) (j, i)
/-- 用prod_subtype推出𝓦.W -/
lemma sm111 (h: ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc:8*c ≤ z) (ok:Prop):mul50 ψ c cl st ok x = ∑ y:Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, adjTop (∀ u, ¬ LenH c (sgEval (RowSm row c st)) v u → y v u = 0) *
        ∏ j, sm256 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      adjTop (SideRowH row c (sgEval (RowSm row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hok:ok
  swap; · simp [mul50, sm256, hok, Fintype.prod_option]
  have recA: ∀ f:Fin z → sm3, (∏ j, if j.1 < c then f j else 1) = ∏ j:{j:Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [mul50, one2 hok, one_mul, recA, h, ← prodEqSum_2]
  refine Fintype.sum_of_injective (inlCone cl x) (rowInj2 hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hNeA
    exact hy (expGtMat hc (fun v => prodIndep (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeA) v (mem_univ v)))) (prodIndep (right_ne_zero_of_mul hNeA)))
  · simp only [one2 (rowGtElim θ), one2 (valEqZero536 hc θ _), one_mul, mul_one, Fintype.prod_option, sm256,
      Option.elim, one2 hok, ← smEqSide hc θ]
    rw [prod_comm (s := (univ:Finset (Fin 4))), ← recA fun j => ∏ v, sm262 A row c cl v j (st j)
      (fun i => rkLeMinpoly (RowSm row c st) (j, i)) (Sum.elim (x v) (inlCone cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [sm262, hj]
/-- 用coeffEqSupp推出RelativeRk -/
lemma mulRow (hA: ∀ s side, 𝓦.RelativeAt _ (A row s side))
    (h: ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc:8*c ≤ z) (cl:Fin 4 → ℕ → Λ) (st:Fin z → Bool ⊕ Bool) (ok:Prop) :
    RelativeRk (U := Bool × Fin z) (52*c+4) (mul50 ψ c cl st ok) (SideRowH row c (sgEval (RowSm row c st)) cl)
      (LenH c (sgEval (RowSm row c st))) (sm256 A row c cl st ok) := by
  have hS := rowLeMul (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12*c+(1+c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => sm111 h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.coeffEqSupp (adjTop _) (by rw [indep5]; split_ifs <;> simp)
    · unfold sm256 sm262; dsimp only [Option.elim]; split_ifs; exacts [ZeroSm.comp (hA ..) _, 𝓦.coeffEqSupp _ (.inr rfl)]
  · refine (candLe fun _ h => h.2).trans ?_
    generalize sgEval (RowSm row c st) = r at *
    rw [sum30]; simp [depE3, Fin.card_filter_val_lt]; omega
  · rw [sum17, Fintype.sum_option, ← sum17]
    refine add_le_add (by split_ifs <;> simp) ((candLe (q := fun j:Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [depE3, Fin.card_filter_val_lt]))
omit hz in
/-- 把连乘化为mul50 -/
lemma smEqMulE (κ:Fin z → dualNum): ∏ j:Fin z, sm41 (fun s => ψ s (smRow cl j x)) (j < c) (κ j) =
    mul50 ψ c cl (fun j => encodeBd2 (κ j)) (∀ j:Fin z, ActValid (j < c) (κ j)) x := by
  simp only [sm41, mul50, prod_mul_distrib, prodId]
end
end APF.DCB.LevelRed.DualNum
end

/- P.M02262 -/
section
namespace APF.DCB.LevelRed.DualNum
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {D IsSymmSubCondition X Λ W:Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] {z:ℕ} [Fact (2 ≤ z)]
/-- 以乘积类型定义mid6 -/
abbrev mid6 (D IsSymmSubCondition:Type) := D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition
section cells
variable (cl:mid6 D IsSymmSubCondition → Bool → Fin z → Λ) (g:FamSym D IsSymmSubCondition)
/-- 用向量定义ofNatH -/
def ofNatH:Fin 4 → Fin z → Λ := ![cl (toAffPt6 g) false, cl (exp5 g) false, cl (toAffPt6 g) true, cl (exp5 g) true]
/-- 由ofNatH构造ofNat2 -/
def ofNat2 (s:ℕ × ℕ) (v:Fin 4) (p:ℕ):Λ := ofNatH cl g v (.ofNat z (p+(![s.1, s.2, s.1, s.2] v-toAffPt s*4)))
/-- 由cond构造cond7 -/
def cond7 (b:Bool) (p:Fin 5) (s:Bool):Fin 4 :=
  cond s (![condSide (!b) false false, condSide (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
/-- 按两类分支定义saMat -/
abbrev saMat (D IsSymmSubCondition Λ:Type) (z:ℕ) := Λ ⊕ (FamSym D IsSymmSubCondition × Fin 4) × Bool × Fin z
/-- 定义ofReal6 -/
def ofReal6 (b:Bool) (s:ℕ × ℕ) (p:Fin 5) (t:Bool) (j:Fin z):saMat D IsSymmSubCondition Λ z :=
  let v := cond7 b p t
  let u := cond t (.inl (ofNat2 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (ofNatH cl g v j), .inl (ofNatH cl g v j)] p
end cells
variable (π:D → Equiv.Perm X) (cl:mid6 D IsSymmSubCondition → Bool → Fin z → Λ) (n:mid6 D IsSymmSubCondition → X → ℕ)
/-- 由mvP8构造injInj2 -/
def injInj2 (g:FamSym D IsSymmSubCondition) (v:Fin 4) (o:X):X × FrameH D IsSymmSubCondition := (mvP8 π g v o, exCastSubmat g v)
omit [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] in
/-- 推出(injInj2 π g v).Injective -/
lemma injInjInj (g:FamSym D IsSymmSubCondition) (v):(injInj2 π g v).Injective := fun _ _ h => (mvP8 π g v).injective (congrArg Prod.fst h)
/-- 通过n构造injInj -/
def injInj (o:X) (g:FamSym D IsSymmSubCondition):ℕ × ℕ := (n (toAffPt6 g) o, n (exp5 g) o)
/-- 要求二进循环中核对a的等式 -/
def sumSm2 (a:X × FrameH D IsSymmSubCondition → Λ → W):Prop :=
  (∀ (k:isLeftIsRight D IsSymmSubCondition) o (j:Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j:Fin z, j < n (toAffPt6 g) o-toAffPt (injInj n o g)*4 →
      a (injInj2 π g 0 o) (ofNatH cl g 0 j) = a (injInj2 π g 2 o) (ofNatH cl g 2 j)) ∧
    ∀ j:Fin z, j < n (exp5 g) o-toAffPt (injInj n o g)*4 →
      a (injInj2 π g 1 o) (ofNatH cl g 1 j) = a (injInj2 π g 3 o) (ofNatH cl g 3 j)
/-- 由smRow构造unifEqRoot -/
def unifEqRoot (a:X × FrameH D IsSymmSubCondition → Λ → W) (g:FamSym D IsSymmSubCondition) (o:X) (j:ℕ):Fin 4 → Fin 4 → W :=
  smRow (ofNat2 cl g (injInj n o g)) j fun v => a (injInj2 π g v o)
variable {π cl n}
/-- 用ofNat刻画量化式 -/
lemma ofNatBd {a m:ℕ} (h:m ≤ a) (_h':a ≤ z) (P:Fin z → Prop):(∀ j:Fin z, j < a → P j) ↔
    (∀ j:Fin z, j < a-m → P j) ∧ ∀ p < m, P (.ofNat z (p+(a-m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e:j < a-m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j-(a-m)) (by omega)
omit [Fact (2 ≤ z)] in
/-- 由mod_add_div推得iffDsimp -/
lemma iffDsimp {c:ℕ} (hc:c ≤ z) (P:ℕ → Prop) :
    (∀ p < c*4, P p) ↔ ∀ j:Fin z, j < c → ∀ r:Fin 4, P (r+4*j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p/4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
omit [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] in
/-- 验证积满足toAffPt -/
lemma injInjBd (o:X) (g:FamSym D IsSymmSubCondition):toAffPt (injInj n o g)*4 ≤ n (toAffPt6 g) o ∧ toAffPt (injInj n o g)*4 ≤ n (exp5 g) o :=
  le_min_iff.1 (mulLeMin (injInj n o g))
omit [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] in
/-- 用sumSm2刻画量化式 -/
lemma condIffInj (hn: ∀ k o, n k o ≤ z) (a:X × FrameH D IsSymmSubCondition → Λ → W) :
    (∀ k o (j:Fin z), j < n k o → a (valLtOne3 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (valLtOne3 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    sumSm2 π cl n a ∧ ∀ u:(FamSym D IsSymmSubCondition × X) × Fin z, u.2 < toAffPt (injInj n u.1.2 u.1.1) →
      unifEqRoot π cl n a u.1.1 u.1.2 u.2 0 = unifEqRoot π cl n a u.1.1 u.1.2 u.2 2 ∧
      unifEqRoot π cl n a u.1.1 u.1.2 u.2 1 = unifEqRoot π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [elimSubty.surjective.forall, Sum.forall, Sum.forall, sumSm2, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := FamSym D IsSymmSubCondition × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := injInjBd (n := n) o g
  have k':toAffPt (injInj n o g) ≤ z := by have := hn (toAffPt6 g) o; omega
  refine (and_congr (ofNatBd k.1 (hn ..) _) (ofNatBd k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [iffDsimp k', iffDsimp k']
  simp only [funext_iff, imp_and, forall_and]
  rfl
/-- 定义srMvP2 -/
abbrev srMvP2 (D IsSymmSubCondition Λ:Type) (z:ℕ) := (FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) × saMat D IsSymmSubCondition Λ z
variable (cl) in
/-- 定义condInl -/
def condInl (m:isLeftIsRight D IsSymmSubCondition → ℕ) (b b':Bool) (k:isLeftIsRight D IsSymmSubCondition) (p:Fin 5):Bd z (srMvP2 D IsSymmSubCondition Λ z) :=
  (if p = 0 then m (equivInvolutive b b' k) else 0, (false, true), fun t j =>
    (cond t (equivPerm b' k.1.2.2, k.1.2.2) (equivPerm b k.1.2.1, k.1.2.1), .inl (cl (equivInvolutive b b' k) t j)))
variable (cl) in
/-- 由valLtOne5构造cond4 -/
def cond4 (μ:FamSym D IsSymmSubCondition → sm69) (b:Bool) (g:FamSym D IsSymmSubCondition) (p:Fin 5):Bd z (srMvP2 D IsSymmSubCondition Λ z) :=
  (valLtOne5 b (μ (numSpan b p g)) p, sd b p, fun t j =>
    ((exCastSubmat (numSpan b p g) (cond7 b p t), equivPerm b (exCastSubmat (numSpan b p g) (cond7 b p t))), ofReal6 cl (numSpan b p g) b (μ (numSpan b p g)).1 p t j))
variable (π cl n) in
/-- 由q.elim构造valLePow -/
def valLePow (μ:X → FamSym D IsSymmSubCondition → sm69) (op:X → Bool) (q:isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition) (p:Fin 5) (o:X):Bd z (srMvP2 D IsSymmSubCondition Λ z) :=
  q.elim (fun k => condInl cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => cond4 cl (μ o) (op o) g p
variable (π) in
/-- 由degEqVal构造saInl -/
def saInl (b:Bool) (x:X × FrameH D IsSymmSubCondition):X × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition := (degEqVal π (equivPerm b x.2) x.1, x.2, equivPerm b x.2)
variable (π cl n) in
/-- 验证二进循环的sumSm2 -/
def InlInj (μ:X → FamSym D IsSymmSubCondition → sm69) (op:X → Bool) (a:X × FrameH D IsSymmSubCondition → saMat D IsSymmSubCondition Λ z → W):Prop :=
  sumSm2 π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, SideRowH (!op o) (toAffPt (μ o g).1) ((μ o g).2 !op o) (ofNat2 cl g (μ o g).1)
    fun v l => a (injInj2 π g v o) (l.map id ((g, v), ·))
variable {μ:X → FamSym D IsSymmSubCondition → sm69} {op:X → Bool}
omit [Fintype X] in
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 用InlInj刻画量化式 -/
lemma iffAssocCongr (hμ: ∀ o g, (μ o g).1 = injInj n o g) (a:X → srMvP2 D IsSymmSubCondition Λ z → W) :
    (∀ q o p (j:Fin z), j < (valLePow π cl n μ op q p o).1 →
      a (sumLeIsNonarchimedean π q (valLePow π cl n μ op q p o).2.1.1 o) ((valLePow π cl n μ op q p o).2.2 false j) =
        a (sumLeIsNonarchimedean π q (valLePow π cl n μ op q p o).2.1.2 o) ((valLePow π cl n μ op q p o).2.2 true j)) ↔
    InlInj π cl n μ op fun x l => a (saInl π (op x.1) x).1 ((saInl π (op x.1) x).2, l) := by
  rw [InlInj, sumSm2, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(involutiveGt (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, equivInvolutive, sumLeIsNonarchimedean, valLePow, condInl, saInl]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (involutive2 (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [valLePow, cond4, Sum.elim_inr, involutive2 _ _ g, hμ, SideRowH]
    cases h:op o <;>
      simp [h, hμ, Fin.forall_fin_succ, numSpan, sd, cond7, exCastSubmat, mvP8, sumLeIsNonarchimedean, degEqVal, toAffPt6, exp5, ofReal6, condSide, valLtOne5, saInl, injInj2, injInj] <;>
      simp [equivPerm] <;> tauto
/-- 由sum_comp推得sum117 -/
lemma sum117 {M:Type} [AddCommMonoid M] (f:mid6 D IsSymmSubCondition → M) :
    ∑ k, f k = ∑ k:isLeftIsRight D IsSymmSubCondition, f k+(∑ g, f (toAffPt6 g) + ∑ g, f (exp5 g)) := by
  rw [← elimSubty.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl
omit [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] in
/-- 分类时用2*K控制valLePow -/
lemma expBd10 {K:ℕ} (hμ: ∀ o g, (μ o g).1 = injInj n o g) (hr: ∀ o g row, (μ o g).2 row ≤ 8*toAffPt (μ o g).1)
    (hn: ∀ k o, n k o ≤ K) (q p o):(valLePow π cl n μ op q p o).1 ≤ 2*K := by
  rcases q with k | g
  · have := hn (equivInvolutive (op o) (op (π k.1.1 o)) k) o
    simp only [valLePow, condInl, Sum.elim_inl]; split_ifs <;> omega
  · simp only [valLePow, cond4, Sum.elim_inr]
    generalize numSpan _ _ _ = g
    have a := injInjBd (n := n) o g; have b := hr o g !op o; have := hn (toAffPt6 g) o; have := hn (exp5 g) o
    fin_cases p <;> simp [valLtOne5, hμ, injInj] at a b ⊢ <;> omega
/-- 由sum_le_sum推得bddDegMem4 -/
lemma bddDegMem4 (hμ: ∀ o g, (μ o g).1 = injInj n o g) (hr: ∀ o g row, (μ o g).2 row ≤ 8*toAffPt (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (valLePow π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum117, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (involutiveGt (op o) fun k => op (π k o)).bijective.sum_comp fun k:isLeftIsRight D IsSymmSubCondition => n k o]
    simp [valLePow, condInl]; omega
  · simp only [valLePow, cond4, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (involutive2 (op o) p).bijective.sum_comp fun g =>
      valLtOne5 (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := injInjBd (n := n) o g; have b := hr o g !op o
    simp [valLtOne5, hμ, injInj, Fin.sum_univ_five] at a b ⊢; omega
/-- 由q.elim构造finInf -/
abbrev finInf (q:isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition):ℕ := q.elim (fun _ => 640) fun _ => 1279
omit [Fintype X] in
/-- 把二重和化为和 -/
lemma finInfEqDim (o:X): ∑ q, (∑ p, ((valLePow π cl n μ op q p o).valA2:ℝ))^2/finInf q =
    (∑ k:isLeftIsRight D IsSymmSubCondition, (n k o:ℝ)^2)/640+dimA (μ o) (op o)/1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (involutiveGt (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [Bd.valA2, valLePow, condInl]
  · rw [dimA, sum_div]; rfl
end
end APF.DCB.LevelRed.DualNum
end

/- P.M13892 -/
section
namespace APF.DCB.LevelRed.LamEquiv
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
variable {𝓦:ZeroSm} {V P S J E H G Λ:Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E] [Fintype H] [Fintype G]
/-- 按定义验证𝓦.RelativeAt -/
lemma mvPEqZero2 (t:Prop) (l:Λ):𝓦.RelativeAt Λ fun a => adjTop (t → a l = 0) := by
  by_cases ht:t
  · simpa [ht] using 𝓦.suppAlg (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.coeffEqSupp 1 (.inr rfl)
omit [Fintype V] in
/-- 由单调性验证ssrMvP -/
lemma card23 (en:P → Bool → V) (T:S → Prop) (v:S → V) (l:S → Λ) :
    ssrMvP (card S) en (fun _ => 0) fun x:V → Λ → 𝓦.W => adjTop (∀ s, T s → x (v s) (l s) = 0) :=
  ((ssrMvP.inlMemInr (N := fun _ => 1) (n := fun _ _ => 0) fun s => ssrMvP.detLog (v s) (mvPEqZero2 (T s) (l s))).mono
    (by simp) (by simp)).congr fun x => (prodId _).symm
omit [Fintype H] [Fintype G] in
/-- 对i归纳证归纳证求和保持Wf -/
lemma cardEqPos [AddCommGroup H] (g:G → H) {pos:ℕ → E → H} {mv:ℕ → E → Option G}
    (step: ∀ i e, pos (i+1) e = pos i e+(mv i e).elim 0 g) (i:ℕ) :
    Wf 𝓦 ((4*i+3)*card E) (condA fun o => Equiv.addRight (g o))
      (fun p => ∑ s:Fin i, sgEval fun e => pos s e = p.1 ∧ mv s e = some p.2) (pos 0) (pos i) := by
  induction i with
  | zero => exact (Wf.cardGt3 (fun _ => none) fun _ => rfl).mono (by simp) (by simp)
  | succ i ih =>
    have edge := Wf.cardGt3 (𝓦 := 𝓦) (en := condA fun o => Equiv.addRight (g o)) (a := pos i) (b := pos (i+1))
      (fun e => (mv i e).map fun o => (pos i e, o)) fun e => by
        rw [step]
        cases mv i e
        exacts [(add_zero _).symm, ⟨false, true, rfl, rfl⟩]
    refine (ih.trans edge).mono (le_of_eq (by ring)) ?_
    rintro ⟨u, o⟩
    rw [Fin.sum_univ_castSucc]
    refine add_le_add le_rfl (candLe fun e he => ?_)
    obtain ⟨o', ho, e'⟩ := Option.map_eq_some_iff.1 he
    cases e'
    exact ⟨rfl, ho⟩
variable [AddCommGroup H] {Q B:Type} [Fintype Q] [Fintype B]
/-- 逐点，将积写作adjTop值 -/
lemma smId138 {W:Type} [Fintype W] [Zero W] {p c:E → H} {s:E → (Q × H) × B}
    (inj:(fun e => (p e, s e)).Injective) (hc: ∀ e, p e+(s e).1.2 = c e) (w:E → W) (T:(E → W) → Prop) :
    ∑ y:H → (Q × H) × Bool × B → W,
      adjTop (∀ e, w e = y (p e) ((s e).1, true, (s e).2))*adjTop (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        adjTop (∀ z:H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) → y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q:Q × H, adjTop (∀ v t, y v (q, true, t) = y (v+q.2) (q, false, t)) = (adjTop (T w):sm3) := by
  simp only [prodId, mul11]
  let start:H × (Q × H) × B → W := Function.extend (fun e => (p e, s e)) w fun _ => 0
  have used: ∀ e, start (p e, s e) = w e := inj.extend_apply w _
  have unused: ∀ z, (¬ ∃ e, (p e, s e) = z) → start z = 0 := Function.extend_apply' w _
  refine sum19 ?_ fun hT => ?_
  · rintro y ⟨⟨⟨put, test⟩, -⟩, carry⟩
    convert test using 1
    exact funext fun e => by rw [put, carry, hc]
  refine ⟨fun v u => start (cond u.2.1 v (v-u.1.2), u.1, u.2.2),
    ⟨⟨⟨fun e => (used e).symm, ?_⟩, unused⟩, ?_⟩, ?_⟩
  · convert hT using 1
    exact funext fun e => by simp only [cond, ← hc, add_sub_cancel_right, used]
  · intro q v t
    simp only [cond, add_sub_cancel_right]
  · rintro y ⟨⟨⟨put, -⟩, zero⟩, carry⟩
    have first: ∀ z:H × (Q × H) × B, y z.1 (z.2.1, true, z.2.2) = start z := fun z => by
      by_cases hz: ∃ e, (p e, s e) = z
      · obtain ⟨e, rfl⟩ := hz
        rw [used, put]
      · rw [unused z hz, zero z hz]
    funext v ⟨q, b, t⟩
    cases b
    · exact ((congrArg (y · (q, false, t)) (sub_add_cancel v q.2)).symm.trans (carry q _ t).symm).trans
        (first (v-q.2, q, t))
    · exact first (v, q, t)
/-- 选取函数g满足ssrMvP -/
lemma elimEqAdd4 {en:P → Bool → H} {N:ℕ} {n:P → ℕ} {a b c:J → H} {p:J × Bool → H}
    {s:J × Bool → (Q × H) × B} (hw:Wf 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj:(fun e => (p e, s e)).Injective) (hc: ∀ e, p e+(s e).1.2 = c e.1) (cl hContEqFin:J → Λ) :
    ∃ g:(H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → sm3,
      ssrMvP (N+3*card J+card H*(card H*(card Q*card B))) en n g ∧
      ∀ x:H → Λ → 𝓦.W, adjTop (∀ j, x (a j) (cl j) = x (b j) (hContEqFin j)) =
        ∑ y:H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q:Q × H, adjTop (∀ v t, y v (q, true, t) = y (v+q.2) (q, false, t)) := by
  let cell:Bool → (Q × H) × B → Λ ⊕ (Q × H) × Bool × B := fun o u => .inr (u.1, o, u.2)
  have hInl69 := hw _ (fun e => .inl (cond e.2 cl hContEqFin e.1)) fun e => cell true (s e)
  have meet := Wf.cardGt3 (𝓦 := 𝓦) (en := en) (a := c) (b := c) (fun _ => none) (fun _ => rfl) _
    (fun j => cell false (s (j, true))) fun j => cell false (s (j, false))
  have zero := card23 (𝓦 := 𝓦) en (fun z:H × (Q × H) × B => ¬ ∃ e, (p e, s e) = z) Prod.fst
    fun z => cell true z.2
  refine ⟨_, ((hInl69.mul meet).mul zero).mono (le_of_eq ?_) (by simp), fun x => ?_⟩
  · simp only [Fintype.card_prod]
    ring
  · exact (smId138 inj hc (fun e => x (cond e.2 a b e.1) (cond e.2 cl hContEqFin e.1))
      fun w => ∀ j, w (j, true) = w (j, false)).symm
end
end APF.DCB.LevelRed.LamEquiv
end
