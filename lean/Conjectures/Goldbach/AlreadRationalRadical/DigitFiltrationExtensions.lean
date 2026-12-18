import Conjectures.Goldbach.AlreadRationalRadical.FiniteFieldLinearForms

/-! 通过模坐标的延拓比较相邻层的滤过，并研究带权表示的可测性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M06899 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
open RMA
variable {p:ℕ} [Fact p.Prime]
/-- 化简证明xMem7 -/
theorem xMem7 {M M':FMS.{0} (PFC p)} (B:WtModel p M) (B':WtModel p M') {𝒦:Set (M.F × M'.F)}
    (span19:SmulCone 𝒦) (hF: ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH: ∀ φ, NZFS p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ:IsBddWt p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordFn p 0), B'.H γ (coordFn p 0)) ∈ 𝒦 :=
  have h := B.toLinMapMem B' span19 1 0 (fun d hd => hF d fun e => hd (by simp [e, IsSuppBelow])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (valNeZero3 0), h.2 _ (evMono 0) (by simp [FinsuppSingle2])⟩
/-- 构造L2F.TopConst所需见证 -/
theorem memBdGe {M:FMS.{0} (PFC p)} (B:WtModel p M) {σ:Type} [Fintype σ] [DecidableEq σ] {n:σ → ℕ}
    (hn:Function.Injective n):L2F.TopConst (fun j:σ × {γ:ℝ → ℝ≥0 // IsBddWt p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordFn p (n j.1)) := by
  obtain ⟨𝒦, -, mem, comapBdL⟩ := B.flatE (fun α => e p (n α)) (fun α => coordFn p (n α))
    (fun _ => evMono _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.topA j.2.2 (evMono _) (by simp),
    fun i j => ⟨comapBdL _ _ i.2.2 _ (mem _ _ j.2.2).1, comapBdL _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩
/-- 选取t使OrderDualH t -/
theorem exExPair (L:Type) [Finite L]: ∃ t:L → ℕ ↪ ℕ, OrderDualH t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
/-- 反证证函数为单射 -/
theorem OrderDualH.injMap {L:Type} {t:L → ℕ ↪ ℕ} (h:OrderDualH t):Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩
variable {W:ResGG p} {σ:Type} [Fintype σ] {q:σ → ℕ} (hq: ∀ α, 0 < q α)
  {s:σ → ℕ ↪ ℕ} (hs:OrderDualH s) {t:(Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht:OrderDualH t)
include hq hs ht
/-- 化简证使FMS.mapF与y (s α)相等 -/
theorem exSub7: ∃ (M₀:FMS.{0} (PFC p)) (φ ψ:M₀.toSMS.Hom W.M.toSMS)
    (hφ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (φ.app Unit S) = FMS.rank S)
    (hψ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (ψ.app Unit S) = FMS.rank S),
    ∀ α (y:(ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, FilterEv i y) → ∃ x, FMS.mapF φ hφ x = y (s α) ∧
      FMS.mapF ψ hψ x = (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exSub2 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, FilterEv i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c: ∀ α l, SuppMonomial i (s α) (t ⟨α, l⟩) := fun α l => (SuppMonomial.nonempPushforward ..).some
      refine equivCardGt (I := fun α => coordIndices p (s α) i) (fun _ _ ne => disjointA (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjointA (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.rangeIm2 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩
/-- 选取M₀满足L2F.TopConst -/
theorem exSub3 [DecidableEq σ] (D:DigMod W): ∃ (M₀:FMS.{0} (PFC p)) (φ ψ:M₀.toSMS.Hom W.M.toSMS)
    (hφ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (φ.app Unit S) = FMS.rank S)
    (hψ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (ψ.app Unit S) = FMS.rank S)
    (x x':σ × {γ:ℝ → ℝ≥0 // IsBddWt p γ} → M₀.F), L2F.TopConst x x' ∧ ∀ α γ,
      FMS.mapF φ hφ (x (α, γ)) = D.wtFilt γ.1 (coordVar p (s α 0)) ∧ FMS.mapF ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.wtFilt (γ.1 ∘ eval12 p √(q α)) (coordVar p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exSub7 (W := W) hq hs ht
  have link: ∀ γ, IsBddWt p γ → ∀ n, (D.B all).F γ (e p n) = D.wtFilt γ (coordVar p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (valNeZero3 n), e, finsuppEqCoord]; rfl
  have key: ∀ j:σ × {γ:ℝ → ℝ≥0 // IsBddWt p γ}, ∃ x x', FMS.mapF φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FMS.mapF φ hφ x' = (D.B all).H j.2.1 (coordFn p (s j.1 0)) ∧ FMS.mapF ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        boxSum Finset.univ fun l => D.wtFilt (j.2.1 ∘ eval12 p √(q j.1)) (coordVar p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have:Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos:0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := sgEqApp (D.B all) (s α)
    obtain ⟨B', hB'⟩ := span40 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one:IsBddWt p 1 := IsBddWt.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := xMem7 B B' (rangeGt3 φ ψ hφ hψ)
      (fun d hd => (h α _ (allGt2 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (allGt D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (valNeZero3 0), zMod10, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, finsuppLapply, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [zMod10, link _ (eval72 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hIdeal3 using key
  have comm := memBdGe (D.B all) hs.injMap
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (cone5 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hIdeal3 _⟩⟩
  · rw [hx, hx']; exact comm.topA j
  · rw [← cone4 φ hφ, ← cone4 φ hφ, hx, hx', hx, hx']; exact comm.comapBdL i j
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M18429 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
omit [W.IsDense] in
/-- 逐点证使数乘与D.wtFilt相等 -/
private theorem exetaleChart (D:DigMod W) {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod p}
    (hE:LocU fun ω α => E α ω) {n:σ → ℕ} (hn:Function.Injective n) :
    ∃ g:MixRen, ∀ γ, IsBddWt p γ → ∀ α, g • D.wtFilt γ (coordVar p (n α)) = D.wtFilt γ (E α) := by
  have names := coordGt (Fact.out:p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((iffIndep.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩
omit [GsGeo.IsDense W] in
/-- 选取M₀满足L2F.TopConst -/
theorem DigMod.exSubalgAlgIndep (D:DigMod W) {σ:Type} [Fintype σ] [DecidableEq σ] (q:σ → ℕ) (hq: ∀ α, 0 < q α)
    {E:σ → MSS → ZMod p} {E':(Σ α, Fin (q α)) → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
    (hEImpl:LocU fun ω a => E' a ω): ∃ (M₀:FMS.{0} (PFC p)) (φ ψ:M₀.toSMS.Hom W.M.toSMS)
      (hφ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (φ.app Unit S) = FMS.rank S)
      (hψ: ∀ S:M₀.Sub Unit, FMS.rank (M := W.M) (ψ.app Unit S) = FMS.rank S)
      (x x':σ × {γ:ℝ → ℝ≥0 // IsBddWt p γ} → M₀.F), L2F.TopConst x x' ∧ ∀ α γ,
        FMS.mapF φ hφ (x (α, γ)) = D.wtFilt γ.1 (E α) ∧ FMS.mapF ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.wtFilt (γ.1 ∘ eval12 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := DisjointLeftFact.exExPair σ
  obtain ⟨t, ht⟩ := DisjointLeftFact.exExPair (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := DisjointLeftFact.exSub3 hq hs ht D
  obtain ⟨g, hg⟩ := exetaleChart D hE hs.injMap
  obtain ⟨g', hg'⟩ := exetaleChart D hEImpl ht.injMap
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.rank_act g Unit _).trans (hφ S),
    fun S => (W.rank_act g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos:0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', span2, hg' _ (DisjointLeftFact.eval72 γ.2 pos)]
/-- 素幂滤过中有m=logMes p -/
theorem mEqMes (hp:3 ≤ p) (m:Measure ℝ) [IsFiniteMeasure m] (h0:m (Set.Ico 1 (p:ℝ))ᶜ = 0)
    (h1:m.real Set.univ = Real.log p) (h:m.map (eval12 p √2) = m):m = logMes p :=
  DisjointLeftFact.mEqMes2 hp m h0 h1 h
/-- 按定义得LocU (coordVar p n) -/
private theorem coord17 (n:ℕ):LocU (coordVar p n) :=
  (iffIndep.1 (coordGt (Fact.out:p.Prime).two_le ⟨fun _:Unit => n, fun _ _ _ => rfl⟩)).1 ()
/-- 验证素幂滤过的LocU -/
private theorem coordGt_2P1616:LocU fun ω (l:Fin 2) => coordVar p l ω :=
  coordGt (Fact.out:p.Prime).two_le Fin.valEmbedding
/-- 以积分表示半径平方 -/
private theorem spanEqInt (D:DigMod W) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) :
    radius (boxSum Finset.univ fun l:Fin 2 => D.wtFilt γ (coordVar p l))^2 = 2 * ∫ μ, (γ μ*γ μ:ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat coordGt_2P1616
  have suppE:cPair (D.wtFilt γ (coordVar p 0)) (D.wtFilt γ (coordVar p 1)) = 0 := by
    have := (D.B DisjointLeftFact.all).matEqZero7 hγ hγ (DisjointLeftFact.liZMod3 zero_ne_one)
    rwa [D.link _ _ _ hγ (valNeZero3 _), D.link _ _ _ hγ (valNeZero3 _), e, e, finsuppEqCoord, finsuppEqCoord] at this
  have sumSm2:((Finset.univ:Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.span6 zero_ne_one fun l => mem γ l hγ, sumSm2, spanEqZero, boxEqTop, powEqMat, ← matEqPow, ← matEqPow,
    D.lowE hγ hγ (coord17 _), D.lowE hγ hγ (coord17 _)]
  exact (congrArg (_+2 * ·) suppE).trans (by ring)
/-- 由cast_ofNat推得intEqEval2 -/
private theorem intEqEval2 (D:DigMod W) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) :
    ∫ μ, (γ μ*γ μ:ℝ) ∂D.m = ∫ μ, (γ (eval12 p √2 μ)*γ (eval12 p √2 μ):ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.exSubalgAlgIndep (fun _:Unit => 2) (fun _ => two_pos) (E := fun _ => coordVar p 0)
    (E' := fun a => coordVar p a.2) ((coord17 0).comp (uniqueSymmApply (Equiv.funUnique Unit _).symm))
    (coordGt_2P1616.comp (uniqueSymmApply ((Equiv.uniqueSigma fun _:Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((coneE4 φ hφ (x ((), ⟨γ, hγ⟩))).trans (coneE4 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← matEqPow, D.lowE hγ hγ (coord17 0), val3, mul_pow, spanEqInt D (DisjointLeftFact.eval72 hγ (by positivity))] at e
  simpa using e
/-- 用外延性得D.m=logMes p -/
theorem DigMod.mes2 (D:DigMod W) (hp:3 ≤ p):D.m = logMes p := by
  obtain ⟨fin, supp, mass⟩ := D.isFinEqReal
  refine mEqMes hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq: ∀ μ, ((A.indicator fun _ => (1:ℝ≥0)) μ*(A.indicator fun _ => (1:ℝ≥0)) μ:ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h:μ ∈ A <;> simp [h]
  have := intEqEval2 D ((IsBddWt.const 1).indicatorA hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (DisjointLeftFact.msEval _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (DisjointLeftFact.msEval _ hA)]
  rfl
end APF.ResGeo
end
end

/- P.M85481 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
variable {p:ℕ} [Fact p.Prime]
/-- 用p控制1:ℝ -/
private theorem pBd:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
omit [Fact p.Prime] in
/-- 素幂滤过中eval12 p c可测 -/
theorem msEval (c:ℝ):Measurable (eval12 p c) := by
  have log:Measurable fun μ:ℝ => Real.logb p (c*μ) :=
    (Real.measurable_log.comp (measurable_const_mul c)).div_const _
  exact (measurable_const_mul c).div ((measurable_of_countable fun k:ℤ => (p:ℝ)^k).comp log.floor)
/-- 线性组合证eval12属于Set.Ico -/
theorem evalIco {c μ:ℝ} (h:0 < c*μ):eval12 p c μ ∈ Set.Ico (1:ℝ) p := by
  have hp := pBd (p := p)
  have pos:(0:ℝ) < p := one_pos.trans hp
  rw [eval12, Set.mem_Ico, one_le_div (zpow_pos pos _), div_lt_iff₀ (zpow_pos pos _), ← zpow_one_add₀ pos.ne',
    ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp h, ← Real.logb_lt_iff_lt_rpow hp h]
  exact ⟨Int.floor_le _, by push_cast; linarith [Int.lt_floor_add_one (Real.logb p (c*μ))]⟩
/-- 将eval12值化为μ -/
theorem evalE21 (n:ℕ) {μ:ℝ} (h:μ ∈ Set.Ico (1:ℝ) p):eval12 p ((p:ℝ)^n) μ = μ := by
  have hp := pBd (p := p)
  have pos:(0:ℝ) < p := one_pos.trans hp
  have hμ:0 < μ := one_pos.trans_le h.1
  have floor: ⌊Real.logb p ((p:ℝ)^n*μ)⌋ = n := by
    rw [Real.logb_mul (pow_pos pos n).ne' hμ.ne', Real.logb_pow, Real.logb_self_eq_one hp, mul_one,
      Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ⟨Real.logb_nonneg hp h.1, ?_⟩, add_zero]
    rw [Real.logb_lt_iff_lt_rpow hp hμ, Real.rpow_one]
    exact h.2
  rw [eval12, floor, zpow_natCast, mul_div_cancel_left₀ _ (pow_pos pos n).ne']
/-- 推出IsBddWt p (γ∘eval12 p c) -/
theorem IsBddWt.eval12 {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) {c:ℝ} (hc:0 < c):IsBddWt p (γ ∘ eval12 p c) :=
  ⟨h.1.comp (msEval c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, evalIco (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩)⟩
omit [Fact p.Prime] in
/-- 选取ϱ使γ μ≤ϱ -/
theorem IsBddWt.computableGtFac {γ:ℝ → ℝ≥0} (h:IsBddWt p γ): ∃ ϱ:ℝ≥0, ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ hLamBd3 μ hμ => hLamBd3 ⟨μ, hμ, rfl⟩
omit [Fact p.Prime] in
/-- 构造MemLp所需见证 -/
theorem IsBddWt.memLp2 {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) {m:Measure ℝ} [IsFiniteMeasure m]
    (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0):MemLp (fun μ => (γ μ:ℝ)) 2 m := by
  obtain ⟨ϱ, hLamBd3⟩ := h.computableGtFac
  refine MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hLamBd3 μ hμ
omit [Fact p.Prime] in
/-- 素幂滤过中有IsBddWt p f -/
theorem msRange (f:SimpleFunc ℝ ℝ≥0):IsBddWt p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
omit [Fact p.Prime] in
/-- 选取函数f满足Tendsto -/
theorem IsBddWt.simpleGeTendsto {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) {m:Measure ℝ} [IsFiniteMeasure m]
    (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0): ∃ f:ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n => ∫ μ, (f n μ-γ μ:ℝ)^2 ∂m) atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn γ h.1 Set.univ 0 (Set.mem_univ _)
  have lim:Tendsto (fun n => ∫ μ, (f n μ-γ μ:ℝ)^2 ∂m) atTop (𝓝 (∫ _, (0:ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun μ => (γ μ:ℝ)^2) (fun n => ?_)
      (h.memLp2 hm).integrable_sq (fun n => .of_forall fun μ => ?_) (.of_forall fun μ => ?_)
    · exact (((f n).measurable.coe_nnreal_real.sub h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · have := SimpleFunc.edist_approxOn_le h.1 (Set.mem_univ 0) μ n
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, NNReal.dist_eq, NNReal.dist_eq,
        NNReal.coe_zero, zero_sub, abs_neg] at this
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 this
    · have := NNReal.tendsto_coe.2 (SimpleFunc.tendsto_approxOn h.1 (Set.mem_univ 0) (x := μ) (by simp))
      simpa using (this.sub_const (γ μ:ℝ)).pow 2
  exact ⟨f, by simpa using lim⟩
end APF.ResGeo
end
end

/- P.M30314 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section LocU
variable {Γ σ τ:Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E:σ → MSS → Γ}
/-- 素幂滤过中有LocU (E α) -/
theorem LocU.ackMem (hE:LocU fun ω α => E α ω) (α:σ):LocU (E α) := (iffIndep.1 hE).1 α
/-- 素幂滤过中传递LocU条件 -/
theorem LocU.reindexA [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE:LocU fun ω α => E α ω) {i:τ → σ}
    (hi:Function.Injective i):LocU fun ω t => E (i t) ω :=
  hE.comp (cardEqSubtype (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))
/-- 构造Indep所需见证 -/
theorem LocU.indepGt4 (hE:LocU fun ω α => E α ω) {a:σ} {i:τ → σ} (hi: ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split:LocU (pairV (E a) fun ω (j:{j // j ≠ a}) => E j ω) := hE.comp (uniqueSymmApply (Equiv.funSplitAt a Γ))
  (indepIff.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩
/-- 选取函数E满足LocU -/
theorem zModGt7 (p:ℕ) [Fact p.Prime] (σ:Type) [Fintype σ] [DecidableEq σ] :
    ∃ E:σ → MSS → ZMod p, LocU fun ω α => E α ω :=
  ⟨_, coordGt (Fact.out:p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩
/-- 选取g实现ResGeo.moveVar等式 -/
theorem LocU.algNumsEqConj {E':σ → MSS → Γ} (hE:LocU fun ω α => E α ω) (hEImpl:LocU fun ω α => E' α ω) :
    ∃ g:MixRen, ∀ α, ResGeo.moveVar g (E α) = E' α :=
  (conj' hE.1 hEImpl.1 fun c => (hE.2 c).trans (hEImpl.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end LocU
/-- 对s归纳证归纳证求和保持Rep -/
theorem repGtSpan {L:Type} [CRL L] {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} {Φ:L2F.Flat L ν}
    {σ:Type} (s:Finset σ) {X:σ → Ω → ℝ} {x:σ → L2F L} (h: ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (boxSum s x) := by
  simp only [← Finset.sum_map_toList, boxSum]
  induction s.toList with
  | nil => exact Φ.aevalIff
  | cons a l ih => exact Φ.add (h a) ih
section rep9
variable {K:Type} [Field K] {M N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
  (hφ: ∀ S:M.Sub Unit, FMS.rank (M := N) (φ.app Unit S) = FMS.rank S)
/-- 对s归纳证mapF与boxSum换序 -/
theorem span16 {σ:Type} (s:Finset σ) (x:σ → M.F) :
    FMS.mapF φ hφ (boxSum s x) = boxSum s fun α => FMS.mapF φ hφ (x α) := by
  simp only [boxSum]
  induction s.toList with
  | nil => exact FMS.coneEqZero φ hφ
  | cons a l ih => exact (FMS.coneE φ hφ _ _).trans (congrArg _ ih)
/-- 将rankMes写作x.rankMes值 -/
theorem cone3 (x:M.F):(FMS.mapF φ hφ x).rankMes = x.rankMes := L2F.stepIdEq _ _ _ x
/-- 由同余性证映射后univIci不变 -/
theorem mesUnivEq (x y:M.F) (a:ℝ):L2F.univIci (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) a = L2F.univIci x y a :=
  congrArg (fun m:Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1^2 ∂m)
    (L2F.matMatIdEq2 _ _ _ (fun A B => φ.appE A B) x y)
/-- 构造L2F.TopConst所需见证 -/
theorem topComapBdGt {J:Type} {x x':J → M.F} (h:L2F.TopConst x x') :
    L2F.TopConst (fun j => FMS.mapF φ hφ (x j)) fun j => FMS.mapF φ hφ (x' j) :=
  ⟨fun j => (FMS.coneIff φ hφ).2 (h.topA j), fun i j =>
    ⟨FMS.cone4 φ hφ (h.topA i) (h.comapBdL i j).1, FMS.cone4 φ hφ (h.topA i) (h.comapBdL i j).2⟩⟩
end rep9
section Model
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type}
/-- 核对L2F.univIci的等式 -/
theorem actEq (g:MixRen) (x y:W.M.F) (a:ℝ):L2F.univIci (g • x) (g • y) a = L2F.univIci x y a :=
  mesUnivEq (W.act.hom g) (W.rank_act g Unit) x y a
/-- 改写传递StabFix条件 -/
theorem StabFix.smStep {Z:MSS → Γ} {y z:W.M.F} (hy:StabFix Z y) (hz:StabFix Z z) (a b:ℝ) :
    StabFix Z (L2F.ofLatEl (y.step a ⊓ z.step b):W.M.F) ∧ StabFix Z (L2F.ofLatEl (y.step a ⊔ z.step b):W.M.F) := by
  have ind: ∀ (g:MixRen) (S:W.M.Sub Unit), g • (L2F.ofLatEl S:W.M.F) = L2F.ofLatEl ((W.act.hom g).app Unit S) :=
    fun g S => L2F.stepIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, SMS.Hom.appE, ← W.stepEqAct, ← W.stepEqAct, ← W.arLeftMat, ← W.arLeftMat, hy g hg, hz g hg]
  · rw [ind, SMS.Hom.appE3, ← W.stepEqAct, ← W.stepEqAct, ← W.arLeftMat, ← W.arLeftMat, hy g hg, hz g hg]
/-- 将val化为积 -/
theorem step24 [W.IsDense] {E:MSS → Γ} {Z:MSS → Δ} (h:Indep E Z) {y:W.M.F} (hy:StabFix Z y) (a b:ℝ) :
    val ((entF W E).step a ⊓ y.step b) = val ((entF W E).step a)*val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.rangeE
  have on:SampPart.IsSuppOn (Setoid.ker (moveVar B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change coordPart B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := adjTop (U := (B.g⁻¹ • entF W E).step a)
    ⟨_, a, setoidKer (h.1.locA _), PathP.zeroLeOneMove on, by rw [locE _ h.1]; rfl⟩ (hy.exMvPEval hB' b)
  rw [SMS.Sub.nId, W.arLeftMat, W.arLeftMat, W.stepEqAct, W.stepEqAct, ← SMS.Hom.appE, W.rank_act, W.rank_act,
    W.rank_act] at this
  rw [inf_comm, mul_comm]
  exact this
end Model
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] (D:DigMod W)
namespace DigMod
variable {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod p} {e:MSS → ZMod p} {γ γ':ℝ → ℝ≥0}
omit [GsGeo.IsDense W] in
/-- 推出IsFiniteMeasure D.m -/
theorem isFinMesA:IsFiniteMeasure D.m := D.isFinEqReal.1
omit [GsGeo.IsDense W] in
/-- 素幂滤过中补集为零 -/
theorem icoEqZero:D.m (Set.Ico 1 (p:ℝ))ᶜ = 0 := D.isFinEqReal.2.1
omit [GsGeo.IsDense W] in
/-- γ换成γ'不改变wtFilt -/
theorem indicator8 (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') (he:LocU e) (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ = γ' μ) :
    D.wtFilt γ e = D.wtFilt γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.icoEqZero) h)
omit [GsGeo.IsDense W] in
/-- 将wtFilt值化为D.wtFilt γ e -/
theorem indicator3 (hγ:IsBddWt p γ) (he:LocU e) {q n:ℕ} (hq:q = p^(2*n)) :
    D.wtFilt (γ ∘ eval12 p √q) e = D.wtFilt γ e := by
  have pos:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  have root: √(q:ℝ) = (p:ℝ)^n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.indicator8 (hγ.eval12 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (evalE21 n hμ)
omit [GsGeo.IsDense W] in
/-- 以积分表示距离平方 -/
theorem distEqSm (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') (he:LocU e) :
    dist (D.wtFilt γ e) (D.wtFilt γ' e)^2 = ∫ μ, (γ μ-γ' μ:ℝ)^2 ∂D.m := by
  have := D.isFinMesA
  have h := hγ.memLp2 D.icoEqZero
  have h' := hγ'.memLp2 D.icoEqZero
  have i₀:Integrable (fun μ => (γ μ*γ μ:ℝ)) D.m := h.integrable_mul h
  have i₀':Integrable (fun μ => (γ' μ*γ' μ:ℝ)) D.m := h'.integrable_mul h'
  have i₁:Integrable (fun μ => (γ μ*γ μ+γ' μ*γ' μ:ℝ)) D.m := i₀.add i₀'
  have i₂:Integrable (fun μ => 2*(γ μ*γ' μ:ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [intIoi, ← matEqPow, ← matEqPow, D.lowE hγ hγ he, D.lowE hγ' hγ' he, D.lowE hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring
/-- 由boxSum构造bddDegMem -/
def bddDegMem (γ:σ → ℝ → ℝ≥0) (E:σ → MSS → ZMod p):W.M.F := boxSum Finset.univ fun α => D.wtFilt (γ α) (E α)
omit [W.IsDense] in
/-- 由单调性验证StabFix -/
theorem smGtIndicator (hγ:IsBddWt p γ) (hE:LocU fun ω α => E α ω) (α:σ) :
    StabFix (fun ω α => E α ω) (D.wtFilt γ (E α)) :=
  ((D.eqv γ hγ).evalEqU (hE.ackMem α)).mono fun _ _ h => congrFun h α
omit [W.IsDense] in
/-- 验证素幂滤过的StabFix -/
theorem smMatGt3 {γ:σ → ℝ → ℝ≥0} (hγ: ∀ α, IsBddWt p (γ α)) (hE:LocU fun ω α => E α ω) :
    StabFix (fun ω α => E α ω) (D.bddDegMem γ E) := (smMatCl _).1.spanA fun α _ => D.smGtIndicator (hγ α) hE α
omit [W.IsDense] in
/-- 将数乘写作D.bddDegMem值 -/
theorem loc13 (g:MixRen) {γ:σ → ℝ → ℝ≥0} (hγ: ∀ α, IsBddWt p (γ α)) (hE:LocU fun ω α => E α ω) :
    g • D.bddDegMem γ E = D.bddDegMem γ fun α => moveVar g (E α) := by
  simp only [bddDegMem, span2, fun α => D.eqv _ (hγ α) g _ (hE.ackMem α)]
/-- 推出cPair (D.wtFilt γ (E a)) y=0 -/
theorem matEqZero20 (hγ:IsBddWt p γ) (hE:LocU fun ω α => E α ω) {a:σ} {τ:Type} {i:τ → σ} (hi: ∀ t, i t ≠ a)
    {y:W.M.F} (hy:StabFix (fun ω t => E (i t) ω) y):cPair (D.wtFilt γ (E a)) y = 0 :=
  matEqZero3 (hE.indepGt4 hi) ((D.eqvRefl hγ).isCentered _ (hE.ackMem a)) ((D.eqv γ hγ).evalEqU (hE.ackMem a)) hy
omit [GsGeo.IsDense W] in
/-- 选取函数ν满足Φ.Rep -/
theorem isFinGtIndicator (hE:LocU fun ω α => E α ω) {J:Type} [Fintype J] (a:J → σ) (γ:J → ℝ → ℝ≥0)
    (hγ: ∀ j, IsBddWt p (γ j)): ∃ (ν:Measure (J → ℝ)) (_:IsFiniteMeasure ν) (Φ:L2F.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.wtFilt (γ j) (E (a j))) := by
  obtain ⟨E', hEImpl⟩ := zModGt7 p (Σ _:σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.exSubalgAlgIndep (fun _ => 1) (fun _ => one_pos) hE hEImpl
  have all := topComapBdGt φ hφ comm
  have sub:L2F.TopConst (fun j => FMS.mapF φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => FMS.mapF φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.topA _, fun _ _ => all.comapBdL _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.isFinGtIndicator
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩
variable {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {Φ:L2F.Flat (W.M.Sub Unit) ν}
/-- 化简证积分为零 -/
theorem intgEqZero (hγ:IsBddWt p γ) (he:LocU e) {Δ:Type} {Z:MSS → Δ} (hZImpl:Loc Z) {y z:W.M.F}
    (xEqZero:StabFix Z y) (sr8:StabFix Z z) (matrixIndicatorIdentity:cPair (D.wtFilt γ e) y = 0) (evalMem:cPair (D.wtFilt γ e) z = 0) {f g h:Ω → ℝ}
    (submatAux:Φ.Rep f (D.wtFilt γ e)) (ry:Φ.Rep g y) (algebraMapEqSingle:Φ.Rep h z) {F:ℝ × ℝ → ℝ} (hF:Measurable F)
    (int:Integrable (fun ω => f ω*F (g ω, h ω)) ν): ∫ ω, f ω*F (g ω, h ω) ∂ν = 0 := by
  have pos: ∀ u:W.M.F, StabFix Z u → 0 ≤ cPair u (D.wtFilt γ e) := fun u hu =>
    (matNonneg (D.eqvRefl hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.impMono hZImpl)).trans_eq (matE _ _)
  have steps: ∀ u:W.M.F, StabFix Z u → cPair (D.wtFilt γ e) u = 0 → ∀ a, cPair (L2F.ofLatEl (u.step a)) (D.wtFilt γ e) = 0 :=
    fun u hu h0 => L2F.matEqZero44 ((D.eqvRefl hγ).isCentered e he).eNNRealLeBall
      (fun a => by simpa using pos _ (hu.smStep hu a a).1) ((matE _ _).trans h0)
  exact L2F.Flat.intgEqZero submatAux ry algebraMapEqSingle (fun a b => pos _ (xEqZero.smStep sr8 a b).1)
    (fun a b => pos _ (xEqZero.smStep sr8 a b).2) (steps y xEqZero matrixIndicatorIdentity) (steps z sr8 evalMem) hF int
/-- 分类，将L2F.univIci化为和 -/
theorem indicator4 (hγ:IsBddWt p γ) (he:LocU e) {Δ:Type} {Z:MSS → Δ} (hZImpl:Loc Z) {y z:W.M.F}
    (xEqZero:StabFix Z y) (sr8:StabFix Z z) (matrixIndicatorIdentity:cPair (D.wtFilt γ e) y = 0) (evalMem:cPair (D.wtFilt γ e) z = 0) {f g h:Ω → ℝ}
    (submatAux:Φ.Rep f (D.wtFilt γ e)) (ry:Φ.Rep g y) (algebraMapEqSingle:Φ.Rep h z) (a:ℝ) :
    L2F.univIci (APF.RMA.box (D.wtFilt γ e) y) z a = L2F.univIci (D.wtFilt γ e) z a+L2F.univIci y z a := by
  have hA:MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measGt algebraMapEqSingle measurableSet_Ici
  have cut: ∀ ω, f ω*(Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω*g ω) ω := fun ω => by
    by_cases hω:a ≤ h ω <;> simp [hω]
  have := D.intgEqZero hγ he hZImpl xEqZero sr8 matrixIndicatorIdentity evalMem submatAux ry algebraMapEqSingle
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp submatAux).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact L2F.Flat.indicator4 submatAux ry algebraMapEqSingle a ((integral_indicator hA).symm.trans this)
/-- 化简证D.wtFilt可积 -/
theorem intgGtIndicator (hγ:IsBddWt p γ) (he:LocU e) (n:ℕ) :
    Integrable (fun t => |t| ^ n) (D.wtFilt γ e).rankMes := by
  obtain ⟨ϱ, hLamBd3⟩ := hγ.computableGtFac
  have hc:IsBddWt p ((fun _ => ϱ)-γ) := (IsBddWt.const ϱ).midFldGt hγ.1
  have one:IsBddWt p 1 := IsBddWt.const 1
  have total:(APF.RMA.box (D.wtFilt γ e) (D.wtFilt ((fun _ => ϱ)-γ) e)) = ϱ • entF W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.indicator8 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (hLamBd3 μ hμ)]
  have arithmeticOrder: ∀ x:W.M.F, IsProbabilityMeasure x.rankMes := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((L2F.rankuniv x).trans W.mass)⟩
  have := arithmeticOrder (D.wtFilt γ e)
  have := arithmeticOrder (ϱ • entF W e)
  have fix := (D.eqv γ hγ).evalEqU he
  refine intgGtPow2 (μ' := (ϱ • entF W e).rankMes) ((L2F.memLpA _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ L2F.maxBd4 (fun a => ?_) c) n
  · rw [L2F.mul105, rankgs he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s*ϱ)
  · exact ((D.eqvRefl hγ).isCentered e he).eNNRealLeBall.trans ((matH he.1).smul ϱ).eNNRealLeBall.symm
  · rw [matE]
    simpa using matNonneg (D.eqvRefl hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.smStep fix a a).1.impMono he.1)
omit [IsFiniteMeasure ν] in
/-- 素幂滤过中有MesIsFin ν f -/
theorem submatFlat (hγ:IsBddWt p γ) (he:LocU e) {f:Ω → ℝ} (submatAux:Φ.Rep f (D.wtFilt γ e)):MesIsFin ν f :=
  ⟨Φ.measGt submatAux, fun n => (L2F.Flat.intgIff submatAux (by fun_prop)).1 (D.intgGtIndicator hγ he n)⟩
end DigMod
end APF.ResGeo
end
end

/- P.M60447 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] (D:DigMod W)
namespace DigMod
variable {σ:Type} [Fintype σ] [DecidableEq σ] {β:σ → ℝ → ℝ≥0} (hβ: ∀ α, IsBddWt p (β α))
  {E:Option σ → MSS → ZMod p} (hE:LocU fun ω o => E o ω) {γ γ':ℝ → ℝ≥0} (a:ℝ)
/-- 由L2F.univIci构造univIndicator -/
def univIndicator (β:σ → ℝ → ℝ≥0) (E:Option σ → MSS → ZMod p) (a:ℝ) (γ:ℝ → ℝ≥0):ℝ :=
  L2F.univIci (D.wtFilt γ (E none)) (D.bddDegMem β fun α => E (some α)) a
include hβ hE
omit [W.IsDense] in
/-- 验证素幂滤过的StabFix -/
private theorem smMatGt2:StabFix (fun ω α => E (some α) ω) (D.bddDegMem β fun α => E (some α)) :=
  D.smMatGt3 hβ (hE.reindexA (Option.some_injective σ))
omit [W.IsDense] in
/-- E换成E'不改变univIndicator -/
theorem hEEqEq (hγ:IsBddWt p γ) {E':Option σ → MSS → ZMod p} (hEImpl:LocU fun ω o => E' o ω) :
    D.univIndicator β E a γ = D.univIndicator β E' a γ := by
  obtain ⟨g, hg⟩ := hE.algNumsEqConj hEImpl
  rw [univIndicator, ← actEq g, D.eqv γ hγ g _ (hE.ackMem none), D.loc13 g hβ (hE.reindexA (Option.some_injective σ))]
  simp only [hg, univIndicator]
omit [GsGeo.IsDense W] in
/-- 选取函数ν满足Φ.Rep -/
private theorem repGt4 (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') :
    ∃ (ν:Measure (Bool ⊕ σ → ℝ)) (_:IsFiniteMeasure ν) (Φ:L2F.Flat (W.M.Sub Unit) ν) (f f' g:_ → ℝ),
      Φ.Rep f (D.wtFilt γ (E none)) ∧ Φ.Rep f' (D.wtFilt γ' (E none)) ∧ Φ.Rep g (D.bddDegMem β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.isFinGtIndicator hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), repGtSpan _ fun α => rep (.inr α)⟩
omit [GsGeo.IsDense W] in
/-- 将D.univIndicator化为积 -/
theorem pow171 (hγ:IsBddWt p γ) (c:ℝ≥0):D.univIndicator β E a (c • γ) = c^2*D.univIndicator β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, ratFuncEqTop, -, coeffIffRange⟩ := D.repGt4 hβ hE hγ hγ
  rw [univIndicator, D.smul hγ (hE.ackMem none), L2F.Flat.univIciE ratFuncEqTop coeffIffRange, univIndicator]
omit [GsGeo.IsDense W] in
/-- 用距离控制两项之差 -/
theorem distIndicator (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') :
    |√(D.univIndicator β E a γ) - √(D.univIndicator β E a γ')| ≤ dist (D.wtFilt γ (E none)) (D.wtFilt γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, ratFuncEqTop, hRepGt, coeffIffRange⟩ := D.repGt4 hβ hE hγ hγ'
  exact L2F.Flat.univDist ratFuncEqTop hRepGt coeffIffRange a
/-- 逐点证univIndicator保持加法 -/
theorem add331 (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') (h: ∀ μ, γ μ*γ' μ = 0) :
    D.univIndicator β E a (γ+γ') = D.univIndicator β E a γ+D.univIndicator β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, ratFuncEqTop, hRepGt, coeffIffRange⟩ := D.repGt4 hβ hE hγ hγ'
  have sumSm2 := D.smMatGt2 hβ hE
  rw [univIndicator, D.add hγ hγ' (hE.ackMem none)]
  refine D.indicator4 hγ (hE.ackMem none) hE.1 (D.smGtIndicator hγ' hE none)
    (sumSm2.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.matEqZero20 hγ hE (fun α => Option.some_ne_none α) sumSm2) ratFuncEqTop hRepGt coeffIffRange a
  simp only [D.lowE hγ hγ' (hE.ackMem none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]
/-- 将D.univIndicator化为积 -/
theorem step59:D.univIndicator β E a 1 = val ((D.bddDegMem β fun α => E (some α)).step a)*Real.log p := by
  rw [univIndicator, D.one _ (hE.ackMem none),
    L2F.univEqStep (step24 (hE.indepGt4 fun α => Option.some_ne_none α) (D.smMatGt2 hβ hE)),
    radiusentropy (hE.ackMem none).1, (hE.ackMem none).H, ZMod.card]
/-- 逐分支定义simpleFuncA -/
private abbrev simpleFuncA (σ:Type):Option σ → ℕ
  | none => 2
  | some _ => 1
/-- 比较univIndicator第4个输入 -/
theorem evalE57 (hγ:IsBddWt p γ):D.univIndicator β E a (γ ∘ eval12 p √2) = D.univIndicator β E a γ := by
  have hr:IsBddWt p (γ ∘ eval12 p √2) := hγ.eval12 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', hEImpl⟩ := zModGt7 p (Σ o, Fin (simpleFuncA σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.exSubalgAlgIndep (simpleFuncA σ) (by rintro (_ | _) <;> simp) hE hEImpl
  let i:Fin 2 → Option σ → Σ o, Fin (simpleFuncA σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi: ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have valE2 := fun l => hEImpl.reindexA (hi l)
  set y := D.bddDegMem β fun α => E' ⟨some α, 0⟩ with hy
  have xEqZero:StabFix (fun ω α => E' ⟨some α, 0⟩ ω) y := D.smMatGt2 hβ (valE2 0)
  have transfer:D.univIndicator β E a γ = L2F.univIci ((NNReal.sqrt 2)⁻¹ • boxSum Finset.univ fun l:Fin 2 =>
      D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, l⟩)) y a := by
    have left:FMS.mapF φ hφ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.bddDegMem β fun α => E (some α) := by
      rw [span16]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right:FMS.mapF ψ hψ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [span16]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [boxSum] using D.indicator3 (hβ α) (hEImpl.ackMem _) (q := 1) (n := 0) rfl
    rw [univIndicator, ← (hx none ⟨γ, hγ⟩).1, ← left, mesUnivEq, ← mesUnivEq ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.isFinGtIndicator hEImpl id (fun j => j.1.elim (γ ∘ eval12 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry:Φ.Rep _ y := repGtSpan _ fun α => rep ⟨some α, 0⟩
  have submatAux: ∀ l:Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := submatAux 0
  have r₁ := submatAux 1
  have sumMembership_55 := repGtSpan Finset.univ submatAux
  have two:(boxSum Finset.univ fun l:Fin 2 => D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, l⟩)) =
      (APF.RMA.box (D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, 0⟩)) (D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, 1⟩))) :=
    L2F.Flat.isomorphicA (by simpa only [Fin.sum_univ_two] using sumMembership_55) (Φ.add r₀ r₁)
  have suppE:cPair (D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, 0⟩)) (D.wtFilt (γ ∘ eval12 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.matEqZero20 hr hEImpl (i := fun _:Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).evalEqU (hEImpl.ackMem _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, L2F.Flat.univIciE (Φ.add r₀ r₁) ry, D.indicator4 hr (hEImpl.ackMem _) hEImpl.1 (D.smGtIndicator hr hEImpl _)
    (xEqZero.mono fun _ _ e => funext fun α => congrFun e _) suppE (D.matEqZero20 hr hEImpl (by simp) xEqZero) r₀ r₁ ry]
  have e₀ := D.hEEqEq hβ hE a hr (valE2 0)
  have e₁ := D.hEEqEq hβ hE a hr (valE2 1)
  change _ = _*(D.univIndicator β (fun o => E' (i 0 o)) a _+D.univIndicator β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring
omit hβ in
omit [GsGeo.IsDense W] in
/-- 分类，将幂写作D.m.real值 -/
private theorem indicatorEqReal {I:Set ℝ} (hI:MeasurableSet I) :
    radius (D.wtFilt (I.indicator 1) (E none))^2 = D.m.real I := by
  have coneMemNe:IsBddWt p (I.indicator 1) := (IsBddWt.const 1).indicatorA hI
  rw [← matEqPow, D.lowE coneMemNe coneMemNe (hE.ackMem none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ:μ ∈ I <;> simp [hμ]
/-- 将D.univIndicator化为积 -/
theorem indicatorEqStep (hp:3 ≤ p) {I:Set ℝ} (hI:MeasurableSet I) :
    D.univIndicator β E a (I.indicator 1) = val ((D.bddDegMem β fun α => E (some α)).step a)*D.m.real I := by
  have := D.isFinMesA
  have coneMemNe: ∀ {I:Set ℝ}, MeasurableSet I → IsBddWt p (I.indicator 1) := (IsBddWt.const 1).indicatorA
  have le: ∀ I, MeasurableSet I → D.univIndicator β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (L2F.univLePow _ _ _).trans_eq (D.indicatorEqReal hE hI)
  obtain ⟨ν, _, hν⟩ := real4 D.m (fun I => D.univIndicator β E a (I.indicator 1))
    (fun _ _ => L2F.univNonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.add331 hβ hE a (coneMemNe hI) (coneMemNe hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.step59 hβ hE] at total
  obtain ⟨s, hs⟩: ∃ s:ℝ≥0, val ((D.bddDegMem β fun α => E (some α)).step a) = s := ⟨⟨_, CRL.padicNonneg _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp:ν (Set.Ico 1 (p:ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.icoEqZero)) measureReal_nonneg)
  have inv:ν.map (eval12 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (msEval _) hI, hν _ (msEval _ hI), hν _ hI,
      ← D.evalE57 hβ hE a (coneMemNe hI)]
    rfl)
  have eq := mEqMes hp (s⁻¹ • ν) (by rw [smul_apply, supp, smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (msEval _).aemeasurable, inv])
  rw [D.mes2 hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]
/-- 归纳，将D.univIndicator化为积 -/
private theorem step56 (hp:3 ≤ p) (f:SimpleFunc ℝ ℝ≥0) :
    D.univIndicator β E a f = val ((D.bddDegMem β fun α => E (some α)).step a)*radius (D.wtFilt f (E none))^2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e: ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ:μ ∈ I <;> simp [hμ]
    have coneMemNe:IsBddWt p (I.indicator 1) := (IsBddWt.const 1).indicatorA hI
    rw [e, D.pow171 hβ hE a coneMemNe, D.smul coneMemNe (hE.ackMem none), val3, mul_pow, D.indicatorEqReal hE hI,
      D.indicatorEqStep hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf:IsBddWt p f := msRange f
    have sr22:IsBddWt p g := msRange g
    have zero: ∀ μ, f μ*g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [FunLike.coe_add, D.add331 hβ hE a pf sr22 zero, hf, hg, D.add pf sr22 (hE.ackMem none), powEqMat,
      D.lowE pf sr22 (hE.ackMem none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring
/-- 将D.univIndicator化为积 -/
theorem step17 (hp:3 ≤ p) (hγ:IsBddWt p γ) :
    D.univIndicator β E a γ = val ((D.bddDegMem β fun α => E (some α)).step a)*radius (D.wtFilt γ (E none))^2 := by
  have := D.isFinMesA
  obtain ⟨f, hf⟩ := hγ.simpleGeTendsto D.icoEqZero
  have opTgt:Tendsto (fun n => dist (D.wtFilt (f n) (E none)) (D.wtFilt γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.distEqSm (msRange _) hγ (hE.ackMem none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have hTendstoGtLam_3:Tendsto (fun n => √(D.univIndicator β E a (f n))) atTop (𝓝 √(D.univIndicator β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.distIndicator hβ hE a (msRange _) hγ) opTgt)
  have hTendstoIffZero2 := ((((tendsto_iff_dist_tendsto_zero.2 opTgt).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.bddDegMem β fun α => E (some α)).step a))).sqrt
  simp only [D.step56 hβ hE a hp] at hTendstoGtLam_3
  exact (Real.sqrt_inj (L2F.univNonneg _ _ _) (mul_nonneg (CRL.padicNonneg _) (sq_nonneg _))).1
    (tendsto_nhds_unique hTendstoGtLam_3 hTendstoIffZero2)
end DigMod
end APF.ResGeo
end
end

/- P.M61198 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] (D:DigMod W)
namespace DigMod
variable {σ:Type} [Fintype σ] [DecidableEq σ] {γ:σ → ℝ → ℝ≥0} (hγ: ∀ α, IsBddWt p (γ α))
  {E:σ → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
include hγ hE
section Flat
variable {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {Φ:L2F.Flat (W.M.Sub Unit) ν}
  {X:σ → Ω → ℝ} (rep: ∀ α, Φ.Rep (X α) (D.wtFilt (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
/-- 化简验证Φ.Rep -/
private theorem repGtSum (j:σ) :
    Φ.Rep (fun ω => ∑ i, X i ω-X j ω) (D.bddDegMem (fun i:{i // i ≠ j} => γ i) fun i => E i) := by
  have e: ∀ ω, ∑ i, X i ω-X j ω = ∑ i:{i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, bddDegMem] using repGtSpan (Φ := Φ) Finset.univ fun i:{i // i ≠ j} => rep i
/-- 验证差满足MesIsFin -/
private theorem sumGt9 (j:σ):MesIsFin ν fun ω => ∑ i, X i ω-X j ω :=
  have schemeSetting := fun α => D.submatFlat (hγ α) (hE.ackMem α) (rep α)
  (MesIsFin.mprA _ fun α _ => schemeSetting α).midFldGt (schemeSetting j)
/-- 将积分化为0 -/
private theorem comapSm5 (j:σ) (n:ℕ): ∫ ω, X j ω*(∑ i, X i ω-X j ω)^n ∂ν = 0 := by
  have valE2 := hE.reindexA (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.smMatGt3 (fun i:{i // i ≠ j} => hγ i) valE2
  have suppE := D.matEqZero20 (hγ j) hE (fun i:{i // i ≠ j} => i.2) fix
  exact D.intgEqZero (hγ j) (hE.ackMem j) valE2.1 fix fix suppE suppE (rep j) (D.repGtSum rep j)
    (D.repGtSum rep j) (F := fun q => q.1^n) (by fun_prop)
    ((D.submatFlat (hγ j) (hE.ackMem j) (rep j)).mul ((D.sumGt9 hγ hE rep j).pow n)).intgA
/-- 把积分化为积 -/
private theorem sumLeDist2 (hp:3 ≤ p) (j:σ) (n:ℕ): ∫ ω, X j ω^2*(∑ i, X i ω-X j ω)^n ∂ν =
    radius (D.wtFilt (γ j) (E j))^2 * ∫ ω, (∑ i, X i ω-X j ω)^n ∂ν := by
  have others := (D.sumGt9 hγ hE rep j).pow n
  exact L2F.Flat.int5 (rep j) (D.repGtSum rep j) (fun a => D.step17 (fun i:{i // i ≠ j} => hγ i)
    (hE.reindexA (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t^n) (by fun_prop)
    (((D.submatFlat (hγ j) (hE.ackMem j) (rep j)).pow 2).mul others).intgA others.intgA
/-- 用和式控制幂的积分 -/
private theorem sumLeIndicator (hp:3 ≤ p) {δ:ℝ} (hδ:0 < δ) (m:ℕ) :
    ∫ ω, (∑ i, X i ω)^(2*m+2) ∂ν ≤ (2*m+1)*((1+δ)^(2*m) *
      ((∑ j, radius (D.wtFilt (γ j) (E j))^2) * ∫ ω, (∑ i, X i ω)^(2*m) ∂ν) +
        (1+δ⁻¹)^(2*m) * ∑ j, ∫ t, t^(2*m+2) ∂(D.wtFilt (γ j) (E j)).rankMes) := by
  simp only [fun j => L2F.Flat.intEqSup (rep j) (F := fun t => t^(2*m+2)) (by fun_prop)]
  exact sumBd39 (fun α => D.submatFlat (hγ α) (hE.ackMem α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.comapSm5 hγ hE rep) fun j => D.sumLeDist2 hγ hE rep hp j _
end Flat
/-- 素幂滤过中D.bddDegMem可积 -/
theorem intgGtPow3 (n:ℕ):Integrable (fun t:ℝ => t^n) (D.bddDegMem γ E).rankMes := by
  obtain ⟨ν, _, Φ, rep⟩ := D.isFinGtIndicator hE id γ hγ
  exact (L2F.Flat.intgIff (repGtSpan _ rep) (by fun_prop)).2
    ((MesIsFin.mprA _ fun α _ => D.submatFlat (hγ α) (hE.ackMem α) (rep α)).pow n).intgA
/-- 用幂控制和式 -/
theorem indicatorLePow: ∑ α, radius (D.wtFilt (γ α) (E α))^2 ≤ radius (D.bddDegMem γ E)^2 := by
  rw [← matEqPow (D.bddDegMem γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (matBd2 _ _ _)
  rw [matE, ← matEqPow]
  refine le_trans ?_ (matBd2 _ _ _)
  exact Finset.single_le_sum (f := fun β => cPair (D.wtFilt (γ α) (E α)) (D.wtFilt (γ β) (E β))) (fun β _ =>
    matNonneg (D.eqvRefl (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.ackMem α) ((D.smGtIndicator (hγ β) hE β).impMono hE.1))
    (Finset.mem_univ α)
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
/-- 由eqv推得indicator6 -/
private theorem indicator6 (α:σ) {e e':MSS → ZMod p} (he:LocU e) (heAux:LocU e') :
    (D.wtFilt (γ α) e).rankMes = (D.wtFilt (γ α) e').rankMes := by
  obtain ⟨g, rfl⟩ := conj' he.1 heAux.1 fun c => (he.2 c).trans (heAux.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (actIndEq g _).1]
/-- 用和式控制幂的积分 -/
theorem intLeIndicator (hp:3 ≤ p) (m N:ℕ) {t:ℝ} (ht:t = ((p:ℝ)^N)⁻¹) :
    ∫ s, s^(2*m+2) ∂(D.bddDegMem γ E).rankMes ≤ (2*m+1)*((1+t)^(2*m) *
      ((∑ α, radius (D.wtFilt (γ α) (E α))^2) * ∫ s, s^(2*m) ∂(D.bddDegMem γ E).rankMes) +
        (t^2+t)^(2*m) * ∑ α, ∫ s, s^(2*m+2) ∂(D.wtFilt (γ α) (E α)).rankMes) := by
  have pos:0 < p := (Fact.out:p.Prime).pos
  have tpos:0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩: ∃ q, q = p^(2*(2*N)) := ⟨_, rfl⟩
  have logBd4:(t^2)^2*q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N*(2*2) = 2*(2*N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root:(((NNReal.sqrt q)⁻¹:ℝ≥0):ℝ) = t^2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right logBd4, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', hEImpl⟩ := zModGt7 p (Σ _:σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.exSubalgAlgIndep (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hEImpl
  obtain ⟨ν, _, Φ, rep⟩ := D.isFinGtIndicator hEImpl id (fun j => γ j.1) fun j => hγ j.1
  have left:FMS.mapF φ hφ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.bddDegMem γ E := by
    rw [span16]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right:Φ.Rep (fun ω => ∑ α, t^2 * ∑ l, ω ⟨α, l⟩)
      (FMS.mapF ψ hψ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [span16]
    refine repGtSpan _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicator3 (hγ α) (hEImpl.ackMem _) hq, ← root]
    exact Φ.smul _ (repGtSpan _ fun l => rep ⟨α, l⟩)
  have moment: ∀ n:ℕ, ∫ s, s^n ∂(D.bddDegMem γ E).rankMes = (t^2)^n * ∫ ω, (∑ j, ω j)^n ∂ν := fun n => by
    rw [← left, cone3, ← cone3 ψ hψ, L2F.Flat.intEqSup right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have bGt: ∀ j:Σ _:σ, Fin q, (D.wtFilt (γ j.1) (E' j)).rankMes = (D.wtFilt (γ j.1) (E j.1)).rankMes := fun j =>
    D.indicator6 hγ j.1 (hEImpl.ackMem j) (hE.ackMem j.1)
  have main := D.sumLeIndicator (fun j => hγ j.1) hEImpl rep hp tpos m
  simp only [L2F.powEqInt, bGt, Fintype.sum_sigma (fun j:Σ _:σ, Fin q => ∫ s, _ ∂(D.wtFilt (γ j.1) (E j.1)).rankMes),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split:t^2+t = t^2*(1+t⁻¹) := by field_simp
  simp only [L2F.powEqInt, split, mul_pow (t^2), pow_add (t^2)]
  linear_combination (2*m+1)*(t^2)^(2*m)*((1+t)^(2*m) *
    ((∑ α, ∫ s, s^2 ∂(D.wtFilt (γ α) (E α)).rankMes) * ∫ ω, (∑ j, ω j)^(2*m) ∂ν) +
      (1+t⁻¹)^(2*m) * ∑ α, ∫ s, s^(2*m+2) ∂(D.wtFilt (γ α) (E α)).rankMes)*logBd4
/-- 用积分控制幂的积分 -/
theorem intgBd6 (hp:3 ≤ p) {m:ℕ} (hm:m ≠ 0): ∫ s, s^(2*m+2) ∂(D.bddDegMem γ E).rankMes ≤
    (2*m+1)*(radius (D.bddDegMem γ E)^2 * ∫ s, s^(2*m) ∂(D.bddDegMem γ E).rankMes) := by
  set c := ∑ α, radius (D.wtFilt (γ α) (E α))^2
  set M := ∫ s, s^(2*m) ∂(D.bddDegMem γ E).rankMes
  set R := ∑ α, ∫ s, s^(2*m+2) ∂(D.wtFilt (γ α) (E α)).rankMes
  have small:Tendsto (fun N:ℕ => ((p:ℝ)^N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont:Continuous fun t:ℝ => (2*m+1)*((1+t)^(2*m)*(c*M)+(t^2+t)^(2*m)*R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.intLeIndicator hγ hE hp m N rfl
  have hM:0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.indicatorLePow hγ hE)
/-- 归纳得IntgFac (D.bddDegMem γ E) -/
theorem massSucc (hp:3 ≤ p):IntgFac (D.bddDegMem γ E) := fun k => by
  refine ⟨D.intgGtPow3 hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((L2F.rankuniv (D.bddDegMem γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [L2F.powEqInt]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.intgBd6 hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2*(n+1+1)-1 = 2*n+1+2 by omega, show 2*n.succ-1 = 2*n+1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end DigMod
end APF.ResGeo
end
end

/- P.M63145 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
/-- 验证素幂滤过的IntgFac -/
theorem DigMod.spanGtIndicator (D:DigMod W) (hp:3 ≤ p) {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod p}
    (hE:LocU fun ω α => E α ω) (γ:σ → ℝ → ℝ≥0) (hγ: ∀ α, IsBddWt p (γ α)) :
    IntgFac (boxSum Finset.univ fun α => D.wtFilt (γ α) (E α)) := D.massSucc hγ hE hp
end APF.ResGeo
end
end

/- P.M73510 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- 定义PPF -/
abbrev PPF (W:ResGG p) (j:ℕ):Type := (MSS → ZMod (p^j)) → W.M.F
/-- 由boxSum构造truncSum -/
def truncSum (W:ResGG p) (j:ℕ):PPF W j := fun E => boxSum (Finset.range j) fun i => entF W (lowDigits p i ∘ E)
/-- 由boxSum构造spanRange15 -/
def spanRange15 (W:ResGG p) (j:ℕ) (B:InrD):PPF W j := fun E =>
  boxSum (Finset.range j) fun i => (APF.RMA.box (entF W (fun ω => (E ω).val/p^i)) (B.exAlgClos W))
/-- 由boxSum构造digitFil -/
def digitFil (D:DigMod W) (j:ℕ) (γ:ℕ → ℝ → ℝ≥0):PPF W j := fun E =>
  boxSum (Finset.range j) fun i => D.wtFilt (γ i) (digitAt p i ∘ E)
/-- 取值为x (lowDigits p j∘E) -/
abbrev PPF.up {j:ℕ} (n:ℕ) (x:PPF W j):PPF W n := fun E => x (lowDigits p j ∘ E)
/-- 由APF.RMA.box构造lowExt -/
def lowExt {j:ℕ} (G:PPF W j):PPF W (j+1) := fun L => (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (G (down p j ∘ L)))
variable (D:DigMod W) (η l:ℝ)
/-- 由digitFil构造windowFil -/
def windowFil (j:ℕ):PPF W j := digitFil D j fun _ => winInd η l
/-- 用差定义offFil -/
def offFil (j:ℕ):PPF W j := digitFil D j fun _ => 1-winInd η l
/-- 由offFil构造offDigits -/
def offDigits (j:ℕ):PPF W (j+1) := fun L => offFil D η l j (down p j ∘ L)
/-- 用和定义liftWt -/
def liftWt (j:ℕ) (ϱ:ℝ≥0) (γ:ℝ → ℝ≥0) (i:ℕ):ℝ → ℝ≥0 :=
  (if i < j then ϱ • winInd η l else 0)+(if i = 0 then γ*(1-winInd η l) else 0)+if i = j then γ*winInd η l else 0
/-- 由digitFil构造liftFil -/
def liftFil (j:ℕ) (ϱ:ℝ≥0) (γ:ℝ → ℝ≥0):PPF W (j+1) := digitFil D (j+1) (liftWt η l j ϱ γ)
/-- 要求IsGoodRule含ctrEqv及unit -/
structure IsGoodRule (j:ℕ) (G:PPF W j):Prop where
  ctrEqv:CtrEqv G
  unit: ∀ (β:(ZMod (p^j))ˣ) E, LocU E → G (fun ω => β*E ω) = G E
  flat:Le G G
  isAsymptoticFil: ∀ E, LocU E → IsAsymptotic (truncSum W j E) (G E) (windowFil D η l j E)
  mass: ∀ E, LocU E → cPair (entF W E) (G E) = j*winMass η
  le_lowDigitExtension:Le (G.up (j+1)) (lowExt G)
variable {D η l} [W.IsDense]
open IndepIsDns
/-- 推出Finset.range i⊆Finset.range j -/
private theorem range30 {i j:ℕ} (h:i ∈ Finset.range j):Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
/-- 验证素幂滤过的StabFix -/
private theorem smGtIndicator {j i:ℕ} {E:MSS → ZMod (p^j)} (hE:LocU E) (hi:i < j) {γ:ℝ → ℝ≥0}
    (hγ:IsBddWt p γ):StabFix (digitAt p i ∘ E) (D.wtFilt γ (digitAt p i ∘ E)) := (D.eqv γ hγ).evalEqU (zMod17 hE hi)
omit [W.IsDense] in
/-- 推出StabFix E (truncSum W j E) -/
private theorem smMatMat {j:ℕ} {E:MSS → ZMod (p^j)} (hE:LocU E):StabFix E (truncSum W j E) :=
  (smMatCl E).1.spanA fun _ _ => (smMat3 (hE.1.comp _)).mono (dependsGt _ E)
/-- 由单调性传递L2F.stepCan条件 -/
theorem matRange {j:ℕ} {B:InrD} {E:MSS → ZMod (p^j)} (hE:LocU E) (hB:B.Is E) :
    L2F.IsOpp (truncSum W j E) (spanRange15 W j B E) ∧ (IsPolar (truncSum W j E) ∧ StabFix E (truncSum W j E)) ∧
      (IsPolar (spanRange15 W j B E) ∧ B.sr3 (spanRange15 W j B E)) ∧
      (∀ γ:ℕ → ℝ → ℝ≥0, (∀ i, IsBddWt p (γ i)) → L2F.stepCan (truncSum W j E) (spanRange15 W j B E) (digitFil D j γ E)) ∧
      ∀ y, B.saMvP W y → L2F.stepCan (truncSum W j E) (spanRange15 W j B E) y := by
  have grA := fun i (hi:i ∈ Finset.range j) => matMat4 (W := W) hE hB (range30 hi)
    (polyEqMod2 (Finset.mem_range.1 hi).le) (congrArg (fun t => APF.RMA.box t (B.exAlgClos W)) (powEqMod (Finset.mem_range.1 hi).le))
  obtain ⟨topA, top2, mat13, comapBdL⟩ := spanMat (Finset.range j) (fun i hi => (grA i hi).1)
    (fun i hi k hk => by
      obtain ⟨topA, -, -, digit, neg, -⟩ := grA i hi
      have mem := fun s => zModMem3 hE (s := s) (evalIffSmul6 topA) fun a ha => digit a ha _ (smMat3 (hE.1.comp _))
      rw [polyEqMod2 (Finset.mem_range.1 hk).le, powEqMod (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range30 hk), BindD.box topA (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (grA i hi).2.1) fun i hi => (grA i hi).2.2.1
  have valEqZero32:L2F.IsOpp (truncSum W j E) (spanRange15 W j B E) := topA
  refine ⟨topA, ⟨top2, smMatMat hE⟩, ⟨mat13, (subrIsCl B).1.spanA fun i _ => (subrIsCl B).1.box _ ?_ _ B.srTop.2⟩,
    fun γ hγ => (valEqZero32.sEqStep _).2 (comapBdL _ fun i hi => ?_),
    fun y hy => (valEqZero32.sEqStep _).2 (comapBdL _ fun i hi => (grA i hi).2.2.2.2.2 y hy)⟩
  · have fn := dependsGt (fun x:ZMod (p^j) => x.val/p^i) E
    exact ((smMat3 (hE.1.rootConjecture fn)).mono fn).on hB.ge
  · exact (evalIffSmul6 (grA i hi).1).spanA fun a ha => (grA i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (smGtIndicator hE (Finset.mem_range.1 ha) (hγ a))
omit [GsGeo.IsDense W] in
/-- 改写得Eqv (truncSum W j) -/
theorem eqvMat (j:ℕ):Eqv (truncSum W j) := fun g E hE => by
  rw [truncSum, span2]
  exact spanE fun i _ => locE g (hE.1.comp _)
/-- 验证digitAt满足LocU -/
private theorem indep10 {j:ℕ} {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    LocU (digitAt p 0 ∘ L) ∧ LocU (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (equivOfBijective hL (bijGtMod2 j))
/-- 逐点证明zMod347 -/
private theorem zMod347 {j:ℕ} (i:ℕ) (L:MSS → ZMod (p^(j+1))) :
    digitAt p i ∘ down p j ∘ L = digitAt p (i+1) ∘ L := funext fun _ => zMod27 i j _
omit [W.IsDense] in
/-- 把entF化为APF.RMA.box -/
private theorem polyEqMod4 {i j:ℕ} (hi:i ≤ j) {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    entF W (lowDigits p (i+1) ∘ L) = (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (entF W (lowDigits p i ∘ down p j ∘ L))) := by
  rw [← (entropyindep ((indep10 hL).2.2.mono (fun _ _ e => e) (dependsGt _ _))).1]
  refine leBdEq (fun _ _ e => (polyIffMod (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, zMod27] using (polyIffMod hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (polyIffMod (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((polyIffMod hi).2 fun a ha => by
      simpa only [Function.comp, zMod27] using e (a+1) (by omega))
omit [W.IsDense] in
/-- 把entF W L化为APF.RMA.box -/
private theorem zModE30 {j:ℕ} {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    entF W L = (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (entF W (down p j ∘ L))) := by
  simpa only [Function.comp_def, polyEqX] using polyEqMod4 (W := W) le_rfl hL
/-- 用zModMem3推出truncSum -/
theorem matEqMod2 {j:ℕ} {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    truncSum W (j+1) L = (APF.RMA.box ((j:ℝ≥0) • entF W (digitAt p 0 ∘ L)) (truncSum W j (down p j ∘ L))) ∧
    truncSum W (j+1) L = (APF.RMA.box (truncSum W j (lowDigits p j ∘ L)) (entF W (lowDigits p j ∘ L))) := by
  obtain ⟨𝒦, flat, digit⟩ := zBd (W := W) hL
  have low: ∀ i < j+1, entF W (lowDigits p i ∘ L) ∈ 𝒦 := fun i hi =>
    polyEqMod2 (W := W) (E := L) hi.le ▸ zModMem3 hL (coneGen flat) digit (Finset.range_subset_range.2 hi.le)
  have high: ∀ i ∈ Finset.range j, entF W (lowDigits p i ∘ down p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [polyEqMod2 (Finset.mem_range.1 hi).le]
    exact zModMem3 (indep10 hL).2.1 (coneGen flat)
      (fun a ha => zMod347 a L ▸ digit (a+1) (by omega)) (range30 hi)
  constructor
  · rw [truncSum, span25 flat low, polyEqMod2 (Nat.zero_le _), Finset.range_zero, zEqZero4, xIdL,
      spanE fun i hi => polyEqMod4 (Finset.mem_range.1 hi).le hL,
      span5 flat (fun _ _ => digit 0 (by omega)) high, IndepIsDns.spanEqCard flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [truncSum, span22 flat low]
    refine congrArg (fun t => APF.RMA.box t _) (spanE fun i hi => congrArg _ (funext fun ω => ?_))
    exact (poly5 (Finset.mem_range.1 hi).le j.le_succ _).symm
/-- 选取𝒦满足SmulInfixl -/
private theorem indicatorMat (D:DigMod W) {j:ℕ} {E:MSS → ZMod (p^j)} (hE:LocU E) :
    ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ (∀ γ, IsBddWt p γ → ∀ i < j, D.wtFilt γ (digitAt p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, IsPolar x :=
  let ⟨𝒦, flat, mem, top2, _⟩ := D.flat (zModGt hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (top2 x hx).1⟩
/-- 改写得CtrEqv (digitFil D j γ) -/
theorem spanRange5 {j:ℕ} {γ:ℕ → ℝ → ℝ≥0} (h: ∀ i, IsBddWt p (γ i)):CtrEqv (digitFil D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [digitFil, span2]
    exact spanE fun i hi => D.eqv _ (h i) g _ (zMod17 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, top2⟩ := indicatorMat D hE
    exact top2 _ ((coneGen flat).spanA fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
/-- 验证数乘满足digitFil -/
theorem spanRange {j:ℕ} {γ γ':ℕ → ℝ → ℝ≥0} (h: ∀ i, IsBddWt p (γ i)) (h': ∀ i, IsBddWt p (γ' i)) (c:ℝ≥0)
    {E:MSS → ZMod (p^j)} (hE:LocU E):digitFil D j (γ+γ') E = (APF.RMA.box (digitFil D j γ E) (digitFil D j γ' E)) ∧
      digitFil D j (c • γ) E = c • digitFil D j γ E ∧
      cPair (digitFil D j γ E) (digitFil D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ*γ' i μ:ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorMat D hE
  have m := fun i (hi:i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi:i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi:i ∈ Finset.range j) => zMod17 hE (Finset.mem_range.1 hi)
  unfold digitFil
  refine ⟨?_, ?_, ?_⟩
  · rw [← span5 flat m m']
    exact spanE fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [span3]
    exact spanE fun i hi => D.smul (h i) (u i hi) c
  · rw [mat40 flat ((coneGen flat).spanA m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [matE, mat40 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, matE, D.lowE (h i) (h' i) (u i hi)]
    intro k hk hki
    exact matEqZero3 (indepMod2 hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.eqvRefl (h' i)).isCentered _ (u i hi)) ((D.eqv _ (h' i)).evalEqU (u i hi)) ((D.eqv _ (h k)).evalEqU (u k hk))
/-- 将digitFil值化为entF W E -/
theorem spanRange2 {j:ℕ} {E:MSS → ZMod (p^j)} (hE:LocU E):digitFil D j (fun _ => 1) E = entF W E := by
  obtain ⟨𝒦, flat, digit⟩ := zBd (W := W) hE
  rw [zModE38, zEqSpan2 hE flat digit subset_rfl]
  exact spanE fun i hi => D.one _ (zMod17 hE (Finset.mem_range.1 hi))
/-- 逐点，把up化为digitFil -/
theorem spanRangeE5 {j n:ℕ} (h:j ≤ n) {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) {E:MSS → ZMod (p^n)}
    (hE:LocU E):(digitFil D j γ).up n E = digitFil D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorMat D hE
  unfold PPF.up digitFil
  beta_reduce
  rw [span44 flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.aevalIff (zMod17 hE hi')]]
  refine spanE fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => zModE7 (Finset.mem_range.1 hi) h _)
/-- 把digitFil化为APF.RMA.box -/
private theorem spanEqIndicator2 {j:ℕ} {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) {L:MSS → ZMod (p^(j+1))}
    (hL:LocU L):digitFil D (j+1) γ L =
      (APF.RMA.box (D.wtFilt (γ 0) (digitAt p 0 ∘ L)) (digitFil D j (fun i => γ (i+1)) (down p j ∘ L))) := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorMat D hL
  unfold digitFil
  simp only [zMod347]
  exact span25 flat fun i hi => mem _ (hγ i) i hi
/-- 用leLeLeEq推出IsAsymptotic -/
theorem matLow {j n:ℕ} (h:j ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E) {x x':W.M.F}
    (hx:StabFix (lowDigits p j ∘ E) x) (hx':StabFix (lowDigits p j ∘ E) x') (hn:IsAsymptotic (truncSum W j (lowDigits p j ∘ E)) x x') :
    IsAsymptotic (truncSum W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, polyEqX] using hn
  | succ n h ih =>
    have hEImpl:LocU (lowDigits p n ∘ E) := hE.comp (polyMod n.le_succ)
    have e:lowDigits p j ∘ E = lowDigits p j ∘ lowDigits p n ∘ E := funext fun ω => (poly5 h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := exIndRange hEImpl
    have comapBdL: ∀ {y:W.M.F}, StabFix (lowDigits p n ∘ E) y → L2F.stepCan (B.top W) (B.exAlgClos W) y := fun hy =>
      InrD.topA3 (hy.on hB.ge)
    rw [(matEqMod2 hE).2, ← hB.top]
    exact leLeLeEq (ih hEImpl hx hx' hn) B.topA B.topA (comapBdL (hx.mono (dependsGt _ _))) (comapBdL (smMatMat hEImpl))
      (comapBdL (hx'.mono (dependsGt _ _))) (comapBdL (smMatMat hEImpl))
/-- 由IntgFac推得zMod3 -/
theorem IsAsymptotic.zMod3 {j:ℕ} {E:MSS → ZMod (p^j)} (hE:LocU E) (hp:3 ≤ p) {γ:ℕ → ℝ → ℝ≥0}
    (hγ: ∀ i, IsBddWt p (γ i)) {x:W.M.F} (h:IsAsymptotic (truncSum W j E) x (digitFil D j γ E)) :
    (∀ t:ℝ≥0, IsPolar (APF.RMA.box x (t • truncSum W j E))) ∧ IntgFac x := by
  obtain ⟨B, hB⟩ := exIndRange hE
  obtain ⟨topA, n, n', comapBdL, -⟩ := matRange (D := D) hE hB
  refine ⟨IsAsymptotic.top2 topA (comapBdL γ hγ) h ((spanRange5 hγ).isCentered E hE) fun q hq => ?_, ?_⟩
  · exact (mat97 topA ⟨n.1, n.2.monoLeft hE.1⟩ ⟨n'.1, n'.2.monoLeft⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := indicatorMat D hE
    have sub := D.spanGtIndicator hp (zModGt hE) (fun i => γ i) fun i => hγ i
    rw [← span31 flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [IntgFac, h.castGtNeSec.1, h.castGtNeSec.2.1]
    exact sub
omit [Fact p.Prime] in
/-- 分类验证winInd -/
private theorem indicatorBaseIdentity_2P1534 (η l μ:ℝ):winInd η l μ = 0 ∨ winInd η l μ = 1 := by
  by_cases h:μ ∈ window η l <;> simp [winInd, h]
omit [Fact (Nat.Prime p)] in
/-- 素幂滤过中有IsBddWt p 1 -/
private theorem constBase:IsBddWt p 1 := IsBddWt.const 1
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (1-winInd η l) -/
private theorem indicatorBase5 (η l:ℝ):IsBddWt p (1-winInd η l) := constBase.midFldGt (indicatorBase2 (p := p) η l).1
/-- 逐点证和为一 -/
private theorem indicatorEqOne3 (η l:ℝ):winInd η l+(1-winInd η l) = 1 :=
  funext fun μ => by rcases indicatorBaseIdentity_2P1534 η l μ with h | h <;> simp [h]
omit [Fact (Nat.Prime p)] in
/-- 分类传递IsBddWt条件 -/
theorem exactsConst {j:ℕ} {ϱ:ℝ≥0} {γ} (hγ:IsBddWt p γ) (i:ℕ):IsBddWt p (liftWt η l j ϱ γ i) := by
  have ite: ∀ (c:Prop) [Decidable c] {γ:ℝ → ℝ≥0}, IsBddWt p γ → IsBddWt p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, IsBddWt.const 0]
  exact ((ite _ ((indicatorBase2 η l).smul ϱ)).add (ite _ (hγ.mul (indicatorBase5 η l)))).add
    (ite _ (hγ.mul (indicatorBase2 η l)))
omit [GsGeo.IsDense W] in
/-- 证明γ μ:ℝ可积 -/
private theorem intgGt3 (D:DigMod W) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) :
    Integrable (fun μ => (γ μ:ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.isFinEqReal
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p:ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
omit [GsGeo.IsDense W] in
/-- 证明γ μ*γ' μ:ℝ可积 -/
private theorem intgGtReal (D:DigMod W) {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') :
    Integrable (fun μ => (γ μ*γ' μ:ℝ)) D.m := intgGt3 D (hγ.mul hγ')
/-- 逐项，把有限和化为和 -/
private theorem rangeEqBase (j:ℕ) (ϱ real38:ℝ≥0) (γ γ':ℝ → ℝ≥0) (μ:ℝ) :
    ∑ i ∈ Finset.range (j+1), (liftWt η l j ϱ γ i μ*liftWt η l j real38 γ' i μ:ℝ) =
      ϱ*real38*(j*winInd η l μ)+γ μ*γ' μ := by
  rcases indicatorBaseIdentity_2P1534 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [liftWt, ite_apply, h, hi]]
    simp [liftWt, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ*real38:ℝ)) fun i hi => by
      simp [liftWt, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [liftWt, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
/-- 素幂滤过中有3≤p -/
private theorem WinOK.eval8 (h:WinOK p η l):3 ≤ p := le_trans (by norm_num) h.seven_le
/-- 将cPair化为和 -/
theorem matEqMes (h:WinOK p η l) {j:ℕ} {ϱ real38:ℝ≥0} {γ γ'} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
    {L:MSS → ZMod (p^(j+1))} (hL:LocU L):cPair (liftFil D η l j ϱ γ L) (liftFil D η l j real38 γ' L) =
      ϱ*real38*(j*winMass η) + ∫ μ, (γ μ*γ' μ:ℝ) ∂logMes p := by
  rw [liftFil, liftFil, (spanRange (exactsConst hγ) (exactsConst hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    intgGtReal D (exactsConst hγ i) (exactsConst hγ' i)]
  simp only [rangeEqBase]
  rw [integral_add (((intgGt3 D (indicatorBase2 η l)).const_mul _).const_mul _) (intgGtReal D hγ hγ'),
    integral_const_mul, integral_const_mul, D.mes2 h.eval8, h.indicatorBase.1]
section digit2
variable {j:ℕ} {E:MSS → ZMod (p^j)}
/-- 推出CtrEqv (windowFil D η l j) -/
private theorem spanBase3:CtrEqv (windowFil D η l j) := spanRange5 fun _ => indicatorBase2 η l
/-- 推出CtrEqv (offFil D η l j) -/
private theorem sa112:CtrEqv (offFil D η l j) := spanRange5 fun _ => indicatorBase5 η l
/-- 将box值化为entF W E -/
private theorem sa12 (hE:LocU E):(APF.RMA.box (windowFil D η l j E) (offFil D η l j E)) = entF W E := by
  rw [← spanRange2 (D := D) hE, ← indicatorEqOne3 η l]
  exact (spanRange (fun _ => indicatorBase2 η l) (fun _ => indicatorBase5 η l) 0 hE).1.symm
/-- 化简证cPair为零 -/
private theorem matEqZero68 (hE:LocU E):cPair (windowFil D η l j E) (offFil D η l j E) = 0 := by
  rw [windowFil, offFil, (spanRange (fun _ => indicatorBase2 η l) (fun _ => indicatorBase5 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases indicatorBaseIdentity_2P1534 η l μ with h | h <;> simp [h]
/-- 把幂化为积 -/
private theorem powEqMul24 (h:WinOK p η l) (hE:LocU E):radius (windowFil D η l j E)^2 = j*winMass η := by
  have sq: ∀ μ, (winInd η l μ*winInd η l μ:ℝ) = winInd η l μ := fun μ => by
    rcases indicatorBaseIdentity_2P1534 η l μ with h | h <;> simp [h]
  rw [← matEqPow, windowFil, (spanRange (fun _ => indicatorBase2 η l) (fun _ => indicatorBase2 η l) 0 hE).2.2]
  simp [sq, D.mes2 h.eval8, h.indicatorBase.1]
/-- 逐项，将cPair化为幂 -/
private theorem matEqSA (hE:LocU E):cPair (entF W E) (offFil D η l j E) = radius (offFil D η l j E)^2 := by
  have compl := fun _:ℕ => indicatorBase5 (p := p) η l
  rw [← matEqPow, ← spanRange2 (D := D) hE, offFil, (spanRange (fun _ => constBase) compl 0 hE).2.2,
    (spanRange compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases indicatorBaseIdentity_2P1534 η l μ with h | h <;> simp [h]
end digit2
section F
variable {j:ℕ} {A A':PPF W j}
/-- 改写得CtrEqv (lowExt A) -/
private theorem indIndep (hA:CtrEqv A):CtrEqv (lowExt A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := indep10 hL
  · rw [lowExt, isoWithEq, locE g e.1, hA.eqv g _ L₁]
    rfl
  · exact (polyIffMat ind (matH e.1) (smMat3 e.1) (hA.eqv.evalEqU L₁)).2 (hA.isCentered _ L₁)
omit [W.IsDense] in
/-- 整数运算，把up化为lowExt -/
private theorem add281 {n:ℕ} (h:j ≤ n) (A:PPF W j):(lowExt A).up (n+1) = lowExt (A.up n) := funext fun L => by
  have e₁:digitAt p 0 ∘ lowDigits p (j+1) ∘ L = digitAt p 0 ∘ L := funext fun ω => zModE7 (by omega) (by omega) _
  have e₂:down p j ∘ lowDigits p (j+1) ∘ L = lowDigits p j ∘ down p n ∘ L := funext fun ω => (polyId8L h _).symm
  simp only [PPF.up, lowExt, e₁, e₂]
/-- 由单调性证明zMod115 -/
private theorem zMod115 {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L')) {x y:W.M.F}
    (hx:StabFix (down p j ∘ L) x) (hy:StabFix (down p j ∘ L') y) :
    (APF.RMA.box (APF.RMA.box (entF W (digitAt p 0 ∘ L)) x) (APF.RMA.box (entF W (digitAt p 0 ∘ L')) y)) = (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) ∧
    (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) = (APF.RMA.box (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) x) y) ∧
    LocU (pairV (down p j ∘ L) (down p j ∘ L')) ∧
    Indep (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairV (down p j ∘ L) (down p j ∘ L')) := by
  have all:LocU (pairV (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairV (down p j ∘ L) (down p j ∘ L'))) :=
    (equivOfBijective hL ((bijGtMod2 j).prodMap (bijGtMod2 j))).comp
      (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := indepIff.1 all
  obtain ⟨e, e', algebraicIndependentNeZero⟩ := indepIff.1 low
  have hx := hx.mono (smInj _ (down p j ∘ L'))
  have hy := hy.mono (smInj2 (down p j ∘ L) _)
  refine ⟨?_, (dist3 ind (matH low.1) (smMat3 low.1) hx hy).2, high, ind⟩
  rw [(entropyindep algebraicIndependentNeZero).1]
  exact (dist2 ind (matH e.1) (matH e'.1) ((entropyindep (W := W) algebraicIndependentNeZero).1 ▸ matH low.1)
    ((smMat3 e.1).mono (smInj _ _)) ((smMat3 e'.1).mono (smInj2 _ _)) hx hy).2.2
/-- 化简得Le (lowExt A) (lowExt A') -/
private theorem addGtSm (hA:Eqv A) (hF:Le A (entF W)) (hA':Eqv A') (h:Le A A'):Le (lowExt A) (lowExt A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := zMod20 (p := p) j
  have hS := addGt2 hL
  have high := fun {M:MSS → ZMod (p^(j+1))} (hM:LocU (pairV M L')) =>
    indepIff.1 (indHf hM (amMod j) (amMod j))
  have fix' := hA'.evalEqU (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := zMod115 hS (hA.evalEqU (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := zMod115 hL (hA.evalEqU (high hL).1) fix'
  have sum := (indepIff.1 (addGt2 u)).1
  have fn:DetBy (fun ω => (down p j ∘ L) ω+(down p j ∘ L') ω) (pairV (down p j ∘ L) (down p j ∘ L')) :=
    dependsGt (fun c:_ × _ => c.1+c.2) _
  have low:entF W (pairV (digitAt p 0 ∘ fun ω => L ω+L' ω) (digitAt p 0 ∘ L')) = entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) := by
    refine leBdEq (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, zMod5] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := add163 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [lowExt, lowExt, lowExt, s₁, s₂, t₁, low, ← h _ _ u, (dist3 ind (matH loc) (smMat3 loc)
    ((hA.evalEqU sum).mono fn) (fix'.mono (smInj2 _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F
omit [GsGeo.IsDense W] in
/-- 构造IsGoodRule所需见证 -/
theorem algeb2 (_h:WinOK p η l):IsGoodRule D η l 0 fun _ => 0 where
  ctrEqv := ⟨fun g _ _ => valEqZero4 g, fun _ _ => matH3⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  isAsymptoticFil _ _ := leTransEq2 (t := 0) (congrArg (fun t => APF.RMA.box t _) (spanEqZero _).symm)
  mass _ _ := by simp
  le_lowDigitExtension _ _ _ := rfl
namespace IsGoodRule
variable (h:WinOK p η l) {j:ℕ} {G:PPF W j} (hG:IsGoodRule D η l j G)
include h hG
/-- 改写得radius (G E)^2=j*winMass η -/
theorem powEqRk {E} (hE:LocU E):radius (G E)^2 = j*winMass η := by rw [(hG.isAsymptoticFil E hE).castGtNeSec.2.1, powEqMul24 h hE]
/-- 由matE74推得injNotRange -/
theorem injNotRange {E} (hE:LocU E):(APF.RMA.box (G E) (offFil D η l j E)) = entF W E ∧ cPair (G E) (offFil D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exIndRange hE
  obtain ⟨topA, -, -, comapBdL, -⟩ := matRange (D := D) hE hB
  have le := matBd28 (x := G E) topA (comapBdL _ fun _ => indicatorBase2 η l) (comapBdL _ fun _ => indicatorBase5 η l)
  change cPair (G E) (offFil D η l j E) ≤ cPair (windowFil D η l j E) (offFil D η l j E)+asymptoticDist _ _ (windowFil D η l j E)*_ at le
  rw [hG.isAsymptoticFil E hE, zero_mul, add_zero, matEqZero68 hE] at le
  have top := powEqMat (windowFil D η l j E) (offFil D η l j E)
  rw [sa12 hE, matEqZero68 hE, powEqMul24 h hE] at top
  have sq := intIoi (entF W E) (APF.RMA.box (G E) (offFil D η l j E))
  rw [matE74 hE (hG.ctrEqv.eqv.evalEqU hE) (sa112.eqv.evalEqU hE), powEqMat, hG.powEqRk h hE, hG.mass E hE, matEqSA hE,
    top] at sq
  have nonneg := sq_nonneg (dist (entF W E) (APF.RMA.box (G E) (offFil D η l j E)))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
/-- 按定义得Le G (entF W) -/
theorem succHG:Le G (entF W) :=
  act8 (aLeExp hG.ctrEqv hG.ctrEqv.eqv sa112.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.injNotRange h hE).1
/-- 用matLow推出IsAsymptotic -/
theorem matGtBase {n:ℕ} (hn:j ≤ n):CtrEqv (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (entF W) ∧
    (∀ (β:(ZMod (p^n))ˣ) E, LocU E → G.up n (fun ω => β*E ω) = G.up n E) ∧
    (∀ E, LocU E → cPair (entF W E) (G.up n E) = j*winMass η) ∧
    ∀ E, LocU E → IsAsymptotic (truncSum W n E) (G.up n E) (digitFil D n (fun i => if i < j then winInd η l else 0) E) := by
  have low := fun {E:MSS → ZMod (p^n)} (hE:LocU E) => hE.comp (polyMod hn)
  refine ⟨eqvTopGt hG.ctrEqv (polyMod hn), actGt4 hG.flat (polyMod hn) (polyId2L hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := indepIff.1 hE
    have := add163 hG.ctrEqv.eqv (hG.succHG h) (low u) (ind.mono (dependsGt _ _) fun _ _ e => e) (lowDigits p j)
    rw [boxMidEqL, boxMidEqL (G.up n E)]
    simpa only [PPF.up, Function.comp_def, polyId2L hn] using this
  · obtain ⟨β', hβ⟩ := isUnitPoly hn β.isUnit
    simpa only [PPF.up, Function.comp_def, polyIdL hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := exIndRange hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exZRange hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := indepIff.1 (zModRange hE (Finset.range_subset_range.2 hn))
    have fix:StabFix (zMod30 p (Finset.range j) E) (G.up n E) := (hG.ctrEqv.eqv.evalEqU (low hE)).mono
      (zMod46 fun _ _ e => (polyIffMod hn).2 (by simpa using e))
    rw [← hB.top, split.topE.1, h₁.top, h₂.top, boxMidEqL, mat51 ind.symm (matH u'.1) (smMat3 u'.1)
      (smMat3 u.1) fix, ← polyEqMod2 hn, hG.mass _ (low hE)]
  · rw [← spanRangeE5 hn (fun _ => indicatorBase2 η l) hE]
    exact matLow hn hE (hG.ctrEqv.eqv.evalEqU (low hE)) (spanBase3.eqv.evalEqU (low hE)) (hG.isAsymptoticFil _ (low hE))
omit h in
/-- 推出CtrEqv (lowExt G) -/
theorem eqvInd:CtrEqv (lowExt G) := indIndep hG.ctrEqv
/-- 将box值化为entF W L -/
theorem indIndepEq {L} (hL:LocU L):(APF.RMA.box (lowExt G L) (offDigits D η l j L)) = entF W L := by
  obtain ⟨e, L₁, ind⟩ := indep10 hL
  rw [lowExt, offDigits, ← (dist3 ind (matH e.1) (smMat3 e.1) (hG.ctrEqv.eqv.evalEqU L₁) (sa112.eqv.evalEqU L₁)).2,
    (hG.injNotRange h L₁).1, zModE30 hL]
/-- 验证和满足cPair -/
theorem matEqLog {L} (hL:LocU L):cPair (entF W L) (lowExt G L) = Real.log p+j*winMass η ∧
    radius (lowExt G L)^2 = Real.log p+j*winMass η := by
  obtain ⟨e, L₁, ind⟩ := indep10 hL
  have prod := fun {y:W.M.F} (hy:StabFix (down p j ∘ L) y) =>
    (dist51 ind (matH e.1) (smMat3 e.1) hy (hG.ctrEqv.eqv.evalEqU L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, radiusentropy e.1, e.H, ZMod.card] at prod
  rw [zModE30 hL, ← matEqPow, lowExt, prod (smMat3 L₁.1), prod (hG.ctrEqv.eqv.evalEqU L₁), hG.mass _ L₁, matEqPow,
    hG.powEqRk h L₁]
  exact ⟨rfl, rfl⟩
/-- 将lowExt值化为lowExt G L -/
theorem valEqOne28 (β:(ZMod (p^(j+1)))ˣ) {L} (hL:LocU L):lowExt G (fun ω => β*L ω) = lowExt G L := by
  obtain ⟨e, L₁, ind⟩ := indep10 hL
  obtain ⟨κ, hκ⟩ := zEqPoly j (β:ZMod (p^(j+1)))
  obtain ⟨β', hβ⟩ := isUnitPoly j.le_succ β.isUnit
  obtain ⟨u, algebraicIndependentNeZero⟩ := ind.symm.mvPDvdEval L₁ fun _ => β'.mulLeft
  have low:entF W (digitAt p 0 ∘ fun ω => (β:ZMod (p^(j+1)))*L ω) = entF W (digitAt p 0 ∘ L) := by
    refine leBdEq (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, zMod6] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((isUnitIffMod _).1 β.isUnit) e]
  have carry := add163 hG.ctrEqv.eqv (hG.succHG h) u algebraicIndependentNeZero κ
  rw [lowExt, lowExt, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
/-- 推出Le (lowExt G) (lowExt G) -/
theorem eqvEqv2:Le (lowExt G) (lowExt G) := addGtSm hG.ctrEqv.eqv (hG.succHG h) hG.ctrEqv.eqv hG.flat
/-- 按定义得Le (lowExt G) (entF W) -/
theorem eqvEqv:Le (lowExt G) (entF W) :=
  act8 (addGtSm hG.ctrEqv.eqv (hG.succHG h) eqvSm (hG.succHG h)) (fun _ _ => rfl) fun _ hL => (zModE30 hL).symm
omit h in
/-- 替换box第1项lowExt G L -/
theorem add44 {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L')) :
    (APF.RMA.box (lowExt G (fun ω => L ω+p*L' ω)) (G.up (j+1) L')) = (APF.RMA.box (lowExt G L) (G.up (j+1) L')) := by
  obtain ⟨u, -, hIndepEqInd⟩ := indepIff.1 hL
  obtain ⟨e, L₁, ind⟩ := indep10 u
  have high := indHf hL (amMod j) (polyMod j.le_succ)
  obtain ⟨-, low, algebraicIndependentNeZero⟩ := indepIff.1 high
  have hIndep121:Indep (digitAt p 0 ∘ L) (pairV (down p j ∘ L) (lowDigits p j ∘ L')) :=
    ((hIndepEqInd.symm.mono (dependsGt (lowDigits p j) L') (dependsGt (fun x => (digitAt p 0 x, down p j x)) L)).elimA ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y:W.M.F} hy => (dist3 (y := y) hIndep121 (matH e.1) (smMat3 e.1) hy
    ((hG.ctrEqv.eqv.evalEqU low).mono (smInj2 _ _))).2
  have shift:lowExt G (fun ω => L ω+p*L' ω) =
      (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (G fun ω => (down p j ∘ L) ω+(lowDigits p j ∘ L') ω)) := by
    simp only [lowExt, Function.comp_def, ← polyEqMul, addEqZMod]
  rw [shift, lowExt, PPF.up, ← cancel ((hG.ctrEqv.eqv.evalEqU L₁).mono (smInj _ _)), ← hG.flat _ _ high,
    cancel ((hG.ctrEqv.eqv.evalEqU (indepIff.1 (addGt2 high)).1).mono (dependsGt (fun c:_ × _ => c.1+c.2) _))]
omit h hG in
/-- 推出CtrEqv (offDigits D η l j) -/
private theorem saMat6:CtrEqv (offDigits D η l j) := eqvTopGt sa112 (amMod j)
/-- 验证积满足cPair -/
theorem mat57 {L} (hL:LocU L):cPair (lowExt G L) (G.up (j+1) L) = j*winMass η ∧
    cPair (offDigits D η l j L) (G.up (j+1) L) = 0 ∧
    ∀ a b:ℝ≥0, IsPolar (APF.RMA.box (a • lowExt G L) (b • G.up (j+1) L)) := by
  obtain ⟨eqvRefl, flat, le, -, mass, -⟩ := hG.matGtBase h j.le_succ
  have fix := hG.eqvInd.eqv.evalEqU hL
  have isCartanEqC := (saMat6 (D := D) (η := η) (l := l)).eqv.evalEqU hL
  have h₂ := powLeMat eqvRefl (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (eqvHy hG.le_lowDigitExtension hL)
  rw [Function.id_comp, zero_mul, sub_zero, PPF.up, hG.powEqRk h (hL.comp (polyMod j.le_succ))] at h₂
  have h₀ := matNonneg eqvRefl flat hL (isCartanEqC.impMono hL.1)
  have h₁ := matBd (G.up (j+1) L) (lowExt G L) (offDigits D η l j L)
  rw [hG.indIndepEq h hL, matE _ (entF W L), mass L hL] at h₁
  have e₁:cPair (G.up (j+1) L) (lowExt G L) = j*winMass η := by linarith
  have e₂:cPair (G.up (j+1) L) (offDigits D η l j L) = 0 := by linarith
  refine ⟨(matE _ _).trans e₁, (matE _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := exIndRange hL
  obtain ⟨topA, top2, on, comapBdL⟩ := evalE5 ⟨hG.eqvInd.isCentered L hL, fix.on hB.ge⟩ ⟨saMat6.isCentered L hL, isCartanEqC.on hB.ge⟩
    ((hG.indIndepEq h hL).trans hB.top.symm)
  have comapBd := (comapBdL _ ((eqvRefl.eqv.evalEqU hL).on hB.ge)).2 (by rw [hB.top, matE, mass L hL, e₁, e₂, add_zero])
  rw [boxMidEqL]
  exact (mat5 topA ⟨hG.eqvInd.isCentered L hL, fix.monoLeft hL.1⟩ ⟨top2, on.monoLeft⟩ ((eqvRefl.isCentered L hL).smul b)
    ((topA.sEqStep _).2 (BindD.smul ((topA.sEqStep _).1 comapBd) b)) a).1
omit h hG in
/-- 推出CtrEqv (offDigits D η l j) -/
theorem saMatMat:CtrEqv (offDigits D η l j) := saMat6
/-- 用mat149推出IsAsymptotic -/
theorem mat207 {L} (hL:LocU L):IsAsymptotic (truncSum W (j+1) L) (lowExt G L) (liftFil D η l j 1 1 L) ∧
    IsAsymptotic (truncSum W (j+1) L) (G.up (j+1) L) (liftFil D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := indep10 hL
  constructor
  · have first:liftWt η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (indicatorEqOne3 η l)
      rcases j with _ | j <;> simp [liftWt, add_comm]
    have sumSm2:digitFil D j (fun i => liftWt η l j 1 1 (i+1)) (down p j ∘ L) = windowFil D η l j (down p j ∘ L) := by
      refine spanE fun i hi => congrArg (D.wtFilt · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [liftWt, hj, hj.ne]
      · simp [liftWt, ← hj]
    rw [liftFil, spanEqIndicator2 (exactsConst constBase) hL, first, sumSm2, D.one _ e, (matEqMod2 hL).1]
    exact mat149 ind (matH e.1) (smMat3 e.1) (smMatMat L₁) (hG.ctrEqv.eqv.evalEqU L₁) (spanBase3.eqv.evalEqU L₁) j
      (hG.isAsymptoticFil _ L₁)
  · have coneMemNe:liftWt η l j 1 0 = fun i => if i < j then winInd η l else 0 := funext fun i => by simp [liftWt]
    rw [liftFil, coneMemNe]
    exact (hG.matGtBase h j.le_succ).2.2.2.2.2 L hL
/-- 改写得Le (G'.up (j+2)) (lowExt G') -/
theorem eqvReflLeSucc {G':PPF W (j+1)} (hG':CtrEqv G') (_hF:Le G' (entF W)) (h₁:Le (G.up (j+1)) G')
    (h₂:Le G' (lowExt G)):Le (G'.up (j+2)) (lowExt G') := by
  obtain ⟨eqvRefl, -, le, -⟩ := hG.matGtBase h j.le_succ
  have up:Le (G'.up (j+2)) ((lowExt G).up (j+2)) :=
    actGt4 h₂ (polyMod (j+1).le_succ) (polyId2L (j+1).le_succ)
  rw [add281 j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (polyMod (j+1).le_succ)) (indIndep eqvRefl) (indIndep hG').eqv up
    (addGtSm eqvRefl.eqv le hG'.eqv h₁)
end IsGoodRule
end APF.ResGeo
end
end

/- P.M16159 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- 由boxSum构造spanUniv4 -/
def spanUniv4 (W:ResGG p) (n:ℕ) {σ:Type} [Fintype σ] (E:σ → MSS → ZMod (p^n)):W.M.F :=
  boxSum Finset.univ fun α => truncSum W n (E α)
/-- 用求和定义degNeEval -/
def degNeEval {R σ:Type} [CommRing R] [Fintype σ] (a:σ → R) (E:σ → MSS → R):MSS → R := fun ω => ∑ α, a α*E α ω
/-- 用复合定义smZMod14 -/
def smZMod14 {n:ℕ} {σ:Type} [Fintype σ] (i:ℕ) (a:σ → ZMod (p^n)) (E:σ → MSS → ZMod (p^n)):MSS → ZMod p :=
  degNeEval (fun α => digitAt p 0 (a α)) fun α => digitAt p i ∘ E α
/-- 由APF.RMA.box构造lab -/
def lab {n:ℕ} (q y:PPF W n) (E₁ E₂:MSS → ZMod (p^n)) (s:OnePoint (ZMod p)):W.M.F :=
  (APF.RMA.box (q (oneMod E₁ E₂ s)) (y (oneMod2 E₁ E₂ s)))
/-- 由APF.RMA.box构造oneMod13 -/
def oneMod13 (D:DigMod W) (η l:ℝ) (j:ℕ) (E₁ E₂:MSS → ZMod (p^(j+1))):W.M.F :=
  (APF.RMA.box ((windowFil D η l j).up (j+1) E₁) ((windowFil D η l j).up (j+1) E₂))
/-- 由APF.RMA.box构造indicatorMod -/
def indicatorMod (D:DigMod W) (η l:ℝ) (j:ℕ) (γ:ℝ → ℝ≥0) (C:Finset (OnePoint (ZMod p)))
    (E₁ E₂:MSS → ZMod (p^(j+1))) (s:OnePoint (ZMod p)):W.M.F :=
  (APF.RMA.box (fibZMod p C (fun v => D.wtFilt (γ*(1-winInd η l)) (oneMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v)) s) (fibZMod p C (fun v => D.wtFilt (γ*winInd η l) (oneMod (digitAt p j ∘ E₁) (digitAt p j ∘ E₂) v)) s))
end APF.ResGeo
end
end

/- P.M94378 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section ArRelativeCarrier
variable {τ Γ Δ Θ:Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e:τ → MSS → Γ}
omit [Fintype τ] [DecidableEq τ] in
/-- 反证证Z为满射 -/
theorem LocU.surjective {Z:MSS → Γ} (h:LocU Z):Function.Surjective Z := fun c => by
  by_contra hc
  have:Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [eventProb, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e
omit [Fintype τ] [DecidableEq τ] in
/-- 逐点得LocU Z' -/
theorem LocU.surjRightInverse {Z Z':MSS → Γ} (h:LocU Z) (e: ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω'):LocU Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj:Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have:Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (uniqueSymmApply _)
/-- 素幂滤过中传递LocU条件 -/
theorem zModGt3 (he:LocU fun ω a => e a ω) (P:τ → Prop) [DecidablePred P] :
    LocU (pairV (fun ω (a:{a // P a}) => e a ω) fun ω (a:{a // ¬P a}) => e a ω) :=
  he.comp (uniqueSymmApply (Equiv.piEquivPiSubtypeProd P fun _ => Γ))
/-- 由单调性得Indep Z Z' -/
theorem indepGt3 (he:LocU fun ω a => e a ω) (P:τ → Prop) {Z:MSS → Δ} {Z':MSS → Θ}
    (hZImpl: ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ': ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω'):Indep Z Z' := by
  classical
  exact (indepIff.1 (zModGt3 he P)).2.2.mono (fun ω ω' h => hZImpl ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩
omit [Fintype τ] [DecidableEq τ] in
/-- 逐点证LocU的等价判据 -/
theorem coordGt2 {E₁ E₂:MSS → Γ}:(LocU fun ω α => ![E₁, E₂] α ω) ↔ LocU (pairV E₁ E₂) := by
  refine ⟨fun h => h.comp (uniqueSymmApply (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (uniqueSymmApply (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense]
/-- 对s归纳，把entF W Z化为boxSum -/
theorem span18 (he:LocU fun ω a => e a ω) (s:Finset τ) {Z:MSS → Δ}
    (hZImpl: ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω'):entF W Z = boxSum s fun a => entF W (e a) := by
  obtain ⟨valE2, ind⟩ := iffIndep.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := matCondMem (W := W) ind fun a => ⟨matH (valE2 a).1, smMat3 (valE2 a).1⟩
  have key:entF W (fun ω (a:s) => e a ω) = boxSum s fun a => entF W (e a) := by
    clear hZImpl
    induction s using Finset.induction_on with
    | empty =>
      rw [spanEqZero, ← valEqZero20 (W := W) ()]
      exact leBdEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [span4 flat ha fun b _ => mem b, ← ih, ← (entropyindep (indepGt3 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b:s => h b fun hb => ha (hb ▸ b.2))).1]
      refine leBdEq (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact leBdEq (fun ω ω' h => (hZImpl ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (hZImpl ω ω').1 h a a.2
omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
/-- 构造cPair所需见证 -/
theorem matE19 {Z:MSS → Δ} {Z':MSS → Θ} (h:Indep Z Z') {y:W.M.F} (hy:StabFix Z y) :
    cPair y (entF W (pairV Z Z')) = cPair y (entF W Z) ∧ cPair y (entF W Z') = 0 := by
  have zero:IsPolar (0:W.M.F) := fun u _ => (matEqZero2 u).le
  have prod := (dist2 h.symm (matH h.2.1) zero (by simpa using matH h.2.1) (smMat3 h.2.1)
    (smMatCl Z').1.zero (smMat3 h.1) hy).2.1
  refine ⟨?_, by rw [matE, matEqZero3 h.symm (matH h.2.1) (smMat3 h.2.1) hy]⟩
  rw [(entropyindep h).1, boxMidEqL, matE, matE y]
  simpa using prod
end ArRelativeCarrier
section Frames
variable {p:ℕ} [Fact p.Prime] {σ:Type} [Fintype σ] {n:ℕ}
/-- 用量化式刻画lowDigits -/
theorem polyIffMod2 {i:ℕ} (hi:i ≤ n) (x y:ZMod (p^n)) :
    lowDigits p i x = lowDigits p i y ↔ ∀ k < i, digitAt p k x = digitAt p k y := by
  refine ⟨fun h k hk => by rw [← zModE7 hk hi, h, zModE7 hk hi], fun h => (bijGtMod i).1 ?_⟩
  funext k
  simp only [zModE7 k.2 hi, h k k.2]
/-- 给出smZMod33的取值规则 -/
def smZMod33 (a:σ → ZMod (p^n)) (E:σ → MSS → ZMod (p^n)):MSS → ZMod (p^n) := fun ω =>
  (Equiv.ofBijective _ (bijGtMod n)).symm fun i:Fin n => smZMod14 i a E ω
/-- 逐点，将复合写作smZMod14值 -/
theorem zEqMod (a:σ → ZMod (p^n)) (E:σ → MSS → ZMod (p^n)) {i:ℕ} (hi:i < n) :
    digitAt p i ∘ smZMod33 a E = smZMod14 i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (bijGtMod n)).apply_symm_apply fun i:Fin n => smZMod14 i a E ω) ⟨i, hi⟩
/-- 用lowDigits刻画量化式 -/
def Poly2 (E L:σ → MSS → ZMod (p^n)):Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, lowDigits p i (E α ω) = lowDigits p i (E α ω')) ↔ ∀ α, lowDigits p i (L α ω) = lowDigits p i (L α ω')
variable [DecidableEq σ] {E L:σ → MSS → ZMod (p^n)}
omit [Fintype σ] [DecidableEq σ] in
/-- 由polyEqX推得cardEqLinMap -/
theorem Poly2.cardEqLinMap (h:Poly2 E L) (ω ω':MSS) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [polyEqX, funext_iff] using h n le_rfl ω ω'
/-- 素幂滤过中传递LocU条件 -/
theorem Poly2.valE2 (h:Poly2 E L) (hE:LocU fun ω α => E α ω):LocU fun ω α => L α ω := hE.surjRightInverse h.cardEqLinMap
/-- 逐点证明sumIff11 -/
private theorem sumIff11 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) {g:Matrix σ σ R} (hg:IsUnit g)
    (x y:σ → S):(∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β)*x β = ∑ β, φ (g α β)*y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩
/-- 化简验证Poly2 -/
theorem mapMulGt (E:σ → MSS → ZMod (p^n)) {g:Matrix σ σ (ZMod (p^n))} (hg:IsUnit g) :
    Poly2 E fun α => degNeEval (g α) E := fun i hi ω ω' => by
  simpa only [polyEqMod hi, degNeEval, map_sum, map_mul] using sumIff11 (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _
/-- 把digitAt化为ZMod.castHom -/
theorem zMod12 (x:ZMod (p^(n+1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [digitAt]
/-- 化简验证Poly2 -/
theorem smModGt4 (E:σ → MSS → ZMod (p^(n+1))) {g:Matrix σ σ (ZMod (p^(n+1)))} (hg:IsUnit g) :
    Poly2 E fun α => smZMod33 (g α) E := fun i hi ω ω' => by
  simp only [polyIffMod2 hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (zEqMod (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, smZMod14, degNeEval, zMod12, Function.comp_apply] using sumIff11 _ hg _ _
/-- 素幂滤过中传递LocU条件 -/
theorem zModGt (hE:LocU fun ω α => E α ω) :
    LocU fun ω (a:σ × Fin n) => (digitAt p a.2 ∘ E a.1) ω :=
  hE.comp (uniqueSymmApply ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (bijGtMod n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames
end APF.ResGeo
end
end

/- P.M99724 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {σ:Type} [Fintype σ] {n:ℕ}
/-- 由lowDigits构造zModQ -/
abbrev zModQ (i:ℕ) (E:σ → MSS → ZMod (p^n)):MSS → σ → ZMod (p^i) := fun ω α => lowDigits p i (E α ω)
/-- 由digitAt构造smZMod39 -/
abbrev smZMod39 (i:ℕ) (E:σ → MSS → ZMod (p^n)):MSS → {a:σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => digitAt p a.1.2 (E a.1.1 ω)
/-- 要求SmFlat含flat及top2 -/
structure SmFlat (D:DigMod W) (E:σ → MSS → ZMod (p^n)) (𝒦:Set W.M.F):Prop where
  flat:SmulInfixl 𝒦
  indicatorE: ∀ {γ}, IsBddWt p γ → ∀ α, ∀ i < n, D.wtFilt γ (digitAt p i ∘ E α) ∈ 𝒦
  top2: ∀ x ∈ 𝒦, IsPolar x
  fix: ∀ x ∈ 𝒦, StabFix (fun ω α => E α ω) x
  filterLoc: ∀ {Δ:Type} (Z:MSS → Δ) (P:σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → digitAt p i (E α ω) = digitAt p i (E α ω')) → entF W Z ∈ 𝒦
namespace SmFlat
variable {D:DigMod W} {E:σ → MSS → ZMod (p^n)} {𝒦:Set W.M.F} (h:SmFlat D E 𝒦)
include h
omit [Fintype σ] in
/-- 按定义证entF属于𝒦 -/
theorem polyE (α:σ) {i:ℕ} (hi:i ≤ n):entF W (lowDigits p i ∘ E α) ∈ 𝒦 :=
  h.filterLoc _ (fun β k => β = α ∧ k < i) fun _ _ => (polyIffMod2 hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
/-- 推出entF W (zModQ i E)∈𝒦 -/
theorem low {i:ℕ} (hi:i ≤ n):entF W (zModQ i E) ∈ 𝒦 :=
  h.filterLoc _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (polyIffMod2 hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
/-- 推出entF W (smZMod39 i E)∈𝒦 -/
theorem high (i:ℕ):entF W (smZMod39 i E) ∈ 𝒦 :=
  h.filterLoc _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
/-- 推出truncSum W n (E α)∈𝒦 -/
theorem xiA (α:σ):truncSum W n (E α) ∈ 𝒦 := h.flat.spanMemL fun _ hi => h.polyE α (Finset.mem_range.1 hi).le
/-- 推出spanUniv4 W n E∈𝒦 -/
theorem sg22:spanUniv4 W n E ∈ 𝒦 := h.flat.spanMemL fun α _ => h.xiA α
omit [Fintype σ] in
/-- 推出digitFil D n γ (E α)∈𝒦 -/
theorem spanRange_2 {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) (α:σ):digitFil D n γ (E α) ∈ 𝒦 :=
  h.flat.spanMemL fun i hi => h.indicatorE (hγ i) α i (Finset.mem_range.1 hi)
end SmFlat
variable [W.IsDense] [DecidableEq σ] {E L:σ → MSS → ZMod (p^n)}
/-- 逐点得∃𝒦,SmFlat D E 𝒦 -/
theorem exFlatIndicator (D:DigMod W) (hE:LocU fun ω α => E α ω): ∃ 𝒦, SmFlat D E 𝒦 := by
  classical
  have hd := zModGt hE
  obtain ⟨𝒦, flat, indicatorE, mem, -⟩ := D.flat (E := fun a:σ × Fin n => digitAt p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => indicatorE _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (digitAt p a.2) (congrFun e a.1), fun Z P hZImpl => ?_⟩
  rw [span18 hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (hZImpl ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.spanMemL fun a _ => ?_
  rw [← D.one _ ((iffIndep.1 hd).1 a)]
  exact indicatorE _ a (IsBddWt.const 1)
omit [W.IsDense] in
/-- 逐点得LocU (zModQ i E) -/
theorem zModHom (hE:LocU fun ω α => E α ω) {i:ℕ} (hi:i ≤ n):LocU (zModQ i E) := by
  have := hE.comp (cardEqSubtype ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p^i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact polyEqMod hi _
/-- 把spanUniv4化为boxSum -/
theorem spanEqSpan (hE:LocU fun ω α => E α ω):spanUniv4 W n E = boxSum (Finset.range n) fun i => entF W (zModQ i E) := by
  obtain ⟨D⟩ := nonempModel (W := W)
  obtain ⟨𝒦, h⟩ := exFlatIndicator D hE
  refine (h.flat.span33 fun α _ i hi => h.polyE α (Finset.mem_range.1 hi).le).trans (spanE fun i hi => ?_)
  exact (span18 (e := fun α => lowDigits p i ∘ E α) (zModHom hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm
omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
/-- 逐点证核对zModQ对entF的影响 -/
theorem Poly2.flatEq (h:Poly2 E L) {i:ℕ} (hi:i ≤ n):entF W (zModQ i L) = entF W (zModQ i E) :=
  leBdEq (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))
/-- 改写证L换成E不改变spanUniv4 -/
theorem Poly2.sg22 (h:Poly2 E L) (hE:LocU fun ω α => E α ω):spanUniv4 W n L = spanUniv4 W n E := by
  rw [spanEqSpan hE, spanEqSpan (h.valE2 hE)]
  exact spanE fun i hi => h.flatEq (Finset.mem_range.1 hi).le
omit [W.IsDense] in
/-- 构造Indep所需见证 -/
theorem indepMod (hE:LocU fun ω α => E α ω) {i:ℕ} (hi:i ≤ n):Indep (zModQ i E) (smZMod39 i E) :=
  indepGt3 (zModGt hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (polyIffMod2 hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt
omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
/-- 逐点核对entF的等式 -/
theorem smMod9 {i:ℕ} (hi:i ≤ n):entF W (pairV (zModQ i E) (smZMod39 i E)) = entF W fun ω α => E α ω := by
  refine leBdEq (fun ω ω' e => Prod.ext (funext fun α => congrArg (lowDigits p i) (congrFun e α))
    (funext fun a => congrArg (digitAt p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (bijGtMod n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (polyIffMod2 hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩
/-- 用topA推出L2F.stepCan -/
theorem ptMat {B:InrD} {x ptSm:W.M.F} (hxc:IsPolar ptSm ∧ B.sr3 ptSm) (hx:B.sr3 x) {ϱ:ℝ≥0}
    (h:(APF.RMA.box x ptSm) = ϱ • B.top W):L2F.IsOpp x (APF.RMA.box ptSm (ϱ • B.exAlgClos W)) ∧ IsPolar (APF.RMA.box ptSm (ϱ • B.exAlgClos W)) ∧
      B.sr3 (APF.RMA.box ptSm (ϱ • B.exAlgClos W)) ∧
      ∀ u, B.sr3 u → ϱ*cPair u (B.top W) ≤ cPair u x+cPair u ptSm → L2F.stepCan x (APF.RMA.box ptSm (ϱ • B.exAlgClos W)) u := by
  have topA:(APF.RMA.box (ϱ • B.exAlgClos W) (ϱ • B.top W)) = 0 := valEqZero12 ((boxMidEqL _ _).trans B.topA) ϱ
  have par: ∀ u:W.M.F, B.sr3 u → RMA.BindD (ϱ • B.exAlgClos W) (ϱ • B.top W) u := fun u hu =>
    (RMA.BindD.symm ((B.topA.sEqStep u).1 (InrD.topA3 hu))).stepH ϱ
  have valEqZero32:L2F.IsOpp x (APF.RMA.box ptSm (ϱ • B.exAlgClos W)) := by
    rw [L2F.IsOpp, ← RMA.BindD.elimA topA (par x hx) (par ptSm hxc.2), h, boxMidEqL]
    exact topA
  refine ⟨valEqZero32, (mat5 B.topA ⟨B.top2.1, B.srTop.1.monoLeft⟩ ⟨B.top2.2, B.srTop.2.monoLeft⟩ hxc.1
    (InrD.topA3 hxc.2) ϱ).2, (subrIsCl B).1.box _ hxc.2 _ ((subrIsCl B).1.smul _ _ B.srTop.2), fun u hu e => ?_⟩
  have h₁ := matBd u x ptSm
  have h₂:cPair u (ϱ • B.exAlgClos W)+cPair u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [valEqZero32.sEqStep, RMA.BindD.matBd topA (par ptSm hxc.2) (par u hu)]
  rw [matE2 _ u (B.top W)] at h₁ h₂
  linarith
/-- 选取hyA2满足L2F.stepCan -/
theorem exSpanMat (hE:LocU fun ω α => E α ω) {B:InrD} (hB:B.Is fun ω α => E α ω) :
    ∃ hyA2, L2F.IsOpp (spanUniv4 W n E) hyA2 ∧ (IsPolar (spanUniv4 W n E) ∧ B.sr3 (spanUniv4 W n E)) ∧
      (IsPolar hyA2 ∧ B.sr3 hyA2) ∧ (∀ y, B.saMvP W y → L2F.stepCan (spanUniv4 W n E) hyA2 y) ∧
      ∀ i < n, ∀ y, StabFix (fun ω α => digitAt p i (E α ω)) y → L2F.stepCan (spanUniv4 W n E) hyA2 y := by
  obtain ⟨D⟩ := nonempModel (W := W)
  obtain ⟨𝒦, h⟩ := exFlatIndicator D hE
  have le: ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on: ∀ x ∈ 𝒦, IsPolar x ∧ B.sr3 x := fun x hx => ⟨h.top2 x hx, (h.fix x hx).on hB.ge⟩
  have high:(boxSum (Finset.range n) fun i => entF W (smZMod39 i E)) ∈ 𝒦 := h.flat.spanMemL fun i _ => h.high i
  have sum:(APF.RMA.box (spanUniv4 W n E) (boxSum (Finset.range n) fun i => entF W (smZMod39 i E))) = (n:ℝ≥0) • B.top W := by
    rw [spanEqSpan hE, ← h.flat.span5 (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      spanE fun i hi => (entropyindep (indepMod hE (le i hi))).1.symm.trans (smMod9 (le i hi)),
      spanEqCard, Finset.card_range, hB.top]
  obtain ⟨topA, top2, hcovA, comapBdL⟩ := ptMat (on _ high) (on _ h.sg22).2 sum
  refine ⟨_, topA, on _ h.sg22, ⟨top2, hcovA⟩, fun y hy => (mat58 topA (on _ h.sg22) ⟨top2, hcovA⟩ hy).1, fun i hi y hy => ?_⟩
  refine comapBdL y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have powNeZero: ∀ k ∈ Finset.range n, cPair y (B.top W) = cPair y (entF W (zModQ k E))+cPair y (entF W (smZMod39 k E)) := by
    intro k hk
    have ind := indepMod hE (le k hk)
    rw [hB.top, ← smMod9 (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := matE19 ind (hy.mono fun ω ω' e => funext fun α =>
        (polyIffMod2 (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := matE19 ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (leBdEq (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [spanEqSpan hE]
  refine le_trans (le_of_eq ?_) (add_le_add (matBd2 y _ _) (matBd2 y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl powNeZero]
  simp
end APF.ResGeo
end
end

/- P.M32113 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Products
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {σ:Type} [Fintype σ] {Γ:σ → Type}
  {Z: ∀ α, MSS → Γ α} {x y V:σ → W.M.F}
/-- 化简证box与boxSum换序 -/
theorem span41 (h:MutuallyIndep Z) (hx: ∀ α, IsPolar (x α) ∧ StabFix (Z α) (x α)) (hV: ∀ α, IsPolar (V α) ∧ StabFix (Z α) (V α))
    (hs: ∀ α, IsPolar (APF.RMA.box (x α) (V α))) (t:ℝ≥0) :
    (APF.RMA.box (boxSum Finset.univ x) (t • boxSum Finset.univ V)) = boxSum Finset.univ fun α => (APF.RMA.box (x α) (t • V α)) := by
  obtain ⟨Z', -, ind⟩ := isRatLeSqrt Unit (Loc.prodSubms h.1)
  rw [span3]
  refine (matCondEqDist h ind.symm (fun α => (smulBoxGe (x α) (V α)).coneGen) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (smMatCl Z').1.zero (smMatCl Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨clMat (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.matEqZero10 ((hx α).2.monoLeft (h.1 α)) hu,
      (hV α).1.matEqZero10 ((hV α).2.monoLeft (h.1 α)) hu⟩) a b,
    (smMatCl _).1.box _ ((smMatCl _).1.smul a _ (hx α).2) _ ((smMatCl _).1.smul b _ (hV α).2)⟩
/-- 用distBd7推出IsAsymptotic -/
theorem spanUniv16 (h:MutuallyIndep Z) (hx: ∀ α, IsPolar (x α) ∧ StabFix (Z α) (x α)) (hy: ∀ α, IsPolar (y α) ∧ StabFix (Z α) (y α))
    (hV: ∀ α, IsPolar (V α) ∧ StabFix (Z α) (V α)) (mvPBd2: ∀ α, IsPolar (APF.RMA.box (x α) (V α))) (subIsSymm: ∀ α, IsPolar (APF.RMA.box (y α) (V α)))
    (opTgt: ∀ α, IsAsymptotic (V α) (x α) (y α)):IsAsymptotic (boxSum Finset.univ V) (boxSum Finset.univ x) (boxSum Finset.univ y) := by
  refine tendstoIff3.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => tendstoIff3.1 (opTgt α)))
  rw [span41 h hx hV mvPBd2, span41 h hy hV subIsSymm]
  exact distBd7 _ _ _
/-- 核对box对asymptoticDist的影响 -/
theorem iInfConeEq {Δ Θ:Type} {Y:MSS → Δ} {Y':MSS → Θ} (h:Indep Y Y') {V Ξ x y:W.M.F} (hN:IsPolar V)
    (hV:StabFix Y V) (powerSeriesCoeff_13:StabFix Y' Ξ) (hx:StabFix Y' x) (hy:StabFix Y' y):asymptoticDist (APF.RMA.box V Ξ) x y = asymptoticDist Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (smMatCl Y).1.smul t _ hV
  have powerSeriesCoeff_13 := (smMatCl Y').1.smul t _ powerSeriesCoeff_13
  have split: ∀ z:W.M.F, StabFix Y' z → (APF.RMA.box z (t • (APF.RMA.box V Ξ))) = (APF.RMA.box (t • V) (APF.RMA.box z (t • Ξ))) := fun z hz => by
    rw [boxE, boxMidEqL z, boxMidEqL z, (dist3 h hN hV powerSeriesCoeff_13 hz).2]
  rw [split x hx, split y hy, (dist3 h hN hV ((smMatCl Y').1.box _ hx _ powerSeriesCoeff_13) ((smMatCl Y').1.box _ hy _ powerSeriesCoeff_13)).1]
end Products
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] {D:DigMod W} {σ:Type} [Fintype σ] [DecidableEq σ]
  {n:ℕ}
/-- 构造IsPolar所需见证 -/
theorem matMat2 {E:MSS → ZMod (p^n)} (hE:LocU E):IsPolar (truncSum W n E) ∧ StabFix E (truncSum W n E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  obtain ⟨D⟩ := nonempModel (W := W)
  exact (matRange (D := D) hE hB).2.1
/-- 比较asymptoticDist第1个输入 -/
theorem spanUniv3 {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) {τ:Type} [Fintype τ] (i:τ ↪ σ)
    {x y:W.M.F} (hx:StabFix (fun ω β => E (i β) ω) x) (hy:StabFix (fun ω β => E (i β) ω) y) :
    asymptoticDist (spanUniv4 W n E) x y = asymptoticDist (spanUniv4 W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := nonempModel (W := W)
  obtain ⟨𝒦, h⟩ := exFlatIndicator D hE
  have xiA := fun α => matMat2 (W := W) ((iffIndep.1 hE).1 α)
  have split:spanUniv4 W n E = (APF.RMA.box (boxSum (Finset.univ.map i)ᶜ fun α => truncSum W n (E α)) (spanUniv4 W n (E ∘ i))) := by
    rw [spanUniv4, spanUniv4, ← Finset.union_compl (Finset.univ.map i), h.flat.span29 disjoint_compl_right fun α _ => h.xiA α,
      h.flat.span7 i fun β _ => h.xiA _, boxMidEqL]
    rfl
  have ind:Indep (fun ω (α:((Finset.univ.map i)ᶜ:Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indepGt3 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact iInfConeEq ind (h.top2 _ (h.flat.spanMemL fun α _ => h.xiA α))
    ((smMatCl _).1.spanA fun α hα => (xiA α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((smMatCl _).1.spanA fun β _ => (xiA (i β)).2.mono fun _ _ e => congrFun e β) hx hy
/-- 改写证box与boxSum换序 -/
private theorem zMod8 {E L:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) (hL:Poly2 E L)
    {γ:σ → ℕ → ℝ → ℝ≥0} (hγ: ∀ α i, IsBddWt p (γ α i)) (t:ℝ≥0) :
    (APF.RMA.box (boxSum Finset.univ fun α => digitFil D n (γ α) (L α)) (((Fintype.card σ:ℝ≥0)*t) • spanUniv4 W n E)) =
      boxSum Finset.univ fun α => boxSum (Finset.range n) fun i =>
        (APF.RMA.box (D.wtFilt (γ α i) (digitAt p i ∘ L α)) (t • entF W (zModQ i E))) := by
  obtain ⟨𝒦, h⟩ := exFlatIndicator D (hL.valE2 hE)
  have low: ∀ i ∈ Finset.range n, t • entF W (zModQ i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.flatEq (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← spanEqCard, spanEqSpan hE, span3,
    ← h.flat.span5 (fun α _ => h.spanRange_2 (hγ α) α) fun _ _ => h.flat.spanMemL low]
  exact spanE fun α _ => (h.flat.span5 (fun i hi => h.indicatorE (hγ α i) α i (Finset.mem_range.1 hi)) low).symm
/-- 用congrArg推出IsAsymptotic -/
theorem spanGtSpan {E:σ → MSS → ZMod (p^(n+1))} (hE:LocU fun ω α => E α ω)
    {g:Matrix σ σ (ZMod (p^(n+1)))} (hg:IsUnit g) {γ:σ → ℕ → ℝ → ℝ≥0} (hγ: ∀ α i, IsBddWt p (γ α i)) :
    IsAsymptotic (spanUniv4 W (n+1) E) (boxSum Finset.univ fun α => digitFil D (n+1) (γ α) (degNeEval (g α) E))
      (boxSum Finset.univ fun α => digitFil D (n+1) (γ α) (smZMod33 (g α) E)) := by
  obtain ⟨t, ht⟩: ∃ t:ℝ≥0, ∀ α, ∀ i < n+1, ∀ μ ∈ Set.Ico (1:ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a:σ × Fin (n+1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have statement_eq_proof_type := smModGt4 E hg
  refine leTransEq2 (t := Fintype.card σ*t) ?_
  rw [zMod8 hE (mapMulGt E hg) hγ, zMod8 hE statement_eq_proof_type hγ]
  refine spanE fun α _ => spanE fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := zMod55 hi (g α)
  have ind:Indep (digitAt p i ∘ smZMod33 (g α) E) (zModQ i E) := (indepMod (statement_eq_proof_type.valE2 hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((statement_eq_proof_type i hi.le ω ω').2 (congrFun e))
  rw [← add10 (D.eqv _ (hγ α i)) (D.succHG (hγ α i) (ht α i hi))
    ((iffIndep.1 (zModGt (statement_eq_proof_type.valE2 hE))).1 (α, ⟨i, hi⟩)) ind κ, zEqMod _ _ hi]
  exact congrArg (fun e => (APF.RMA.box (D.wtFilt (γ α i) e) _)) (funext fun ω => hκ fun β => E β ω)
/-- 化简传递IsAsymptotic条件 -/
theorem spanUnivGtAdd {E:σ → MSS → ZMod (p^(n+1))} (hE:LocU fun ω α => E α ω)
    {g:Matrix σ σ (ZMod (p^(n+1)))} (hg:IsUnit g) {γ:σ → ℕ → ℝ → ℝ≥0} (hγ: ∀ α i, IsBddWt p (γ α i))
    {x:σ → W.M.F} (hx: ∀ α, StabFix (degNeEval (g α) E) (x α))
    (h: ∀ α, IsAsymptotic (truncSum W (n+1) (degNeEval (g α) E)) (x α) (digitFil D (n+1) (γ α) (degNeEval (g α) E))) (hp:3 ≤ p) :
    IsAsymptotic (spanUniv4 W (n+1) E) (boxSum Finset.univ x)
      (boxSum Finset.univ fun α => digitFil D (n+1) (γ α) (smZMod33 (g α) E)) := by
  obtain ⟨valE2, ind⟩ := iffIndep.1 ((mapMulGt E hg).valE2 hE)
  have casesZero := fun α => ((h α).zMod3 (valE2 α) hp (hγ α)).1
  have ny := fun α => ((IsAsymptotic.reflA _ (digitFil D (n+1) (γ α) (degNeEval (g α) E))).zMod3 (valE2 α) hp (hγ α)).1
  have := spanUniv16 ind (fun α => ⟨by simpa using casesZero α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (spanRange5 (hγ α)).eqv.evalEqU (valE2 α)⟩) (fun α => matMat2 (valE2 α))
    (fun α => by simpa using casesZero α 1) (fun α => by simpa using ny α 1) h
  refine IsAsymptotic.trans ?_ (spanGtSpan hE hg hγ)
  rwa [← (mapMulGt E hg).sg22 hE]
end APF.ResGeo
end
end

/- P.M36799 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
section MvPBall
variable (D:DigMod W) {e e':MSS → ZMod p} {γ γ':ℝ → ℝ≥0}
omit [W.IsDense] in
/-- 推出LocU (linearForm p ι d) -/
private theorem liIffLin (ι:ℕ ↪ ℕ) {d:FpSpace p} (hd:d ≠ 0):LocU (linearForm p ι d) :=
  (iffIndep.1 (signFinGt ι (fun _:Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
/-- 逐点得(D.B ι).SuccCond u -/
private theorem succH6 (ι:ℕ ↪ ℕ) {u:W.M.F} (hu:IsRenamingInv u):(D.B ι).SuccCond u := by
  refine (D.B ι).succ4 (fun d hd => ?_) fun φ hφ => ?_
  · have valE2 := liIffLin ι hd
    rw [D.link ι 1 d (IsBddWt.const 1) hd, D.one _ valE2, matE,
      (matH valE2.1).matEqZero10 ((smMat3 valE2.1).monoLeft valE2.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep:DependsOn (kerValues ι i φ) (coordIndices p ι i:Set MAI) := fun _ _ e =>
      funext fun d => dependsIm ι d.2.1 e
    let B := InrD.cardLeMul (coordIndices p ι i)
    have on:B.sr3 (entF W (kerValues ι i φ)) := (smMat3 ⟨_, dep⟩).on (dependsIffInr.1 dep)
    have neg:B.exAlgClos W = negFil W (coordIndices p ι i) := one_smul _ _
    have top2 := (mat5 B.topA ⟨B.top2.1, B.srTop.1.monoLeft⟩ ⟨B.top2.2, B.srTop.2.monoLeft⟩ (matH ⟨_, dep⟩)
      (InrD.topA3 on) 1).2
    rw [one_smul] at top2
    rw [D.H_one ι φ i hi hφ.1, ← neg, matE, top2.matEqZero10 ((subrIsCl B).1.box _ on _ B.srTop.2).monoLeft hu]
omit [W.IsDense] in
/-- 化简证ZMod线性无关 -/
private theorem liZMod14 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1:FpSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
/-- 逐点证使fibZMod与数乘相等 -/
private theorem iciBd (he:LocU (pairV e e')): ∃ (g:MixRen) (B:WtModel p W.M), B.m = D.m ∧
    (∀ u, IsRenamingInv u → B.SuccCond u) ∧ ∀ γ, IsBddWt p γ → ∀ C s, fibZMod p C (fun v => D.wtFilt γ (oneMod e e' v)) s =
      g • fibZMod p C (fun v => B.F γ (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc:LocU (pairV (coordVar p 0) (coordVar p 1)) := coordGt2.1 (by
    convert coordGt (Fact.out:p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl:moveVar g (coordVar p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl:moveVar g (coordVar p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.m_B ι, fun u => succH6 D ι, fun γ hγ C s => ?_⟩
  rw [actSmGt]
  refine memInvFunEq (fun v _ => ?_) s
  have line:linearForm p ι (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = oneMod (coordVar p 0) (coordVar p 1) v := by
    cases v with
    | infty => exact finsuppEqCoord ι 1
    | coe s => simp only [oneMod9, oneMod, fmEqSym, mulEqMvP, finsuppEqCoord, ZMod.natCast_zmod_val]; rfl
  have ne:oneMod9 p (Finsupp.single 0 1:FpSpace p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [oneMod9]
    | coe s => exact fun h => by simpa [oneMod9] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (indepIff.1 (zInfty hc v).1).1]
  cases v <;> rfl
variable (he:LocU (pairV e e')) (hγ:IsBddWt p γ) (C:Finset (OnePoint (ZMod p))) (s:OnePoint (ZMod p))
include he hγ
/-- 以积分表示半径平方 -/
theorem indicatorEqInt:radius (fibZMod p C (fun v => D.wtFilt γ (oneMod e e' v)) s)^2 =
    ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := iciBd D he
  rw [h γ hγ, ← matEqPow, mat11, matEqPow, (powEqInt2 C).choose_spec.2.2 _ B _ _ liZMod14 γ hγ, hm]
/-- 把fibZMod化为APF.RMA.box -/
theorem indicatorE5 (hγ':IsBddWt p γ') (h0: ∀ μ, γ μ*γ' μ = 0) :
    fibZMod p C (fun v => D.wtFilt (γ+γ') (oneMod e e' v)) s =
      (APF.RMA.box (fibZMod p C (fun v => D.wtFilt γ (oneMod e e' v)) s) (fibZMod p C (fun v => D.wtFilt γ' (oneMod e e' v)) s)) := by
  obtain ⟨g, B, -, -, h⟩ := iciBd D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.add82 liZMod14 hγ hγ' h0, isoWithEq]
/-- 用le推出IsPolar -/
theorem matGtIndicator:IsPolar (fibZMod p C (fun v => D.wtFilt γ (oneMod e e' v)) s) := by
  classical
  obtain ⟨g, B, -, comapBd, h⟩ := iciBd D he
  rw [h γ hγ]
  refine IsPolar.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [emptyEqZero2, matEqZero2]
  have := (B.indicatorIdL liZMod14 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [comapBd u hu, B.succH.cone.zero]) s).2
  rw [invMapEq ha fun v _ hvAux => ite_eq_right hvAux, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
/-- 由单调性验证StabFix -/
theorem smIndicator (v:OnePoint (ZMod p)):StabFix (pairV e e') (D.wtFilt γ (oneMod e e' v)) :=
  ((D.eqv γ hγ).evalEqU (indepIff.1 (zInfty he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((zInfty he v).2.1 ω ω' h)
omit [W.IsDense] in
/-- 验证素幂滤过的StabFix -/
theorem smGtIndicator2:StabFix (pairV e e') (fibZMod p C (fun v => D.wtFilt γ (oneMod e e' v)) s) :=
  (smMat36 _).fib C _ s fun v _ => smIndicator D he hγ v
/-- 化简证核对indicator7的box变换 -/
theorem indicator7:(APF.RMA.box (D.wtFilt γ (oneMod e e' s)) (D.wtFilt γ (oneMod2 e e' s))) = (APF.RMA.box (D.wtFilt γ e) (D.wtFilt γ e')) := by
  cases s with
  | infty => exact boxMidEqL _ _
  | coe s =>
    simpa only [oneMod, oneMod2, nsmul_eq_mul] using
      Le.valLeSz (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end MvPBall
section Frames
variable {n:ℕ}
omit [W.IsDense] in
/-- 构造ResGeo.digitFil所需见证 -/
theorem SmFlat.oneModMem {D:DigMod W} {E₁ E₂:MSS → ZMod (p^n)} {𝒦:Set W.M.F} (h:SmFlat D ![E₁, E₂] 𝒦)
    {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)):ResGeo.digitFil D n γ E₁ ∈ 𝒦 ∧ ResGeo.digitFil D n γ E₂ ∈ 𝒦 :=
  ⟨h.spanRange_2 hγ 0, h.spanRange_2 hγ 1⟩
/-- 逐分支定义oneMod19 -/
def oneMod19 (R:Type) [CommRing R]:OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s:ZMod p) => !![1, s.val; 0, 1]
/-- 由smZMod33构造smZMod52 -/
def smZMod52 (E₁ E₂:MSS → ZMod (p^n)) (s:OnePoint (ZMod p)):MSS → ZMod (p^n) :=
  smZMod33 (oneMod19 _ s 0) ![E₁, E₂]
omit [Fact p.Prime] in
/-- 分情形证oneMod19 R s为单位 -/
theorem isUnit41 (R:Type) [CommRing R] (s:OnePoint (ZMod p)):IsUnit (oneMod19 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [oneMod19]
omit [Fact p.Prime] in
/-- 分情形验证degNeEval -/
theorem framesEq {R:Type} [CommRing R] (E₁ E₂:MSS → R) (s:OnePoint (ZMod p)) :
    degNeEval (oneMod19 R s 0) ![E₁, E₂] = oneMod E₁ E₂ s ∧ degNeEval (oneMod19 R s 1) ![E₁, E₂] = oneMod2 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [degNeEval, oneMod19, oneMod, oneMod2]
variable (E₁ E₂:MSS → ZMod (p^(n+1))) (s:OnePoint (ZMod p))
/-- 逐点，把smZMod14化为degNeEval -/
private theorem smEqMod6 (i:ℕ) (α:Fin 2) :
    smZMod14 i (oneMod19 _ s α) ![E₁, E₂] = degNeEval (oneMod19 _ s α) ![digitAt p i ∘ E₁, digitAt p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, smZMod14, degNeEval, oneMod19, zMod12]
/-- 将复合写作oneMod值 -/
theorem zMod35 {i:ℕ} (hi:i < n+1) :
    digitAt p i ∘ smZMod52 E₁ E₂ s = oneMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  rw [smZMod52, zEqMod _ _ hi, smEqMod6, (framesEq _ _ s).1]
omit [Fact p.Prime] in
/-- 分情形，将复合写作oneMod2值 -/
theorem zMod49 (i:ℕ):digitAt p i ∘ oneMod2 E₁ E₂ s = oneMod2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  cases s <;> rfl
/-- 逐点，把smZMod33化为向量 -/
private theorem smMod32 :
    (fun α => smZMod33 (oneMod19 _ s α) ![E₁, E₂]) = ![smZMod52 E₁ E₂ s, oneMod2 E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (bijGtMod _).1 (funext fun i => ?_)⟩)
  have := zEqMod (oneMod19 _ s 1) ![E₁, E₂] i.2
  rw [smEqMod6, (framesEq _ _ s).2, ← zMod49] at this
  exact congrFun this ω
/-- 验证向量满足Poly2 -/
theorem smZMod51:Poly2 ![E₁, E₂] ![smZMod52 E₁ E₂ s, oneMod2 E₁ E₂ s] :=
  smMod32 E₁ E₂ s ▸ smModGt4 _ (isUnit41 _ s)
variable {E₁ E₂} {D:DigMod W} (hE:LocU (pairV E₁ E₂))
include hE
/-- 验证素幂滤过的LocU -/
theorem smZMod50:LocU (pairV (smZMod52 E₁ E₂ s) (oneMod2 E₁ E₂ s)) :=
  coordGt2.1 ((smZMod51 E₁ E₂ s).valE2 (coordGt2.2 hE))
/-- 构造LocU所需见证 -/
theorem zMod31 {i:ℕ} (hi:i < n+1):LocU (pairV (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  exact indepIff.2 ⟨h₁.comp (zZMod hi), h₂.comp (zZMod hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
/-- 改写传递IsAsymptotic条件 -/
theorem transcendentalEqAdj (hp:3 ≤ p) {γ γ':ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i))
    {x y:W.M.F} (hx:StabFix (oneMod E₁ E₂ s) x) (hy:StabFix (oneMod2 E₁ E₂ s) y)
    (casesZero:IsAsymptotic (truncSum W _ (oneMod E₁ E₂ s)) x (digitFil D _ γ (oneMod E₁ E₂ s)))
    (ny:IsAsymptotic (truncSum W _ (oneMod2 E₁ E₂ s)) y (digitFil D _ γ' (oneMod2 E₁ E₂ s))) :
    IsAsymptotic (spanUniv4 W _ ![E₁, E₂]) (APF.RMA.box x y) (APF.RMA.box (digitFil D _ γ (smZMod52 E₁ E₂ s)) (digitFil D _ γ' (oneMod2 E₁ E₂ s))) := by
  obtain ⟨l₀, l₁⟩ := framesEq E₁ E₂ s
  have := spanUnivGtAdd (D := D) (coordGt2.2 hE) (isUnit41 _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ casesZero, l₁ ▸ ny⟩) hp
  rwa [span23, span23, congrFun (smMod32 E₁ E₂ s) 1] at this
/-- 改写证核对smZMod3的box变换 -/
theorem smZMod3 {δ:ℕ → ℝ → ℝ≥0} (hδ: ∀ i, IsBddWt p (δ i)) :
    (APF.RMA.box (digitFil D _ δ (smZMod52 E₁ E₂ s)) (digitFil D _ δ (oneMod2 E₁ E₂ s))) = (APF.RMA.box (digitFil D _ δ E₁) (digitFil D _ δ E₂)) := by
  have split: ∀ {L₁ L₂:MSS → ZMod (p^(n+1))}, LocU (pairV L₁ L₂) → (APF.RMA.box (digitFil D _ δ L₁) (digitFil D _ δ L₂)) =
      boxSum (Finset.range (n+1)) fun i => (APF.RMA.box (D.wtFilt (δ i) (digitAt p i ∘ L₁)) (D.wtFilt (δ i) (digitAt p i ∘ L₂))) := fun hL => by
    obtain ⟨𝒦, h⟩ := exFlatIndicator D (coordGt2.2 hL)
    exact (h.flat.span5 (fun i hi => h.indicatorE (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.indicatorE (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (smZMod50 s hE)]
  refine spanE fun i hi => ?_
  rw [zMod35 _ _ _ (Finset.mem_range.1 hi), zMod49,
    indicator7 D (zMod31 hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames
end APF.ResGeo
end
end

/- P.M27089 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
/-- 验证素数泛函的PolyCoeff -/
def CastHom (A: ∀ v, X v → Y v → Polynomial ℤ) (e:ℕ) (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ):Prop :=
  PolyCoeff (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T
/-- GNonnegNonneg含val及G -/
structure GNonnegNonneg (V:Type) [Fintype V] [DecidableEq V] where
  val: ∀ {X:V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G:ℝ
  g:Finset V → ℝ
  g_nonneg: ∀ S, 0 ≤ g S
  saBd2: ∀ S, g S ≤ G
  mono: ∀ {X Y:V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ},
    MaxH S T → S ≠ 0 → val S ≤ val T
  leAntisymmKerEq: ∀ {X Y:V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ},
    S ≠ 0 → T ≠ 0 → val (tensKron S T) ≤ val S+val T
  pow: ∀ {X:V → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ} (n:ℕ), T ≠ 0 → val (tensPow n T) = n*val T
  sum_le: ∀ {X:V → Type} {ι:Type} [∀ v, Fintype (X v)] [Fintype ι] (T:ι → (∀ v, X v) → ℚ) {s:ℝ},
    (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 → val (∑ i, T i) ≤ s+G*Real.log (Fintype.card ι)
  valPolyLe: ∀ {X Y:V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
    {A: ∀ v, X v → Y v → Polynomial ℤ} {e:ℕ}, CastHom A e S T → S ≠ 0 → val S ≤ val T
  unit: ∀ {X:V → Type} {M:Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M] [Nonempty M] {T:(∀ v, X v) → ℚ} (S:Finset V),
    T ≠ 0 → val (tensKron T (eqTens (A := M) S)) = val T+g S*Real.log (Fintype.card M)
/-- 由open构造zRange -/
def zRange {Λ:V → Type} (c: ∀ v, X v → Λ v) (T:(∀ v, X v) → ℚ) (n:ℕ) (τ: ∀ v, Λ v → ℕ)
    (z: ∀ v, Fin n → X v):ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then tensPow n T z else 0
/-- 用二重和定义gNonneg -/
def gNonneg {Λ:V → Type} [∀ v, Fintype (Λ v)] (β: ∀ v, Λ v → ℝ) (τ: ∀ v, Λ v → ℕ):ℝ := ∑ v, ∑ l, β v l*τ v l
namespace GNonnegNonneg
variable (φ:GNonnegNonneg V)
/-- 用上确界定义sSup2 -/
def sSup2 (T:(∀ v, X v) → ℚ) (wt: ∀ v, X v → ℝ):ℝ :=
  sSup {r | ∃ (n:ℕ) (τ: ∀ v, X v → ℕ), 0 < n ∧ zRange (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (zRange (fun _ a => a) T n τ)+gNonneg wt τ)/n}
end GNonnegNonneg
end APF.FlatR
end
end
