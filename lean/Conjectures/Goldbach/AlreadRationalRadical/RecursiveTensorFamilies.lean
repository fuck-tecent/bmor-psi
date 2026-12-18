import Conjectures.Goldbach.AlreadRationalRadical.ModularFiltrationPairings
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerGrowth

/-! 对张量族递归地替换标记和坐标，比较递归前后的取值界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M94000 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneIco
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 素幂滤过中有2≤p^(j+1) -/
theorem powBd21 (p j:ℕ) [Fact p.Prime]:2 ≤ p^(j+1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out:p.Prime).one_lt
/-- 将digitAt值化为n -/
private theorem zMod26 (n:ℕ):digitAt p 0 (n:ZMod (p^(j+1))) = n := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
/-- 逐点证reduceP保持加法 -/
theorem zMod4 (a b:VecPow p j):reduceP (a+b) = reduceP a+reduceP b :=
  Finsupp.ext fun i => zMod5 (a i) (b i)
/-- 证明reduceP与数乘相容 -/
theorem zMod11 (s:ZMod p) (a:VecPow p j):reduceP ((s.val:ZMod (p^(j+1))) • a) = s • reduceP a :=
  Finsupp.ext fun i => (zMod6 _ (a i)).trans (by rw [zMod26, ZMod.natCast_zmod_val]; rfl)
/-- 改写求reduceP的值 -/
theorem zEqFinsupp (i:ℕ):reduceP (bVec i:VecPow p j) = Finsupp.single i 1 := by
  rw [reduceP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p^(j+1))), zMod26, Nat.cast_one]
/-- 用外延性证ZMod线性无关 -/
theorem liZMod (g:stabPow p j):LinearIndependent (ZMod p) ![reduceP (column g 0), reduceP (column g 1)] := by
  obtain ⟨b, -, hb, -⟩ := sgE (p := p) (n := j)
  have base:LinearIndependent (ZMod p) ![(Finsupp.single 0 1:FpSpace p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, zEqFinsupp]
/-- 逐分支定义oneMod15 -/
def oneMod15:OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0:ZMod p)
  | (_:ZMod p) => OnePoint.infty
/-- 对s归纳得s≠oneMod15 s -/
theorem sNe (s:OnePoint (ZMod p)):s ≠ oneMod15 s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
/-- 对s归纳证ZMod线性无关 -/
theorem liZMod4 {d d':FpSpace p} (h:LinearIndependent (ZMod p) ![d, d']) (s:OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![oneMod9 p d d' s, oneMod9 p d d' (oneMod15 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [oneMod9, oneMod15] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
/-- 素幂滤过中oneMod9非零 -/
theorem valNeZero60 {d d':FpSpace p} (h:LinearIndependent (ZMod p) ![d, d']) (s:OnePoint (ZMod p)) :
    oneMod9 p d d' s ≠ 0 := (liZMod4 h s).ne_zero 0
/-- 要求SgOnePairAdd含line及hSmMod -/
structure SgOnePairAdd (g g':stabPow p j) (s:OnePoint (ZMod p)):Prop where
  line:evenFm (column g' 0) = oneMod (evenFm (column g 0)) (evenFm (column g 1)) s
  hSmMod:evenFm (column g' 1) = oneMod2 (evenFm (column g 0)) (evenFm (column g 1)) s
  hZMod5:reduceP (column g' 0) = oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) s
  hZMod4:reduceP (column g' 1) = oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) (oneMod15 s)
  span:Submodule.span (ZMod (p^(j+1))) (column g' '' ({0, 1}:Finset ℕ)) =
    Submodule.span (ZMod (p^(j+1))) (column g '' ({0, 1}:Finset ℕ))
/-- 分类证使column g 0与a相等 -/
private theorem exFilterOnePt {a b:VecPow p j} (h:LinearIndependent (ZMod p) ![reduceP a, reduceP b]) :
    ∃ g:stabPow p j, column g 0 = a ∧ column g 1 = b := by
  obtain ⟨g, hg⟩ := derE ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
/-- 归纳得∃g',SgOnePairAdd g g' s -/
theorem fldEqCoord (g:stabPow p j) (s:OnePoint (ZMod p)): ∃ g', SgOnePairAdd g g' s := by
  have h := liZMod g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := exFilterOnePt (a := column g 1) (b := column g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg evenFm e₀, congrArg evenFm e₁, congrArg reduceP e₀, by simp [e₁, oneMod9, oneMod15], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have grpOver:reduceP (column g 0+(s.val:ZMod (p^(j+1))) • column g 1) = reduceP (column g 0)+s • reduceP (column g 1) := by
      rw [zMod4, zMod11]
    obtain ⟨g', e₀, e₁⟩ := exFilterOnePt (grpOver ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg evenFm e₁, (congrArg reduceP e₀).trans grpOver, congrArg reduceP e₁, ?_⟩
    · rw [e₀, evenFm, fmEqSym, mulEqMvP]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b+a*s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b-a*s.val, by rw [← e]; module⟩⟩
omit [Fact p.Prime] in
/-- 把evenFm化为coordVar -/
theorem rkLeDeg (i:ℕ):evenFm (column (1:stabPow p j) i) = coordVar (p^(j+1)) (evenEmb i) := finsuppEqCoord evenEmb i
/-- 验证素幂滤过的LocU -/
theorem smRk4 (g:stabPow p j):LocU (pairV (evenFm (column g 0)) (evenFm (column g 1))) :=
  (smModGt g Fin.valEmbedding).comp (uniqueSymmApply (piFinTwoEquiv fun _ => ZMod (p^(j+1))))
/-- 推出LocU (evenFm (column g i)) -/
theorem smRk6 (g:stabPow p j) (i:ℕ):LocU (evenFm (column g i)) :=
  (iffIndep.1 (smModGt g (⟨fun _:Unit => i, fun _ _ _ => rfl⟩:Unit ↪ ℕ))).1 ()
/-- 素幂滤过中有SameLaw E E' -/
private theorem IooCarrier.monoNonneg {Γ:Type} [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E'):SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
/-- 使moveVar与evenFm相等 -/
theorem algNumsEqConj {E₁ E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E₁ E₂)) :
    ∃ σ:MixRen, moveVar σ E₁ = evenFm (column (1:stabPow p j) 0) ∧ moveVar σ E₂ = evenFm (column (1:stabPow p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (smRk4 1).1 (IooCarrier.monoNonneg hE (smRk4 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
/-- 选取σ满足DependsMod -/
private theorem exLoc {Δ:Type} {Z:MSS → Δ} (hZImpl:Loc Z): ∃ σ:MixRen, DependsMod p j (moveVar σ Z) := by
  obtain ⟨I, hI⟩ := hZImpl
  let Γ := (n:I) → Fin (CoordAlph.size (n:MAI))
  let N := Fintype.card (Γ × Fin (p^(j+1)+1))
  have hN:p^(j+1)+1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := powBd21 p j
  have:NeZero N := ⟨by omega⟩
  let e:ZMod N ≃ Γ × Fin (p^(j+1)+1) := Fintype.equivOfCardEq (ZMod.card N)
  have u:LocU (coordVar N 0) :=
    (iffIndep.1 (coordGt (q := N) (by omega) (⟨fun _:Unit => 0, fun _ _ _ => rfl⟩:Unit ↪ ℕ))).1 ()
  have u':LocU (Prod.fst ∘ e ∘ coordVar N 0) :=
    (indepIff.1 (show LocU (pairV _ (Prod.snd ∘ e ∘ coordVar N 0)) from u.comp (uniqueSymmApply e))).1
  obtain ⟨σ, hσ⟩ := conj' (smSz4 I).1 u'.1 (IooCarrier.monoNonneg (smSz4 I) u')
  refine ⟨σ, {coordIdx N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c:coordVar N 0 ω = coordVar N 0 ω' := by rw [coordVar, coordVar, h _ (by simp)]
    have:moveVar σ (smSz I) ω = moveVar σ (smSz I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [coordIdx] at this
    omega
/-- 选取σ满足moveVar -/
theorem locEqMod2 {E₁ E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E₁ E₂)) {Δ:Type} {Z:MSS → Δ}
    (hZImpl:Indep (pairV E₁ E₂) Z): ∃ σ:MixRen, moveVar σ E₁ = evenFm (column (1:stabPow p j) 0) ∧
      moveVar σ E₂ = evenFm (column (1:stabPow p j) 1) ∧ DependsMod p j (moveVar σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := exLoc (p := p) (j := j) hZImpl.2.1
  have u := smRk4 (1:stabPow p j)
  have dep:DependsOn (pairV (evenFm (column (1:stabPow p j) 0)) (evenFm (column (1:stabPow p j) 1)))
      (({coordIdx (p^(j+1)) (evenEmb 0), coordIdx (p^(j+1)) (evenEmb 1)}:Finset MAI):Set MAI) := fun ω ω' h => by
    simp only [rkLeDeg, pairV, coordVar]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indepA dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.evalEqZero hZImpl.2.1) (u.1.evalEqZero ind.2.1) fun c => by
    have law:eventProb (fun ω => moveVar τ Z ω = c.2) = eventProb fun ω => Z ω = c.2 := locE2 τ (hZImpl.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [hZImpl.2.2, ind.2.2, law, IooCarrier.monoNonneg hE u]
  have eZ:moveVar σ Z = moveVar τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
/-- 改写得radius (σ•x)=radius x -/
theorem distEqvEq (σ:MixRen) (x:W.M.F):radius (σ • x) = radius x := by rw [radius, radius, ← dist_smul σ x, valEqZero4]
/-- 对s归纳，将数乘写作lab值 -/
theorem lab5 {q y:PPF W (j+1)} (hq:Eqv q) (hy:Eqv y) {E₁ E₂:MSS → ZMod (p^(j+1))}
    (hE:LocU (pairV E₁ E₂)) (σ:MixRen) (s):σ • lab q y E₁ E₂ s = lab q y (moveVar σ E₁) (moveVar σ E₂) s := by
  obtain ⟨u, u', -⟩ := indepIff.1 (zInfty hE s).1
  rw [lab, isoWithEq, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl
variable [W.IsDense]
/-- 由rkLeDeg推得depDepends -/
theorem depDepends {x:PPF W (j+1)} (hx:Eqv x) (g:stabPow p j):(matMod evenEmb g 0).saMvP W (x (evenFm (column g 1))) := by
  have u := (indepIff.1 (smRk4 (1:stabPow p j))).2.1
  have e:x (evenFm (column g 1)) = stabRenaming _ evenEmb g • x (evenFm (column 1 1)) := by
    rw [hx _ _ u, matZModE2 evenEmb (powBd21 p j)]
    rfl
  rw [e, InrD.saMvP, matMod, inv_smul_smul]
  refine ((hx.evalEqU u).renamingZ (I := {coordIdx (p^(j+1)) (evenEmb 1)}) fun ω ω' h => ?_).exMvPEval
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (evenEmb.injective (congrArg Prod.snd e)))
  rw [rkLeDeg, coordVar, coordVar, h _ (by simp)]
/-- 由saMvP推得exMvPEval -/
theorem SmDepends.exMvPEval {y:W.M.F} (hy:SmDepends p j y) (i:ℕ):(matMod evenEmb (1:stabPow p j) i).saMvP W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [InrD.saMvP, matMod, map_one, inv_one, one_smul]
  exact hI.exMvPEval (by simp [off])
end APF.ResGeo.OneIco
end
end

/- P.M54403 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X:Type} [Fintype V] [DecidableEq V] [Fintype X]
/-- 高斯模型中函数连续 -/
private theorem contGtPoly (F:Flat) {Y:Type} [Fintype Y] (S:(Option V → Y) → ℚ) (y:V → EuPl) :
    Continuous fun q => F.val (labT S (elim20 q y)) :=
  continuousOn_univ.1 ((convexGtPoly F S y).continuousOn isOpen_univ)
/-- 清分母证lineMap属于segment -/
private theorem affSegment (o b:EuPl) {s t:ℝ} (hs:0 ≤ s) (hst:s ≤ t) (ht:0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s/t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp
/-- 用F.val控制基数 -/
theorem polyBd11 (F:Flat) {G I:Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T:(V → X) → ℚ} (h0:T ≠ 0) {u:V} {c:X → I} (hG:MatAlg G T u c)
    (y:V → EuPl) (b:EuPl) :
    F.val (labT T y)+(F.g (elim20 b y)-F.g y)*Real.log (Fintype.card I) ≤
      F.val (labT (sMul T u c) (elim20 b y)) := by
  let pt:ℝ → EuPl := AffineMap.lineMap (y u) b
  have hptAux:Continuous pt := AffineMap.lineMap_continuous
  have total := subBd6 (𝔲 := fun t => F.val (labT (sMul T u c) (elim20 (pt t) y)))
    (h := fun t => F.g (elim20 (pt t) y)*Real.log (Fintype.card I)) ((contGtPoly F _ y).comp hptAux)
    ((((contGtPoly F _ y).comp hptAux).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine polyE2 F hG h0 (affSegment _ _ (by linarith) (by linarith) (by linarith))
        (affSegment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start:F.g (elim20 (y u) y) = F.g y := F.leLogEq <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have setoidA := polyBd9 T u c F.toTensVal y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith
end APF.FlatR.IsPretransitiveSegment
end
end

/- P.M59895 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
open IsPretransitiveSegment
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
omit [∀ v, Fintype (X v)] in
/-- 对D归纳得T x=T x' -/
private theorem keyDisjointEq {T:(∀ v, X v) → ℚ} {S:Finset V}
    (hS: ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x': ∀ v, X v} (h: ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key: ∀ D:Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hvAux ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases hvAux:v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hvAux), h v hvAux]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using hvAux)]
/-- 用F.val控制基数 -/
theorem polyBd4 (F:Flat) {G I:Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ: ∀ v, G →* Equiv.Perm (X v)) (T:(∀ v, X v) → ℚ) (h0:T ≠ 0)
    (hT: ∀ g x, T (fun v => ρ v g (x v)) = T x) (S:Finset V)
    (hS: ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u:V} (hu:u ∈ S) (c: ∀ v, X v → I)
    (hc: ∀ g x, c u (ρ u g x) = g • c u x) (y:V → EuPl) (q:V) :
    F.val (labT T y)+((Vleft fun v:(insert q S:Finset V) => y v)-Vleft fun v:S => y v) *
      Real.log (Fintype.card I) ≤ F.val (labT (ratA {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have:Nonempty I := ⟨c u (x₀ u)⟩
  have:Nonempty S := ⟨⟨u, hu⟩⟩
  have:Nonempty (insert q S:Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h:V → S := fun v => if hvAux:v ∈ S then ⟨v, hvAux⟩ else ⟨u, hu⟩
  have hh: ∀ v (hvAux:v ∈ S), h v = ⟨v, hvAux⟩ := fun v hvAux => dite_eq_left hvAux
  let c':(∀ v, X v) → I := fun x => c u (x u)
  have hG:MatAlg G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := polyBd11 F (pushNeZero h0 h) hG (fun v => y v) (y q)
  have before:F.val (labT T y) ≤ F.val (labT (push h T) fun v:S => y v) := by
    refine F.valNonnegNeIffLe (X := fun _:S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine keyDisjointEq hS fun v hvAux => ?_
    rw [hh v hvAux]
    exact (Function.update_self ..).symm
  have after:F.val (labT (sMul (push h T) ⟨u, hu⟩ c') (elim20 (y q) fun v:S => y v)) ≤
      F.val (labT (ratA {u} q c T) y) := by
    have hy:(elim20 (y q) fun v:S => y v) = y ∘ fun o:Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.rkBd (RatTens.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, sMul, ratA, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (keyDisjointEq hS fun v hvAux => by rw [hh v hvAux]) rfl
  have hg:F.g (elim20 (y q) fun v:S => y v) = F.g fun v:(insert q S:Finset V) => y v :=
    F.leLogEq (by ext b; simp [Option.exists])
  rw [← F.vleftE, ← F.vleftE, ← hg]
  linarith
end APF.FlatR
end
end

/- P.M95204 -/
section
open Finset
noncomputable section
namespace APF.FlatR.SetoidHull
open Flat (Vleft)
variable {Ω P P':Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W:P → Type} {Z':P' → Type}
open Classical in
/-- 用求和定义elimPos -/
def elimPos (w:Ω → ℚ) (f: ∀ p, Ω → Z p) (z: ∀ p, Z p):ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0
/-- 按定义得ite p a b=ite q a b -/
theorem hqEq {α:Type} {p q:Prop} {_:Decidable p} {_:Decidable q} (h:p ↔ q) {a b:α} :
    ite p a b = ite q a b := if_congr h rfl rfl
open Classical in
/-- 逐项得RatTens S (elimPos w f) -/
theorem elimPos6 [∀ p, Fintype (Z p)] (w:Ω → ℚ) (f: ∀ p, Ω → Z p) (R: ∀ p, W p → Ω → Prop)
    (hR: ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S:(∀ p, W p) → ℚ}
    (hS: ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0):RatTens S (elimPos w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, applyMaps, elimPos, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key: ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp
omit [DecidableEq P] in
/-- 反证得∃x,∀p,z p=f p x -/
theorem exExNeZeroNeZeroIteEq {w:Ω → ℚ} {f: ∀ p, Ω → Z p} {z: ∀ p, Z p} (h:elimPos w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩
omit [DecidableEq P] in
/-- 化简证elimPos w f非零 -/
theorem elimPosNeZero {w:Ω → ℚ} {f: ∀ p, Ω → Z p} (hw:w ≠ 0) (hf: ∀ x x', (∀ p, f p x = f p x') → x = x') :
    elimPos w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [elimPos, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp
/-- 逐项，比较val第1参数的影响 -/
theorem polyBd34 {Q:Type} (F:TensVal Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w:Ω → ℚ)
    (f: ∀ p, Ω → Z p) (f': ∀ p, Ω → Z' p) (y:P → Q) (y':P' → Q)
    (h: ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (labT (elimPos w f') y') ≤ F.val (labT (elimPos w f) y) := by
  classical
  have h': ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π flagA hOverBd using h'
  have merge:F.val (labT (elimPos w f') (y ∘ π)) ≤ F.val (labT (elimPos w f) y) := by
    rw [← F.push']
    refine F.rkBd (elimPos6 w f (fun p (z: ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (flagA p' x x' hx)
    · refine sum_congr rfl fun x _ => hqEq ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.logBd48 (elimPos w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := exExNeZeroNeZeroIteEq hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases hOverBd p' with hc | hp
  · have hcard: #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.valEqZero35, mul_zero]
/-- 赋予Quotient s有限枚举 -/
scoped instance instQuotient (s:Setoid Ω):Fintype (Quotient s) := Fintype.ofFinite _
/-- 用对数定义smCard2 -/
def smCard2 (s:Setoid Ω):ℝ := Real.log (Nat.card (Quotient s))
/-- 由G.val构造polyPos -/
def polyPos (G:Flat) (w:Ω → ℚ) (y:P → EuPl) (κ:P → Setoid Ω):ℝ :=
  G.val (labT (elimPos w fun p => Quotient.mk (κ p)) y)
/-- 按条件分段定义setoid8 -/
def setoid8 (κ:P → Setoid Ω) (N:Finset P) (σ:Setoid Ω) (p:P):Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p
/-- 取intE为sinA (y '' S) -/
def intE (y:P → EuPl) (S:Finset P):ℝ := sinA (y '' S)
omit [Fintype Ω] in
/-- 高斯模型中有0≤smCard2 s -/
theorem smNonneg (s:Setoid Ω):0 ≤ smCard2 s := Real.log_natCast_nonneg _
/-- 转换数域得smCard2 s'≤smCard2 s -/
theorem smBd {s s':Setoid Ω} (h:s ≤ s'):smCard2 s' ≤ smCard2 s := by
  have hle:Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [smCard2, h0, Nat.cast_zero, Real.log_zero]
    exact smNonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
omit [Fintype Ω] [Fintype P] in
/-- 推出setoid8 κ N σ p=κ p⊓σ -/
theorem setoidE8 (κ:P → Setoid Ω) {N:Finset P} (σ:Setoid Ω) {p:P} (h:p ∈ N) :
    setoid8 κ N σ p = κ p ⊓ σ := ite_eq_left h
omit [Fintype Ω] [Fintype P] in
/-- 推出setoid8 κ N σ p=κ p -/
theorem setoid3 (κ:P → Setoid Ω) {N:Finset P} (σ:Setoid Ω) {p:P} (h:p ∉ N) :
    setoid8 κ N σ p = κ p := ite_eq_right h
omit [Fintype Ω] [Fintype P] in
/-- 分类得setoid8 κ N σ p≤κ p -/
theorem setoidBd3 (κ:P → Setoid Ω) (N:Finset P) (σ:Setoid Ω) (p:P):setoid8 κ N σ p ≤ κ p := by
  unfold setoid8
  split_ifs
  exacts [inf_le_left, le_rfl]
omit [Fintype Ω] [Fintype P] in
/-- 分类得s≤setoid8 κ N σ p -/
theorem sLeSetoid {κ:P → Setoid Ω} {N:Finset P} {σ s:Setoid Ω} {p:P} (h:s ≤ κ p) (h':p ∈ N → s ≤ σ) :
    s ≤ setoid8 κ N σ p := by
  unfold setoid8
  split_ifs with hp
  exacts [le_inf h (h' hp), h]
omit [Fintype Ω] [Fintype P] in
/-- 逐点得setoid8 κ ∅ σ=κ -/
theorem setoid12 (κ:P → Setoid Ω) (σ:Setoid Ω):setoid8 κ ∅ σ = κ := by
  funext p
  simp [setoid8]
omit [Fintype Ω] [Fintype P] in
/-- 逐点核对setoid8的等式 -/
theorem setoidE15 (κ:P → Setoid Ω) (N:Finset P) (q:P) (σ:Setoid Ω) :
    setoid8 κ (insert q N) σ = setoid8 (setoid8 κ N σ) {q} σ := by
  funext p
  by_cases hq:p = q <;> by_cases hN:p ∈ N <;> simp_all [setoid8]
omit [Fintype P] [DecidableEq P] in
/-- 按定义，将Vleft值化为intE y S -/
theorem vleftEqInt (y:P → EuPl) (S:Finset P):(Vleft fun v:S => y v) = intE y S := by
  rw [vleftEqRange, intE, Set.image_eq_range]
  rfl
omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
/-- 推出intE y S≤Vleft y' -/
theorem intLeVleft {y:P → EuPl} {S:Finset P} {y':P' → EuPl} (h: ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    intE y S ≤ Vleft y' :=
  vleftEqInt y S ▸ vleftBd _ _ fun p => h p p.2
omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
/-- 推出Vleft y'≤intE y S -/
theorem vleftLeInt {y:P → EuPl} {S:Finset P} {y':P' → EuPl} (h: ∀ i, ∃ p ∈ S, y p = y' i):Vleft y' ≤ intE y S :=
  vleftEqInt y S ▸ vleftBd _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩
variable (G:Flat) (w:Ω → ℚ)
/-- 改写比较polyPos的取值 -/
theorem polyImpLe [Nonempty P] {y:P → EuPl} {y':P' → EuPl} {κ:P → Setoid Ω} {κ':P' → Setoid Ω}
    (h: ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p'):polyPos G w y' κ' ≤ polyPos G w y κ := by
  refine polyBd34 G.toTensVal w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩
/-- 比较polyPos在κ'和κ处 -/
theorem inrLe [Nonempty P] (y:P → EuPl) {κ κ':P → Setoid Ω} (h: ∀ p, κ p ≤ κ' p) :
    polyPos G w y κ' ≤ polyPos G w y κ :=
  polyImpLe G w fun p => .inr ⟨p, rfl, h p⟩
/-- 按定义，把G.val化为polyPos -/
theorem polyEqSetoid [Nonempty P] [∀ p, Fintype (Z p)] (f: ∀ p, Ω → Z p) (y:P → EuPl) :
    G.val (labT (elimPos w f) y) = polyPos G w y fun p => Setoid.ker (f p) :=
  le_antisymm (polyBd34 G.toTensVal w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (polyBd34 G.toTensVal w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)
/-- 分类得polyPos G w y κ≤0 -/
theorem valNonpos9 (y:P → EuPl) {κ:P → Setoid Ω} (u:P) (h: ∀ p ≠ u, κ p = ⊤):polyPos G w y κ ≤ 0 := by
  have h1:polyPos G w y κ ≤ polyPos G w (fun _:Unit => y u) fun _ => κ u := polyImpLe G w fun p => by
    by_cases hp:p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.const _ _ fun _ _ => rfl).le
end APF.FlatR.SetoidHull
end
end

/- P.M76971 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT
variable {a b:kronT}
/-- 用和控制sSup2 -/
theorem polyNonnegBd {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (F:Flat) (o:V) {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (y:V → EuPl)
    (A: ∀ v, X v → Y v → Polynomial ℚ) (e:ℕ) (h:PolyCoeff A e S T) (h0:S ≠ 0) (hT:T ≠ 0)
    {ws: ∀ v, X v → ℝ} {wt: ∀ v, Y v → ℝ} {c:ℝ}
    (hw: ∀ (x: ∀ v, X v) (z: ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)+c) :
    (polyNonneg F.toTensVal y).sSup2 S ws ≤ (polyNonneg F.toTensVal y).sSup2 T wt+c := by
  have hsum (z: ∀ v, Y v): ∑ v, (wt v (z v)+if v = o then c else 0) = ∑ v, wt v (z v)+c := by
    simp [sum_add_distrib]
  refine (sSupBd5 F.toTensVal y A e h h0 (wt := fun v a => wt v a+if v = o then c else 0)
    fun x z hz hA => ?_).trans ((polyNonneg F.toTensVal y).sSupBd3 hT fun z _ => (hsum z).le)
  rw [hsum]
  exact hw x z hz hA
section hInl26
variable {K V V':Type} {X:V → Type} {X':V' → Type} {y:V → EuPl} {y':V' → EuPl} (S:ZRec K X X' y y')
open Classical in
/-- 按条件分段定义mvPEqEval3 -/
def mvPEqEval3 [Zero K] [One K] (x₀: ∀ v, X' v) (o:Option S.Z) (α: ∀ v, X v) (β: ∀ v, X' v):K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0
open Classical in
/-- 按条件分段定义cardBd -/
def cardBd (x₀ x': ∀ v, X' v) (o:Option S.Z) (v:V'):X' v := if some (S.p' v) = o then x' v else x₀ v
/-- 按定义，将cardBd值化为x' v -/
theorem cardBd8 (x₀ x': ∀ v, X' v) (v:V'):cardBd S x₀ x' (some (S.p' v)) v = x' v := ite_eq_left rfl
/-- 逐点，把η化为cardBd -/
theorem cardBdE4 [Zero K] [One K] {x₀: ∀ v, X' v} {ζ:Option S.Z → ∀ v, X v} {η:Option S.Z → ∀ v, X' v}
    (h: ∀ o, mvPEqEval3 S x₀ o (ζ o) (η o) ≠ 0):η = cardBd S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold cardBd
  split_ifs with hvAux
  · rw [← hvAux]
  · exact (ite_ne_right_iff.1 (h o)).1 v hvAux
/-- 分情形，把mvPEqEval3化为o.elim -/
theorem cardEqElim2 [Zero K] [One K] (x₀ x': ∀ v, X' v) (ζ:Option S.Z → ∀ v, X v) (o:Option S.Z) :
    mvPEqEval3 S x₀ o (ζ o) (cardBd S x₀ x' o) = o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  have h: ∀ v, some (S.p' v) ≠ o → cardBd S x₀ x' o v = x₀ v := fun v hvAux => ite_eq_right hvAux
  rw [mvPEqEval3, ite_eq_left h]
  rcases o with _ | z
  · rfl
  · exact S.loc z _ _ _ _ (fun v hvAux => by rw [hvAux]) fun v hvAux => by rw [← hvAux, cardBd8]
/-- 逐点，将积展开为求和 -/
theorem prodEqSum6 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z] [∀ v, Fintype (X' v)]
    (x₀: ∀ v, X' v) (ζ:Option S.Z → ∀ v, X v) (t:(∀ v, X' v) → K) :
    ∑ η:Option S.Z → ∀ v, X' v, (∏ o, mvPEqEval3 S x₀ o (ζ o) (η o))*t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x')*t x' := by
  refine (Fintype.sum_of_injective (cardBd S x₀) (fun x₁ x₂ h => funext fun v => ?_) _ _ (fun η hη => ?_)
    fun x' => ?_).symm
  · rw [← cardBd8 S x₀ x₁, h, cardBd8]
  · obtain ⟨o, ho⟩ := not_forall.1 fun h => hη ⟨_, (cardBdE4 S (ζ := ζ) h).symm⟩
    rw [prod_eq_zero (mem_univ o) (not_not.1 ho), zero_mul]
  · simp only [cardEqElim2, cardBd8, Fintype.prod_option, Option.elim, one_mul]
end hInl26
/-- 逐点证b.T非零 -/
theorem TotalTop.lamNeZero (h:a.TotalTop b) (h0:a.T ≠ 0):b.T ≠ 0 := by
  obtain ⟨S, e, hT, -⟩ := h
  intro hb
  refine h0 (funext fun x => ?_)
  simpa [hb] using (hT x e le_rfl).symm
/-- 逐项得a.zMod7 F≤b.zMod7 F -/
theorem TotalTop.zModBd (F:Flat) (h:a.TotalTop b) (h0:a.T ≠ 0):a.zMod7 F ≤ b.zMod7 F := by
  classical
  have hb := TotalTop.lamNeZero h h0
  obtain ⟨S, e, hT, hw⟩ := h
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y:Option S.Z → EuPl := fun o => o.elim 0 S.place
  have ha' := sSup4 F.toTensVal (fun v => some (S.p v)) h0 y a.wt
  have hb' := sSup4 F.toTensVal (fun v => some (S.p' v)) hb y b.wt
  rw [show (y ∘ fun v => some (S.p v)) = a.y from funext fun v => (S.hp v).symm] at ha'
  rw [show (y ∘ fun v => some (S.p' v)) = b.y from funext fun v => (S.hp' v).symm] at hb'
  have hSLeUniv {V:Type} [Fintype V] {X:V → Type} (p:V → Option S.Z) (w: ∀ v, X v → ℝ)
      (ζ:Option S.Z → ∀ v, X v): ∑ o, ∑ v with p v = o, w v (ζ o v) = ∑ v, w v (ζ (p v) v) := by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v hvAux => by rw [(mem_filter.1 hvAux).2]
  have key := polyNonnegBd F none y (mvPEqEval3 S x₀) e
    (S := push (fun v => some (S.p v)) a.T) (T := push (fun v => some (S.p' v)) b.T)
    (fun ζ i hi => by
      have := hT (fun v => ζ (some (S.p v)) v) i hi
      rw [← prodEqSum6 S x₀ ζ fun x' => Polynomial.C (b.T x')] at this
      exact this)
    (pushNeZero h0 _) (pushNeZero hb _)
    (ws := fun o α => ∑ v with some (S.p v) = o, a.wt v (α v))
    (wt := fun o β => ∑ v with some (S.p' v) = o, b.wt v (β v)) (c := b.finsuppStrictBd-a.finsuppStrictBd) fun ζ η hη hA => by
      have := hw (fun v => ζ (some (S.p v)) v) _ hη fun z => by
        have hz := hA (some z)
        rw [cardBdE4 S hA, cardEqElim2] at hz
        exact hz
      rw [hSLeUniv, hSLeUniv]
      unfold suppLeUniv at this
      linarith
  rw [ha', hb'] at key
  unfold zMod7
  linarith
/-- 由同余性得a.TotalTop b -/
theorem MatIsSymmCases.idlEqP (h:a.MatIsSymmCases b):a.TotalTop b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨{ S with
    A := fun z x x' => Polynomial.C (S.A z x x')
    loc := fun z _ _ _ _ h h' => congrArg _ (S.loc z _ _ _ _ h h') }, 0, fun x i hi => ?_,
    fun x x' hx' hA => hw x x' hx' fun z hz => hA z (by simp [hz])⟩
  obtain rfl := Nat.le_zero.1 hi
  simp only [← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero, hT x, ite_true]
/-- 对h归纳证b.T非零 -/
theorem ZXH.lamNeZero (h:a.ZXH b) (h0:a.T ≠ 0):b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ h ih => exact TotalTop.lamNeZero (MatIsSymmCases.idlEqP h) ih
/-- 对h归纳得a.zMod7 F≤b.zMod7 F -/
theorem ZXH.zModBd (F:Flat) (h:a.ZXH b) (h0:a.T ≠ 0):a.zMod7 F ≤ b.zMod7 F := by
  induction h with
  | refl => exact le_rfl
  | tail h₁ h ih => exact ih.trans (TotalTop.zModBd F (MatIsSymmCases.idlEqP h) (ZXH.lamNeZero h₁ h0))
/-- 推出a.zMod7 F≤b.zMod7 F -/
theorem MatIsSymmCases.zModBd (F:Flat) (h:a.MatIsSymmCases b) (h0:a.T ≠ 0):a.zMod7 F ≤ b.zMod7 F := TotalTop.zModBd F (MatIsSymmCases.idlEqP h) h0
/-- 高斯模型中b.T非零 -/
theorem MatIsSymmCases.lamNeZero (h:a.MatIsSymmCases b) (h0:a.T ≠ 0):b.T ≠ 0 := TotalTop.lamNeZero (MatIsSymmCases.idlEqP h) h0
/-- 反证得a.MatIsSymmCases b -/
theorem MatIsSymmCases.eqv13 (S:ZRec Prop a.X b.X a.y b.y)
    (hT: ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.suppLeUniv x ≤ b.suppLeUniv x')
    (huniq: ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) → x₁ = x₂)
    (hex: ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'):a.MatIsSymmCases b := by
  classical
  refine ⟨{ S with
    A := fun z x x' => if S.A z x x' then 1 else 0
    loc := fun z _ _ _ _ h h' => by rw [S.loc z _ _ _ _ h h'] }, fun x => ?_,
    fun x x' hx' hA => (hT x x' hx' fun z => (ite_ne_right_iff.1 (hA z)).1).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases h: ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hx', hA⟩ := h
    rw [sum_eq_single x' (fun x₂ _ hNeA => ?_) (by simp), ite_eq_left hA, (hT x x' hx' hA).1]
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    exact hNeA (huniq x _ _ h4 hx' h3 hA)
  · rw [not_not.1 fun hx => h (hex x hx)]
    exact (sum_eq_zero fun x' _ => not_not.1 fun h2 =>
      h ⟨x', (ite_ne_right_iff.1 h2).2, (ite_ne_right_iff.1 h2).1⟩).symm
/-- 逐点得a.MatIsSymmCases b -/
theorem MatIsSymmCases.locSm (h:b.V → a.V) (hy: ∀ v, b.y v = a.y (h v)) (f: ∀ v, a.X v → ℚ)
    (r: ∀ v, a.X (h v) → b.X v) (hT: ∀ z, a.T z = (∏ v, f v (z v))*b.T fun v => r v (z (h v)))
    (hw: ∀ z, a.T z ≠ 0 → a.suppLeUniv z ≤ b.suppLeUniv fun v => r v (z (h v))):a.MatIsSymmCases b := by
  classical
  have hA (x: ∀ v, a.X v) (x': ∀ v, b.X v) :
      ∏ u, (f u (x u)*if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then ∏ u, f u (x u) else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H _ v _ => congrFun H v⟩ rfl rfl
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u)*if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' h₁ h₂ => ?_⟩, fun x => ?_, fun x x' hx' hNeA => ?_⟩
  · rw [h₁ u rfl]
    congr 1
    exact if_congr (forall₂_congr fun v hvAux => by rw [h₂ v hvAux, h₁ _ hvAux]) rfl rfl
  · simp only [hA, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain ⟨rfl, h2⟩ := ite_ne_right_iff.1 (hA x x' ▸ prod_ne_zero_iff.2 fun u _ => hNeA u)
    exact hw x (hT x ▸ mul_ne_zero h2 hx')
/-- 分类得a.MatIsSymmCases b -/
theorem MatIsSymmCases.finAbove (h:b.V → a.V) (hy: ∀ v, b.y v = a.y (h v)) (p: ∀ v, a.X v → Prop)
    (r: ∀ v, a.X (h v) → b.X v) (hT: ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0: ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw: ∀ z, a.T z ≠ 0 → a.suppLeUniv z ≤ b.suppLeUniv fun v => r v (z (h v))):a.MatIsSymmCases b := by
  classical
  refine MatIsSymmCases.locSm h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hz
  · rw [one_mul, hT z hz]
  · rw [zero_mul]
    exact not_not.1 fun hx => hz (h0 z hx)
/-- 环化简，把suppLeUniv化为和 -/
theorem inl4 (a b:kronT) (z: ∀ v, (a.mul b).X v) :
    (a.mul b).suppLeUniv z = a.suppLeUniv (fun v => z (.inl v))+b.suppLeUniv fun v => z (.inr v) := by
  have:(a.mul b).suppLeUniv z = ∑ v:a.V ⊕ b.V, (a.mul b).wt v (z v)+(a.finsuppStrictBd+b.finsuppStrictBd) := rfl
  rw [this, Fintype.sum_sum_type]
  simp only [suppLeUniv, mul]
  ring
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M03774 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT
open Flat (Vleft)
variable (F:Flat) {a b:kronT}
/-- 由同余性得F.g y=Vleft y -/
theorem vleftE {V:Type} [Fintype V] [DecidableEq V] (y:V → EuPl):F.g y = Vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [TensVal.g, F.const _ _ fun u => hV.elim u, zero_div, ← vleftEqZero (V := V) 0]
    exact congrArg Vleft (Subsingleton.elim ..)
  · exact F.vleftE y
/-- 改写得a.zMod7 F=a.finsuppStrictBd -/
theorem ssElimEq (hV:IsEmpty a.V) (ha:a.T ≠ 0):a.zMod7 F = a.finsuppStrictBd := by
  rw [zMod7, show a.wt = 0 from Subsingleton.elim .., GNonnegNonneg.sSupE2 _ ha, polyNonnegEqPoly,
    F.const _ _ fun u => hV.elim u, zero_add]
/-- 高斯模型中(a.mul b).T非零 -/
theorem valNeZero20 (ha:a.T ≠ 0) (hb:b.T ≠ 0):(a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', mul_ne_zero hx hx'⟩
/-- 双向比较，把zMod7化为和 -/
theorem submatId7 (ha:a.T ≠ 0) (hb:b.T ≠ 0):(a.mul b).zMod7 F = a.zMod7 F+b.zMod7 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y:a.V ⊕ b.V → EuPl := Sum.elim a.y b.y
  have h1 := sSup11 F.toTensVal y (pushNeZero ha Sum.inl) (pushNeZero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [sSup4 _ _ ha, sSup4 _ _ hb] at h1
  let: ∀ v:a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).hFinPlaceE
  have h2:(polyNonneg F.toTensVal y).sSup2 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (polyNonneg F.toTensVal a.y).sSup2 a.T a.wt+(polyNonneg F.toTensVal b.y).sSup2 b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (polyNonneg F.toTensVal y).sSupBd2 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (valNeZero20 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (polyNonneg F.toTensVal y).sSupBd2 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (valNeZero9 (pushNeZero ha _) (pushNeZero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (polyNonneg F.toTensVal y).sSup2 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt+(a.finsuppStrictBd+b.finsuppStrictBd) = _
  rw [h2, zMod7, zMod7]
  ring
open Classical in
/-- 由V和p构造prodSubms -/
abbrev prodSubms {M:Type} [Fintype M] (Y:M → kronT):kronT where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  finsuppStrictBd := ∑ m, (Y m).finsuppStrictBd
/-- 将suppLeUniv展开为求和 -/
theorem prodEqSum {M:Type} [Fintype M] (Y:M → kronT) (z: ∀ p, (prodSubms Y).X p) :
    (prodSubms Y).suppLeUniv z = ∑ m, (Y m).suppLeUniv fun l => z ⟨m, l⟩ := by
  have:(prodSubms Y).suppLeUniv z = ∑ p:Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).finsuppStrictBd := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl
/-- 高斯模型中T非零 -/
theorem prodSubmsNeZero {M:Type} [Fintype M] {Y:M → kronT} (h: ∀ m, (Y m).T ≠ 0):(prodSubms Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩
/-- 由prodEqSum推得prodSubmsGt4 -/
theorem prodSubmsGt4 {M M':Type} [Fintype M] [Fintype M'] (e:M' ≃ M) (Y:M → kronT) :
    (prodSubms Y).MatIsSymmCases (prodSubms fun m => Y (e m)) :=
  MatIsSymmCases.finAbove (a := prodSubms Y) (b := prodSubms fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [prodEqSum, prodEqSum]
      exact (e.sum_comp fun m => (Y m).suppLeUniv fun l => z ⟨m, l⟩).ge
/-- 将zMod7展开为求和 -/
theorem prodEqSum3 {M:Type} [Fintype M] [IsEmpty M] (Y:M → kronT) (h: ∀ m, (Y m).T ≠ 0) :
    (prodSubms Y).zMod7 F = ∑ m, (Y m).zMod7 F := by
  rw [ssElimEq F (a := prodSubms Y) ⟨fun p => isEmptyElim p.1⟩ (prodSubmsNeZero h)]
  simp
/-- 由le_antisymm推得prodSubmsId4 -/
theorem prodSubmsId4 {M:Type} [Fintype M] (Y:Option M → kronT) (h: ∀ m, (Y m).T ≠ 0) :
    (prodSubms Y).zMod7 F = ((Y none).mul (prodSubms fun m => Y (some m))).zMod7 F := by
  refine le_antisymm (MatIsSymmCases.zModBd F ?_ (prodSubmsNeZero h)) (MatIsSymmCases.zModBd F ?_ (valNeZero20 (h _) (prodSubmsNeZero fun _ => h _)))
  · refine MatIsSymmCases.finAbove (a := prodSubms Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((prodEqSum Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inl4 ..).trans (congrArg _ (prodEqSum ..))).le
  · refine MatIsSymmCases.finAbove (b := prodSubms Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((prodEqSum ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inl4 ..).trans (congrArg _ (prodEqSum ..))).ge
/-- 将zMod7展开为求和 -/
theorem prodEqSum2 {M:Type} [Fintype M] (Y:M → kronT) (h: ∀ m, (Y m).T ≠ 0):(prodSubms Y).zMod7 F = ∑ m, (Y m).zMod7 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y:M → kronT, (∀ m, (Y m).T ≠ 0) → (prodSubms Y).zMod7 F = ∑ m, (Y m).zMod7 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let:Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (MatIsSymmCases.zModBd F (prodSubmsGt4 e Y) (prodSubmsNeZero h)) ?_
    have := MatIsSymmCases.zModBd F (prodSubmsGt4 e.symm fun m => Y (e m)) (prodSubmsNeZero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact prodEqSum3 F Y h
  · rw [prodSubmsId4 F Y h, submatId7 F (h _) (prodSubmsNeZero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]
/-- 用积定义pow -/
abbrev pow (a:kronT) (n:ℕ):kronT where
  V := a.V
  X v := Fin n → a.X v
  T := tensPow n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  finsuppStrictBd := n*a.finsuppStrictBd
/-- 推出(pow a n).zMod7 F=n*a.zMod7 F -/
theorem mul327 (ha:a.T ≠ 0) (n:ℕ):(pow a n).zMod7 F = n*a.zMod7 F := by
  rw [zMod7, zMod7, mul_add, ← GNonnegNonneg.sSupE3 _ ha]
/-- 将suppLeUniv展开为求和 -/
theorem sum138 (a:kronT) (n:ℕ) (z: ∀ v, (pow a n).X v):(pow a n).suppLeUniv z = ∑ i, a.suppLeUniv fun v => z v i := by
  have:(pow a n).suppLeUniv z = ∑ v:a.V, ∑ i, a.wt v (z v i)+n*a.finsuppStrictBd := rfl
  rw [this, sum_comm]
  simp [suppLeUniv, sum_add_distrib]
open Classical in
/-- 定义lab -/
abbrev lab (a:kronT) (u:a.V) {M:Type} (c:a.X u → M) (n:ℕ) (k:M → ℕ):kronT :=
  { pow a n with T := fun z => if logLeRk c (z u) = k then tensPow n a.T z else 0 }
/-- 化简证线性组合得a.zMod7 F≤s -/
theorem sBd14 (ha:a.T ≠ 0) (u:a.V) {M:Type} (c:a.X u → M) {s:ℝ}
    (h: ∀ n k, (lab a u c n k).T ≠ 0 → (lab a u c n k).zMod7 F ≤ n*s):a.zMod7 F ≤ s := by
  classical
  rw [zMod7, ← le_sub_iff_add_le]
  refine GNonnegNonneg.sBd5 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z: ∀ v, Fin n → a.X v) (hz: ∀ v, logLeRk (fun a => a) (z v) = τ v) :
      zRange (fun _ a => a) a.T n τ z = (lab a u c n (logLeRk c (z₀ u))).T z :=
    (iteEqLeftEq _ _ hz).trans
      (ite_eq_left (keySumEq c ((hz u).trans (finEquivEq hz₀ u).symm))).symm
  have h0:(lab a u c n (logLeRk c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (finEquivEq hz₀) ▸ hz₀⟩
  have h1 := (polyNonneg F.toTensVal a.y).addLeMul3 (n := 1) (T := (lab a u c n (logLeRk c (z₀ u))).T)
    (wt := (pow a n).wt) (w := gNonneg a.wt τ) (fun _ x _ => x) (fun v x => logLeRk (fun a => a) x = τ v)
    (fun z hz => by simp [tensPow, hT z hz]) (fun _ => valEqZero70 _ _)
    (fun z hz => by simp [sum38 a.wt hz]) hp
  have h2:(polyNonneg F.toTensVal a.y).sSup2 (lab a u c n (logLeRk c (z₀ u))).T (pow a n).wt+n*a.finsuppStrictBd ≤ n*s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M00772 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT SumNeZeroIff
open Flat (Vleft)
/-- 逐项时用sSup2控制基数 -/
theorem vleftBd8 {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F:Flat)
    {Γ I:Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ: ∀ v, Γ →* Equiv.Perm (X v)) {T:(∀ v, X v) → ℚ} (h0:T ≠ 0)
    (hT: ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt: ∀ v, X v → ℝ} (hw: ∀ v g x, wt v (ρ v g x) = wt v x)
    (S:Finset V) (hS: ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS': ∀ v ∉ S, ∀ a, wt v a = 0)
    {u:V} (hu:u ∈ S) (c: ∀ v, X v → I) (hc: ∀ g x, c u (ρ u g x) = g • c u x) (y:V → EuPl) (q:V) :
    (polyNonneg F.toTensVal y).sSup2 T wt+((Vleft fun v:(insert q S:Finset V) => y v)-Vleft fun v:S => y v) *
      Real.log (Fintype.card I) ≤ (polyNonneg F.toTensVal y).sSup2 (ratA {u} q c T) fun v a => wt v a.1 := by
  have honeA {Y:V → Type} {J:Type} (R:(∀ v, Y v) → ℚ) (d: ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u}:Finset V), ∀ v' ∈ ({u}:Finset V), d v (x v) = d v' (x v') := by
    intro x _ v hvAux v' hv'
    rw [mem_singleton.1 hvAux, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine GNonnegNonneg.sSupLeB _ h0 _ fun n τ hτ => ?_
  set b:V → ℝ := fun v => ∑ a, wt v a*τ v a
  have hres:RatTens (zRange (fun _ a => a) T n τ) (evRange T wt n b) := by
    refine prodOneMul (fun v a => IteNeRightIff a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (valNeZero40 hz).1
    rw [unfoldGt, ite_eq_left hz, evRange, ite_eq_left fun v => (hz v).suppEqHt (wt v)]
  have hCutEqMin := hres.lamNeZero hτ
  have:MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v:V):(Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v:V) (a:Fin n → X v) (i:Fin n):I := c v (a i)
  have h1 := polyBd4 F ρ' (evRange T wt n b) hCutEqMin (fun g x => by simp [evRange, tensPow, ρ', hT, hw]) S
    (fun v hvAux x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (polyNonneg F.toTensVal y).addLeSup2 ((sumEqUniv (singleton_nonempty u) (honeA T c) q).lamNeZero h0)
      (fun v a => wt v a.1)
      ((sumEqUniv (c := c') (singleton_nonempty u) (honeA _ c') q).lamNeZero hCutEqMin)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [prodZeroIffGt]
        simp only [ratA, evRange, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.rkBd hres y
    have h4:gNonneg wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [polyNonnegEqPoly] at h2 ⊢
    linarith
  · have hwt (v':V): ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h:v' = v
      · subst h
        simp only [hS' v' hvAux]
      · rw [Function.update_of_ne h]
    have hAevalEqPow (i:Fin n):T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v hvAux (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w:Fin n → X v') => w i) x v a v')
    simp only [evRange, tensPow, hwt, hAevalEqPow]
variable (F:Flat) (a:kronT) {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀:a.V) (c:a.X v₀ → M)
  (q:Q → EuPl)
open Classical in
/-- 按条件分段定义inrInl37 -/
def inrInl37 (D:Finset Q) (z: ∀ v, (a.recGt v₀ c q).X v):ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
/-- 取disjSumA为S.disjSum D -/
def disjSumA (S:Finset a.V) (D:Finset Q):Finset (a.recGt v₀ c q).V := S.disjSum D
/-- 将suppLeUniv写作a.suppLeUniv值 -/
theorem inl6 (z: ∀ v, (a.recGt v₀ c q).X v):(a.recGt v₀ c q).suppLeUniv z = a.suppLeUniv fun v => z (.inl v) := by
  have:(a.recGt v₀ c q).suppLeUniv z = ∑ v:a.V ⊕ Q, (a.recGt v₀ c q).wt v (z v)+a.finsuppStrictBd := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.finsuppStrictBd) ((congrArg _ sum_const_zero).trans (add_zero _))
/-- 按定义，把inrInl37化为T -/
theorem inrInl4:inrInl37 a v₀ c q univ = (a.recGt v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl
open Classical in
/-- 按定义求inrInl37的值 -/
theorem inrInlEqInr2 (D:Finset Q) (p:Q) (z: ∀ v, (a.recGt v₀ c q).X v):inrInl37 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then inrInl37 a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)
/-- disjSumA与插入集换序 -/
theorem disjEqInsert (S:Finset a.V) (D:Finset Q) (p:Q) :
    disjSumA a v₀ c q S (insert p D) = insert (.inr p) (disjSumA a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)
/-- 反证核对Vleft的等式 -/
theorem vleft7 (S:Finset a.V) :
    (Vleft fun v:disjSumA a v₀ c q S ∅ => (a.recGt v₀ c q).y v) = Vleft fun v:S => a.y v := by
  refine vleft2 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvAux⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 hvAux⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 hvAux) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
/-- 双向比较核对Vleft的等式 -/
theorem vleft10 (S:Finset a.V) :
    (Vleft fun v:disjSumA a v₀ c q S univ => (a.recGt v₀ c q).y v) = Vleft (Sum.elim (fun v:S => a.y v) q) := by
  refine vleft2 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvAux⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 hvAux⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩
/-- 用congrArg₂推出a.MatIsSymmCases -/
theorem inrInl38 (D:Finset Q) (m₀: ∀ p ∉ D, M) :
    a.MatIsSymmCases ((a.recGt v₀ c q).evalIffShift (inrInl37 a v₀ c q D)) := by
  classical
  refine MatIsSymmCases.eqv13 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp:p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m:M => ∀ hp:p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl:(fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (inl6 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp:p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp:p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp
/-- 高斯模型中inrInl37非零 -/
theorem inrInlNeZero (h0:a.T ≠ 0) (D:Finset Q):inrInl37 a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  MatIsSymmCases.lamNeZero (inrInl38 a v₀ c q D fun _ _ => c (x v₀)) h0
/-- 反证验证a.MatIsSymmCases -/
theorem inrInlUniv:a.MatIsSymmCases (a.recGt v₀ c q) := by
  have := inrInl38 a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [inrInl4] at this
/-- 按定义证明inrInl54 -/
theorem inrInl54:((a.recGt v₀ c q).evalIffShift (inrInl37 a v₀ c q ∅)).MatIsSymmCases a :=
  MatIsSymmCases.finAbove (a := (a.recGt v₀ c q).evalIffShift (inrInl37 a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (inl6 a v₀ c q z).le
/-- 用zMod7定义inrInl39 -/
def inrInl39 (D:Finset Q):ℝ := ((a.recGt v₀ c q).evalIffShift (inrInl37 a v₀ c q D)).zMod7 F
/-- 将inrInl39值化为a.zMod7 F -/
theorem inrInl3 (h0:a.T ≠ 0):inrInl39 F a v₀ c q ∅ = a.zMod7 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (MatIsSymmCases.zModBd F (inrInl54 a v₀ c q) (inrInlNeZero a v₀ c q h0 ∅))
    (MatIsSymmCases.zModBd F (inrInl38 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)
/-- 按定义，把inrInl39化为zMod7 -/
theorem inrInl2:inrInl39 F a v₀ c q univ = (a.recGt v₀ c q).zMod7 F := by
  rw [inrInl39, inrInl4]
  rfl
variable (c: ∀ v, a.X v → M)
/-- 由Sum.rec构造famBox2 -/
def famBox2: ∀ v, (a.recGt v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m
/-- 分类时用基数控制inrInl39 -/
theorem inrInlBd11 (h0:a.T ≠ 0) (S:Finset a.V) (hc: ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀:v₀ ∈ S) (D:Finset Q) (p:Q):inrInl39 F a v₀ (c v₀) q (insert p D) ≤ inrInl39 F a v₀ (c v₀) q D +
      ((Vleft fun v:disjSumA a v₀ (c v₀) q S (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
        Vleft fun v:disjSumA a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v)*Real.log (Fintype.card M) := by
  classical
  have hv₀:Sum.inl v₀ ∈ disjSumA a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have hlab (z) (hz:inrInl37 a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ disjSumA a v₀ (c v₀) q S D, famBox2 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := sSupBd6 F.toTensVal (inrInlNeZero a v₀ (c v₀) q h0 D) (a.recGt v₀ (c v₀) q).y (a.recGt v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (famBox2 a v₀ q c) (fun z hz u hu v hvAux => (hlab z hz u hu).trans (hlab z hz v hvAux).symm) (.inr p)
  have h2 := (polyNonneg F.toTensVal (a.recGt v₀ (c v₀) q).y).sSupBd2
    (T := ratA (disjSumA a v₀ (c v₀) q S D) (.inr p) (famBox2 a v₀ q c) (inrInl37 a v₀ (c v₀) q D))
    (fun v x => (x, famBox2 a v₀ q c v x)) (fun z => ?_) (inrInlNeZero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.recGt v₀ (c v₀) q).wt) (wt := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [vleftE, vleftE, ← disjEqInsert] at h1
    exact (add_le_add_left (h2.trans h1) a.finsuppStrictBd).trans_eq (add_right_comm ..)
  · rw [inrInlEqInr2]
    by_cases hz:inrInl37 a v₀ (c v₀) q D z = 0
    · simp only [ratA, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (hlab z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl
/-- 用基数控制zMod7 -/
theorem vleftBd5 (h0:a.T ≠ 0) (S:Finset a.V) (hc: ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀:v₀ ∈ S):(a.recGt v₀ (c v₀) q).zMod7 F ≤ a.zMod7 F +
      (Vleft (Sum.elim (fun v:S => a.y v) q)-Vleft fun v:S => a.y v)*Real.log (Fintype.card M) := by
  have key (D:Finset Q):inrInl39 F a v₀ (c v₀) q D ≤ a.zMod7 F +
      ((Vleft fun v:disjSumA a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v)-Vleft fun v:S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [inrInl3 F a v₀ _ q h0, vleft7, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [inrInlBd11 F a v₀ q c h0 S hc h₀ D p]
  simpa only [inrInl2, vleft10] using key univ
section
variable {Γ:Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ: ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0:a.T ≠ 0) (hT: ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw: ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc: ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc
/-- 反证时用inrInl39控制基数 -/
theorem inrInlBd7 (D:Finset Q) {p:Q} (hp:p ∉ D):inrInl39 F a v₀ (c v₀) q D +
    ((Vleft fun v:disjSumA a v₀ (c v₀) q univ (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
      Vleft fun v:disjSumA a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v)*Real.log (Fintype.card M) ≤
    inrInl39 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff: ∀ v ∉ disjSumA a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) hvAux
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) hvAux
    · exact ⟨v, fun h => hvAux (inr_mem_disjSum.2 h), rfl⟩
  have hD := inrInlNeZero a v₀ (c v₀) q h0 D
  let ρ': ∀ v, Γ →* Equiv.Perm ((a.recGt v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := vleftBd8 F ρ' hD (fun g z => ?_) (wt := (a.recGt v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (disjSumA a v₀ (c v₀) q univ D) (fun v hvAux z m => ?_) (fun v hvAux m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (famBox2 a v₀ q c) hc (a.recGt v₀ (c v₀) q).y (.inr p)
  · have h2 := (polyNonneg F.toTensVal (a.recGt v₀ (c v₀) q).y).sSupBd2 (X := fun v => (a.recGt v₀ (c v₀) q).X v × M)
      (S := ratA {.inl v₀} (.inr p) (famBox2 a v₀ q c) (inrInl37 a v₀ (c v₀) q D))
      (T := inrInl37 a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((sumEqUniv (singleton_nonempty _) (fun x _ v hvAux v' hv' => by
        rw [mem_singleton.1 hvAux, mem_singleton.1 hv']) _).lamNeZero hD)
      (ws := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) (wt := (a.recGt v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← disjEqInsert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.finsuppStrictBd)
    · rw [inrInlEqInr2]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v hvAux
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v hvAux
    rfl
/-- 用zMod7控制基数 -/
theorem vleftBd6:a.zMod7 F+(Vleft (Sum.elim a.y q)-Vleft a.y)*Real.log (Fintype.card M) ≤
    (a.recGt v₀ (c v₀) q).zMod7 F := by
  have e₀:(Vleft fun v:(univ:Finset a.V) => a.y v) = Vleft a.y :=
    vleft2 _ _ (by ext; simp)
  have e₁:Vleft (Sum.elim (fun v:(univ:Finset a.V) => a.y v) q) = Vleft (Sum.elim a.y q) :=
    vleft2 _ _ (by ext; simp)
  have key (D:Finset Q):a.zMod7 F +
      ((Vleft fun v:disjSumA a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v)-Vleft a.y) *
        Real.log (Fintype.card M) ≤ inrInl39 F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [inrInl3 F a v₀ _ q h0, vleft7, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [inrInlBd7 F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [inrInl2, vleft10, e₁] using key univ
end
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M32705 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT
section recA
variable {ι:Type} {L:ι → Type} {X: ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i:ι} {T:(∀ l, X i l) → ℚ} {z: ∀ p:Σ i, L i, Option (X p.1 p.2)}
/-- 逐点得recA i T z=T x -/
theorem arAct21 {x: ∀ l, X i l} (h0: ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (h: ∀ l, z ⟨i, l⟩ = some (x l)) :
    recA i T z = T x := by
  rw [recA, ite_eq_left h0, sum_eq_single x (fun x' _ hx' => ite_eq_right fun h' => hx' ?_) (by simp),
    ite_eq_left h]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (h l))
/-- 反证得z p≠none↔i=p.1 -/
theorem iffNeRightIffNeZeroSumNe (h:recA i T z ≠ 0) (p:Σ i, L i):z p ≠ none ↔ i = p.1 := by
  classical
  obtain ⟨h0, h1⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => by_contra fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  rw [(ite_ne_right_iff.1 hx).1 l]
  exact Option.some_ne_none _
end recA
section compress
variable {A:Type} {n k:ℕ}
/-- 定义OrderFin -/
def OrderFin (P:Finset (Fin n)) (h: #P = k) (η:Fin n → Option A) (ξ:Fin k → A):Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)
variable {P:Finset (Fin n)} {h: #P = k} {η η':Fin n → Option A} {ξ finIdx:Fin k → A}
/-- 推出∃j,P.orderEmbOfFin h j=i -/
theorem orderEqI (h: #P = k) {i:Fin n} (hi:i ∈ P): ∃ j, P.orderEmbOfFin h j = i :=
  (P.range_orderEmbOfFin h).ge hi
/-- 反证得η i≠none↔i∈P -/
theorem OrderFin.iffNeNone (hc:OrderFin P h η ξ) (i:Fin n):η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => by_contra fun hP => hi (hc.1 i hP), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := orderEqI h hi
  rw [hc.2]
  exact Option.some_ne_none _
/-- 逐点得η=η' -/
theorem OrderFin.hcEq2 (hc:OrderFin P h η ξ) (hc':OrderFin P h η' ξ):η = η' := by
  funext i
  by_cases hi:i ∈ P
  · obtain ⟨j, rfl⟩ := orderEqI h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]
/-- 逐点得ξ=finIdx -/
theorem OrderFin.someHcEq (hc:OrderFin P h η ξ) (hc':OrderFin P h η finIdx):ξ = finIdx :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))
/-- 选取η使OrderFin P h η ξ -/
theorem exExtendFin (h: #P = k) (ξ:Fin k → A): ∃ η, OrderFin P h η ξ :=
  ⟨Function.extend (P.orderEmbOfFin h) (fun j => some (ξ j)) fun _ => none,
    fun _ hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ P.orderEmbOfFin_mem h j),
    (P.orderEmbOfFin h).injective.extend_apply _ _⟩
/-- 选取ξ使OrderFin P h η ξ -/
theorem exNeIffFin (h: #P = k) (hη: ∀ i, η i ≠ none ↔ i ∈ P): ∃ ξ, OrderFin P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.1 ((hη _).2 (P.orderEmbOfFin_mem h j))
  exact ⟨ξ, fun i hi => not_not.1 fun h' => hi ((hη i).1 h'), hξ⟩
/-- 由prod_map推得prodEmb -/
theorem prodEmb {R:Type} [CommMonoid R] (h: #P = k) (g:Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← P.map_orderEmbOfFin_univ h]
  exact prod_map ..
/-- 由sum_map推得sum_orderEmb -/
theorem sum_orderEmb {R:Type} [AddCommMonoid R] (h: #P = k) (g:Fin n → R) :
    ∑ i ∈ P, g i = ∑ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← P.map_orderEmbOfFin_univ h]
  exact sum_map ..
/-- 由sum_subset推得suppEqHt -/
theorem OrderFin.suppEqHt (hc:OrderFin P h η ξ) (w:A → ℝ): ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hc.1 i hi, Option.elim_none], sum_orderEmb h]
  exact sum_congr rfl fun j _ => by rw [hc.2, Option.elim_some]
end compress
variable {M:Type} [Fintype M] {n:ℕ} (Y:M → kronT)
open Classical in
/-- 用条件集定义rHBd -/
def rHBd (ω:Fin n → M) (m:M):Finset (Fin n) := {i | ω i = m}
omit [Fintype M] in
/-- 化简得i∈rHBd ω m↔ω i=m -/
theorem iffFin {ω:Fin n → M} {m:M} {i:Fin n}:i ∈ rHBd ω m ↔ ω i = m := by simp [rHBd]
variable {ω:Fin n → M} {k:M → ℕ} (h: ∀ m, #(rHBd ω m) = k m)
  {η: ∀ p:Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)} {ξ: ∀ p:Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc: ∀ p, OrderFin (rHBd ω p.1) (h p.1) (η p) (ξ p))
include hc
/-- 逐项，把连乘化为T -/
theorem prodFiberwise: ∏ i, recA (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (prodSubms fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  refine (prodEmb (h m) _).trans (prod_congr rfl fun j _ => ?_)
  have hj:ω ((rHBd ω m).orderEmbOfFin (h m) j) = m := iffFin.1 (orderEmbOfFin_mem ..)
  rw [hj]
  exact arAct21 (fun m' l hm' => (hc ⟨m', l⟩).1 _ fun hi => hm' ((iffFin.1 hi).symm.trans hj))
    fun l => (hc ⟨m, l⟩).2 j
/-- 逐项，把和式化为suppLeUniv -/
theorem elimEqProdSubms: ∑ i, ((Y (ω i)).finsuppStrictBd + ∑ p:Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (prodSubms fun m => pow (Y m) (k m)).suppLeUniv ξ := by
  rw [sum_add_distrib, sum_comm, sum28 (fun m => m) ω fun m => (Y m).finsuppStrictBd, add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun p _ => (hc p).suppEqHt _)
    (sum_congr rfl fun m _ => (mul_comm ..).trans (congrArg (fun r:ℕ => r*(Y m).finsuppStrictBd) (h m)))
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M81776 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT
open Flat (Vleft)
variable (F:Flat) (a:kronT) {M:Type} (v₀:a.V) (c:a.X v₀ → M)
open Classical in
/-- 验证高斯模型的logLeRk -/
theorem iteNeRightIffNe {a:kronT} {v₀:a.V} {c:a.X v₀ → M} {n:ℕ} {k:M → ℕ} {z: ∀ v, Fin n → a.X v}
    (hz:(lab a v₀ c n k).T z ≠ 0):logLeRk c (z v₀) = k ∧ tensPow n a.T z ≠ 0 := ite_ne_right_iff.1 hz
/-- 由finAbove推得lab3 -/
theorem lab3 (n:ℕ) (k:M → ℕ):(lab a v₀ c n k).MatIsSymmCases (pow a n) := by
  refine MatIsSymmCases.finAbove (a := lab a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h:v = v₀, logLeRk c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (iteNeRightIffNe hz).1
/-- 用n*a.zMod7 F控制zMod7 -/
theorem labLeMod (ha:a.T ≠ 0) {n:ℕ} {k:M → ℕ} (h:(lab a v₀ c n k).T ≠ 0) :
    (lab a v₀ c n k).zMod7 F ≤ n*a.zMod7 F :=
  (MatIsSymmCases.zModBd F (lab3 a v₀ c n k) h).trans_eq (mul327 F ha n)
/-- 按定义，把suppLeUniv化为和 -/
theorem add138 (g:a.X v₀ → ℝ) (x: ∀ v, a.X v):(a.rec3 v₀ g).suppLeUniv x = a.suppLeUniv x+g (x v₀) := by
  have:(a.rec3 v₀ g).suppLeUniv x = ∑ v, (a.wt v (x v)+if h:v = v₀ then g (h ▸ x v) else 0)+a.finsuppStrictBd := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), suppLeUniv, add_right_comm]
variable [Fintype M]
/-- 双向比较，把zMod7化为和 -/
theorem lab16 (g:M → ℝ) {n:ℕ} {k:M → ℕ} (h:(lab a v₀ c n k).T ≠ 0) :
    (lab (a.rec3 v₀ fun x => g (c x)) v₀ c n k).zMod7 F = (lab a v₀ c n k).zMod7 F + ∑ m, k m*g m := by
  classical
  have coeff52 (z: ∀ v, Fin n → a.X v) (hz:(lab a v₀ c n k).T z ≠ 0) :
      (pow (a.rec3 v₀ fun x => g (c x)) n).suppLeUniv z = (pow a n).suppLeUniv z + ∑ m, k m*g m := by
    refine (sum138 ..).trans <| (sum_congr rfl fun i _ => add138 a v₀ _ _).trans ?_
    rw [sum_add_distrib, sum138, sum28 c (z v₀) g, (iteNeRightIffNe hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1:(lab (a.rec3 v₀ fun x => g (c x)) v₀ c n k).MatIsSymmCases ((lab a v₀ c n k).up (∑ m, k m*g m)) :=
    MatIsSymmCases.finAbove (a := lab (a.rec3 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeff52 z hz).trans (add_assoc ..)).le
  have h2:((lab a v₀ c n k).up (∑ m, k m*g m)).MatIsSymmCases (lab (a.rec3 v₀ fun x => g (c x)) v₀ c n k) :=
    MatIsSymmCases.finAbove (b := lab (a.rec3 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeff52 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (MatIsSymmCases.zModBd F h1 h) (MatIsSymmCases.zModBd F h2 h)).trans (add_assoc ..).symm
variable (Y:M → kronT)
/-- 把suppLeUniv化为和 -/
theorem inl14 (z: ∀ v, (a.recInl2 v₀ c Y).X v):(a.recInl2 v₀ c Y).suppLeUniv z = a.suppLeUniv (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).finsuppStrictBd + ∑ p:Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have:(a.recInl2 v₀ c Y).suppLeUniv z = ∑ v:a.V ⊕ Σ m, (Y m).V, (a.recInl2 v₀ c Y).wt v (z v)+a.finsuppStrictBd := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (add138 a v₀ (fun x => (Y (c x)).finsuppStrictBd) fun v => z (.inl v))
variable {a v₀ c Y} {n:ℕ} {k:M → ℕ} {z: ∀ v, Fin n → (a.recInl2 v₀ c Y).X v}
/-- 用i刻画rHBd -/
theorem pattern (hz:(lab (a.recInl2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(rHBd (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p:Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ rHBd (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := iteNeRightIffNe hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [iffFin]
  exact iffNeRightIffNeZeroSumNe (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p
variable (h: ∀ m, #(rHBd (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ: ∀ p:Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc: ∀ p, OrderFin (rHBd (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc
/-- 逐点，把T化为积 -/
theorem lab14:(lab (a.recInl2 v₀ c Y) (.inl v₀) c n k).T z =
    (lab a v₀ c n k).T (fun v => z (.inl v))*(prodSubms fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prodFiberwise Y h hc)))
  exact (ite_eq_left (funext h)).symm
/-- 逐项，把suppLeUniv化为和 -/
theorem lab23:(lab (a.recInl2 v₀ c Y) (.inl v₀) c n k).suppLeUniv z =
    (lab a v₀ c n k).suppLeUniv (fun v => z (.inl v))+(prodSubms fun m => pow (Y m) (k m)).suppLeUniv ξ := by
  refine (sum138 (a.recInl2 v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => inl14 a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum138 a n _).symm (elimEqProdSubms Y h hc))
omit hc
variable (a v₀ c Y n k)
/-- 由eqv13推得labGt6 -/
theorem labGt6 :
    ((lab a v₀ c n k).mul (prodSubms fun m => pow (Y m) (k m))).MatIsSymmCases (lab (a.recInl2 v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z: ∀ v, Fin n → (a.recInl2 v₀ c Y).X v} (hz:(lab (a.recInl2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p:Σ m, (Y m).V} {ξ} (hξ: ∃ P h, OrderFin P h (z (.inr p)) ξ) :
      OrderFin (rHBd (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl:P = rHBd (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.iffNeNone i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine MatIsSymmCases.eqv13 ⟨(a.recInl2 v₀ c Y).V, (a.recInl2 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, OrderFin P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, OrderFin P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx:(fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((lab14 _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((lab23 _ hc).trans <| Eq.symm <| (inl4 ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e:z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.hcEq2 h2
  · have h: ∀ m, #(rHBd (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (iteNeRightIffNe (left_ne_zero_of_mul hx)).1
    choose η hη using fun p:Σ m, (Y m).V => exExtendFin (h p.1) (x (.inr p))
    let z: ∀ v, Fin n → (a.recInl2 v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (lab14 (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩
open Classical in
/-- 由a.recGt构造recGt6 -/
def recGt6:kronT := a.recGt v₀ c fun p:Σ m, (Y m).V => (Y p.1).y p.2
variable {a v₀ c Y n k} in
/-- 核对x (.inr p)与函数相等 -/
theorem inrEqInl3 {x: ∀ v, Fin n → (recGt6 a v₀ c Y).X v}
    (hx:(lab (recGt6 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p:Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (iteNeRightIffNe hx).2 i (mem_univ i))).1 p
variable {a v₀ c Y n k} in
/-- 按定义证明lab17 -/
theorem lab17 {x: ∀ v, Fin n → (recGt6 a v₀ c Y).X v}
    (hx: ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (lab (recGt6 a v₀ c Y) (.inl v₀) c n k).T x = (lab a v₀ c n k).T fun v => x (.inl v) := by
  have h:tensPow n (recGt6 a v₀ c Y).T x = tensPow n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl
/-- 按定义证明lab15 -/
theorem lab15 (x: ∀ v, Fin n → (recGt6 a v₀ c Y).X v) :
    (lab (recGt6 a v₀ c Y) (.inl v₀) c n k).suppLeUniv x = (lab a v₀ c n k).suppLeUniv fun v => x (.inl v) := by
  classical
  exact (sum138 _ n x).trans ((sum_congr rfl fun i _ => inl6 ..).trans (sum138 a n _).symm)
/-- 由eqv13推得labGt7 -/
theorem labGt7:(lab (a.recInl2 v₀ c Y) (.inl v₀) c n k).MatIsSymmCases
    ((lab (recGt6 a v₀ c Y) (.inl v₀) c n k).mul (prodSubms fun m => pow (Y m) (k m))) := by
  have key {z: ∀ v, Fin n → (a.recInl2 v₀ c Y).X v} {x: ∀ v, Fin n → (recGt6 a v₀ c Y).X v}
      (hx:(lab (recGt6 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e:x (.inl v₀) = z (.inl v₀))
      {p:Σ m, (Y m).V} {ξ:Fin (k p.1) → (Y p.1).X p.2} (hξ: ∃ h, OrderFin (rHBd (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, OrderFin (rHBd (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [inrEqInl3 hx, e] at hξ
  refine MatIsSymmCases.eqv13 ⟨(a.recInl2 v₀ c Y).V, (a.recInl2 v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, OrderFin (rHBd (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, OrderFin (rHBd (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, OrderFin (rHBd μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e:(fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h: ∀ m, #(rHBd (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (logLeRk c) (hA (.inl v₀))).symm.trans (iteNeRightIffNe h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(lab14 h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (lab17 (inrEqInl3 h0)).trans (congrArg _ e),
      ((lab23 h hc).trans <| Eq.symm <| (inl4 ..).trans <| congrArg (· + _) <|
        (lab15 ..).trans (congrArg _ e)).le⟩
  · have e (v:a.V):x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (inrEqInl3 (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (inrEqInl3 (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.someHcEq
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p:Σ m, (Y m).V => exNeIffFin (h p.1) (hp p)
    let x: ∀ v, Fin n → (recGt6 a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((lab14 h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (lab17 (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩
variable {a Y} (ha:a.T ≠ 0) (hY: ∀ m, (Y m).T ≠ 0)
include hY
/-- 高斯模型中T非零 -/
theorem prodNeZero2:(prodSubms fun m => pow (Y m) (k m)).T ≠ 0 := prodSubmsNeZero fun m => valNeZero8 (hY m) _
/-- 逐项，将zMod7展开为求和 -/
theorem prodEqMod:(prodSubms fun m => pow (Y m) (k m)).zMod7 F = ∑ m, k m*(Y m).zMod7 F :=
  (prodEqSum2 F _ fun m => valNeZero8 (hY m) _).trans (sum_congr rfl fun m _ => mul327 F (hY m) _)
include ha
/-- 按定义证T非零 -/
theorem valNeZero149:(a.recInl2 v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    mul_ne_zero hx ?_⟩
  exact (arAct21 (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)
/-- 改写估计zMod7的上界 -/
theorem zModBd14:(a.rec3 v₀ fun x => (Y (c x)).zMod7 F).zMod7 F ≤ (a.recInl2 v₀ c Y).zMod7 F := by
  refine sBd14 F (a := a.rec3 v₀ fun x => (Y (c x)).zMod7 F) ha v₀ c fun n k h => ?_
  have h0 := valNeZero20 (a := lab a v₀ c n k) h (prodNeZero2 k hY)
  have hs := labGt6 a v₀ c Y n k
  have h1 := (MatIsSymmCases.zModBd F hs h0).trans (labLeMod F _ _ _ (valNeZero149 v₀ c ha hY) (MatIsSymmCases.lamNeZero hs h0))
  rw [submatId7 F (a := lab a v₀ c n k) h (prodNeZero2 k hY), prodEqMod F k hY] at h1
  exact (lab16 F a v₀ c (fun m => (Y m).zMod7 F) h).trans_le h1
/-- 逐点估计zMod7的上界 -/
theorem zLeRecGt :
    (a.recInl2 v₀ c Y).zMod7 F ≤ ((recGt6 a v₀ c Y).rec3 (.inl v₀) fun x => (Y (c x)).zMod7 F).zMod7 F := by
  have hB:(recGt6 a v₀ c Y).T ≠ 0 := by
    classical
    exact MatIsSymmCases.lamNeZero (inrInlUniv ..) ha
  refine sBd14 F (valNeZero149 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := labGt7 a v₀ c Y n k
  have h0:(lab (recGt6 a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    MatIsSymmCases.lamNeZero hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := MatIsSymmCases.zModBd F hs h
  rw [submatId7 F h0 (prodNeZero2 k hY), prodEqMod F k hY] at h1
  exact (h1.trans_eq (lab16 F _ _ _ (fun m => (Y m).zMod7 F) h0).symm).trans
    (labLeMod F ((recGt6 a v₀ c Y).rec3 (.inl v₀) fun x => (Y (c x)).zMod7 F) (.inl v₀) c hB h0)
omit ha hY in
/-- 由同余性证明recGtInl -/
theorem recGtInl {Q:Type} [Fintype Q] [DecidableEq Q] (q:Q → EuPl) (g:a.X v₀ → ℝ) :
    ((a.recGt v₀ c q).rec3 (.inl v₀) g).MatIsSymmCases ((a.rec3 v₀ g).recGt v₀ c q) :=
  MatIsSymmCases.finAbove (a := (a.recGt v₀ c q).rec3 (.inl v₀) g) (b := (a.rec3 v₀ g).recGt v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((add138 ..).trans <| Eq.symm <| (inl6 (a.rec3 v₀ g) v₀ c q z).trans <| (add138 ..).trans <|
      congrArg (· + _) (inl6 a v₀ c q z).symm).le
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M48865 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IteNeRightIffFlat
open kronT SumNeZeroIff
open Flat (Vleft)
/-- 用指数控制求和 -/
theorem expBd135 {ι:Type} [Fintype ι] {γ:ι → ℝ} {Γ g G:ℝ} (hG:0 < G) (h:G ≤ g)
    (hs: ∑ i, Real.exp (γ i/g) ≤ Real.exp (Γ/g)): ∑ i, Real.exp (γ i/G) ≤ Real.exp (Γ/G) := by
  have hg := hG.trans_le h
  have hd:0 ≤ 1/G-1/g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hsplit (x:ℝ):Real.exp (x/G) = Real.exp (x/g)*Real.exp (x*(1/G-1/g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle (i:ι):γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j/g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i/G) ≤ ∑ i, Real.exp (γ i/g)*Real.exp (Γ*(1/G-1/g)) :=
        sum_le_sum fun i _ => by
          rw [hsplit]
          gcongr
          exact hle i
    _ ≤ Real.exp (Γ/G) := by
        rw [← sum_mul, hsplit Γ]
        gcongr
/-- 分类时用指数控制求和 -/
theorem expBd52 (F:Flat) (a:kronT) {M ι:Type} [DecidableEq M] [Fintype ι] (S:Finset a.V)
    (c: ∀ v, a.X v → M) (hc: ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀:a.V} (h₀:v₀ ∈ S)
    {G:ℝ} (hG:0 < G) (h:G ≤ Vleft fun v:S => a.y v) (e:ι → M)
    (hT: ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0) (he:Function.Injective e) :
    ∑ i, Real.exp ((a.evalIffShift fun x => if c v₀ (x v₀) = e i then a.T x else 0).zMod7 F/G) ≤
      Real.exp (a.zMod7 F/G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using (Real.exp_pos _).le
  set T:ι → (∀ v, a.X v) → ℚ := fun i x => if c v₀ (x v₀) = e i then a.T x else 0
  rw [← vleftE F] at h
  have hg := hG.trans_le h
  have h1 := logLeSup F.toTensVal T a.y S hT hg i₀ fun v x => a.wt v x.1
  have hp (z: ∀ v, a.X v × ι) (hz:rat2 S i₀ T z ≠ 0) (v:a.V) :
      if v ∈ S then c v (z v).1 = e (z v).2 else (z v).2 = i₀ := by
    rw [sumEqEqRightNotMem h₀] at hz
    obtain ⟨⟨h2, h3⟩, h4⟩ := ite_ne_right_iff.1 hz
    obtain ⟨h5, h6Aux⟩ := ite_ne_right_iff.1 h4
    split_ifs with hvAux
    · rw [h2 v hvAux, ← h5]
      exact hc _ h6Aux v hvAux v₀ h₀
    · exact h3 v hvAux
  have h2 := (polyNonneg F.toTensVal a.y).sSupBd9 (valNeZero118 ⟨v₀, h₀⟩ (hT i₀))
    (fun v x => if v ∈ S then c v x.1 = e x.2 else x.2 = i₀) (fun _ x => x.1) (T := a.T) (fun z hz => ?_) hp a.wt
  · have h3 := h1.trans h2
    rw [← le_div_iff₀' hg, Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)] at h3
    have h4 := mul_le_mul_of_nonneg_right (expBd135 hG h h3) (Real.exp_pos (a.finsuppStrictBd/G)).le
    rw [sum_mul] at h4
    simp only [zMod7, add_div, Real.exp_add]
    exact h4
  · have hS (v) (hvAux:v ∈ S):c v (z v).1 = e (z v).2 := (ite_eq_left hvAux).mp (hz v)
    rw [sumEqEqRightNotMem h₀]
    by_cases h0:a.T (fun v => (z v).1) = 0
    · simp only [T, h0, ite_self]
    · rw [ite_eq_left ⟨fun u hu => he ((hS u hu).symm.trans ((hc _ h0 u hu v₀ h₀).trans (hS v₀ h₀))),
        fun u hu => (ite_eq_right hu).mp (hz u)⟩]
      exact ite_eq_left (hS v₀ h₀)
end APF.FlatR.IteNeRightIffFlat
end
end

/- P.M11015 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
/-- 要求核对F'.val x与F.val相等 -/
def ExpMul (F F':Flat):Prop := ∀ x:LabTens EuPl, F'.val x = F.val { x with y := fun v => rec2 (x.y v) }
/-- 要求c u (x u)=c v (x v) -/
def kronT.ExpMul2 (a:kronT) {M:Type} (S:Finset a.V) (c: ∀ v, a.X v → M):Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)
namespace kronT
variable (F:Flat) {G:ℝ} {a b c:kronT}
/-- 分类得0≤a.ex F G -/
theorem valNonneg16 (G:ℝ) (a:kronT):0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]
/-- 推出a.ex F G=Real.exp (a.zMod7 F/G) -/
theorem exp20 (G:ℝ) (h:a.T ≠ 0):a.ex F G = Real.exp (a.zMod7 F/G) := ite_eq_right h
/-- 高斯模型中有a.ex F G=0 -/
theorem valEqZero147 (G:ℝ) (h:a.T = 0):a.ex F G = 0 := ite_eq_left h
/-- 分类时用指数控制a.ex F G -/
theorem expBd157 (hG:0 < G) {s:ℝ} (h:a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod7 F ≤ b.zMod7 F+s) :
    a.ex F G ≤ b.ex F G*Real.exp (s/G) := by
  by_cases h0:a.T = 0
  · exact (valEqZero147 F G h0).trans_le (mul_nonneg (valNonneg16 F G b) (Real.exp_pos _).le)
  · rw [exp20 F G h0, exp20 F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)
/-- 化简得a.ex F G≤b.ex F G -/
theorem expBdLe (hG:0 < G) (h:a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod7 F ≤ b.zMod7 F):a.ex F G ≤ b.ex F G := by
  simpa using expBd157 F hG (s := 0) (by simpa using h)
/-- 高斯模型中有0<a.ex F G -/
theorem valPos29 (G:ℝ) (h:a.T ≠ 0):0 < a.ex F G := (Real.exp_pos _).trans_eq (exp20 F G h).symm
/-- 分类得a.ex F G'=a.ex F G^(G/G') -/
theorem pow34 (hG:0 < G) {G':ℝ} (hG':0 < G') (a:kronT):a.ex F G' = a.ex F G^(G/G') := by
  by_cases h0:a.T = 0
  · rw [valEqZero147 F G h0, valEqZero147 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [exp20 F G h0, exp20 F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']
/-- 推出(a.up c).zMod7 F=a.zMod7 F+c -/
theorem zMod21 (a:kronT) (c:ℝ):(a.up c).zMod7 F = a.zMod7 F+c := (add_assoc ..).symm
/-- 分类，把ex化为积 -/
theorem exp8 (a:kronT) (c:ℝ):(a.up c).ex F G = Real.exp (c/G)*a.ex F G := by
  by_cases h0:a.T = 0
  · rw [valEqZero147 F G h0, valEqZero147 F G (a := a.up c) h0, mul_zero]
  · rw [exp20 F G h0, exp20 F G (a := a.up c) h0, zMod21, add_div, Real.exp_add, mul_comm]
/-- 高斯模型中有a.ZXH a -/
theorem ZXH.reflA (a:kronT):a.ZXH a := Relation.ReflTransGen.refl
/-- 高斯模型中有a.ZXH c -/
theorem ZXH.trans (h:a.ZXH b) (h':b.ZXH c):a.ZXH c := Relation.ReflTransGen.trans h h'
/-- 高斯模型中有a.ZXH b -/
theorem MatIsSymmCases.evalNe (h:a.MatIsSymmCases b):a.ZXH b := Relation.ReflTransGen.single h
/-- 高斯模型中有a.ZXH b -/
theorem ZXH.locSm (h:b.V → a.V) (hy: ∀ v, b.y v = a.y (h v)) (f: ∀ v, a.X v → ℚ)
    (r: ∀ v, a.X (h v) → b.X v) (hT: ∀ z, a.T z = (∏ v, f v (z v))*b.T fun v => r v (z (h v)))
    (hw: ∀ z, a.T z ≠ 0 → a.suppLeUniv z ≤ b.suppLeUniv fun v => r v (z (h v))):a.ZXH b :=
  MatIsSymmCases.evalNe (IteNeRightIffFlat.MatIsSymmCases.locSm h hy f r hT hw)
/-- 推出a.zMod7 F≤b.zMod7 F -/
theorem ZXH.zModBd (h:a.ZXH b) (h0:a.T ≠ 0):a.zMod7 F ≤ b.zMod7 F := IteNeRightIffFlat.ZXH.zModBd F h h0
/-- 推出a.ex F G≤b.ex F G -/
theorem ZXH.sumLeCard (h:a.ZXH b) (hG:0 < G):a.ex F G ≤ b.ex F G :=
  expBdLe F hG fun h0 => ⟨IteNeRightIffFlat.ZXH.lamNeZero h h0, IteNeRightIffFlat.ZXH.zModBd F h h0⟩
/-- 推出a.ex F G≤b.ex F G -/
theorem TotalTop.sumLeCard (h:a.TotalTop b) (hG:0 < G):a.ex F G ≤ b.ex F G :=
  expBdLe F hG fun h0 => ⟨IteNeRightIffFlat.TotalTop.lamNeZero h h0, IteNeRightIffFlat.TotalTop.zModBd F h h0⟩
/-- 把zMod7化为和 -/
theorem submatId7 (ha:a.T ≠ 0) (hb:b.T ≠ 0):(a.mul b).zMod7 F = a.zMod7 F+b.zMod7 F := IteNeRightIffFlat.submatId7 F ha hb
/-- 逐点，把ex化为积 -/
theorem mul46 (a b:kronT):(a.mul b).ex F G = a.ex F G*b.ex F G := by
  by_cases ha:a.T = 0
  · rw [valEqZero147 F G ha, zero_mul]
    exact valEqZero147 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb:b.T = 0
  · rw [valEqZero147 F G hb, mul_zero]
    exact valEqZero147 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [exp20 F G ha, exp20 F G hb, exp20 F G (IteNeRightIffFlat.valNeZero20 ha hb), submatId7 F ha hb, add_div,
    Real.exp_add]
/-- 逐点，把zMod7化为积 -/
theorem zEqVleft {V:Type} [Fintype V] [DecidableEq V] (M:Type) [Fintype M] [Nonempty M] (y:V → EuPl) :
    (mvPE M y).zMod7 F = Vleft y*Real.log (Fintype.card M) := by
  classical
  have hT:(mvPE M y).T = eqTens (A := M) univ := funext fun z:V → M => by
    by_cases h: ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← IteNeRightIffFlat.vleftE F, ← F.mvPE, ← polyNonnegEqPoly, ← GNonnegNonneg.sSupE2 _ (neIffArbitrary _)]
  exact (add_zero _).trans (congrArg (fun T => (polyNonneg F.toTensVal y).sSup2 (X := fun _ => M) T 0) hT)
/-- 逐项时用求和控制ex -/
theorem hasGtFac {ι:Type} [Fintype ι] (a:kronT) (T:ι → (∀ v, a.X v) → ℚ) (hG:0 < G) (h:Vleft a.y ≤ G) :
    (a.evalIffShift (∑ i, T i)).ex F G ≤ ∑ i, (a.evalIffShift (T i)).ex F G := by
  classical
  by_cases h0: ∑ i, T i = 0
  · exact (valEqZero147 F G (a := a.evalIffShift _) h0).trans_le (sum_nonneg fun _ _ => valNonneg16 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((polyNonneg F.toTensVal a.y).expNe T a.wt ((IteNeRightIffFlat.vleftE F a.y).trans_le h) hG h0) (Real.exp_pos (a.finsuppStrictBd/G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (exp20 F G (a := a.evalIffShift _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (exp20 F G (a := a.evalIffShift _) hi).symm
  · exact (valEqZero147 F G (a := a.evalIffShift _) (not_not.1 hi)).symm
open Classical in
/-- 逐项时用a.ex F G控制和式 -/
theorem sumBd33 {M:Type} [Fintype M] (a:kronT) (S:Finset a.V) (c: ∀ v, a.X v → M) (hc:a.ExpMul2 S c)
    {v₀:a.V} (h₀:v₀ ∈ S) (hG:0 < G) (h:G ≤ Vleft fun v:S => a.y v) :
    ∑ m, (a.evalIffShift fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T:M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0:a.T = 0
  · refine (sum_eq_zero fun m _ => valEqZero147 F G (funext fun x => ?_)).trans_le (valNonneg16 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [exp20 F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ:Finset {m // ¬T m ≠ 0})) fun m _ => valEqZero147 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => exp20 F G m.2).trans_le
    (IteNeRightIffFlat.expBd52 F a S c hc h₀ hG h (fun m:{m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)
/-- 用基数控制ex -/
theorem expBd16 {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a:kronT) (S:Finset a.V)
    (c: ∀ v, a.X v → M) (hc:a.ExpMul2 S c) {v₀:a.V} (h₀:v₀ ∈ S) (q:Q → EuPl) (hG:0 < G) :
    (a.recGt v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((Vleft (Sum.elim (fun v:S => a.y v) q)-Vleft fun v:S => a.y v)*Real.log (Fintype.card M)/G) :=
  expBd157 F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0:a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, IteNeRightIffFlat.vleftBd5 F a v₀ q c h0 S hc h₀⟩
/-- 推出a.ZXH (a.recGt v₀ c q) -/
theorem evalDistinct_6 {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a:kronT) (v₀:a.V) (c:a.X v₀ → M)
    (q:Q → EuPl):a.ZXH (a.recGt v₀ c q) := MatIsSymmCases.evalNe (IteNeRightIffFlat.inrInlUniv a v₀ c q)
/-- 用ex控制基数 -/
theorem expBd64 {Γ M Q:Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a:kronT) (ρ: ∀ v, Γ →* Equiv.Perm (a.X v)) (hT: ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw: ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀:a.V) (c:a.X v₀ → M) (hc: ∀ g x, c (ρ v₀ g x) = g • c x)
    (q:Q → EuPl) (hG:0 < G) :
    a.ex F G*Real.exp ((Vleft (Sum.elim a.y q)-Vleft a.y)*Real.log (Fintype.card M)/G) ≤
      (a.recGt v₀ c q).ex F G := by
  rw [mul_comm, ← exp8]
  refine expBdLe F hG fun h0 => ⟨IteNeRightIffFlat.MatIsSymmCases.lamNeZero (IteNeRightIffFlat.inrInlUniv ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩: ∃ c': ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (zMod21 ..).trans_le (IteNeRightIffFlat.vleftBd6 F a v₀ q c' ρ h0 hT hw hc)
/-- 高斯模型中ex的上界 -/
theorem zModBd16 {M:Type} [Fintype M] (a:kronT) (v₀:a.V) (c:a.X v₀ → M) (Y:M → kronT)
    (hY: ∀ m, (Y m).T ≠ 0) (hG:0 < G) :
    (a.rec3 v₀ fun x => (Y (c x)).zMod7 F).ex F G ≤ (a.recInl2 v₀ c Y).ex F G :=
  expBdLe F hG fun h0 => ⟨IteNeRightIffFlat.valNeZero149 v₀ c h0 hY, IteNeRightIffFlat.zModBd14 F v₀ c h0 hY⟩
open Classical in
/-- 用基数控制ex -/
theorem zModBd8 {M:Type} [Fintype M] (a:kronT) (S:Finset a.V) (c: ∀ v, a.X v → M) (hc:a.ExpMul2 S c)
    {v₀:a.V} (h₀:v₀ ∈ S) (Y:M → kronT) (hY: ∀ m, (Y m).T ≠ 0) (hG:0 < G) :
    (a.recInl2 v₀ (c v₀) Y).ex F G ≤ (a.rec3 v₀ fun x => (Y (c v₀ x)).zMod7 F).ex F G *
      Real.exp ((Vleft (Sum.elim (fun v:S => a.y v) fun p:Σ m, (Y m).V => (Y p.1).y p.2)-Vleft fun v:S => a.y v) *
        Real.log (Fintype.card M)/G) := by
  refine le_trans ?_ (expBd16 F (a.rec3 v₀ fun x => (Y (c v₀ x)).zMod7 F) S c hc h₀ _ hG)
  refine le_trans (expBdLe F hG fun h => ?_) ((IteNeRightIffFlat.recGtInl v₀ (c v₀) _ _).evalNe.sumLeCard F hG)
  have h0:a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := IteNeRightIffFlat.MatIsSymmCases.lamNeZero (IteNeRightIffFlat.inrInlUniv a v₀ (c v₀) fun p:Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, IteNeRightIffFlat.zLeRecGt F v₀ (c v₀) h0 hY⟩
/-- 分类时用积控制ex -/
theorem addLePow11 (a:kronT) (y y':a.V → EuPl) (w w': ∀ v, a.X v → ℝ) (c c':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1)
    (hG:0 < G) :
    (a.leftInvSourceEq ((1-θ) • y+θ • y') ((1-θ) • w+θ • w') ((1-θ)*c+θ*c')).ex F G ≤
      (a.leftInvSourceEq y w c).ex F G^(1-θ)*(a.leftInvSourceEq y' w' c').ex F G^θ := by
  by_cases h0:a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (valNonneg16 ..) _) (Real.rpow_nonneg (valNonneg16 ..) _))
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c):(a.leftInvSourceEq y w c).ex F G = Real.exp (((polyNonneg F.toTensVal y).sSup2 a.T w+c)/G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring
/-- 把zMod7化为积 -/
theorem evalIffEqMod2 (hF:F.IsPoslyHomog) (a:kronT) {t:ℝ} (ht:0 ≤ t):(a.evalIff t).zMod7 F = t*a.zMod7 F :=
  (congrArg (· + t*a.finsuppStrictBd) (sSup10 F hF a.y a.wt ht)).trans (mul_add ..).symm
/-- 分类，把ex化为a.ex F G -/
theorem evalIffE4 (hF:F.IsPoslyHomog) (a:kronT) {t:ℝ} (ht:0 < t):(a.evalIff t).ex F (t*G) = a.ex F G := by
  by_cases h0:a.T = 0
  · rw [valEqZero147 F G h0, valEqZero147 F _ (a := a.evalIff t) h0]
  · rw [exp20 F G h0, exp20 F _ (a := a.evalIff t) h0, evalIffEqMod2 F hF a ht.le, mul_div_mul_left _ _ ht.ne']
/-- 推出(a.shift c).zMod7 F=a.zMod7 F -/
theorem shiftEqMod (a:kronT) (h:a.T ≠ 0) (c:EuPl):(a.shift c).zMod7 F = a.zMod7 F :=
  have _ := h
  congrArg (· + a.finsuppStrictBd) (sSup9 F a.y a.wt c)
/-- 推出a.zMod7 F'=a.matGroup.zMod7 F -/
theorem zMod65 {F F':Flat} (h:ExpMul F F') (a:kronT):a.zMod7 F' = a.matGroup.zMod7 F := by
  have h1 (n:ℕ) (R:(∀ v, Fin n → a.X v) → ℚ):F'.val (labT R a.y) = F.val (labT R fun v => rec2 (a.y v)) := h _
  change _ = (polyNonneg F.toTensVal fun v => rec2 (a.y v)).sSup2 a.T a.wt+a.finsuppStrictBd
  simp only [zMod7, GNonnegNonneg.sSup2, polyNonnegEqPoly, h1]
end kronT
/-- 选取F满足ExpMul -/
theorem exFlat (F:Flat) (h:F.IsPoslyHomog): ∃ F':Flat, F'.IsPoslyHomog ∧ ExpMul F F' := exFlat3 F h
/-- 用外延性得ExpMul F' F -/
theorem ExpMul.symm {F F':Flat} (h:ExpMul F F'):ExpMul F' F := fun x => by
  have h2 (p:EuPl):rec2 (rec2 p) = p := by
    ext i
    fin_cases i <;> simp [rec2]
  simp only [h _, h2]
end APF.FlatR
end
end

/- P.M72934 -/
section
open Finset
noncomputable section
namespace APF.FlatR
open Classical in
/-- 按条件分段定义eval3 -/
def eval3 (p:Prop):ℚ := if p then 1 else 0
/-- 高斯模型中有eval3 p=1 -/
theorem evalIdEqOne {p:Prop} (h:p):eval3 p = 1 := ite_eq_left h
/-- 高斯模型中有eval3 p=0 -/
theorem evalIdEqZero3 {p:Prop} (h: ¬p):eval3 p = 0 := ite_eq_right h
/-- 化简得eval3 p≠0↔p -/
theorem evalIffP {p:Prop}:eval3 p ≠ 0 ↔ p := by simp [eval3]
/-- 核对分段式与eval3 p*c相等 -/
theorem eval5 {p:Prop} {_:Decidable p} (c:ℚ):(if p then c else 0) = eval3 p*c := by
  by_cases h:p <;> simp [eval3, h]
/-- 推出eval3 (p∧q)=eval3 p*eval3 q -/
theorem evalE4 (p q:Prop):eval3 (p ∧ q) = eval3 p*eval3 q := by
  by_cases h:p <;> by_cases h':q <;> simp [eval3, h, h']
/-- 将eval3展开为连乘 -/
theorem eval16 {J:Type} [Fintype J] (p:J → Prop):eval3 (∀ j, p j) = ∏ j, eval3 (p j) := by
  classical
  simp only [eval3, Fintype.prod_boole]
  congr
/-- 化简得∑j,eval3 (j=a)*f j=f a -/
theorem evalE8 {J:Type} {_:Fintype J} (a:J) (f:J → ℚ): ∑ j, eval3 (j = a)*f j = f a := by
  classical
  simp [eval3]
/-- 化简得∑j,eval3 (a=j)*f j=f a -/
theorem eval7 {J:Type} {_:Fintype J} (a:J) (f:J → ℚ): ∑ j, eval3 (a = j)*f j = f a := by
  classical
  simp [eval3]
section kernels
variable {V V' W W' C:Type} {X:V → Type} {X':V' → Type} {Y:W → Type} {Y':W' → Type}
  {y:V → EuPl} {y':V' → EuPl}
/-- 要求K x₁ x₁'=K x₂ x₂' -/
def ProdSort (y:V → EuPl) (y':V' → EuPl) (z:EuPl) (K:(∀ v, X v) → (∀ v, X' v) → C):Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'
/-- 用闭包定义sMon11 -/
def sMon11 (X:V → Type) (X':V' → Type) (y:V → EuPl) (y':V' → EuPl) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, ProdSort y y' z K}
/-- 推出K∈sMon11 X X' y y' -/
theorem ProdSort.zModIff {z:EuPl} {K:(∀ v, X v) → (∀ v, X' v) → ℚ} (h:ProdSort y y' z K):K ∈ sMon11 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩
/-- 函数属于sMon11 X X' y y' -/
theorem mulSMon {K K':(∀ v, X v) → (∀ v, X' v) → ℚ} (h:K ∈ sMon11 X X' y y') (h':K' ∈ sMon11 X X' y y') :
    (fun x x' => K x x'*K' x x') ∈ sMon11 X X' y y' := mul_mem h h'
/-- 逐点证连乘属于sMon11 -/
theorem prodSMon {J:Type} (s:Finset J) {K:J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h: ∀ j ∈ s, K j ∈ sMon11 X X' y y'):(fun x x' => ∏ j ∈ s, K j x x') ∈ sMon11 X X' y y' := by
  have e:(fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h
/-- 函数属于sMon11 X X' y y' -/
theorem sMonMem (c:ℚ):(fun _ _ => c) ∈ sMon11 X X' y y' :=
  ProdSort.zModIff (z := 0) fun _ _ _ _ _ _ => rfl
/-- 化简证函数属于sMon11 X X' y y' -/
theorem evalSMon {J:Type} [Finite J] (z:J → EuPl) (R:J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h: ∀ j, ProdSort y y' (z j) (R j)) {P:(∀ v, X v) → (∀ v, X' v) → Prop}
    (hP: ∀ x x', P x x' ↔ ∀ j, R j x x'):(fun x x' => eval3 (P x x')) ∈ sMon11 X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, eval16]
  exact prodSMon _ fun j _ => ProdSort.zModIff (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]
/-- 归纳证函数属于sMon11 Y Y' w w' -/
theorem sMonMem2 {K:(∀ v, X v) → (∀ v, X' v) → ℚ} (h:K ∈ sMon11 X X' y y') {w:W → EuPl} {w':W' → EuPl}
    (σ:EuPl → EuPl) (φ:(∀ v, Y v) → ∀ v, X v) (φ':(∀ v, Y' v) → ∀ v, X' v)
    (hφ: ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ': ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ sMon11 Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdSort.zModIff (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v hvAux => hφ v _ _ (hvAux ▸ h₁)) fun v hvAux => hφ' v _ _ (hvAux ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mulSMon h h'
/-- 归纳证函数属于sMon11 X' X y' y -/
theorem sMonMem3 {K:(∀ v, X v) → (∀ v, X' v) → ℚ} (h:K ∈ sMon11 X X' y y') :
    (fun x' x => K x x') ∈ sMon11 X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdSort.zModIff (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mulSMon h h'
/-- 选取函数A满足ProdSort -/
theorem prod27 {K:(∀ v, X v) → (∀ v, X' v) → ℚ} (h:K ∈ sMon11 X X' y y') (Z:Finset EuPl) {z₀:EuPl}
    (h₀:z₀ ∈ Z) (hy: ∀ v, y v ∈ Z) (hy': ∀ v, y' v ∈ Z) :
    ∃ A:EuPl → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, ProdSort y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single: ∀ K:(∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, ProdSort y y' z K →
      ∃ A:EuPl → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, ProdSort y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases hZImpl:z ∈ Z
    · exact single K z hZImpl hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v hvAux => absurd (hvAux ▸ hy v) hZImpl) fun v hvAux => absurd (hvAux ▸ hy' v) hZImpl
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A*A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]
/-- 用外延性证属于sMon11的判据 -/
theorem sMonIffProd [Fintype V] [Fintype V'] {K:(∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ sMon11 X X' y y' ↔ ∃ S:ZRec ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := prod27 h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y'):Finset EuPl), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v hvAux => h₁ v (Subtype.ext hvAux))
                fun v hvAux => h₂ v (Subtype.ext hvAux) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact prodSMon _ fun z _ => ProdSort.zModIff (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v hvAux => h₁ v (hvAux ▸ S.hp v)) fun v hvAux => h₂ v (hvAux ▸ S.hp' v)
/-- 用sMon11刻画量化式 -/
theorem iffSMon2 [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A:Type} (T:A → (∀ v, X v) → ℚ)
    (T':A → (∀ v, X' v) → ℚ) (P:(∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S:ZRec ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x')*T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ sMon11 X X' y y', (∀ ω x, T ω x = ∑ x', K x x'*T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, sMonIffProd.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := sMonIffProd.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩
end kernels
/-- 推出a.MatIsSymmCases b -/
theorem kronT.iffSMon {a b:kronT} {K:(∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK:K ∈ sMon11 a.X b.X a.y b.y)
    (hT: ∀ x, a.T x = ∑ x', K x x'*b.T x') (hw: ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.suppLeUniv x ≤ b.suppLeUniv x') :
    a.MatIsSymmCases b := by
  obtain ⟨S, h, h'⟩ := (iffSMon2 (fun _:Unit => a.T) (fun _ => b.T) fun x x' => a.suppLeUniv x ≤ b.suppLeUniv x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩
/-- 对h归纳证b.T非零 -/
theorem kronT.ZXH.lamNeZero {a b:kronT} (h:a.ZXH b) (h0:a.T ≠ 0):b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])
/-- 分类得a.ex F G=b.ex F G -/
theorem kronT.notNotTrueEq (F:Flat) (G:ℝ) {a b:kronT} (h:a.ZXH b) (h':b.ZXH a):a.ex F G = b.ex F G := by
  by_cases h0:a.T = 0
  · have hb:b.T = 0 := not_not.1 fun hb => h'.lamNeZero hb h0
    simp only [kronT.ex, h0, hb, ite_true]
  · have hb := h.lamNeZero h0
    simp only [kronT.ex, h0, hb, ite_false, le_antisymm (h.zModBd F h0) (h'.zModBd F hb)]
/-- 由induction_on推得relationGt2 -/
theorem relationGt2 {P:Type} [Finite P] {α:P → Type 1} {r: ∀ p, α p → α p → Prop} (hr: ∀ p a, r p a a)
    {a b: ∀ p, α p} (h: ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b: ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H: ∀ s:Finset P, Relation.ReflTransGen (fun a b: ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e:s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq:q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _
end APF.FlatR
end
end

/- P.M40621 -/
section
open Finset
noncomputable section
namespace APF.FlatR.mvMat
variable {A B:Type}
/-- 要求存在K满足有界条件 -/
def Loc (e e':mvMat A):Prop :=
  ∃ K ∈ sMon11 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x'*e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.suppLeUniv x ≤ e'.suppLeUniv x'
/-- 要求e.d l=0∨∃l',e'.d l'=e.d l -/
def CramerGlobal (e:mvMat A) (e':mvMat B):Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l
/-- 用CramerGlobal刻画MatIsSymmCases -/
theorem locIff {e e':mvMat A}:e.MatIsSymmCases e' ↔ e.CramerGlobal e' ∧ e.Loc e' :=
  and_congr_right fun _ => iffSMon2 e.T e'.T fun x x' => e.suppLeUniv x ≤ e'.suppLeUniv x'
/-- 高斯模型中有e.ZXH e' -/
theorem Loc.evalNe {e e':mvMat A} (h:e.Loc e') (h':e.CramerGlobal e'):e.ZXH e' :=
  Relation.ReflTransGen.single (locIff.2 ⟨h', h⟩)
/-- 化简得e.Loc e' -/
theorem Loc.loc10 {e e':mvMat A} (ψ:(∀ l, e.X l) → ∀ l, e'.X l)
    (hψ: ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f:(∀ l, e.X l) → ℚ)
    (hf:(fun x _ => f x) ∈ sMon11 e.X e'.X e.d e'.d) (hT: ∀ ω x, e.T ω x = f x*e'.T ω (ψ x))
    (hw: ∀ ω x, e.T ω x ≠ 0 → e.suppLeUniv x ≤ e'.suppLeUniv (ψ x)):e.Loc e' := by
  refine ⟨fun x x' => f x*eval3 (x' = ψ x), mulSMon hf (evalSMon e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, evalE8]
  · obtain ⟨rEqZero, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl:x' = ψ x := evalIffP.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero rEqZero h)
/-- 化简得e.Loc e' -/
theorem Loc.loc5 {e e':mvMat A} {P:A → Type} [∀ ω, Fintype (P ω)]
    (n: ∀ ω, P ω → ∀ l, e'.X l) (c: ∀ ω, P ω → ℚ) (hT': ∀ ω x', e'.T ω x' = ∑ p, eval3 (x' = n ω p)*c ω p)
    {K:(∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK:K ∈ sMon11 e.X e'.X e.d e'.d)
    (hT: ∀ ω x, e.T ω x = ∑ p, K x (n ω p)*c ω p)
    (hw: ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.suppLeUniv x ≤ e'.suppLeUniv (n ω p)):e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), evalE8]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := evalIffP.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'
/-- 按定义得e.Loc e -/
theorem Loc.reflA (e:mvMat A):e.Loc e :=
  Loc.loc10 id (fun l _ _ h => h l rfl) (fun _ => 1) (sMonMem 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl
/-- 按定义得e.CramerGlobal e -/
theorem CramerGlobal.reflA (e:mvMat A):e.CramerGlobal e := fun l => Or.inr ⟨l, rfl⟩
/-- 推出e.MatIsSymmCases e -/
theorem MatIsSymmCases.reflA (e:mvMat A):e.MatIsSymmCases e := locIff.2 ⟨CramerGlobal.reflA e, Loc.reflA e⟩
/-- 定义degNeEval -/
def degNeEval (e:mvMat A) [Fintype A] (q:B → A → ℚ):mvMat B := { e with T := fun β x => ∑ α, q β α*e.T α x }
/-- 由sum_comm推得degNeEval -/
theorem Loc.degNeEval [Fintype A] {e e':mvMat A} (h:e.Loc e') (q:B → A → ℚ):(e.degNeEval q).Loc (e'.degNeEval q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α*e.T α x = ∑ x': ∀ l, e'.X l, K x x' * ∑ α, q β α*e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'
/-- 构造comapSm的见证 -/
theorem Loc.comapSm {e e':mvMat A} (h:e.Loc e') (f:B → A):(e.comapSm f).Loc (e'.comapSm f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩
/-- 把suppLeUniv化为和 -/
theorem add55 (e:mvMat A) (c:ℝ) (x):(e.up c).suppLeUniv x = e.suppLeUniv x+c := (add_assoc _ _ _).symm
/-- 推出(e.up c).Loc (e'.up c') -/
theorem Loc.up {e e':mvMat A} (h:e.Loc e') {c c':ℝ} (hc:c ≤ c'):(e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (add55 e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (add55 e' c' x').symm)⟩
/-- 推出e.matGroup.Loc e'.matGroup -/
theorem Loc.matGroup {e e':mvMat A} (h:e.Loc e'):e.matGroup.Loc e'.matGroup :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, sMonMem2 hK rec2 id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩
/-- 按定义，把suppLeUniv化为积 -/
theorem evalIffEqMul5 (e:mvMat A) (t:ℝ) (x: ∀ l, e.X l):(e.evalIff t).suppLeUniv x = t*e.suppLeUniv x := by
  rw [show e.suppLeUniv x = ∑ l, e.wt l (x l)+e.finsuppStrictBd from rfl, mul_add, mul_sum]
  rfl
/-- 按定义证明evalIff -/
theorem Loc.evalIff {e e':mvMat A} (h:e.Loc e') {t:ℝ} (ht:0 ≤ t):(e.evalIff t).Loc (e'.evalIff t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, sMonMem2 hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (evalIffEqMul5 e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (evalIffEqMul5 e' t x').symm)⟩
/-- 把suppLeUniv化为和 -/
theorem inl4 (e:mvMat A) (f:mvMat B) (x) :
    (e.mul f).suppLeUniv x = e.suppLeUniv (fun l => x (.inl l))+f.suppLeUniv fun l => x (.inr l) := by
  refine (congrArg (· + (e.finsuppStrictBd+f.finsuppStrictBd)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..
/-- 按定义，把求和化为积 -/
theorem inlEqSum {L L':Type} {X:L ⊕ L' → Type} {_:Fintype (∀ l, X l)} {_:Fintype (∀ l, X (.inl l))}
    {_:Fintype (∀ l, X (.inr l))} (f:(∀ l, X (.inl l)) → ℚ) (g:(∀ l, X (.inr l)) → ℚ) :
    ∑ x: ∀ l, X l, f (fun l => x (.inl l))*g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl
/-- 逐项得(e.mul f).Loc (e'.mul f') -/
theorem Loc.mul {e e':mvMat A} {f f':mvMat B} (h:e.Loc e') (h':f.Loc f'):(e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l))*K' (fun l => x (.inr l)) fun l => x' (.inr l),
    mulSMon (sMonMem2 hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (sMonMem2 hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((inlEqSum (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [inl4, inl4]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))
/-- 将suppLeUniv展开为求和 -/
theorem prodEqSum {P:Type} [Fintype P] {A:P → Type} (e: ∀ p, mvMat (A p)) (x) :
    (prodSubms e).suppLeUniv x = ∑ p, (e p).suppLeUniv fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).finsuppStrictBd) (Fintype.sum_sigma fun l => (prodSubms e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm
/-- 构造mul的见证 -/
theorem CramerGlobal.mul {A' B':Type} {e:mvMat A} {e':mvMat A'} {f:mvMat B} {f':mvMat B'} (h:e.CramerGlobal e') (h':f.CramerGlobal f') :
    (e.mul f).CramerGlobal (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩
/-- 用外延性得rec2 0=0 -/
theorem valEqZero258:rec2 0 = 0 := by
  ext i
  fin_cases i <;> simp [rec2]
/-- 用外延性得rec2 (rec2 p)=p -/
theorem pE17 (p:EuPl):rec2 (rec2 p) = p := by
  ext i
  fin_cases i <;> simp [rec2]
/-- 化简得e.matGroup.matGroup=e -/
theorem eId4 (e:mvMat A):e.matGroup.matGroup = e := by
  simp only [matGroup, pE17]
  rfl
/-- 推出(Φ e).ZXH (Φ e') -/
theorem ZXH.lift {e e':mvMat A} (h:e.ZXH e') (Φ:mvMat A → mvMat B)
    (hΦ: ∀ e e', e.CramerGlobal e' → e.Loc e' → (Φ e).CramerGlobal (Φ e') ∧ (Φ e).Loc (Φ e')):(Φ e).ZXH (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => locIff.2 (hΦ _ _ (locIff.1 h).1 (locIff.1 h).2)) _ _ h
end APF.FlatR.mvMat
end
end

/- P.M04920 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
open Flat (Vleft)
variable {a b:kronT}
/-- 选取S实现连乘等式 -/
theorem prod59 {𝕜 J:Type} [CommMonoid 𝕜] [Fintype J] (a b:kronT) (q:J → EuPl)
    (A:J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc: ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂') :
    ∃ S:ZRec 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P:Finset EuPl := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let q':J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨{ Z := P
            place := Subtype.val
            p := fun v => ⟨a.y v, by simp [P]⟩
            p' := fun v => ⟨b.y v, by simp [P]⟩
            hp := fun _ => rfl
            hp' := fun _ => rfl
            A := fun z x x' => ∏ j with q' j = z, A j x x'
            loc := fun z x₁ x₂ x₁' x₂' h h' => prod_congr rfl fun j hj => ?_ }, fun x x' => ?_⟩
  · have hj':q' j = z := (mem_filter.1 hj).2
    exact loc j _ _ _ _ (fun v hvAux => h v (hj' ▸ Subtype.ext hvAux)) fun v hvAux => h' v (hj' ▸ Subtype.ext hvAux)
  · exact prod_fiberwise univ q' _
/-- 化简得a.MatIsSymmCases b -/
theorem prodLoc {J:Type} [Fintype J] (q:J → EuPl) (A:J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc: ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂')
    (hT: ∀ x, a.T x = ∑ x', (∏ j, A j x x')*b.T x')
    (hw: ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.suppLeUniv x ≤ b.suppLeUniv x'):a.MatIsSymmCases b := by
  obtain ⟨S, hS⟩ := prod59 a b q A loc
  refine ⟨S, fun x => by simp only [hS, hT x], fun x x' h h' => hw x x' h ?_⟩
  rw [← hS]
  exact prod_ne_zero_iff.2 fun z _ => h' z
/-- 要求r x₁ v'=r x₂ v' -/
def Loc (a b:kronT) (r:(∀ v, a.X v) → ∀ v, b.X v):Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'
/-- 化简得a.ZXH b -/
theorem keyZero (r:(∀ v, a.X v) → ∀ v, b.X v) (hr:Loc a b r) (hT: ∀ x, a.T x = b.T (r x))
    (hw: ∀ x, a.T x ≠ 0 → a.suppLeUniv x ≤ b.suppLeUniv (r x)):a.ZXH b := by
  classical
  have key: ∀ x x', (∏ v, if x' v = r x v then (1:ℚ) else 0) = if x' = r x then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine kronT.MatIsSymmCases.evalNe (prodLoc b.y (fun v x x' => if x' v = r x v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hr v x₁ x₂ h, h' v rfl]
  · intro x
    simp [key, hT]
  · intro x x' h h'
    obtain rfl:x' = r x := by simpa [key] using h'
    exact hw x (hT x ▸ h)
/-- 分类得a.ZXH b -/
theorem push3 (m:(∀ v, b.X v) → ∀ v, a.X v) (hm:Loc b a m)
    (inj: ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂) (hT: ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (gEqInl: ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x) (hw: ∀ x, b.T x ≠ 0 → a.suppLeUniv (m x) ≤ b.suppLeUniv x) :
    a.ZXH b := by
  classical
  have key: ∀ x x', (∏ v, if x v = m x' v then (1:ℚ) else 0) = if x = m x' then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine kronT.MatIsSymmCases.evalNe (prodLoc a.y (fun v x x' => if x v = m x' v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hm v x₁' x₂' h', h v rfl]
  · intro x
    simp only [key]
    by_cases hx: ∃ x', b.T x' ≠ 0 ∧ m x' = x
    · obtain ⟨x', hx', rfl⟩ := hx
      rw [sum_eq_single x', ite_eq_left rfl, one_mul, hT x' hx']
      · intro x'' _ hNeA
        by_cases h0:b.T x'' = 0
        · rw [h0, mul_zero]
        · rw [ite_eq_right fun e => hNeA (inj _ _ h0 hx' e.symm), zero_mul]
      · simp
    · rw [not_not.1 fun h => hx (gEqInl x h)]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_cases h0:b.T x' = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_right fun e => hx ⟨x', h0, e.symm⟩, zero_mul]
  · intro x x' h h'
    obtain rfl:x = m x' := by simpa [key] using h'
    exact hw x' h
/-- 按定义得a.ZXH b∧b.ZXH a -/
theorem pushInj (r:(∀ v, a.X v) → ∀ v, b.X v) (hr:Loc a b r) (inj:Function.Injective r)
    (hT: ∀ x, a.T x = b.T (r x)) (gEqInl: ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw: ∀ x, a.T x ≠ 0 → a.suppLeUniv x = b.suppLeUniv (r x)):a.ZXH b ∧ b.ZXH a := by
  refine ⟨keyZero r hr hT fun x h => (hw x h).le, push3 r hr (fun _ _ _ _ e => inj e)
    (fun x _ => (hT x).symm) (fun x' h => ?_) fun x h => (hw x h).ge⟩
  obtain ⟨x, rfl⟩ := gEqInl x' h
  exact ⟨x, hT x ▸ h, rfl⟩
/-- 由prod_ite_zero推得sum103 -/
theorem sum103 (a:kronT) (g: ∀ v, a.X v → ℕ) (e:ℕ) (h: ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.evalIffShift fun x => if ∑ v, g v (x v) = e then a.T x else 0).TotalTop a := by
  classical
  have key: ∀ x x': ∀ v, a.X v, (∏ v, if x' v = x v then (Polynomial.X:Polynomial ℚ)^g v (x v) else 0) =
      if x' = x then Polynomial.X ^ ∑ v, g v (x v) else 0 := fun x x' => by
    rw [prod_ite_zero, prod_pow_eq_pow_sum]; simp [funext_iff]
  obtain ⟨S, hS⟩ := prod59 a a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X:Polynomial ℚ)^g v (x v) else 0)
    fun v x₁ x₂ x₁' x₂' h h' => by rw [h v rfl, h' v rfl]
  simp only [key] at hS
  refine ⟨S, e, fun (x: ∀ v, a.X v) i hi => ?_, fun (x: ∀ v, a.X v) x' _ h' => ?_⟩
  · change (∑ x', (∏ z, S.A z x x')*Polynomial.C (a.T x')).coeff i =
      if i = e then (if ∑ v, g v (x v) = e then a.T x else 0) else 0
    simp only [hS, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h0:a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | omega | simp
  · have h1: ∏ z, S.A z x x' ≠ 0 := prod_ne_zero_iff.2 fun z (_:z ∈ univ) => h' z
    rw [hS] at h1
    obtain rfl:x' = x := (ite_ne_right_iff.1 h1).1
    exact le_rfl
section recA
variable {ι:Type} {L:ι → Type} {X: ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i:ι} {T:(∀ l, X i l) → ℚ} {z: ∀ p:Σ i, L i, Option (X p.1 p.2)}
/-- 逐点得kronT.recA i T z=T x -/
theorem arAct21 {x: ∀ l, X i l} (h: ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (hx: ∀ l, z ⟨i, l⟩ = some (x l)) :
    kronT.recA i T z = T x := by
  classical
  rw [kronT.recA, ite_eq_left h, sum_eq_single x, ite_eq_left hx]
  · intro x' _ hNeA
    exact ite_eq_right fun h' => hNeA (funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l)))
  · simp
/-- 改写核对j条件 -/
theorem iteNeRightIffNeZeroNeNe (h:kronT.recA i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [kronT.recA] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨h1, x, ite_ne_right_iff.1 hx⟩
end recA
section addBd58
variable {V:Type} [Fintype V]
/-- 改写得dist (y u) (y v)≤Vleft y -/
theorem distLeVleft (y:V → EuPl) (u v:V):dist (y u) (y v) ≤ Vleft y := by
  rw [vleftEqRange]
  exact distBd47 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩
/-- 将dist值化为t-s -/
theorem distEqSub {s t:ℝ} (h:s ≤ t):dist (!₂[0, s]:EuPl) !₂[0, t] = t-s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]
/-- 用外延性证EuPl为零 -/
theorem onePtE2:(!₂[0, 0]:EuPl) = 0 := by
  ext i
  fin_cases i <;> rfl
/-- 将dist值化为t -/
theorem distEqT {t:ℝ} (h:0 ≤ t):dist (0:EuPl) !₂[0, t] = t := by
  rw [← onePtE2, distEqSub h, sub_zero]
/-- 用外延性得Vleft y≤s+Real.pi*R -/
theorem vleftLeAdd (y:V → EuPl) {s R:ℝ} (hs:0 ≤ s) (hR:0 ≤ R)
    (h: ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]):Vleft y ≤ s+Real.pi*R := by
  have hb:Bornology.IsBounded (Set.range ![(0:EuPl), !₂[0, s]]) := (Set.finite_range _).isBounded
  have h1:sinA (convexHull ℝ (Set.range ![(0:EuPl), !₂[0, s]])) = s := by
    rw [convexHullE hb, ← vleftEqRange, vleftEqDist, distEqT hs]
  have h0:(0:EuPl) ∈ convexHull ℝ (Set.range ![(0:EuPl), !₂[0, s]]) := subset_convexHull _ _ ⟨0, rfl⟩
  have ht:(!₂[0, s]:EuPl) ∈ convexHull ℝ (Set.range ![(0:EuPl), !₂[0, s]]) := subset_convexHull _ _ ⟨1, rfl⟩
  rw [vleftEqRange]
  refine (addBd43 (isBounded_convexHull.2 hb) hR ?_).trans_eq (by rw [h1])
  rintro _ ⟨v, rfl⟩
  rcases h v with hvAux | ⟨τ, hτ, hvAux⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  · refine ⟨y v, ?_, by rwa [dist_self]⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [hvAux, le_antisymm hτ.2 hτ.1]
      exact ht
    · have := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 ht (t := τ/s)
        ⟨div_nonneg hτ.1 hs, div_le_one_of_le₀ hτ.2 hs⟩
      convert this using 1
      rw [hvAux]
      ext i
      fin_cases i <;> simp [hs'.ne']
end addBd58
end APF.FlatR.BlankFlat
end
end

/- P.M33991 -/
section
open Finset
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
/-- 由open构造sa23 -/
def sa23 (T:(∀ v, X v) → ℚ) (A:Type) (z: ∀ p:V × A, X p.1):ℚ :=
  open Classical in ∑ x: ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0
/-- 用G.val控制和 -/
def PolyVleft (G:Flat) (T:(∀ v, X v) → ℚ) (y:V → EuPl) (c:ℝ):Prop :=
  ∀ (A:Type) [Fintype A] [DecidableEq A] [Nonempty A] (k:A → EuPl),
    G.val (labT T y)+c*Vleft k ≤ G.val (labT (sa23 T A) fun p => y p.1+k p.2)
/-- 要求PolyVleft G T y c -/
def SecIsSec (T:(∀ v, X v) → ℚ) (y:V → EuPl) (f₀ c:ℝ):Prop :=
  ∀ G:Flat, f₀ ≤ G.val (labT T y) → PolyVleft G T y c
section chain
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)]
/-- 逐分支定义inlInr23 -/
def inlInr23 (ξ:E → ℝ) (L:ℝ):Bool ⊕ E → EuPl
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]
open Classical in
/-- 用对数定义log26 -/
def log26 (T:(∀ v, X v) → ℚ) (v:Bool ⊕ E):ℝ := Real.log #{a:X v | ∃ x, T x ≠ 0 ∧ x v = a}
/-- 用商定义ioiLog -/
def ioiLog (T:(∀ v, X v) → ℚ) (ξ:E → ℝ):ℝ :=
  (∫ s in Set.Ioi (0:ℝ), ⨆ e, if s ≤ ξ e then log26 T (.inr e) else 0)/2
/-- 要求EquivChain含ne及值域 -/
structure EquivChain (T:(∀ v, X v) → ℚ) (ξ:E → ℝ) (Y:ℝ) (Γ:Type) [Group Γ]
    (ρ: ∀ v, Γ →* Equiv.Perm (X v)):Prop where
  ne:T ≠ 0
  valueNonneg_42:0 ≤ Y
  range: ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  zXY: ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain: ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv: ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans: ∀ (s:Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)
end chain
end APF.FlatR
end
end
