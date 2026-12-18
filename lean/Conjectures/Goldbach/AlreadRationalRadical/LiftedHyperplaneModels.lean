import Conjectures.Goldbach.AlreadRationalRadical.FiniteLoadBounds
import Conjectures.Goldbach.AlreadRationalRadical.ModularSubspaceLimits
import Conjectures.Goldbach.AlreadRationalRadical.TensorFrameNonvanishing

/-! 将有限域的超平面滤过提升到扩张模型，把相应配对表示为质量项与积分之和。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M12329 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace IsDnsTop
/-- 素幂滤过中有2≤p^(j+1) -/
theorem powBd21:2 ≤ p^(j+1) :=
  (Fact.out:p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)
/-- 将digitAt值化为n -/
theorem zMod26 (n:ℕ) (hn:n < p):digitAt p 0 ((n:ℕ):ZMod (p^(j+1))) = n := by
  have:n < p^(j+1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [digitAt, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]
/-- 将digitAt值化为c -/
theorem zModEqC (c:ZMod p):digitAt p 0 ((c.val:ℕ):ZMod (p^(j+1))) = c := by
  rw [zMod26 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
/-- 化简求reduceP的值 -/
theorem zEqFinsupp (l:ℕ):reduceP (bVec l:VecPow p j) = Finsupp.single l 1 := by
  have one:digitAt p 0 (1:ZMod (p^(j+1))) = 1 := by
    simpa using zMod26 (j := j) 1 (Fact.out:p.Prime).one_lt
  rw [reduceP, Finsupp.mapRange_single, one]
/-- 逐点证reduceP保持加法 -/
theorem zMod4 (a b:VecPow p j):reduceP (a+b) = reduceP a+reduceP b :=
  Finsupp.ext fun l => zMod5 (a l) (b l)
/-- 证明reduceP与数乘相容 -/
theorem zMod11 (c:ZMod (p^(j+1))) (a:VecPow p j):reduceP (c • a) = digitAt p 0 c • reduceP a :=
  Finsupp.ext fun l => zMod6 c (a l)
/-- 选取a使reduceP a=d -/
theorem zModEqD (d:FpSpace p): ∃ a:VecPow p j, reduceP a = d :=
  ⟨d.mapRange (fun c => ((c.val:ℕ):ZMod (p^(j+1)))) (by simp), Finsupp.ext fun l => zModEqC (d l)⟩
/-- 选取c实现c.1 (reduceP a)等式 -/
theorem filterE2 (g:stabPow p j): ∃ c:evGL p, ∀ a, c.1 (reduceP a) = reduceP (g.1 a) :=
  let ⟨b, _, hb, _⟩ := sgE (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
/-- 按定义，将column值化为bVec l -/
theorem rkLeDeg (l:ℕ):column (1:stabPow p j) l = bVec l := rfl
/-- 化简得reduceP (column g i)≠0 -/
theorem zNeZero (g:stabPow p j) (i:ℕ):reduceP (column g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := filterE2 g
  rw [← hc, zEqFinsupp]
  simp
/-- 化简证ZMod线性无关 -/
theorem liZMod2 {i i':ℕ} (h:i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1:FpSpace p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩
/-- 化简证使column g l与bVec l相等 -/
theorem rkIdId4 {i:ℕ} {a:VecPow p j} (ha: ¬ IsSuppBelow p i (reduceP a)) :
    ∃ g:stabPow p j, column g i = a ∧ ∀ l < i, column g l = bVec l := by
  have ind:LinearIndependent (ZMod p) fun l:Fin (i+1) =>
      reduceP ((Fin.snoc (fun l:Fin i => bVec l) a:Fin (i+1) → VecPow p j) l) := by
    have e := Fin.comp_snoc (reduceP:VecPow p j → FpSpace p) (fun l:Fin i => bVec l) a
    rw [← Function.comp_def reduceP, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, zEqFinsupp]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le:Submodule.span (ZMod p) (Set.range fun l:Fin i => (Finsupp.single l 1:FpSpace p)) ≤ coordSp p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := derE _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩
/-- 化简得IsSuppBelow p 0 d↔d=0 -/
theorem iffInfty {d:FpSpace p}:IsSuppBelow p 0 d ↔ d = 0 := by simp [IsSuppBelow]
/-- 化简证d非零 -/
theorem dNeZero2 {i:ℕ} {d:FpSpace p} (h: ¬ IsSuppBelow p i d):d ≠ 0 := by
  rintro rfl
  exact h (by simp [IsSuppBelow])
/-- 选取g使column g 0=a -/
theorem rkEqA {a:VecPow p j} (ha:reduceP a ≠ 0): ∃ g:stabPow p j, column g 0 = a :=
  (rkIdId4 (i := 0) (by rwa [iffInfty])).imp fun _ h => h.1
/-- 最终满足支撑条件 -/
theorem suppRange2 {R:Type} [Zero R] (a:ℕ →₀ R): ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
/-- 用coordSp p n控制张成空间 -/
theorem smBd37 {d:FpSpace p} {n:ℕ} (h:d.support ⊆ Finset.range n):Submodule.span (ZMod p) {d} ≤ coordSp p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h
/-- 最终满足张成空间条件 -/
theorem smBd6 (d:FpSpace p): ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ coordSp p n :=
  (suppRange2 d).mono fun _ => smBd37
/-- 选取φ满足NZFS -/
theorem isHomIffCl {d:FpSpace p} (hd:d ≠ 0): ∃ φ:FpDual p, NZFS p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']
/-- 化简得NZFS p (Finsupp.lapply i) -/
theorem finsuppLapply2 (i:ℕ):NZFS p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)
/-- 由单调性证明finsuppEqZero2 -/
theorem AtTopMod.finsuppEqZero2 {φ:FpDual p} (hφ:NZFS p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)
/-- 分情形，将复合写作φ值 -/
theorem toLinMap2 {g:stabPow p j} {i:ℕ} (hg:stabGL.ActsBelow g i) {c:evGL p} (hc: ∀ a, c.1 (reduceP a) = reduceP (g.1 a))
    {φ:FpDual p} (hφ:FinsuppSingle2 p i φ):φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have valBd4: ∀ d:FpSpace p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e:φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← zEqFinsupp (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [valBd4 (reduceP (column g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), zEqFinsupp, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm
/-- 逐分支定义oneMod27 -/
def oneMod27 (j:ℕ):OnePoint (ZMod p) → VecPow p j
  | OnePoint.infty => bVec 1
  | (s:ZMod p) => bVec 0+((s.val:ℕ):ZMod (p^(j+1))) • bVec 1
/-- 逐分支定义oneMod28 -/
def oneMod28 (j:ℕ):OnePoint (ZMod p) → VecPow p j
  | OnePoint.infty => bVec 0
  | (_:ZMod p) => bVec 1
omit [Fact p.Prime] in
/-- 分情形，把evenFm化为oneMod -/
theorem inftyEq (v:OnePoint (ZMod p)):evenFm (oneMod27 j v) = oneMod (evenFm (bVec 0)) (evenFm (bVec 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (fmEqSym evenEmb _ _).trans (by rw [mulEqMvP]; rfl)
omit [Fact p.Prime] in
/-- 分情形，把evenFm化为oneMod2 -/
theorem smMod8 (v:OnePoint (ZMod p)):evenFm (oneMod28 j v) = oneMod2 (evenFm (bVec 0)) (evenFm (bVec 1)) v := by
  cases v <;> rfl
/-- 分情形，把reduceP化为oneMod9 -/
theorem zEqFinsupp3 (v:OnePoint (ZMod p)) :
    reduceP (oneMod27 j v) = oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact zEqFinsupp 1
  | coe s => exact (zMod4 _ _).trans (by rw [zMod11, zModEqC, zEqFinsupp, zEqFinsupp]; rfl)
omit [Fact p.Prime] in
/-- 由hl推得suppRange3 -/
theorem suppRange3 (v:OnePoint (ZMod p)) :
    (oneMod27 j v).support ⊆ Finset.range 2 ∧ (oneMod28 j v).support ⊆ Finset.range 2 := by
  have s: ∀ l < 2, (bVec l:VecPow p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩
/-- 选取g满足column -/
theorem rk8 (v:OnePoint (ZMod p)): ∃ g:stabPow p j, column g 0 = oneMod27 j v ∧ column g 1 = oneMod28 j v ∧
    Submodule.span (ZMod (p^(j+1))) (column g '' (({0, 1}:Finset ℕ):Set ℕ)) =
      Submodule.span (ZMod (p^(j+1))) (column (1:stabPow p j) '' (({0, 1}:Finset ℕ):Set ℕ)) := by
  have ind:LinearIndependent (ZMod p) fun l:Fin 2 => reduceP ((![oneMod27 j v, oneMod28 j v]:Fin 2 → VecPow p j) l) := by
    have e:(fun l:Fin 2 => reduceP ((![oneMod27 j v, oneMod28 j v]:Fin 2 → VecPow p j) l)) =
        ![reduceP (oneMod27 j v), reduceP (oneMod28 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, zEqFinsupp3]
    cases v with
    | infty => simpa [oneMod9, oneMod28, zEqFinsupp] using liZMod2 (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [oneMod9, oneMod28, zEqFinsupp] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := derE _ ind Fin.valEmbedding
  have h₀:column g 0 = oneMod27 j v := hg 0
  have h₁:column g 1 = oneMod28 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, rkLeDeg]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, oneMod27, oneMod28]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a*s.val+b, by module⟩
    · exact ⟨a, b-a*s.val, by module⟩
end IsDnsTop
end APF.ResGeo
end
end

/- P.M91656 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace IsDnsTop
/-- 把moveVar化为coordVar -/
theorem locEqCoord2 (g:stabPow p j) (i:ℕ) :
    moveVar (stabRenaming _ evenEmb g)⁻¹ (evenFm (column g i)) = coordVar (p^(j+1)) (evenEmb i) := by
  rw [← map_inv, matZModE2 evenEmb powBd21, ← finsuppEqCoord]
  exact congrArg _ (g.1.symm_apply_apply _)
/-- 推出LocU (evenFm (column g i)) -/
theorem smRk6 (g:stabPow p j) (i:ℕ):LocU (evenFm (column g i)) := smZMod15 (zNeZero g i)
/-- 推出(matMod evenEmb g i).sr3 y -/
theorem sr62 {g:stabPow p j} {i:ℕ} {y:W.M.F} (hy:StabFix (evenFm (column g i)) y):(matMod evenEmb g i).sr3 y :=
  hy.on (le_of_eq (smRk2 g i).symm)
/-- 由同余性证属于像的判据 -/
theorem imIff2 {q i:ℕ} {s:Finset ℕ}:coordIdx q (evenEmb i) ∈ s.image (fun l => coordIdx q (evenEmb l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => coordIdx q (evenEmb l)) fun _ _ e => evenEmb.injective (congrArg Prod.snd e)
/-- 属于coordIndices的判据 -/
theorem iffRight {q n i:ℕ}:coordIdx q (evenEmb i) ∈ coordIndices q evenEmb n ↔ i < n := imIff2.trans Finset.mem_range
/-- 由单调性验证RenamingDisjoint -/
theorem rangeIm3 {g:stabPow p j} {i n:ℕ} (hg:stabGL.ActsBelow g n) (hi:i < n) {y:W.M.F}
    (hy:(matMod evenEmb g i).sr3 y):RenamingDisjoint (coordIndices (p^(j+1)) evenEmb n) y := by
  have := (RenamingDisjoint.mono hy (Finset.singleton_subset_iff.2 (iffRight.2 hi))).renaming (renamingMod evenEmb powBd21 hg)
  rwa [matMod, smul_inv_smul] at this
/-- 逐点验证DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) :=
  fun _ _ h => funext fun n => h n n.2
variable [W.IsDense]
/-- 推出(matMod evenEmb g i).saMvP W y -/
theorem depDepends {g:stabPow p j} {i:ℕ} {σ:Type} [Fintype σ] (ι:σ → ℕ) (hι: ∀ α, ι α ≠ i) {y:W.M.F}
    (hy:StabFix (fun ω α => evenFm (column g (ι α)) ω) y):(matMod evenEmb g i).saMvP W y := by
  have dep:DependsOn (moveVar (stabRenaming _ evenEmb g)⁻¹ fun ω α => evenFm (column g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => coordIdx (p^(j+1)) (evenEmb l):Finset MAI):Set MAI) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (locEqCoord2 g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coordVar, coordVar, e _ (Finset.mem_coe.2 (imIff2.2 (by simp)))]
  refine ((hy.smul _).renamingZ dep).exMvPEval ?_
  rw [matMod, Finset.disjoint_singleton_left, imIff2]
  simpa using hι
/-- 推出(matMod evenEmb g i).saMvP W y -/
theorem mono12 {g:stabPow p j} {i l:ℕ} (hl:l ≠ i) {y:W.M.F} (hy:StabFix (evenFm (column g l)) y) :
    (matMod evenEmb g i).saMvP W y :=
  depDepends (fun _:Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())
/-- 推出(matMod evenEmb g i).saMvP W y -/
theorem monoSetoid {g:stabPow p j} {i:ℕ} (hg: ∀ l < i, column g l = bVec l) {y:W.M.F}
    (hy:StabFix (smSz (coordIndices (p^(j+1)) evenEmb i)) y):(matMod evenEmb g i).saMvP W y := by
  refine depDepends (fun l:Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have:Setoid.ker (fun ω (l:Fin i) => coordVar (p^(j+1)) (evenEmb l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, evenFm, finsuppEqCoord] at this
  rw [rangeGtCoord evenEmb powBd21 i] at this
  exact this
/-- 推出(matMod evenEmb g i).saMvP W y -/
theorem fixMod {g:stabPow p j} {i n:ℕ} (hg:stabGL.ActsBelow g n) (hi:i < n) {I:Finset MAI}
    (hI:Disjoint (coordIndices (p^(j+1)) evenEmb n) I) {y:W.M.F} (hy:RenamingDisjoint I y):(matMod evenEmb g i).saMvP W y := by
  have fix:(stabRenaming _ evenEmb g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (renamingMod evenEmb powBd21 hg) hI.symm).symm
  rw [InrD.saMvP, matMod, fix]
  exact hy.exMvPEval (hI.mono_left (Finset.singleton_subset_iff.2 (iffRight.2 hi)))
/-- 化简证核对box对cPair的影响 -/
theorem mat362 {B:InrD} {x y u:W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y) (hu:B.saMvP W u) :
    cPair (APF.RMA.box x y) u = cPair y u := by
  have cone:BoxSum (Set.range fun c:ℝ≥0 => c • x) :=
    ⟨⟨0, RMA.valEqZero3 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c*a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a+b, (add5 a b x).symm⟩⟩
  have := dist23 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (subrIsCl B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1
/-- 选取𝒦满足SmulInfixl -/
theorem isFinGtIndicator (g:stabPow p j) (s:Finset ℕ) {x:ℕ → W.M.F} (hx: ∀ l, IsPolar (x l) ∧ StabFix (evenFm (column g l)) (x l)) :
    ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := matCondMem (iffIndep.1 (smModGt g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l:s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩
/-- 把boxSum s x化为APF.RMA.box -/
theorem span59 (g:stabPow p j) {s:Finset ℕ} {i:ℕ} (hi:i ∈ s) {x:ℕ → W.M.F}
    (hx: ∀ l, IsPolar (x l) ∧ StabFix (evenFm (column g l)) (x l)):boxSum s x = (APF.RMA.box (x i) (boxSum (s.erase i) x)) := by
  obtain ⟨𝒦, h, h'⟩ := isFinGtIndicator g s hx
  rw [← span4 h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
omit [W.IsDense] in
/-- 改写得boxSum s x=boxSum s y -/
theorem spanE {s:Finset ℕ} {x y:ℕ → W.M.F} (e: ∀ l ∈ s, x l = y l):boxSum s x = boxSum s y := by
  rw [boxSum, boxSum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]
/-- 选取I满足RenamingDisjoint -/
theorem exDisjointIm {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) {φ:FpDual p}
    (hφ:NZFS p φ) {n:ℕ} (hn:FinsuppSingle2 p n φ) :
    ∃ I, Disjoint (coordIndices (p^(j+1)) evenEmb n) I ∧ RenamingDisjoint I (hypFilt D η l G φ) := by
  obtain ⟨m, hm⟩ := (AtTopMod.finsuppEqZero2 hφ).exists
  refine ⟨_, ?_, (matEqIm h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [iffRight, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)
variable {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
include h hG
/-- 推出CtrEqv (G.up (j+1)) -/
theorem eqvReflMat:CtrEqv (G.up (j+1)) := (hG.matGtBase h j.le_succ).1
/-- 构造IsPolar所需见证 -/
theorem matSmMod {a:VecPow p j} (ha:reduceP a ≠ 0) :
    IsPolar (G.up (j+1) (evenFm a)) ∧ StabFix (evenFm a) (G.up (j+1) (evenFm a)) :=
  ⟨(eqvReflMat h hG).isCentered _ (smZMod15 ha), (eqvReflMat h hG).eqv.evalEqU (smZMod15 ha)⟩
omit h in
/-- 构造IsPolar所需见证 -/
theorem matSmMod2 {a:VecPow p j} (ha:reduceP a ≠ 0):IsPolar (lowExt G (evenFm a)) ∧ StabFix (evenFm a) (lowExt G (evenFm a)) :=
  ⟨hG.eqvInd.isCentered _ (smZMod15 ha), hG.eqvInd.eqv.evalEqU (smZMod15 ha)⟩
omit h hG in
/-- 构造IsPolar所需见证 -/
theorem matSmMod3 {a:VecPow p j} (ha:reduceP a ≠ 0):IsPolar (offDigits D η l j (evenFm a)) ∧ StabFix (evenFm a) (offDigits D η l j (evenFm a)) :=
  ⟨(IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).isCentered _ (smZMod15 ha), (IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).eqv.evalEqU (smZMod15 ha)⟩
/-- 把幂化为积 -/
theorem powEqMul5 {a:VecPow p j} (ha:reduceP a ≠ 0):radius (G.up (j+1) (evenFm a))^2 = j*winMass η :=
  hG.powEqRk h ((smZMod15 ha).comp (polyMod j.le_succ))
/-- 核验素幂滤过中的matMod -/
theorem eraseA (g:stabPow p j) (i:ℕ) (s:Finset ℕ):(matMod evenEmb g i).saMvP W (colBoxSum G g (s.erase i)) :=
  (matMod evenEmb g i).cl4.1.spanA fun k hk =>
    mono12 (Finset.ne_of_mem_erase hk) (matSmMod h hG (zNeZero g k)).2
/-- 改写证明rangeEqMod -/
theorem rangeEqMod (g:stabPow p j) (i:ℕ): ∀ᶠ n in atTop,
    coordSum G n = (APF.RMA.box (G.up (j+1) (evenFm (column g i))) (colBoxSum G g ((Finset.range n).erase i))) := by
  filter_upwards [sgEqRenaming h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact span59 g (Finset.mem_range.2 hi) fun k => matSmMod h hG (zNeZero g k)
/-- 由同余性证明oneEqMod -/
theorem oneEqMod (g:stabPow p j) (i:ℕ): ∀ᶠ n in atTop, spFil G (Submodule.span (ZMod p) {reduceP (column g i)}) n =
    (APF.RMA.box (lowExt G (evenFm (column g i))) (colBoxSum G g ((Finset.range n).erase i))) := by
  filter_upwards [stabGL.atTopSg g, eventually_gt_atTop i] with n hn hi
  rw [onePtE3 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, adaptedSum,
    span59 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), colBoxSum]
  · exact congrArg _ (spanE fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [matSmMod2 hG (zNeZero g k), matSmMod h hG (zNeZero g k)]
/-- 按定义证明matE132 -/
theorem matE132 {g:stabPow p j} {i:ℕ} {u:W.M.F} (hu:(matMod evenEmb g i).saMvP W u): ∀ᶠ n in atTop,
    cPair (spFil G (Submodule.span (ZMod p) {reduceP (column g i)}) n) u = cPair (coordSum G n) u ∧
    cPair (colBoxSum G g ((Finset.range n).erase i)) u = cPair (coordSum G n) u := by
  filter_upwards [rangeEqMod h hG g i, oneEqMod h hG g i] with n hV hz
  have hf := matSmMod2 hG (zNeZero g i)
  have hG' := matSmMod h hG (zNeZero g i)
  rw [hV, hz, mat362 hf.1 (sr62 hf.2) (eraseA h hG g i _) hu,
    mat362 hG'.1 (sr62 hG'.2) (eraseA h hG g i _) hu]
  exact ⟨rfl, rfl⟩
/-- 化简证最终满足积条件 -/
theorem matEqMul41 {a:VecPow p j} (ha:reduceP a ≠ 0) {x:PPF W (j+1)} (hx:Eqv x) (hle:Le x (entF W))
    (hip: ∀ L, LocU L → cPair (x L) (G.up (j+1) L) = j*winMass η): ∀ᶠ n in atTop, cPair (coordSum G n) (x (evenFm a)) = j*winMass η := by
  obtain ⟨g, rfl⟩ := rkEqA ha
  filter_upwards [finsuppSingle4 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    matEqSum5 h hG g (Finsupp.single 0 ((1:ℝ≥0):ℝ))] with n hn e
  rw [hn.2, e]
  simp
/-- 最终满足积条件 -/
theorem matEqMul7 {a:VecPow p j} (ha:reduceP a ≠ 0): ∀ᶠ n in atTop, cPair (coordSum G n) (lowExt G (evenFm a)) = j*winMass η :=
  matEqMul41 h hG ha hG.eqvInd.eqv (hG.eqvEqv h) fun _ hL => (hG.mat57 h hL).1
/-- 最终满足积条件 -/
theorem matEqMul20 {a:VecPow p j} (ha:reduceP a ≠ 0): ∀ᶠ n in atTop, cPair (coordSum G n) (entF W (evenFm a)) = j*winMass η :=
  matEqMul41 h hG ha eqvSm sm68 (hG.matGtBase h j.le_succ).2.2.2.2.1
/-- 改写证最终满足积条件 -/
theorem matEqMul8 {a:VecPow p j} (ha:reduceP a ≠ 0): ∀ᶠ n in atTop, cPair (coordSum G n) (G.up (j+1) (evenFm a)) = j*winMass η :=
  (suppRange2 a).mono fun n hn => by rw [← oneEqRenaming h hG, matEqMul3 h hG bot_le ha hn]
/-- 将cPair化为积 -/
theorem matEqMul4 (n:ℕ):cPair (coordSum G n) (coordSum G n) = n*(j*winMass η) := by
  rw [← oneEqRenaming h hG, (matEqRk h hG bot_le bot_le).1]
  simp
/-- 将cPair化为积 -/
theorem rangeRenamingEqMul {BsA:Submodule (ZMod p) (FpSpace p)} {n:ℕ} (hB:BsA ≤ coordSp p n) :
    cPair (coordSum G n) (spFil G BsA n) = n*(j*winMass η) := by
  rw [← oneEqRenaming h hG, (matEqRk h hG bot_le hB).1]
  simp
/-- 把幂化为和 -/
theorem oneEqLog {d:FpSpace p} (hd:d ≠ 0) {n:ℕ} (hB:Submodule.span (ZMod p) {d} ≤ coordSp p n) :
    radius (spFil G (Submodule.span (ZMod p) {d}) n)^2 = n*(j*winMass η)+Real.log p := by
  rw [← matEqPow, (matEqRk h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp
/-- 构造UnifDiff所需见证 -/
theorem rangeOnePt2 (d:FpSpace p):UnifDiff (coordSum G) (spFil G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (smBd6 d).exists
  rangeOnePt h hG hn
end IsDnsTop
end APF.ResGeo
end
end

/- P.M62245 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace LiftingModel
variable (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ)
open IsDnsTop
omit [W.IsDense] in
/-- 推出radius (O.embed u)=radius u -/
theorem matIdEq2 (u:W.M.F):radius (O.embed u) = radius u := (L2F.mat18 _ _ _ u u).2
omit [W.IsDense] in
/-- 用cPair控制cPair u u' -/
theorem matBd8 (u u':W.M.F):cPair u u' ≤ cPair (O.embed u) (O.embed u') := (L2F.mat18 _ _ _ u u').1
include h hG
/-- 由单调性证cPair非负 -/
theorem matNonneg6 {d:FpSpace p} (hd:d ≠ 0) {u:W.M.F}
    (hu: ∀ᶠ n in atTop, cPair (coordSum G n) u ≤ cPair (spFil G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ cPair (O.embed u) (O.Z.F 1 d) := by
  rw [O.F_one_eq_low d hd, matE]
  exact O.T.rLeMat (rangeOnePt2 h hG d) u (hu.mono fun _ => sub_nonneg.2)
/-- 推出radius (O.Z.F 1 d)^2=Real.log p -/
theorem powEqLog2 {d:FpSpace p} (hd:d ≠ 0):radius (O.Z.F 1 d)^2 = Real.log p := by
  rw [O.F_one_eq_low d hd, O.T.powEqRk2 (rangeOnePt2 h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [smBd6 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, intIoi, oneEqLog h hG hd hn, ← matEqPow, matEqMul4 h hG, matE, rangeRenamingEqMul h hG hn]
  congr 1
  ring
/-- 推出O.Z.m.real Set.univ=Real.log p -/
theorem realEqLog:O.Z.m.real Set.univ = Real.log p := by
  have hd:(Finsupp.single 0 1:FpSpace p) ≠ 0 := by simp
  have := O.Z.matEqInt (γ := 1) (γ' := 1) (IsBddWt.const 1) (IsBddWt.const 1) hd
  rw [matEqPow, O.powEqLog2 h hG hd] at this
  simp [this]
/-- 线性组合得O.Z.SuccCond (O.G' a) -/
theorem succ2 {a:VecPow p j} (ha:reduceP a ≠ 0):O.Z.SuccCond (O.G' a) := by
  refine O.Z.succ4 (fun d hd => O.matNonneg6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [smBd6 d, suppRange2 a, matEqMul8 h hG ha] with n hn ha' e
    rw [e, matEqMul3 h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((AtTopMod.finsuppEqZero2 hφ).and (suppRange2 a)).exists
    have one:stabGL.ActsBelow (1:stabPow p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨topA, -, -, -, comapBdL⟩ := suppRange h hG one
    have e := (topA.sEqStep _).1 (comapBdL a ha ha')
    have e₁:cPair (G.up (j+1) (evenFm a)) (Vf G n) = j*winMass η := by rw [matE, Vf, matEqMul3 h hG le_rfl ha ha']
    have e₂:cPair (G.up (j+1) (evenFm a)) (spFil G (LinearMap.ker φ ⊓ coordSp p n) n) = j*winMass η := by
      rw [matE, matEqMul3 h hG inf_le_right ha ha']
    rw [O.H_one_eq_embed φ hφ, finsuppSingle h hG hφ hn]
    refine le_trans (le_trans ?_ (matBd _ _ _)) (O.matBd8 _ _)
    linarith
/-- 化简得O.Z.SuccCond (O.embed y) -/
theorem succ5 {y:W.M.F} (hy:SmDepends p j y):O.Z.SuccCond (O.embed y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have disjointSpan: ∀ s:Finset ℕ, Disjoint (s.image fun i => coordIdx (p^(j+1)) (evenEmb i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero: ∀ n, ∀ BsA ≤ coordSp p n, cPair (spFil G BsA n) y = 0 := fun n BsA hB =>
    matEqZero6 (disjointSpan _) (matNonneg2 h hG hB).1 ((matNonneg2 h hG hB).2.1.renamingZ (dependsSz _)) hI
  refine O.Z.succ4 (fun d hd => O.matNonneg6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [smBd6 d] with n hn
    rw [← oneEqRenaming h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (AtTopMod.finsuppEqZero2 hφ).exists
    have on := (matEqIm h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.H_one_eq_embed φ hφ, matE]
    exact (matEqZero6 (disjointSpan _) (matEqIm h hG hφ).1 on hI).ge.trans (O.matBd8 _ _)
/-- 构造L2F.IsOpp所需见证 -/
theorem rkRange2 (g:stabPow p j) (i:ℕ):L2F.IsOpp (O.G' (column g i)) (O.lowRange g i) := by
  have hG' := matSmMod h hG (zNeZero g i)
  have hRangeRenaming:UnifDiff (coordSum G) (coordSum G) := (ofForallTopGt (coordSum G) 0).congr (Eventually.of_forall fun _ => xIdL _)
  have e: ∀ᶠ n in atTop, coordSum G n = (APF.RMA.box (colBoxSum G g ((Finset.range n).erase i)) (G.up (j+1) (evenFm (column g i)))) :=
    (rangeEqMod h hG g i).mono fun _ hn => hn.trans (boxMidEqL _ _)
  rw [L2F.IsOpp, boxMidEqL, lowRange, O.T.low5 (rangeGtRange h hG g i) (hRangeRenaming.congr e), ← O.T.lowE2 hRangeRenaming e,
    O.T.lowEqZero]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (smulBoxGe (colBoxSum G g ((Finset.range n).erase i)) (G.up (j+1) (evenFm (column g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩
/-- 用cPair控制r -/
theorem rLeMat2 (g:stabPow p j) (i:ℕ) {u:W.M.F} {r:ℝ}
    (hu: ∀ᶠ n in atTop, r ≤ cPair (colBoxSum G g ((Finset.range n).erase i)) u-cPair (coordSum G n) u) :
    r ≤ cPair (O.embed u) (O.lowRange g i) := by
  rw [matE]
  exact O.T.rLeMat (rangeGtRange h hG g i) u hu
/-- 构造L2F.stepCan所需见证 -/
theorem rkEqZero (g:stabPow p j) (i:ℕ):L2F.IsOpp (O.G' (column g i)) (O.lowRange g i) ∧
    ∀ u, (matMod evenEmb g i).saMvP W u → L2F.stepCan (O.G' (column g i)) (O.lowRange g i) (O.embed u) ∧ cPair (O.G' (column g i)) (O.embed u) = 0 := by
  have topA := O.rkRange2 h hG g i
  refine ⟨topA, fun u hu => ?_⟩
  have hG' := matSmMod h hG (zNeZero g i)
  have h₁:0 ≤ cPair (O.G' (column g i)) (O.embed u) := (matEqZero8 hG'.1 (sr62 hG'.2) hu).ge.trans (O.matBd8 _ _)
  have h₂ := O.rLeMat2 h hG g i ((matE132 h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := topA.matNonpos (O.embed u)
  rw [topA.sEqStep, matE (O.G' _)] at *
  constructor <;> linarith
/-- 把O.embed化为APF.RMA.box -/
theorem xLeExp {a:VecPow p j} (ha:reduceP a ≠ 0):O.embed (lowExt G (evenFm a)) = (APF.RMA.box (O.G' a) (O.Z.F 1 (reduceP a))) := by
  have e: ∀ᶠ n in atTop, (APF.RMA.box (lowExt G (evenFm a)) (coordSum G n)) =
      (APF.RMA.box (spFil G (Submodule.span (ZMod p) {reduceP a}) n) (G.up (j+1) (evenFm a))) :=
    (suppRange2 a).mono fun _ => smEqOnePt h hG ha
  rw [boxMidEqL, O.F_one_eq_low _ ha, O.T.low5 (rangeOnePt2 h hG _) ((ofForallTopGt _ _).congr e), ← O.T.lowE2 (ofForallTopGt _ _) e,
    ← O.T.embed_eq_low]
  filter_upwards [e, matEqMul7 h hG ha, matEqMul8 h hG ha, smBd6 (reduceP a)] with n hn hf hG' hB
  rw [← hn, hG', rangeRenamingEqMul h hG hB, (smulBoxGe (lowExt G (evenFm a)) (coordSum G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, matEqMul4 h hG, add_comm]
end LiftingModel
end APF.ResGeo
end
end

/- P.M90392 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace IsDnsTop
omit [W.IsDense] in
/-- 逐项时用cPair控制和式 -/
theorem sumBd10 {M:FMS.{0} (PFC p)} (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) (s) (u:M.F) :
    ∑ v ∈ C, cPair (z v) u ≤ cPair (fibZMod p C z s) u := by
  refine le_trans (le_of_eq ?_) (matBd6 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (ptEmb p).injective v]
omit [W.IsDense] in
/-- 改写证oneMod9非零 -/
theorem finsuppNeZero (v:OnePoint (ZMod p)):oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := rk8 (j := 0) v
  rw [← zEqFinsupp3 (j := 0), ← hg]
  exact zNeZero g 0
omit [W.IsDense] in
/-- 将B.univFinsupp化为幂 -/
theorem univEqUniv {M:FMS.{0} (PFC p)} (B:WtModel p M) (c:ℝ≥0):B.univFinsupp c = radius (fibZMod p Finset.univ
    (fun v => B.F (c • 1) (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty)^2 := by
  have one:IsBddWt p 1 := IsBddWt.const 1
  simp only [B.smulEq one c (finsuppNeZero _), WtModel.univFinsupp]
omit [W.IsDense] in
/-- 验证素幂滤过的LocU -/
theorem smRk:LocU (pairV (evenFm (bVec 0:VecPow p j)) (evenFm (bVec 1:VecPow p j))) :=
  (smModGt (1:stabPow p j) (Fin.valEmbedding (n := 2))).comp (uniqueSymmApply (piFinTwoEquiv fun _ => _))
/-- 证明liftFil与数乘相容 -/
theorem star5 (c:ℝ≥0) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    liftFil D η l j c (c • γ) L = c • liftFil D η l j 1 γ L := by
  have e:liftWt η l j c (c • γ) = c • liftWt η l j 1 γ := by
    funext i μ
    simp only [liftWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [liftFil, e]
  have coneMemNe := exactsConst (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (spanRange coneMemNe coneMemNe c hL).2.1
/-- 由lab构造oneMod11 -/
def oneMod11 (G:PPF W j) (c:ℝ≥0):OnePoint (ZMod p) → W.M.F :=
  lab (fun L => c • lowExt G L) (fun L => c • G.up (j+1) L) (evenFm (bVec 0)) (evenFm (bVec 1))
omit [W.IsDense] in
/-- 把oneMod11化为APF.RMA.box -/
theorem smMod16 (c:ℝ≥0) (v:OnePoint (ZMod p)) :
    oneMod11 G c v = (APF.RMA.box (c • lowExt G (evenFm (oneMod27 j v))) (c • G.up (j+1) (evenFm (oneMod28 j v)))) := by
  rw [inftyEq, smMod8]
  rfl
variable (h:WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
set_option maxHeartbeats 800000 in
/-- 用和控制幂 -/
theorem univBd2 (c:ℝ≥0):radius (fibZMod p Finset.univ (oneMod11 G c) OnePoint.infty)^2 ≤
    2*((Finset.univ:Finset (OnePoint (ZMod p))).card*c)^2*(j*winMass η)+(D.B evenEmb).univFinsupp c := by
  have one:IsBddWt p 1 := IsBddWt.const 1
  have eqv: ∀ {x:PPF W (j+1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have opTgt: ∀ {Ξ x y:W.M.F}, IsAsymptotic Ξ x y → IsAsymptotic Ξ (c • x) (c • y) := fun hn => by
    rw [IsAsymptotic, distMes, hn, mul_zero]
  have zero: ∀ L, LocU L → liftFil D η l j c 0 L = c • liftFil D η l j 1 0 L := fun L hL => by
    rw [← star5 (γ := 0) c (IsBddWt.const 0) hL, smul_zero]
  have := (spanGeMat2 (D := D) h (one.smul c) (eqv hG.eqvInd.eqv) (eqv (eqvReflMat h hG).eqv)
    (fun L hL => star5 (D := D) c one hL ▸ opTgt (hG.mat207 h hL).1)
    (fun L hL => zero L hL ▸ opTgt (hG.mat207 h hL).2)
    smRk Finset.univ OnePoint.infty).1
  rwa [univEqUniv, (powEqInt2 _).choose_spec.2.2 _ _ _ _ (liZMod2 zero_ne_one) _ (one.smul c), D.m_B,
    D.mes2 (by linarith [h.seven_le])]
/-- 构造AtTopMat所需见证 -/
theorem finsuppSingle16 (g:stabPow p j) (i:ℕ) (c:ℝ≥0):AtTopMat G g (Finsupp.single i c) (c • lowExt G (evenFm (column g i))) ∧
    AtTopMat G g (Finsupp.single i c) (c • G.up (j+1) (evenFm (column g i))) := by
  have eqv: ∀ {x:PPF W (j+1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨finsuppSingle4 h hG g i (eqv hG.eqvInd.eqv) ((hG.eqvEqv h).smul c) fun L hL => ?_,
    finsuppSingle4 h hG g i (eqv (eqvReflMat h hG).eqv) ((hG.matGtBase h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [mat4, (hG.mat57 h hL).1]
  · rw [mat4, matEqPow, PPF.up, hG.powEqRk h (hL.comp (polyMod j.le_succ))]
/-- 构造AtTopMat所需见证 -/
theorem finsuppSingle22 (c:ℝ≥0) (v:OnePoint (ZMod p)) :
    AtTopMat G 1 (Finsupp.single 0 (c:ℝ)+Finsupp.single 1 (c:ℝ)) (oneMod11 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := rk8 (j := j) v
  have β: ∀ i, (Finsupp.single 0 (c:ℝ)+Finsupp.single 1 (c:ℝ):ℕ →₀ ℝ) i =
      if i ∈ ({0, 1}:Finset ℕ) then (c:ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [smMod16, ← h₀, ← h₁]
  exact ((finsuppSingle16 h hG g 0 c).1.box h hG (finsuppSingle16 h hG g 1 c).2).congr
    (onesFinsuppEq (W := W) g 1 _ _ span c _ _ β β)
end IsDnsTop
namespace LiftingModel
variable (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G)
open IsDnsTop
include h hG
omit h hG [W.IsDense] in
/-- 用数乘定义eqv8 -/
def eqv8 (c:ℝ≥0) (v:OnePoint (ZMod p)):O.T.N.F := c • (APF.RMA.box (O.G' (oneMod28 j v)) (O.G' (oneMod27 j v)))
set_option maxHeartbeats 1600000 in
/-- 构造O.Z.SuccCond所需见证 -/
theorem succEqFinsupp (c:ℝ≥0) (v:OnePoint (ZMod p)):O.Z.SuccCond (O.eqv8 c v) ∧ O.embed (oneMod11 G c v) =
    (APF.RMA.box (O.Z.F (c • 1) (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) (O.eqv8 c v)) := by
  obtain ⟨g, h₀, h₁, -⟩ := rk8 (j := j) v
  have one:IsBddWt p 1 := IsBddWt.const 1
  have k₀ := O.succ2 h hG (zNeZero g 0)
  have k₁ := O.succ2 h hG (zNeZero g 1)
  have cone := O.Z.succH.cone
  rw [O.Z.smulEq one c (finsuppNeZero v), ← zEqFinsupp3 (j := j), eqv8, smMod16, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := isHomIffCl (zNeZero g 0)
  have topA := O.Z.topA one hφ hd
  rw [embed, (dist9 h hG O.T (subset_closure ⟨_, (finsuppSingle16 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (finsuppSingle16 h hG g 1 c).2⟩)).2.1, O.T.huMatEq, O.T.huMatEq, ← boxE, ← boxE]
  refine congrArg (fun t => c • t) ?_
  rw [boxMidEqL, boxMidEqL (O.Z.F _ _),
    BindD.elimA topA ((topA.sEqStep _).1 (k₁ _ φ hφ hd)) ((topA.sEqStep _).1 (k₀ _ φ hφ hd)),
    ← O.xLeExp h hG (zNeZero g 0)]
/-- 用幂控制乘2的积 -/
theorem cardLePow28 (c:ℝ≥0) (C:Finset (OnePoint (ZMod p))) (s) :
    2*(C.card*c)^2*(j*winMass η) ≤ radius (fibZMod p C (O.eqv8 c) s)^2 := by
  have nV:radius (O.embed (coordSum G 2))^2 = 2*(j*winMass η) := by
    rw [O.matIdEq2, ← matEqPow, matEqMul4 h hG, Nat.cast_ofNat]
  have hMat129: ∀ a:VecPow p j, reduceP a ≠ 0 → a.support ⊆ Finset.range 2 → j*winMass η ≤ cPair (O.embed (coordSum G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.matBd8 _ _)
      rw [← oneEqRenaming h hG, matEqMul3 h hG bot_le ha ha']
  have lab: ∀ v, c*radius (O.embed (coordSum G 2))^2 ≤ cPair (O.eqv8 c v) (O.embed (coordSum G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := rk8 (j := j) v
    have := matBd (O.embed (coordSum G 2)) (O.G' (oneMod28 j v)) (O.G' (oneMod27 j v))
    have := hMat129 _ (h₀ ▸ zNeZero g 0) (suppRange3 v).1
    have := hMat129 _ (h₁ ▸ zNeZero g 1) (suppRange3 v).2
    rw [eqv8, mat4, matE, nV]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => lab v).trans ((sumBd10 C _ s _).trans
    ((le_abs_self _).trans (matLeMul _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j*winMass η), ← mul_assoc, mul_right_comm, ← nV, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (valNN _)) ?_ 2
  rcases (valNN (O.embed (coordSum G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact valNN _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith
/-- 用univFinsupp控制O.Z.univFinsupp c -/
theorem univBd (c:ℝ≥0):O.Z.univFinsupp c ≤ (D.B evenEmb).univFinsupp c := by
  have one:IsBddWt p 1 := IsBddWt.const 1
  have le := univBd2 h hG c
  obtain ⟨split, suppE⟩ := O.Z.indicatorIdL (liZMod2 zero_ne_one) (one.smul c) Finset.univ (O.eqv8 c)
    (fun v _ => (O.succEqFinsupp h hG c v).1) OnePoint.infty
  rw [← O.matIdEq2, embed, labEqCard h hG O.T _ fun v _ => finsuppSingle22 h hG c v, funext fun v => (O.succEqFinsupp h hG c v).2, split,
    powEqMat, suppE, ← univEqUniv] at le
  linarith [O.cardLePow28 h hG c Finset.univ OnePoint.infty]
/-- 线性组合得O.Z.m=logMes p -/
theorem castGtNeSec:O.Z.m = logMes p := by
  rw [← D.mes2 (by linarith [h.seven_le]), ← D.m_B evenEmb]
  refine O.Z.mesRealEq _ ?_ (O.univBd h hG)
  rw [← measureReal_eq_measureReal_iff, O.realEqLog h hG, D.m_B, D.isFinEqReal.2.2]
end LiftingModel
end APF.ResGeo
end
end

/- P.M73221 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace IsDnsTop
variable {M:FMS.{0} (PFC p)} {Γ:Type} [Group Γ] (a:Action Γ M) (g:Γ)
/-- 将cPair值化为cPair x y -/
theorem mat111 (x y:M.F):cPair (a.smul g x) (a.smul g y) = cPair x y := mat20 _ _ x y
/-- 验证条件集满足SmulCone -/
theorem rangeGt3:SmulCone {x:M.F × M.F | a.smul g x.1 = x.2} where
  zero := coneEqZero _ _
  smul := by
    rintro c x _ (rfl:a.smul g x = _)
    exact cone2 _ _ c x
  box := by
    rintro x _ y _ (rfl:a.smul g x = _) (rfl:a.smul g y = _)
    exact coneE _ _ x y
  closed := isClosed_eq ((isoCone2 (a.hom g) (a.rank_hom_app g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((appRange p _ _ _ (a.hom g) (a.rank_hom_app g Unit)).symm.trans (rangeOnePtEq p _ _ _ _ fun v hvAux => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hvAux
    rw [Function.leftInverse_invFun (ptEmb p).injective v]
    exact hz v hv'
end IsDnsTop
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace LiftingModel
variable (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ)
open IsDnsTop
include h hG
/-- 把数乘化为O.Z.F -/
theorem atTopOnePtEq (g:stabPow p j) {c:evGL p} (hc: ∀ a, c.1 (reduceP a) = reduceP (g.1 a)) {d:FpSpace p} (hd:d ≠ 0) :
    O.T.b.smul g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e: ∀ᶠ n in atTop, spFil G (Submodule.span (ZMod p) {c.1 d}) n =
      (stabAct W j).smul g (spFil G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [stabGL.atTopSg g, smBd6 d] with n hn hB
    rw [sgEqMod, matZEqOnePt h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.F_one_eq_low d hd, O.F_one_eq_low _ (by simpa using hd), O.T.act_low g _ (rangeOnePt2 h hG d), O.T.lowE2 (rangeOnePt2 h hG _) e]
/-- 将smul值化为O.Z.H 1 φ -/
theorem stepEqBdEq {g:stabPow p j} {i:ℕ} (hg:stabGL.ActsBelow g i) {φ:FpDual p} (hφ:NZFS p φ) (hi:FinsuppSingle2 p i φ) :
    O.T.b.smul g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := exDisjointIm h hG hφ hi
  rw [O.H_one_eq_embed φ hφ, O.T.stepEq, sgEqMod, on _ _ (renamingMod evenEmb powBd21 hg) hI.symm]
/-- 逐项证cPair非负 -/
theorem matNonneg26 (g:stabPow p j) (i:ℕ) {d:FpSpace p} (hd:d ≠ 0):0 ≤ cPair (O.lowRange g i) (O.Z.F 1 d) := by
  have hG' := matSmMod h hG (zNeZero g i)
  have real41 := powEqMul5 h hG (zNeZero g i)
  have hLowEqMat:radius (O.lowRange g i)^2 = j*winMass η := by rw [(mat21 (O.rkRange2 h hG g i)).1, O.matIdEq2, real41]
  have hLamEqSm := O.powEqLog2 h hG hd
  have pos:0 ≤ Real.log p+j*winMass η := by rw [← hLowEqMat, ← hLamEqSm]; positivity
  have le:dist (O.lowRange g i) (O.Z.F 1 d) ≤ √(Real.log p+j*winMass η) := by
    rw [O.F_one_eq_low d hd]
    refine O.T.distLeR4 (rangeGtRange h hG g i) (rangeOnePt2 h hG d) ?_
    filter_upwards [rangeEqMod h hG g i, smBd6 d, stabGL.atTopSg g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := matEqMul4 h hG n
    rw [matEqPow, hV, powEqMat, real41, matEqZero8 hG'.1 (sr62 hG'.2) (eraseA h hG g i _)] at e₁
    have e₂ := matBd2 (spFil G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j+1) (evenFm (column g k))
    rw [Finset.sum_congr rfl fun k hk => matEqMul3 h hG hB (zNeZero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), matE] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [intIoi, oneEqLog h hG hd hB, colBoxSum]
    rw [colBoxSum] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [intIoi, hLowEqMat, hLamEqSm] at this
  linarith
include hγ
/-- 把数乘化为O.Z.F -/
theorem actEqMove (g:stabPow p j) {a:VecPow p j} (ha:reduceP a ≠ 0) :
    O.T.b.smul g (O.Z.F γ (reduceP a)) = O.Z.F γ (reduceP (g.1 a)) := by
  obtain ⟨c, hc⟩ := filterE2 g
  obtain ⟨i, hi⟩ := (stabGL.atTopSg g).exists
  rw [← hc]
  refine (O.Z.toLinMapMem O.Z (rangeGt3 O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.atTopOnePtEq h hG g hc (dNeZero2 hd)
  · rw [toLinMap2 hi hc hφ']
    exact O.stepEqBdEq h hG hi hφ hφ'
/-- 改写证cPair非负 -/
theorem matNonneg25 {i:ℕ} {u:W.M.F} (hu:RenamingDisjoint (coordIndices (p^(j+1)) evenEmb i) u)
    (hz: ∀ d, ¬ IsSuppBelow p i d → ∀ᶠ n in atTop, cPair (coordSum G n) u ≤ cPair (spFil G (Submodule.span (ZMod p) {d}) n) u)
    {d:FpSpace p} (hd:d ≠ 0):0 ≤ cPair (O.Z.F γ d) (O.embed u) := by
  rw [matE]
  refine (O.Z.coneA (matBd58 O.T.mass (O.embed u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.matNonneg6 h hG (dNeZero2 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := exDisjointIm h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.H_one_eq_embed φ hφ, matE]
    exact (matEqZero6 hI.symm (matEqIm h hG hφ).1 on hu).ge.trans (O.matBd8 _ _)
/-- 由单调性证cPair非负 -/
theorem aId {i:ℕ} {u:W.M.F} (hu:StabFix (smSz (coordIndices (p^(j+1)) evenEmb i)) u) {d:FpSpace p} (hd:d ≠ 0) :
    0 ≤ cPair (O.Z.F γ d) (O.embed u) := by
  refine O.matNonneg25 h hG hγ (hu.renamingZ (dependsSz _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := zModEqD (j := j) d
  obtain ⟨g, rfl, hg⟩ := rkIdId4 hd
  exact (matE132 h hG (monoSetoid hg hu)).mono fun _ hn => hn.1.ge
/-- 改写证cPair非负 -/
theorem matNonneg8 {g:stabPow p j} {i:ℕ} {u:W.M.F} (hu:(matMod evenEmb g i).sr3 u)
    (hz: ∀ᶠ n in atTop, ∀ BsA ≤ coordSp p n, cPair (spFil G BsA n) u = 0) {d:FpSpace p} (hd:d ≠ 0) :
    0 ≤ cPair (O.Z.F γ d) (O.embed u) := by
  obtain ⟨n, hn, hi⟩ := ((stabGL.atTopSg g).and (eventually_gt_atTop i)).exists
  refine O.matNonneg25 h hG hγ (rangeIm3 hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, smBd6 d] with m hm hB
  rw [← oneEqRenaming h hG, hm _ hB, hm _ bot_le]
/-- 用matNonneg26推出L2F.stepCan -/
theorem rkEqZero2 (g:stabPow p j) (i:ℕ) {d:FpSpace p} (hd:d ≠ 0) :
    L2F.stepCan (O.G' (column g i)) (O.lowRange g i) (O.Z.F γ d) ∧ cPair (O.lowRange g i) (O.Z.F γ d) = 0 := by
  obtain ⟨topA, off⟩ := O.rkEqZero h hG g i
  obtain ⟨n, hn, hi⟩ := ((stabGL.atTopSg g).and (eventually_gt_atTop i)).exists
  have h₁:0 ≤ cPair (O.lowRange g i) (O.Z.F γ d) := by
    refine (O.Z.coneA (matBd58 O.T.mass (O.lowRange g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.matNonneg26 h hG g i (dNeZero2 hd)
    · obtain ⟨I, hI, on⟩ := exDisjointIm h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (fixMod hn hi hI on)
      rw [topA.sEqStep, matE, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.H_one_eq_embed φ hφ, matE]
      exact k.ge
  have h₂ := ((O.succ2 h hG (zNeZero g i)).coneMemNe hγ).1 d hd
  have h₃ := topA.matNonpos (O.Z.F γ d)
  rw [topA.sEqStep]
  rw [matE] at h₁ h₂
  rw [matE (O.lowRange g i)]
  constructor <;> linarith
end LiftingModel
end APF.ResGeo
end
end

/- P.M48707 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace IsDnsTop
/-- 验证素幂滤过的RMA.BindD -/
theorem top9 {B:InrD} {x:W.M.F} (hx:B.sr3 x):RMA.BindD (B.exAlgClos W) (B.top W) x :=
  RMA.BindD.symm ((B.topA.sEqStep x).1 (InrD.topA3 hx))
omit [W.IsDense] in
/-- 素幂滤过中APF.RMA.box为零 -/
theorem spanRangeEqZero (B:InrD):(APF.RMA.box (B.exAlgClos W) (B.top W)) = 0 := (boxMidEqL _ _).trans B.topA
/-- 将box值化为B.exAlgClos W -/
theorem topElimEq {B:InrD} {x x':W.M.F} (hx:B.sr3 x) (hx':B.sr3 x') (e:(APF.RMA.box x x') = B.top W) :
    (APF.RMA.box (APF.RMA.box x' (B.exAlgClos W)) (APF.RMA.box x (B.exAlgClos W))) = B.exAlgClos W := by
  have topA := spanRangeEqZero (W := W) B
  rw [← BindD.elimA topA (BindD.box topA (top9 hx') (matSmul topA)) (top9 hx), boxMidEqL _ x,
    ← BindD.elimA topA (top9 hx) (top9 hx'), e, B.topA, xIdL]
variable (h:WinOK p η l) (hG:IsGoodRule D η l j G) (g:stabPow p j) (i:ℕ)
include h hG
/-- 改写证明atTopTop -/
theorem atTopTop: ∀ᶠ n in atTop, L2F.stepCan ((matMod evenEmb g i).top W) ((matMod evenEmb g i).exAlgClos W) (coordSum G n) := by
  filter_upwards [rangeEqMod h hG g i] with n hn
  have topA := (matMod evenEmb g i).topA (W := W)
  rw [hn, topA.sEqStep]
  exact BindD.box topA (top9 (sr62 (matSmMod h hG (zNeZero g i)).2)).symm
    ((topA.sEqStep _).1 (InrD.lam4 (eraseA h hG g i _)))
/-- 改写证最终满足差条件 -/
theorem mat461: ∀ᶠ n in atTop, cPair (coordSum G n) ((matMod evenEmb g i).exAlgClos W) = -(j*winMass η) ∧
    ∀ x, (matMod evenEmb g i).sr3 x → cPair (coordSum G n) (APF.RMA.box x ((matMod evenEmb g i).exAlgClos W)) = cPair (coordSum G n) x-j*winMass η := by
  filter_upwards [atTopTop h hG g i, matEqMul20 h hG (zNeZero g i)] with n hn e
  have par := ((matMod evenEmb g i).topA.sEqStep _).1 hn
  have e':cPair (coordSum G n) ((matMod evenEmb g i).exAlgClos W) = -(j*winMass η) := by
    rw [(smRk2 g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [BindD.matBd (spanRangeEqZero _) (top9 hx) (RMA.BindD.symm par), e', sub_eq_add_neg]⟩
/-- 由单调性证明matEqZero39 -/
theorem matEqZero39: ∀ᶠ n in atTop, cPair (coordSum G n) (offDigits D η l j (evenFm (column g i))) = 0 :=
  (smEqMat h hG g i).2.mono fun _ hn => by rw [← oneEqRenaming h hG, (hn _ bot_le).1]
/-- 把APF.RMA.box化为top -/
theorem smZEqTop:(APF.RMA.box (lowExt G (evenFm (column g i))) (offDigits D η l j (evenFm (column g i)))) = (matMod evenEmb g i).top W := by
  rw [(smRk2 g i).top, hG.indIndepEq h (smRk6 g i)]
/-- 将cPair化为相反数 -/
theorem matEqMul27:cPair (G.up (j+1) (evenFm (column g i))) (APF.RMA.box (offDigits D η l j (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W)) =
    -(j*winMass η) := by
  have par := top9 (sr62 (matSmMod h hG (zNeZero g i)).2)
  rw [BindD.matBd (spanRangeEqZero _) (top9 (sr62 (matSmMod3 (D := D) (η := η) (l := l) (zNeZero g i)).2)) par, matE,
    (hG.mat57 h (smRk6 g i)).2.1]
  rw [RMA.BindD, (smRk2 g i).top, matE _ (entF W _),
    (hG.matGtBase h j.le_succ).2.2.2.2.1 _ (smRk6 g i)] at par
  linarith
end IsDnsTop
namespace LiftingModel
variable (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ)
open IsDnsTop
include h hG
/-- 把O.embed化为APF.RMA.box -/
theorem topEqRk (g:stabPow p j) (i:ℕ):O.embed ((matMod evenEmb g i).top W) =
    (APF.RMA.box (APF.RMA.box (O.G' (column g i)) (O.Z.F 1 (reduceP (column g i)))) (O.embed (offDigits D η l j (evenFm (column g i))))) := by
  have ha := zNeZero g i
  rw [← O.xLeExp h hG ha, ← smZEqTop h hG]
  refine (O.T.dist27 ?_).2
  filter_upwards [matEqMul20 h hG ha, matEqMul7 h hG ha, matEqZero39 h hG g i] with n e₁ e₂ e₃
  rw [smZEqTop h hG, (smRk2 g i).top, e₁, e₂, e₃, add_zero]
/-- 把O.embed化为APF.RMA.box -/
theorem smMod18 (g:stabPow p j) (i:ℕ):O.embed ((matMod evenEmb g i).exAlgClos W) =
    (APF.RMA.box (O.embed (APF.RMA.box (offDigits D η l j (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W))) (O.embed (APF.RMA.box (lowExt G (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W)))) := by
  have ha := zNeZero g i
  have hf := sr62 (matSmMod2 hG ha).2
  have hC := sr62 (matSmMod3 (D := D) (η := η) (l := l) ha).2
  have e := topElimEq hf hC (smZEqTop h hG g i)
  refine (congrArg _ e.symm).trans (O.T.dist27 ?_).2
  filter_upwards [mat461 h hG g i, matEqMul7 h hG ha, matEqZero39 h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring
/-- 把O.embed化为APF.RMA.box -/
theorem smEqFinsupp2 (i:ℕ):O.embed (APF.RMA.box (offDigits D η l j (evenFm (column 1 i))) ((matMod evenEmb (1:stabPow p j) i).exAlgClos W)) =
    (APF.RMA.box (O.Z.H 1 (Finsupp.lapply i)) (O.lowRange 1 i)) := by
  have ha := zNeZero (1:stabPow p j) i
  have hf := matSmMod2 hG ha
  have hC := matSmMod3 (D := D) (η := η) (l := l) ha
  obtain ⟨-, hN, hon, -⟩ := evalE5 ⟨hf.1, sr62 hf.2⟩ ⟨hC.1, sr62 hC.2⟩ (smZEqTop h hG 1 i)
  have hDLeG := matEqMul27 h hG 1 i
  have eVA: ∀ᶠ n in atTop, cPair (coordSum G n) (APF.RMA.box (offDigits D η l j (evenFm (column 1 i))) ((matMod evenEmb (1:stabPow p j) i).exAlgClos W)) =
      -(j*winMass η) := by
    filter_upwards [mat461 h hG 1 i, matEqZero39 h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (sr62 hC.2), e₂, zero_sub]
  have log5:hypFilt D η l G (Finsupp.lapply i) =
      (APF.RMA.box (G.up (j+1) (evenFm (column 1 i))) (APF.RMA.box (offDigits D η l j (evenFm (column 1 i))) ((matMod evenEmb (1:stabPow p j) i).exAlgClos W))) := finsuppSingleEqMod h hG i
  generalize (APF.RMA.box (offDigits D η l j (evenFm (column 1 i))) ((matMod evenEmb (1:stabPow p j) i).exAlgClos W)) = v at *
  obtain ⟨iso, add⟩ := O.T.dist27 (u := G.up (j+1) (evenFm (column 1 i))) (u' := v) (by
    filter_upwards [matEqZero35 h hG (finsuppLapply2 i), matEqMul8 h hG ha, eVA] with n e₁ e₂ e₃
    rw [← log5, e₁, e₂, e₃, add_neg_cancel])
  have topA := O.rkRange2 h hG 1 i
  have h₁:cPair (O.embed v) (O.G' (column 1 i)) = -(j*winMass η) := by
    rw [matE, cPair, O.matIdEq2, O.matIdEq2, iso]
    exact hDLeG
  have h₂:j*winMass η ≤ cPair (O.embed v) (O.lowRange 1 i) := O.rLeMat2 h hG 1 i (eVA.mono fun n hn => by
    rw [hn, matE, matEqZero8 hN hon (eraseA h hG 1 i _), zero_sub, neg_neg])
  have par:RMA.BindD (O.G' (column 1 i)) (O.lowRange 1 i) (O.embed v) := le_antisymm (topA.matNonpos _) (by linarith)
  rw [O.H_one_eq_embed _ (finsuppLapply2 i), log5, add, boxMidEqL _ (O.T.embed.mapF v)]
  exact (BindD.equivEqZero topA par).symm
include hγ
/-- 验证差满足cPair -/
theorem matE7 (i i':ℕ) :
    cPair (O.embed ((matMod evenEmb (1:stabPow p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0) ∧
    cPair (O.embed ((matMod evenEmb (1:stabPow p j) i).exAlgClos W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0) := by
  have ha := zNeZero (1:stabPow p j) i
  have hd:(Finsupp.single i' 1:FpSpace p) ≠ 0 := by simp
  have one:IsBddWt p 1 := IsBddWt.const 1
  have suppE := (smEqMat h hG 1 i).2
  have iooCarrier:cPair (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduceP (column (1:stabPow p j) i))) =
      if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0 := by
    rw [rkLeDeg, zEqFinsupp]
    split_ifs with e
    · simp [e, O.Z.matEqInt hγ one hd]
    · exact O.Z.matEqZero7 hγ one (liZMod2 (Ne.symm e))
  have log5:cPair (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.matEqInt2 hγ one (finsuppLapply2 i) (by simp [e])]
      simp
    · rw [O.Z.matEqZero13 hγ one (finsuppLapply2 i) hd (by simp [e]), neg_zero]
  have hDLeG := ((O.succ2 h hG ha).coneMemNe hγ).1 _ hd
  have hLapply := (O.rkEqZero2 h hG hγ 1 i hd).2
  have toKA := O.matNonneg8 h hG hγ (sr62 (matSmMod3 (D := D) (η := η) (l := l) ha).2) (suppE.mono fun _ hn BsA hB => (hn BsA hB).1) hd
  have pf := O.matNonneg8 h hG hγ ((subrIsCl _).1.box _ (sr62 (matSmMod2 hG ha).2) _ (InrD.srTop _).2)
    (suppE.mono fun _ hn BsA hB => (hn BsA hB).2) hd
  have le := (O.T.atTopLow (matMod evenEmb (1:stabPow p j) i).topA (atTopTop h hG 1 i)).1.matNonpos (O.Z.F γ (Finsupp.single i' 1))
  have top := O.topEqRk h hG 1 i
  have neg := O.smMod18 h hG 1 i
  rw [O.smEqFinsupp2 h hG] at neg
  rw [matE] at hDLeG hLapply
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := matBd z (O.G' (column 1 i)) (O.Z.F 1 (reduceP (column (1:stabPow p j) i)))
  have t₂ := (matBd z _ _).trans_eq (congrArg (cPair z) top.symm)
  have n₁ := matBd z (O.Z.H 1 (Finsupp.lapply i)) (O.lowRange 1 i)
  have n₂ := (matBd z _ _).trans_eq (congrArg (cPair z) neg.symm)
  rw [matE _ z, matE _ z]
  constructor <;> linarith
/-- 验证差满足cPair -/
theorem eNNRealLeMetric (g:stabPow p j) (i i':ℕ) :
    cPair (O.embed ((matMod evenEmb g i).top W)) (O.Z.F γ (reduceP (column g i'))) = (if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0) ∧
    cPair (O.embed ((matMod evenEmb g i).exAlgClos W)) (O.Z.F γ (reduceP (column g i'))) = -(if i = i' then ∫ μ, (γ μ:ℝ) ∂O.Z.m else 0) := by
  have detCol:matMod evenEmb g i = (matMod evenEmb (1:stabPow p j) i).move (stabRenaming _ evenEmb g) := by simp [matMod, InrD.move]
  obtain ⟨top, neg⟩ := InrD.moveEqTop (W := W) (stabRenaming _ evenEmb g) (matMod evenEmb (1:stabPow p j) i)
  have act := O.actEqMove h hG hγ g (zNeZero 1 i')
  rw [rkLeDeg, zEqFinsupp] at act
  rw [detCol, top, neg, ← sgEqMod, ← sgEqMod, embed, embed, ← O.T.stepEq, ← O.T.stepEq, ← act, mat111, mat111]
  exact O.matE7 h hG hγ i i'
end LiftingModel
end APF.ResGeo
end
end

/- P.M26091 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
section LocU
variable {Γ Δ:Type} [Fintype Γ] [Fintype Δ] {E E₀:MSS → Γ} {E' schemeIdealSheafData_4:MSS → Δ}
/-- 选取g实现ResGeo.moveVar等式 -/
theorem LocU.conj (h₀:LocU E₀) (h:LocU E): ∃ g:MixRen, ResGeo.moveVar g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
/-- 选取g满足各项条件 -/
theorem LocU.residualEqLog (h₀:LocU (pairV E₀ schemeIdealSheafData_4)) (h:LocU (pairV E E')) :
    ∃ g:MixRen, ResGeo.moveVar g E₀ = E ∧ ResGeo.moveVar g schemeIdealSheafData_4 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
/-- 素幂滤过中有LocU E -/
theorem LocU.computableGt (h:LocU (pairV E E')):LocU E := (indepIff.1 h).1
/-- 素幂滤过中有LocU E' -/
theorem LocU.snd (h:LocU (pairV E E')):LocU E' := (indepIff.1 h).2.1
/-- 素幂滤过中有Indep E E' -/
theorem LocU.pEqZero (h:LocU (pairV E E')):Indep E E' := (indepIff.1 h).2.2
/-- 推出LocU (pairV E' E) -/
theorem LocU.swap (h:LocU (pairV E E')):LocU (pairV E' E) := h.comp (uniqueSymmApply (Equiv.prodComm Γ Δ))
/-- 素幂滤过中传递LocU条件 -/
theorem LocU.mvPDvdEval (h:LocU (pairV E E')) (e:Δ → Γ ≃ Γ):LocU (pairV (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (uniqueSymmApply (Equiv.prodCongrLeft e))
/-- 素幂滤过中传递LocU条件 -/
theorem LocU.addGt [AddCommGroup Γ] (h:LocU (pairV E E')) (κ:Δ → Γ) :
    LocU (pairV (fun ω => E ω+κ (E' ω)) E') := h.mvPDvdEval fun c => Equiv.addRight (κ c)
/-- 用外延性传递LocU条件 -/
theorem LocU.finCasesGt {E':MSS → Γ} (h:LocU (pairV E E')):LocU fun ω α => ![E, E'] α ω := by
  convert h.comp (uniqueSymmApply (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
/-- 选取B使B.Is E -/
theorem LocU.exIndRange (h:LocU E): ∃ B:InrD, B.Is E := by
  obtain ⟨Z, -, ind⟩ := isRatLeSqrt Unit h.1
  exact (h.rangeE ind.symm).imp fun _ hB => hB.1
variable {K:Type} [Field K] {W:GsGeo K} {x y:(MSS → Γ) → W.M.F}
/-- 改写核对cPair的等式 -/
theorem Eqv.lowE (hx:Eqv x) (hy:Eqv y) (h₀:LocU E₀) (h:LocU E):cPair (x E) (y E) = cPair (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, mat11]
/-- 改写传递Eqv条件 -/
theorem Eqv.smul (hx:Eqv x) (c:ℝ≥0):Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
/-- 改写传递Eqv条件 -/
theorem Eqv.box (hx:Eqv x) (hy:Eqv y):Eqv fun E => (APF.RMA.box (x E) (y E)) := fun g E hE => by
  rw [isoWithEq, hx g E hE, hy g E hE]
/-- 改写证Le对数乘的封闭性 -/
theorem Le.smulLeS [AddCommGroup Γ] (hx:Le x x) {ϱ real38:ℝ≥0} (hLamBd3:ϱ ≤ real38) :
    Le (fun E => ϱ • x E) fun E => real38 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hLamBd3
  rw [← add28, ← add28, hx.smul ϱ E E' hE]
end LocU
open IsDnsTop
namespace ConjSpace
/-- 把digitAt化为ZMod.castHom -/
theorem zModE8 (x:ZMod (p^(j+1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [digitAt, ZMod.natCast_val]
/-- 化简证reduceP非零 -/
theorem zNeZero2 (i:ℕ):reduceP (bVec i:VecPow p j) ≠ 0 := by simp [zEqFinsupp]
/-- 推出LocU (evenFm (column g i)) -/
theorem smRk7 (g:stabPow p j) (i:ℕ):LocU (evenFm (column g i)) := smZMod15 (zNeZero g i)
/-- 验证素幂滤过的LocU -/
theorem smSF (i:ℕ):LocU (evenFm (bVec i:VecPow p j)) := smZMod15 (zNeZero2 i)
/-- 验证素幂滤过的LocU -/
theorem smRk4 (g:stabPow p j):LocU (pairV (evenFm (column g 0)) (evenFm (column g 1))) :=
  (smModGt g Fin.valEmbedding).comp (uniqueSymmApply (finTwoArrowEquiv _))
/-- 逐点证使column g 0与a相等 -/
theorem rk5 {a b:VecPow p j} (h:LinearIndependent (ZMod p) ![reduceP a, reduceP b]) :
    ∃ g:stabPow p j, column g 0 = a ∧ column g 1 = b := by
  have e:(fun i => reduceP (![a, b] i)) = ![reduceP a, reduceP b] := by
    funext i
    fin_cases i <;> rfl
  exact (derE ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end ConjSpace
open ConjSpace
/-- 将数乘写作x值 -/
theorem Eqv.matEqMod {x:PPF W (j+1)} (hx:Eqv x) (g:stabPow p j) {a:VecPow p j} (ha:reduceP a ≠ 0) :
    stabRenaming _ evenEmb g • x (evenFm a) = x (evenFm (g.1 a)) := by
  rw [hx _ _ (smZMod15 ha), matZModE2 _ powBd21]
/-- 由evenFm推得smRk8 -/
theorem Eqv.smRk8 [W.IsDense] {x:PPF W (j+1)} (hx:Eqv x) (g:stabPow p j) {i i':ℕ} (h:i ≠ i') :
    (matMod evenEmb g i).saMvP W (x (evenFm (column g i'))) := by
  rw [InrD.saMvP, ← hx.matEqMod g (zNeZero2 i'), matMod, inv_smul_smul]
  refine ((hx.evalEqU (smSF i')).renamingZ (I := {coordIdx (p^(j+1)) (evenEmb i')}) ?_).exMvPEval ?_
  · rw [evenFm, finsuppEqCoord]
    intro ω ω' e
    rw [coordVar, coordVar, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (evenEmb.injective (congrArg Prod.snd e))
namespace ConjSpace
/-- 把boxSum s u化为APF.RMA.box -/
theorem span34 {X σ:Type} [MetricSpace X] [RMA X] [CAT0 X] [DecidableEq σ] {a b:σ}
    (hab:a ≠ b) {s:Finset σ} (hs:s ⊆ {a, b}) {u:σ → X} (hu: ∀ i ∉ s, u i = 0) :
    boxSum s u = (APF.RMA.box (u a) (u b)) := by
  by_cases ha:a ∈ s <;> by_cases hb:b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, boxSum]
    rcases perm with e | e <;> simp [e, boxMidEqL (u a)]
  · rw [show s = {a} by grind, span8, hu b hb, boxEqTop]
  · rw [show s = {b} by grind, span8, hu a ha, xIdL]
  · rw [show s = ∅ by grind, spanEqZero, hu a ha, hu b hb, boxEqTop]
/-- 化简得subMemL n n' c=c•n -/
theorem subMemE7 {X:Type} [MetricSpace X] [RMA X] [CAT0 X] (n n':X) (c:ℝ≥0):subMemL n n' c = c • n := by
  simp [subMemL, Real.toNNReal_of_nonpos]
/-- 把AddIsFm化为APF.RMA.box -/
theorem finsuppEqMod (g:stabPow p j) (a b:ℝ≥0):AddIsFm W evenEmb g (Finsupp.single 0 (a:ℝ)+Finsupp.single 1 (b:ℝ)) =
    (APF.RMA.box (a • entF W (evenFm (column g 0))) (b • entF W (evenFm (column g 1)))) := by
  rw [AddIsFm, span34 zero_ne_one, (smRk2 g 0).top, (smRk2 g 1).top]
  · simp [subMemE7]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (subMemE7 _ _ 0).trans (RMA.valEqZero3 _)
/-- 将AddIsFm化为数乘 -/
theorem htLeC (g:stabPow p j) (a:ℝ≥0):AddIsFm W evenEmb g (Finsupp.single 0 (a:ℝ)) = a • entF W (evenFm (column g 0)) := by
  simpa using finsuppEqMod (W := W) g a 0
/-- 把AddIsFm化为exAlgClos -/
theorem finsupp8 (g:stabPow p j) (i:ℕ):AddIsFm W evenEmb g (Finsupp.single i (-1)) = (matMod evenEmb g i).exAlgClos W := by
  rw [AddIsFm, Finsupp.support_single _ (by norm_num), span8]
  simp [subMemL, Real.toNNReal_of_nonpos]
end ConjSpace
/-- 素幂滤过中有u∈sub15 G g -/
theorem AtTopMat.zModIff {G:PPF W j} {g:stabPow p j} {β} {u:W.M.F} (hu:AtTopMat G g β u):u ∈ sub15 G g :=
  subset_closure ⟨β, hu⟩
end APF.ResGeo
end
end

/- P.M08678 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SupportedEqSingle
open RMA CAT0 Module
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 比较coordSp在d和d'处 -/
theorem finsuppMonoLe {d d':ℕ} (h:d ≤ d'):coordSp p d ≤ coordSp p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
/-- 用支撑刻画v∈coordSp p d -/
theorem suppIff3 {d:ℕ} {v:FpSpace p}:v ∈ coordSp p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
/-- 化简得e p i∈coordSp p d -/
theorem finsuppSupportedMem {i d:ℕ} (h:i < d):e p i ∈ coordSp p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
/-- 最终有v∈coordSp p d -/
theorem vMem8 (v:FpSpace p): ∀ᶠ d in atTop, v ∈ coordSp p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => suppIff3.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
/-- 赋予ZMod有限性 -/
instance instZMod (d:ℕ):Module.Finite (ZMod p) (coordSp p d) := by
  rw [coordSp, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
/-- 双向比较，将并写作coordSp值 -/
theorem linMap4 {d:ℕ} {BsA:Submodule (ZMod p) (FpSpace p)} (hB:BsA ≤ coordSp p d) {φ:FpDual p} {v:FpSpace p}
    (hvAux:v ∈ BsA) (hφ:φ v ≠ 0):BsA ⊔ LinearMap.ker φ ⊓ coordSp p d = coordSp p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc:(φ w/φ v) • v ∈ BsA := BsA.smul_mem _ hvAux
  refine Submodule.mem_sup.2 ⟨_, hc, w-(φ w/φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
/-- 用积定义rkZMod -/
def rkZMod (BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)):ℝ :=
  (finrank (ZMod p) BsA+finrank (ZMod p) finrankZModSubmodule-2*finrank (ZMod p) (BsA ⊓ finrankZModSubmodule:Submodule (ZMod p) (FpSpace p))) *
    Real.log p
/-- 验证素幂滤过的StabFix -/
abbrev RangeMono (j d:ℕ) (u:W.M.F):Prop := StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) u
/-- 逐点得RangeMono j d' u -/
theorem RangeMono.mono {d d':ℕ} {u:W.M.F} (h:RangeMono j d u) (hd:d ≤ d'):RangeMono j d' u :=
  StabFix.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
/-- 验证APF.RMA.box满足RangeMono -/
theorem RangeMono.box {d:ℕ} {u u':W.M.F} (h:RangeMono j d u) (h':RangeMono j d u'):RangeMono j d (APF.RMA.box u u') :=
  (smMatCl _).1.box _ h _ h'
omit [Fact p.Prime] in
/-- 构造Indep所需见证 -/
theorem indepIm (d:ℕ):Indep (evenFm (bVec d:VecPow p j)) (smSz (coordIndices (p^(j+1)) evenEmb d)) := by
  refine indepA (I := {coordIdx (p^(j+1)) (evenEmb d)}) (I' := coordIndices (p^(j+1)) evenEmb d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [evenFm, bVec, finsuppEqCoord, coordVar]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (evenEmb.injective (congrArg Prod.snd e))
/-- 化简证reduceP非零 -/
theorem zNeZero2 (d:ℕ):reduceP (bVec d:VecPow p j) ≠ 0 := fun e =>
  (isUnitIffMod (p := p) (n := j) 1).1 isUnit_one (by simpa [reduceP] using DFunLike.congr_fun e d)
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} {d₀ d:ℕ}
include h hG
/-- 推出RangeMono j d (spFil G BsA d) -/
theorem onePt26 (hB:BsA ≤ coordSp p d):RangeMono j d (spFil G BsA d) := (matNonneg2 h hG hB).2.1
/-- 构造IsPolar所需见证 -/
private theorem eqvLeSucc2 (d:ℕ):IsPolar (G.up (j+1) (evenFm (bVec d))) ∧ StabFix (evenFm (bVec d:VecPow p j)) (G.up (j+1) (evenFm (bVec d))) :=
  have eqvRefl := (hG.matGtBase h j.le_succ).1
  ⟨eqvRefl.isCentered _ (smZMod15 (zNeZero2 d)), eqvRefl.eqv.evalEqU (smZMod15 (zNeZero2 d))⟩
/-- 归纳证核对spFil对cPair的影响 -/
theorem onePt30 (hB:BsA ≤ coordSp p d₀) {u:W.M.F} (hu:RangeMono j d₀ u) (hd:d₀ ≤ d) :
    cPair (spFil G BsA d) u = cPair (spFil G BsA d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (finsuppMonoLe hd)
    have hN := eqvLeSucc2 h hG d
    have := (dist2 (indepIm d) hN.1 (x' := 0) (fun q _ => (matEqZero2 q).le) (by simpa using hN.1) hN.2
      (smMatCl _).1.zero (onePt26 h hG hB') (hu.mono hd)).2.1
    rw [onePtE6 h hG hB', boxMidEqL, ← ih]
    simpa using this
/-- 归纳证核对onePtE28的box变换 -/
theorem onePtE28 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) {u u':W.M.F} (hu:RangeMono j d₀ u) (hu':RangeMono j d₀ u')
    (e:(APF.RMA.box (spFil G BsA d₀) u) = (APF.RMA.box (spFil G finrankZModSubmodule d₀) u')) (hd:d₀ ≤ d):(APF.RMA.box (spFil G BsA d) u) = (APF.RMA.box (spFil G finrankZModSubmodule d) u') := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := eqvLeSucc2 h hG d
    have step: ∀ {BsA:Submodule (ZMod p) (FpSpace p)} {u:W.M.F}, BsA ≤ coordSp p d₀ → RangeMono j d₀ u →
        (APF.RMA.box (spFil G BsA (d+1)) u) = (APF.RMA.box (G.up (j+1) (evenFm (bVec d))) (APF.RMA.box (spFil G BsA d) u)) := fun hB hu => by
      have hB := hB.trans (finsuppMonoLe hd)
      rw [onePtE6 h hG hB, (dist3 (indepIm d) hN.1 hN.2 (onePt26 h hG hB) (hu.mono hd)).2,
        boxMidEqL (spFil G _ d)]
    rw [step hB hu, step hB' hu', ih]
/-- 由同余性求dist的值 -/
theorem distEqMod3 (hB:BsA ≤ coordSp p d) (hB':finrankZModSubmodule ≤ coordSp p d):dist (spFil G BsA d) (spFil G finrankZModSubmodule d) = √(rkZMod BsA finrankZModSubmodule) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := spFil G BsA d)), intIoi, ← matEqPow, ← matEqPow, (matEqRk h hG hB hB).1,
    (matEqRk h hG hB' hB').1, (matEqRk h hG hB hB').1, inf_idem, inf_idem, rkZMod]
  congr 1
  ring
omit [W.IsDense] h hG in
/-- 线性组合证rkZMod非负 -/
theorem rkZNonneg (hB:BsA ≤ coordSp p d) (hB':finrankZModSubmodule ≤ coordSp p d):0 ≤ rkZMod BsA finrankZModSubmodule := by
  have:Module.Finite (ZMod p) BsA := Submodule.finiteDimensional_of_le hB
  have:Module.Finite (ZMod p) finrankZModSubmodule := Submodule.finiteDimensional_of_le hB'
  have h₁:(finrank (ZMod p) (BsA ⊓ finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)):ℝ) ≤ finrank (ZMod p) BsA :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂:(finrank (ZMod p) (BsA ⊓ finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)):ℝ) ≤ finrank (ZMod p) finrankZModSubmodule :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
/-- 将cPair化为积 -/
theorem rangeRenamingEqMul (hB:BsA ≤ coordSp p d₀) (hd:d₀ ≤ d):cPair (coordSum G d) (spFil G BsA d₀) = d₀*(j*winMass η) := by
  rw [← oneEqRenaming h hG, onePt30 h hG bot_le (onePt26 h hG hB) hd, (matEqRk h hG bot_le hB).1]
  simp
/-- 改写证配对将box分解为和 -/
theorem rangeRenamingE (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (hd:d₀ ≤ d) :
    cPair (coordSum G d) (APF.RMA.box (spFil G BsA d₀) (spFil G finrankZModSubmodule d₀)) = cPair (coordSum G d) (spFil G BsA d₀)+cPair (coordSum G d) (spFil G finrankZModSubmodule d₀) := by
  rw [rangeRenamingEqMul h hG hB hd, rangeRenamingEqMul h hG hB' hd, ← oneEqRenaming h hG,
    onePt30 h hG bot_le ((onePt26 h hG hB).box (onePt26 h hG hB')) hd, oneEqRenaming h hG, mat129 h hG hB hB',
    rangeRenamingEqMul h hG hB le_rfl, rangeRenamingEqMul h hG hB' le_rfl]
/-- 由oneEqRenaming推得onePtE10 -/
theorem onePtE10 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (finSuccEquivGtScalarColumnImage:BsA ⊓ finrankZModSubmodule = ⊥) (hd:d₀ ≤ d) :
    (APF.RMA.box (spFil G BsA d) (spFil G finrankZModSubmodule d₀)) = (APF.RMA.box (spFil G (BsA ⊔ finrankZModSubmodule) d₀) (coordSum G d)) ∧
    cPair (coordSum G d) (APF.RMA.box (spFil G BsA d) (spFil G finrankZModSubmodule d₀)) = cPair (coordSum G d) (spFil G BsA d)+cPair (coordSum G d) (spFil G finrankZModSubmodule d₀) := by
  have hS := sup_le hB hB'
  have e:(APF.RMA.box (spFil G BsA d) (spFil G finrankZModSubmodule d₀)) = (APF.RMA.box (coordSum G d) (spFil G (BsA ⊔ finrankZModSubmodule) d₀)) := by
    rw [← oneEqRenaming h hG]
    exact onePtE28 h hG hB bot_le (onePt26 h hG hB') (onePt26 h hG hS)
      (by rw [(matEqRk h hG hB hB').2, finSuccEquivGtScalarColumnImage, boxMidEqL]) hd
  have self: ∀ x w:W.M.F, cPair x (APF.RMA.box x w) = cPair x x+cPair x w := fun x w => by
    rw [cPair, dist4, powEqMat, matEqPow]; ring
  refine ⟨e.trans (boxMidEqL _ _), ?_⟩
  rw [e, self, rangeRenamingEqMul h hG hS hd, rangeRenamingEqMul h hG hB' hd, rangeRenamingEqMul h hG (hB.trans (finsuppMonoLe hd)) le_rfl]
  nth_rw 2 [← oneEqRenaming h hG]
  rw [rangeRenamingEqMul h hG bot_le le_rfl]
omit [Fact p.Prime] h hG in
/-- 构造stabGL.ActsBelow所需见证 -/
theorem sgSA2 (d:ℕ):stabGL.ActsBelow (1:stabPow p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
/-- 素幂滤过中APF.RMA.box为零 -/
theorem valEqZero363 (d₀:ℕ):(APF.RMA.box (hypCorrection D η l (1:stabPow p j) d₀) (Vf G d₀)) = 0 :=
  (boxMidEqL _ _).trans (suppRange h hG (sgSA2 d₀)).1
/-- 验证素幂滤过的L2F.stepCan -/
theorem eqNeElim2 (hB:BsA ≤ coordSp p d₀) (hd:d₀ ≤ d) :
    L2F.stepCan (Vf G d₀) (hypCorrection D η l (1:stabPow p j) d₀) (spFil G BsA d) := (suppRange h hG (sgSA2 d₀)).2.2.2.1 BsA d hB hd
/-- 验证素幂滤过的RMA.BindD -/
theorem onePt20 (hB:BsA ≤ coordSp p d₀) (hd:d₀ ≤ d):RMA.BindD (hypCorrection D η l (1:stabPow p j) d₀) (Vf G d₀) (spFil G BsA d) :=
  RMA.BindD.symm (((suppRange h hG (sgSA2 d₀)).1.sEqStep _).1 (eqNeElim2 h hG hB hd))
/-- 配对将box分解为和 -/
theorem onePt9 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (hd:d₀ ≤ d) :
    cPair (spFil G BsA d) (APF.RMA.box (spFil G finrankZModSubmodule d₀) (hypCorrection D η l (1:stabPow p j) d₀)) =
      cPair (spFil G BsA d) (spFil G finrankZModSubmodule d₀)+cPair (spFil G BsA d) (hypCorrection D η l (1:stabPow p j) d₀) :=
  RMA.BindD.matBd (valEqZero363 h hG d₀) (onePt20 h hG hB' le_rfl) (onePt20 h hG hB hd)
/-- 改写证cPair为零 -/
theorem oneEqZero (hB:BsA ≤ finrankZModSubmodule) (hB':finrankZModSubmodule ≤ coordSp p d₀) (hd:d₀ ≤ d) :
    cPair (spFil G BsA d) (APF.RMA.box (spFil G finrankZModSubmodule d₀) (hypCorrection D η l (1:stabPow p j) d₀)) = 0 := by
  have hA := hB.trans hB'
  have par:_+_ = (0:ℝ) := onePt20 h hG hA hd
  rw [Vf, onePt30 h hG hA (onePt26 h hG le_rfl) hd, (matEqRk h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [onePt9 h hG hA hB' hd, onePt30 h hG hA (onePt26 h hG hB') hd, (matEqRk h hG hA hB').1, inf_eq_left.2 hB,
    (add_comm), par]
end APF.ResGeo.SupportedEqSingle
end
end

/- P.M20796 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SupportedEqSingle
open RMA CAT0 Module
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {G:PPF W j} (T:DirectionalUL (stabAct W j) (coordSum G))
/-- 取lowOnePt为T.low (spFil G BsA) -/
def lowOnePt (BsA:Submodule (ZMod p) (FpSpace p)):T.N.F := T.low (spFil G BsA)
/-- 由T.embed.mapF构造exIsFac -/
def exIsFac (d₀:ℕ) (BsA:Submodule (ZMod p) (FpSpace p)):T.N.F := T.embed.mapF (spFil G BsA d₀)
/-- 由T.embed.mapF构造spanMod -/
def spanMod (D:DigMod W) (η l:ℝ) (d₀:ℕ):T.N.F := T.embed.mapF (hypCorrection D η l (1:stabPow p j) d₀)
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) (hG:IsGoodRule D η l j G)
  {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} {d₀:ℕ}
include h hG
/-- 由单调性传递L2F.stepCan条件 -/
private theorem rangeTop (d₀:ℕ):L2F.IsOpp (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) ∧
    (∀ u, L2F.stepCan (Vf G d₀) (hypCorrection D η l (1:stabPow p j) d₀) u →
      L2F.stepCan (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) (T.embed.mapF u)) ∧
    ∀ x, UnifDiff (coordSum G) x → (∀ᶠ d in atTop, L2F.stepCan (Vf G d₀) (hypCorrection D η l (1:stabPow p j) d₀) (x d)) →
      L2F.stepCan (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) (T.low x) :=
  T.atTopLow (suppRange h hG (sgSA2 d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    oneEqRenaming h hG ▸ eqNeElim2 h hG bot_le hd)
/-- 验证素幂滤过的L2F.IsOpp -/
theorem leRfl11 (d₀:ℕ):L2F.IsOpp (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) := (rangeTop T h hG d₀).1
/-- 验证素幂滤过的L2F.stepCan -/
theorem leGeTop (hB:BsA ≤ coordSp p d₀):L2F.stepCan (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) (exIsFac T d₀ BsA) :=
  (rangeTop T h hG d₀).2.1 _ (eqNeElim2 h hG hB le_rfl)
/-- 由单调性验证L2F.stepCan -/
theorem evGeTopMono (hB:BsA ≤ coordSp p d₀):L2F.stepCan (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) (lowOnePt T BsA) :=
  (rangeTop T h hG d₀).2.2 _ (rangeOnePt h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => eqNeElim2 h hG hB hd)
/-- 素幂滤过中APF.RMA.box为零 -/
private theorem valEqZero32 (d₀:ℕ):(APF.RMA.box (spanMod T D η l d₀) (exIsFac T d₀ (coordSp p d₀))) = 0 := (boxMidEqL _ _).trans (leRfl11 T h hG d₀)
/-- 验证素幂滤过的RMA.BindD -/
private theorem lam9 {x:T.N.F} (k:L2F.stepCan (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀) x) :
    RMA.BindD (spanMod T D η l d₀) (exIsFac T d₀ (coordSp p d₀)) x := RMA.BindD.symm (((leRfl11 T h hG d₀).sEqStep _).1 k)
/-- 把T.embed.mapF化为APF.RMA.box -/
theorem onePt31 (hB:BsA ≤ coordSp p d₀) :
    T.embed.mapF (APF.RMA.box (spFil G BsA d₀) (hypCorrection D η l (1:stabPow p j) d₀)) = (APF.RMA.box (exIsFac T d₀ BsA) (spanMod T D η l d₀)) :=
  (T.dist27 ((eventually_ge_atTop d₀).mono fun _ hd => oneEqRenaming h hG ▸ onePt9 h hG bot_le hB hd)).2
/-- 把T.embed.mapF化为APF.RMA.box -/
theorem linMap3 {φ:FpDual p} (hφ:NZFS p φ) (hd: ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.embed.mapF (hypFilt D η l G φ) = (APF.RMA.box (exIsFac T d₀ (LinearMap.ker φ ⊓ coordSp p d₀)) (spanMod T D η l d₀)) := by
  rw [finsuppSingle h hG hφ hd, hypFiltAt, onePt31 T h hG inf_le_right]
/-- 逐点得lowOnePt T⊥=0 -/
theorem botEqZero3:lowOnePt T ⊥ = 0 := by
  rw [lowOnePt, show spFil G ⊥ = coordSum G from funext fun _ => oneEqRenaming h hG, T.lowEqZero]
/-- 改写得(lowOnePt T BsA).mom1=0 -/
theorem valEqZero153 (hB:BsA ≤ coordSp p d₀):(lowOnePt T BsA).mom1 = 0 :=
  T.lowEqR (rangeOnePt h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← oneEqRenaming h hG, (matNonneg2 h hG (hB.trans (finsuppMonoLe hd))).1.eNNRealLeBall, (matNonneg2 h hG bot_le).1.eNNRealLeBall, sub_zero])
/-- 由单调性，将幂写作rkZMod值 -/
theorem distEqMod6 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀):dist (lowOnePt T BsA) (lowOnePt T finrankZModSubmodule)^2 = rkZMod BsA finrankZModSubmodule := by
  rw [lowOnePt, lowOnePt, T.distEqMul2 (rangeOnePt h hG hB) (rangeOnePt h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨mat129 h hG (hB.trans (finsuppMonoLe hd)) (hB'.trans (finsuppMonoLe hd)),
      distEqMod3 h hG (hB.trans (finsuppMonoLe hd)) (hB'.trans (finsuppMonoLe hd))⟩), Real.sq_sqrt (rkZNonneg hB hB')]
/-- 改写证环化简证cPair为零 -/
theorem matEqZero38 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (finSuccEquivGtScalarColumnImage:BsA ⊓ finrankZModSubmodule = ⊥):cPair (lowOnePt T BsA) (lowOnePt T finrankZModSubmodule) = 0 := by
  rw [cPair, radius, radius, ← botEqZero3 T h hG, distEqMod6 T h hG hB bot_le, distEqMod6 T h hG hB' bot_le, distEqMod6 T h hG hB hB']
  rw [rkZMod, rkZMod, rkZMod, finSuccEquivGtScalarColumnImage, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
/-- 把APF.RMA.box化为lowOnePt -/
theorem hBSupLeEq (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (finSuccEquivGtScalarColumnImage:BsA ⊓ finrankZModSubmodule = ⊥) :
    (APF.RMA.box (lowOnePt T BsA) (lowOnePt T finrankZModSubmodule)) = lowOnePt T (BsA ⊔ finrankZModSubmodule) :=
  T.low6 (rangeOnePt h hG hB) (rangeOnePt h hG hB') (rangeOnePt h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨mat129 h hG (hB.trans (finsuppMonoLe hd)) (hB'.trans (finsuppMonoLe hd)), by
      rw [(matEqRk h hG (hB.trans (finsuppMonoLe hd)) (hB'.trans (finsuppMonoLe hd))).2, finSuccEquivGtScalarColumnImage, oneEqRenaming h hG]⟩)
/-- 把APF.RMA.box化为exIsFac -/
theorem evGeTopMonoEq (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (finSuccEquivGtScalarColumnImage:BsA ⊓ finrankZModSubmodule = ⊥) :
    (APF.RMA.box (lowOnePt T BsA) (exIsFac T d₀ finrankZModSubmodule)) = exIsFac T d₀ (BsA ⊔ finrankZModSubmodule) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => onePtE10 h hG hB hB' finSuccEquivGtScalarColumnImage hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [lowOnePt, exIsFac, T.low5 (rangeOnePt h hG hB) ((ofForallTopGt _ _).congr e) (ev.mono fun _ hd => hd.2), exIsFac, T.embed_eq_low,
    T.lowE2 (ofForallTopGt _ _) e]
/-- 用leRfl11推出L2F.IsOpp -/
theorem elimLam (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (finSuccEquivGtScalarColumnImage:BsA ⊓ finrankZModSubmodule = ⊥) (sup:BsA ⊔ finrankZModSubmodule = coordSp p d₀) :
    L2F.IsOpp (lowOnePt T BsA) (APF.RMA.box (exIsFac T d₀ finrankZModSubmodule) (spanMod T D η l d₀)) := by
  rw [L2F.IsOpp, ← RMA.BindD.elimA (valEqZero32 T h hG d₀) (lam9 T h hG (evGeTopMono T h hG hB))
    (lam9 T h hG (leGeTop T h hG hB')), evGeTopMonoEq T h hG hB hB' finSuccEquivGtScalarColumnImage, sup]
  exact leRfl11 T h hG d₀
/-- 由单调性证cPair非负 -/
theorem matNonneg7 (hB:BsA ≤ finrankZModSubmodule) (hB':finrankZModSubmodule ≤ coordSp p d₀) :
    0 ≤ cPair (lowOnePt T BsA) (APF.RMA.box (exIsFac T d₀ finrankZModSubmodule) (spanMod T D η l d₀)) := by
  rw [← onePt31 T h hG hB']
  refine T.rLeMat (rangeOnePt h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← oneEqRenaming h hG, oneEqZero h hG hB hB' hd, oneEqZero h hG bot_le hB' hd, sub_zero]
/-- 由单调性验证dist -/
private theorem dist167 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) :
    dist (exIsFac T d₀ BsA) (exIsFac T d₀ finrankZModSubmodule) = dist (spFil G BsA d₀) (spFil G finrankZModSubmodule d₀) ∧
      T.embed.mapF (APF.RMA.box (spFil G BsA d₀) (spFil G finrankZModSubmodule d₀)) = (APF.RMA.box (exIsFac T d₀ BsA) (exIsFac T d₀ finrankZModSubmodule)) :=
  T.dist27 ((eventually_ge_atTop d₀).mono fun _ hd => rangeRenamingE h hG hB hB' hd)
/-- 将幂写作rkZMod值 -/
theorem distEqMod5 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) :
    dist (APF.RMA.box (exIsFac T d₀ BsA) (spanMod T D η l d₀)) (APF.RMA.box (exIsFac T d₀ finrankZModSubmodule) (spanMod T D η l d₀))^2 = rkZMod BsA finrankZModSubmodule := by
  rw [RMA.BindD.distBd (valEqZero32 T h hG d₀) (lam9 T h hG (leGeTop T h hG hB)) (lam9 T h hG (leGeTop T h hG hB')),
    (dist167 T h hG hB hB').1, distEqMod3 h hG hB hB', Real.sq_sqrt (rkZNonneg hB hB')]
/-- 线性组合证cPair为零 -/
theorem mat156 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) (sup:BsA ⊔ finrankZModSubmodule = coordSp p d₀) :
    cPair (APF.RMA.box (exIsFac T d₀ BsA) (spanMod T D η l d₀)) (APF.RMA.box (exIsFac T d₀ finrankZModSubmodule) (spanMod T D η l d₀)) = 0 := by
  have:Module.Finite (ZMod p) BsA := Submodule.finiteDimensional_of_le hB
  have:Module.Finite (ZMod p) finrankZModSubmodule := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast:ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq BsA finrankZModSubmodule)
  have zero:(APF.RMA.box (exIsFac T d₀ (coordSp p d₀)) (spanMod T D η l d₀)) = 0 := leRfl11 T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [cPair, radius, radius, ← zero, distEqMod5 T h hG hB le_rfl, distEqMod5 T h hG hB' le_rfl, distEqMod5 T h hG hB hB', rkZMod, rkZMod,
    rkZMod, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p*dim
/-- 把box嵌套改为左结合 -/
theorem onePtE11 (hB:BsA ≤ coordSp p d₀) (hB':finrankZModSubmodule ≤ coordSp p d₀) :
    (APF.RMA.box (APF.RMA.box (exIsFac T d₀ BsA) (spanMod T D η l d₀)) (APF.RMA.box (exIsFac T d₀ finrankZModSubmodule) (spanMod T D η l d₀))) =
      (APF.RMA.box (APF.RMA.box (T.embed.mapF (APF.RMA.box (spFil G (BsA ⊔ finrankZModSubmodule) d₀) (spFil G (BsA ⊓ finrankZModSubmodule) d₀))) (spanMod T D η l d₀)) (spanMod T D η l d₀)) := by
  have o := valEqZero32 T h hG d₀
  have k := lam9 T h hG (leGeTop T h hG hB)
  have k' := lam9 T h hG (leGeTop T h hG hB')
  rw [← RMA.BindD.elimA o (k.box o (matSmul o)) k', boxMidEqL _ (exIsFac T d₀ finrankZModSubmodule), ← RMA.BindD.elimA o k' k,
    boxMidEqL (exIsFac T d₀ finrankZModSubmodule), ← (dist167 T h hG hB hB').2, (matEqRk h hG hB hB').2]
end APF.ResGeo.SupportedEqSingle
end
end

/- P.M64297 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SupportedEqSingle
open RMA CAT0 FMS Submodule
section tag12
variable {K:Type} [Field K] {N:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 分类，将sub85化为并 -/
theorem subSubmSysGt (c:ι → Prop) [DecidablePred c] (t:Matrix κ ι K) (x y:ι → N.F) (α:ι → ℝ) :
    sub85 t (fun i => if c i then x i else y i) α =
      sub85 (fun k i => if c i then t k i else 0) x α ⊔ sub85 (fun k i => if c i then 0 else t k i) y α := by
  have zero: ∀ U:N.Sub Unit, SMS.Sub.colImage (fun _:κ => (0:K)) U = ⊥ := fun U => SMS.Sub.matEqBot U
  simp only [sub85, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc:c i <;> simp [hc, zero]
/-- 化简证核对sub85对秩的影响 -/
theorem appCone2 (ψ:N.toSMS.Hom N.toSMS)
    (hψ: ∀ (ι:Type) [Fintype ι] (S:N.Sub ι), rank (M := N) (ψ.app ι S) = rank S) {a b:N.F} (o:L2F.IsOpp a b)
    (ha:mapF ψ (hψ Unit) a = a) {x y x' y':ι → N.F} (hx: ∀ i, mapF ψ (hψ Unit) (x i) = x' i)
    (hy: ∀ i, mapF ψ (hψ Unit) (y i) = y' i) (k: ∀ i, L2F.stepCan a b (x i) ∧ L2F.stepCan a b (y i))
    (k': ∀ i, L2F.stepCan a b (x' i) ∧ L2F.stepCan a b (y' i)) (c:ι → Prop) [DecidablePred c] (t:Matrix κ ι K)
    (α:ι → ℝ):rank (sub85 t (fun i => if c i then x' i else (APF.RMA.box (y' i) b)) α) =
      rank (sub85 t (fun i => if c i then x i else (APF.RMA.box (y i) b)) α) := by
  have o':L2F.IsOpp a (mapF ψ (hψ Unit) b) := by simpa only [ha] using (coneIff ψ (hψ Unit)).2 o
  have exMatFull: ∀ {z}, L2F.stepCan a b z → L2F.stepCan a (mapF ψ (hψ Unit) b) (mapF ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using FMS.cone4 ψ (hψ Unit) o hz
  rw [← hψ κ (sub85 t (fun i => if c i then x i else (APF.RMA.box (y i) b)) α), appMat2 ψ (hψ Unit)]
  simp only [apply_ite (mapF ψ (hψ Unit)), FMS.coneE, hx, hy, subSubmSysGt]
  exact smsSub7 o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ exMatFull (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ exMatFull (k i).2⟩)
    _ _ α α
end tag12
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 分情形得stabGL.ActsBelow g d' -/
theorem sa33 {R:Type} [CommRing R] {g:stabGL R} {d d':ℕ} (h:stabGL.ActsBelow g d) (hd:d ≤ d'):stabGL.ActsBelow g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | hgeAux
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i hgeAux]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
/-- 用coordSp p d控制映射 -/
theorem toLinBd {g:stabGL (ZMod p)} {d:ℕ} (h:stabGL.ActsBelow g d):(coordSp p d).map g.1.toLinearMap ≤ coordSp p d := by
  nth_rw 1 [coordSp]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact suppIff3.2 (h.2 i (by simpa using hi))
/-- 把映射化为coordSp p d -/
theorem toLinMap5 {g:stabGL (ZMod p)} {d:ℕ} (h:stabGL.ActsBelow g d) (h':stabGL.ActsBelow g⁻¹ d) :
    (coordSp p d).map g.1.toLinearMap = coordSp p d :=
  le_antisymm (toLinBd h) fun v hvAux => ⟨_, toLinBd h' (mem_map_of_mem hvAux), g.1.apply_symm_apply v⟩
/-- 化简证双向比较证span保持并 -/
theorem span32 (d d':FpSpace p) :
    span (ZMod p) {d+d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right: ∀ v:FpSpace p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left: ∀ v:FpSpace p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d+d')) (right (d+d'))
/-- 逐分支定义midFldGt -/
def Tag.midFldGt (d₀:ℕ):Tag p → Submodule (ZMod p) (FpSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ coordSp p d₀
/-- 逐分支定义BelowA -/
def Tag.BelowA (d₀:ℕ):Tag p → Prop
  | .inl d => d ∈ coordSp p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
/-- 最终有τ.BelowA d₀ -/
theorem Tag.tagTop: ∀ τ:Tag p, ∀ᶠ d₀ in atTop, τ.BelowA d₀
  | .inl d => vMem8 d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
/-- 用coordSp控制τ.midFldGt -/
theorem Tag.BelowA.coordLeZero {d₀:ℕ}: ∀ {τ:Tag p}, τ.BelowA d₀ → τ.midFldGt d₀ ≤ coordSp p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
/-- 把midFldGt化为映射 -/
theorem Tag.moveEqMap {d₀:ℕ} {g:evGL p} (hg:(coordSp p d₀).map g.1.toLinearMap = coordSp p d₀) :
    ∀ τ:Tag p, (τ.move g).midFldGt d₀ = (τ.midFldGt d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.midFldGt, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.midFldGt, Tag.midFldGt, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]
variable {G:PPF W j} (T:DirectionalUL (stabAct W j) (coordSum G)) [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l)
  (hG:IsGoodRule D η l j G)
include h hG
/-- 构造T.b.smul所需见证 -/
theorem moveModEq {d₀:ℕ} {g:stabPow p j} (hg:stabGL.ActsBelow g d₀) {g':FpSpace p ≃ₗ[ZMod p] FpSpace p}
    (lift: ∀ a, g' (reduceP a) = reduceP (g.1 a)) {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} (hB:BsA ≤ coordSp p d₀)
    (hB':finrankZModSubmodule ≤ coordSp p d₀) (e:finrankZModSubmodule = BsA.map g'.toLinearMap) :
    T.b.smul g (lowOnePt T BsA) = lowOnePt T finrankZModSubmodule ∧ T.b.smul g (exIsFac T d₀ BsA) = exIsFac T d₀ finrankZModSubmodule := by
  have move: ∀ d, d₀ ≤ d → (stabAct W j).smul g (spFil G BsA d) = spFil G finrankZModSubmodule d := fun d hd => by
    rw [sgEqMod]
    refine matZEqOnePt h hG (hB.trans (finsuppMonoLe hd)) (sa33 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [exIsFac, T.stepEq, move d₀ le_rfl, exIsFac]⟩
  rw [lowOnePt, T.act_low g _ (rangeOnePt h hG hB), lowOnePt,
    T.lowE2 (rangeOnePt h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]
/-- 按定义求Sum.elim的值 -/
theorem belowEqIsLeft {d₀:ℕ}: ∀ {τ:Tag p}, τ.BelowA d₀ →
    Sum.elim (fun d => lowOnePt T (span (ZMod p) {d})) (fun φ => T.embed.mapF (hypFilt D η l G φ.1)) τ =
      if τ.isLeft then lowOnePt T (τ.midFldGt d₀) else (APF.RMA.box (exIsFac T d₀ (τ.midFldGt d₀)) (spanMod T D η l d₀))
  | .inl _, _ => rfl
  | .inr φ, hφ => linMap3 T h hG φ.2 hφ
/-- 用appCone2推出Mat17 -/
theorem matGtSingle:Mat17 (Sum.elim (fun d => lowOnePt T (span (ZMod p) {d})) fun φ => T.embed.mapF (hypFilt D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀:stabGL (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((stabGL.atTopSg g₀).and (stabGL.atTopSg g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.tagTop (a i)).and (Tag.tagTop (Tag.move g (a i))))).exists
  obtain ⟨grpOver, -, hEq34, lift⟩ := sgE (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have leRfl_3: ∀ v, g.1 (reduceP v) = reduceP (g₁.1 v) := fun v => by rw [← hEq34, e]
  have mapA:(coordSp p d₀).map g.1.toLinearMap = coordSp p d₀ := toLinMap5 in₁ in₂
  have move := fun i => moveModEq T h hG hg₁ leRfl_3 (below i).1.coordLeZero (below i).2.coordLeZero (Tag.moveEqMap mapA (a i))
  have left: ∀ τ:Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => belowEqIsLeft T h hG (below i).1, fun i => belowEqIsLeft T h hG (below i).2, left]
  exact appCone2 (T.b.hom g₁) (T.b.rank_hom_app g₁) (leRfl11 T h hG d₀)
    (moveModEq T h hG hg₁ leRfl_3 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨evGeTopMono T h hG (below i).1.coordLeZero, leGeTop T h hG (below i).1.coordLeZero⟩)
    (fun i => ⟨evGeTopMono T h hG (below i).2.coordLeZero, leGeTop T h hG (below i).2.coordLeZero⟩) _ t α
/-- 构造L2F.IsOpp所需见证 -/
theorem spanZMod {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hd:φ d ≠ 0) :
    L2F.IsOpp (lowOnePt T (span (ZMod p) {d})) (T.embed.mapF (hypFilt D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((vMem8 d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [linMap3 T h hG hφ h₂]
  refine elimLam T h hG hB inf_le_right ?_ (linMap4 hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1
/-- 用linMap4推出SFTag -/
theorem spanGtSingle:SFTag (fun d => lowOnePt T (span (ZMod p) {d})) fun φ => T.embed.mapF (hypFilt D η l G φ) := by
  have e₀ := evMono (p := p) 0
  have e₁ := evMono (p := p) 1
  have s₀: ∀ i, 2 ≤ i → coordFn p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁: ∀ i, 2 ≤ i → coordFn p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀:e p 0 ∈ coordSp p 2 := finsuppSupportedMem (by omega)
  have m₁:e p 1 ∈ coordSp p 2 := finsuppSupportedMem (by omega)
  have line: ∀ {v}, v ∈ coordSp p 2 → span (ZMod p) {v} ≤ coordSp p 2 := (span_singleton_le_iff_mem _ _).2
  have finSuccEquivGtScalarColumnImage: ∀ {v:FpSpace p}, coordFn p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} hvAux => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at hvAux)).2 fun hm => hvAux ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [coordFn, e]
  have hFinsuppLapply3 := finSuccEquivGtScalarColumnImage (v := e p 0) (by simp [coordFn, e])
  have sup: ∀ {φ:FpDual p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ coordSp p 2 ⊔ LinearMap.ker (coordFn p 1) ⊓ coordSp p 2 = coordSp p 2 := fun hφ => by
    rw [sup_comm]
    exact linMap4 inf_le_right (v := e p 0) ⟨by simp [coordFn, e], m₀⟩ hφ
  have hSup5 := sup (φ := coordFn p 0) (by simp [coordFn, e])
  have hMatEqZero := matEqZero38 T h hG (line m₀) (line m₁) hFinsuppLapply3
  refine ⟨by simpa using botEqZero3 T h hG, matGtSingle T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    valEqZero153 T h hG (line m₀), spanZMod T h hG e₀ (by simp [coordFn, e]), hMatEqZero, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [linMap3 T h hG hφ hd, linMap3 T h hG ((iffNeEqEqZero hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [hMatEqZero, zero_add] using
      (spanZMod T h hG e₁ (d := e p 1) (by simp [coordFn, e])).matNonpos (lowOnePt T (span (ZMod p) {e p 0}))
  · rw [linMap3 T h hG e₁ s₁]
    exact matNonneg7 T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [coordFn, e], m₀⟩) inf_le_right
  · rw [linMap3 T h hG e₀ s₀, linMap3 T h hG e₁ s₁]
    exact mat156 T h hG inf_le_right inf_le_right hSup5
  · rw [hBSupLeEq T h hG (line (add_mem m₀ m₁)) (line m₁) (finSuccEquivGtScalarColumnImage (by simp [coordFn, e])),
      hBSupLeEq T h hG (line m₀) (line m₁) hFinsuppLapply3, span32]
  · rw [linMap3 T h hG e₀ s₀, linMap3 T h hG e₁ s₁, linMap3 T h hG addZMod (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], onePtE11 T h hG inf_le_right inf_le_right,
      onePtE11 T h hG inf_le_right inf_le_right, hSup5, sup (by simp [coordFn, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all
end APF.ResGeo.SupportedEqSingle
end
end

/- P.M88106 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
/-- 由单调性证LiftingModel非空 -/
theorem massMod (h:WinOK p η l) (hG:IsGoodRule D η l j G):Nonempty (LiftingModel D η l G) := by
  obtain ⟨T⟩ := sgAct W.mass (stabAct W j) (coordSum G) fun g => (sgEqRenaming h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (SupportedEqSingle.spanGtSingle T h hG).msEqIoc T.mass
  exact ⟨T, Z, hF, hH⟩
end APF.ResGeo
end
end

/- P.M32343 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 IsDnsTop ConjSpace
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
section flat16
variable {γ γ':ℝ → ℝ≥0} {m:Measure ℝ} [IsFiniteMeasure m] (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
/-- 证明γ μ:ℝ可积 -/
theorem IsBddWt.intgA (hγ:IsBddWt p γ):Integrable (fun μ => (γ μ:ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
omit [Fact (Nat.Prime p)] in
/-- 由几乎处处相等替换积分 -/
theorem IsBddWt.sSupE (hγ:IsBddWt p γ) (hγ':IsBddWt p γ'): ∫ μ, ((γ μ:ℝ)-γ' μ)^2 ∂m =
    ∫ μ, (γ μ*γ μ:ℝ) ∂m + ∫ μ, (γ' μ*γ' μ:ℝ) ∂m-2 * ∫ μ, (γ μ*γ' μ:ℝ) ∂m := by
  have int: ∀ {a b:ℝ → ℝ≥0}, IsBddWt p a → IsBddWt p b → Integrable (fun μ => (a μ*b μ:ℝ)) m :=
    fun ha hb => (ha.mul hb).intgA hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end flat16
namespace WtModel
variable {M:FMS.{0} (PFC p)} (B:WtModel p M) {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
/-- 化简得B.F 0 d=0 -/
theorem valEqZero25 {d} (hd:d ≠ 0):B.F 0 d = 0 := by
  simpa using B.smulEq (IsBddWt.const 0) 0 hd
include hγ hγ'
/-- 以积分表示距离平方 -/
theorem distEqInt3 {d} (hd:d ≠ 0):dist (B.F γ d) (B.F γ' d)^2 = ∫ μ, ((γ μ:ℝ)-γ' μ)^2 ∂B.m := by
  rw [hγ.sSupE B.icoEqZero hγ', intIoi, ← matEqPow, ← matEqPow, B.matEqInt hγ hγ hd, B.matEqInt hγ' hγ' hd,
    B.matEqInt hγ hγ' hd]
/-- 把box的加法改为迭代 -/
private theorem add1014 {d d':FpSpace p} (hd:LinearIndependent (ZMod p) ![d, d']) {φ} (hφ:NZFS p φ)
    (h₀:φ d = 0) (h₁:φ d' ≠ 0):(APF.RMA.box (B.F γ d) (B.F (γ+γ') d')) = (APF.RMA.box (APF.RMA.box (B.F γ d) (B.F γ d')) (B.F γ' d')) := by
  have ne:d ≠ 0 := hd.ne_zero 0
  have ne':d' ≠ 0 := hd.ne_zero 1
  rw [B.add13 hγ hγ' ne']
  refine (RMA.BindD.elimA (B.topA hγ' hφ h₁) ?_ ?_).symm
  · rw [RMA.BindD, B.matEqZero7 hγ hγ' hd, B.matEqZero13 hγ hγ' hφ ne h₀, add_zero]
  · rw [RMA.BindD, B.matEqInt hγ hγ' ne', B.matEqInt2 hγ hγ' hφ h₁, add_neg_cancel]
end WtModel
/-- 化简证ZMod线性无关 -/
theorem ConjSpace.liZMod6 (c:ZMod p):LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1+c • Finsupp.single 1 1:FpSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁
/-- 由单调性证调整box第1项的F -/
theorem WtModel.finsupp11 {M:FMS.{0} (PFC p)} (B:WtModel p M) {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
    (le: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ γ' μ) :
    (APF.RMA.box (B.F γ (Finsupp.single 0 1+Finsupp.single 1 1)) (B.F γ' (Finsupp.single 1 1))) =
      (APF.RMA.box (B.F γ (Finsupp.single 0 1)) (B.F γ' (Finsupp.single 1 1))) := by
  have hδ := hγ'.midFldGt hγ.1
  have i₀:LinearIndependent (ZMod p) ![(Finsupp.single 0 1:FpSpace p), Finsupp.single 1 1] := liZMod2 zero_ne_one
  have i₁:LinearIndependent (ZMod p) ![(Finsupp.single 0 1+Finsupp.single 1 1:FpSpace p), Finsupp.single 1 1] := by
    simpa using liZMod6 (1:ZMod p)
  have split:γ' =ᵐ[B.m] γ+(γ'-γ) := by
    filter_upwards [mem_ae_iff.2 B.icoEqZero] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin: ∀ c:ZMod p, NZFS p (Finsupp.lapply 1-c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.monoIcoEq hγ' (hγ.add hδ) split (by simp), B.add1014 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.add1014 hγ hδ i₀ (fin 0) (by simp) (by simp), B.add9 hγ i₀]
namespace LiftingModel
variable [W.IsDense] (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {g:stabPow p j}
/-- 验证素幂滤过的RMA.BindD -/
def NegZeroBox (g:stabPow p j) (y:O.T.N.F):Prop :=
  ∀ i, RMA.BindD (O.G' (column g i)) (O.lowRange g i) y ∧ cPair (O.G' (column g i)) y = 0
omit [W.IsDense] in
/-- 证明embed与数乘相容 -/
theorem huMatEq (c:ℝ≥0) (u:W.M.F):O.embed (c • u) = c • O.embed u := O.T.huMatEq c u
include h hG
section sub15
variable {u u':W.M.F} (hu:u ∈ sub15 G g) (hu':u' ∈ sub15 G g)
include hu hu'
/-- embed与box换序 -/
theorem huMatEq2:O.embed (APF.RMA.box u u') = (APF.RMA.box (O.embed u) (O.embed u')) := (dist9 h hG O.T hu hu').2.1
/-- 将cPair值化为cPair u u' -/
theorem matE227:cPair (O.embed u) (O.embed u') = cPair u u' := (dist9 h hG O.T hu hu').2.2
/-- 将dist值化为dist u u' -/
theorem dist38:dist (O.embed u) (O.embed u') = dist u u' := (dist9 h hG O.T hu hu').1
/-- 改写得u=u' -/
theorem uId3 (e:O.embed u = O.embed u'):u = u' := by
  rw [← dist_eq_zero, ← O.dist38 h hG hu hu', e, dist_self]
end sub15
omit O in
/-- 将cPair值化为j*winMass η -/
theorem matEqMul25 {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    cPair (G.up (j+1) L) (G.up (j+1) L) = j*winMass η := by
  rw [matEqPow, hG.powEqRk h (hL.comp (polyMod j.le_succ))]
omit O in
/-- 化简验证AtTopMat -/
theorem finsuppGeMod (g:stabPow p j) (i:ℕ):AtTopMat G g (Finsupp.single i (1:ℝ≥0)) (G.up (j+1) (evenFm (column g i))) :=
  have up := hG.matGtBase h j.le_succ
  finsuppSingle4 h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using matEqMul25 h hG hL
omit O in
/-- 化简验证AtTopMat -/
theorem finsuppGeMod2 (g:stabPow p j) (i:ℕ):AtTopMat G g (Finsupp.single i (1:ℝ≥0)) (entF W (evenFm (column g i))) :=
  finsuppSingle4 h hG g i eqvSm (by simpa using sm68) fun L hL => by
    simpa using (hG.matGtBase h j.le_succ).2.2.2.2.1 L hL
/-- 将cPair值化为j*winMass η -/
theorem matEqMul17 (g:stabPow p j) (i:ℕ):cPair (O.G' (column g i)) (O.G' (column g i)) = j*winMass η := by
  rw [O.matE227 h hG (finsuppGeMod h hG g i).zModIff (finsuppGeMod h hG g i).zModIff, matEqMul25 h hG (smRk7 g i)]
/-- 推出O.NegZeroBox g (O.Z.F γ d) -/
theorem sgEvalIff (g:stabPow p j) {γ} (hγ:IsBddWt p γ) {d} (hd:d ≠ 0):O.NegZeroBox g (O.Z.F γ d) := fun i =>
  ⟨((O.rkEqZero h hG g i).1.sEqStep _).1 (O.rkEqZero2 h hG hγ g i hd).1,
    ((O.succ2 h hG (zNeZero g i)).coneMemNe hγ).1 d hd⟩
/-- 验证条件集满足BoxSum -/
theorem evalIffSmul7 (g:stabPow p j):BoxSum {y | O.NegZeroBox g y} where
  zero i := ⟨evalIff_2 _ _, matEqZero _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [matE2, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨RMA.BindD.box (O.rkEqZero h hG g i).1 (hx i).1 (hy i).1, by
    rw [RMA.BindD.matE15 (O.rkEqZero h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
/-- 由matE推得rkMat -/
theorem rkMat {y y':O.T.N.F} (hy:O.NegZeroBox g y) (hy':O.NegZeroBox g y') (a b a' b':ℝ≥0) :
    let x := (APF.RMA.box (a • O.G' (column g 0)) (b • O.G' (column g 1)))
    let x' := (APF.RMA.box (a' • O.G' (column g 0)) (b' • O.G' (column g 1)))
    cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y' ∧ (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) = (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) := by
  refine (dist39 (smulBoxGe _ _).coneGen (O.evalIffSmul7 h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨topA, off⟩ := O.rkEqZero h hG g 1
  have comapBd := (topA.sEqStep _).1 (off _ ((hG.matGtBase h j.le_succ).1.eqv.smRk8 g one_ne_zero)).1
  rw [matE, RMA.BindD.matBd (valEqZero12 topA b) ((RMA.BindD.smul comapBd a).stepH b) ((hy 1).1.stepH b),
    matE2, matE2, matE y, matE y, (hy 0).2, (hy 1).2]
  simp
/-- 验证和满足cPair -/
theorem mat230 {y y':O.T.N.F} (hy:O.NegZeroBox g y) (hy':O.NegZeroBox g y') (a a':ℝ≥0) :
    cPair (APF.RMA.box (a • O.G' (column g 0)) y) (APF.RMA.box (a' • O.G' (column g 0)) y') = a*a'*(j*winMass η)+cPair y y' ∧
    (APF.RMA.box (APF.RMA.box (a • O.G' (column g 0)) y) (APF.RMA.box (a' • O.G' (column g 0)) y')) = (APF.RMA.box ((a+a') • O.G' (column g 0)) (APF.RMA.box y y')) := by
  simpa [mat9, O.matEqMul17 h hG, add5] using O.rkMat h hG hy hy' a 0 a' 0
/-- 把box嵌套改为右结合 -/
theorem rk7 {y y':O.T.N.F} (hy:O.NegZeroBox g y) (hy':O.NegZeroBox g y') (a b:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box (a • O.G' (column g 0)) y) (APF.RMA.box (b • O.G' (column g 1)) y')) =
      (APF.RMA.box (APF.RMA.box (a • O.G' (column g 0)) (b • O.G' (column g 1))) (APF.RMA.box y y')) := by
  simpa using (O.rkMat h hG hy hy' a 0 0 b).2
end LiftingModel
end APF.ResGeo
end
end

/- P.M21783 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
/-- 要求Lift含isBddWt及ctrEqv -/
structure LiftingModel.Lift (O:LiftingModel D η l G) (ϱ:ℝ≥0) (γ:ℝ → ℝ≥0) (q:PPF W (j+1)):Prop where
  isBddWt:IsBddWt p γ
  ctrEqv:CtrEqv q
  le:Le q fun E => ϱ • entF W E
  conePairing_up_eq: ∀ L, LocU L → cPair (q L) (G.up (j+1) L) = ϱ*(j*winMass η)
  embed_eq:O.embed (q (evenFm (bVec 0))) = (APF.RMA.box (ϱ • O.G' (bVec 0)) (O.Z.F γ (Finsupp.single 0 1)))
  isAsymptoticFil: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (q L) (liftFil D η l j ϱ γ L)
end APF.ResGeo
end
end

/- P.M48326 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace ConjSpace
variable [W.IsDense] {ϱ real38:ℝ≥0} {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
  {L:MSS → ZMod (p^(j+1))} (hL:LocU L)
include hγ hL
/-- 证明liftFil与数乘相容 -/
theorem star5 (c:ℝ≥0):liftFil D η l j (c*ϱ) (c • γ) L = c • liftFil D η l j ϱ γ L := by
  have coneMemNe := exactsConst (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [liftFil, liftFil, ← (spanRange coneMemNe coneMemNe c hL).2.1]
  congr 1
  funext i μ
  simp only [liftWt, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
/-- 逐点，把liftFil化为APF.RMA.box -/
theorem totalLeA:liftFil D η l j (ϱ+real38) (γ+γ') L = (APF.RMA.box (liftFil D η l j ϱ γ L) (liftFil D η l j real38 γ' L)) := by
  rw [liftFil, liftFil, liftFil, ← (spanRange (exactsConst hγ) (exactsConst hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [liftWt, Pi.add_apply]
  split_ifs <;> simp <;> ring
/-- 以积分表示距离平方 -/
theorem distEqMes (h:WinOK p η l) :
    dist (liftFil D η l j ϱ γ L) (liftFil D η l j ϱ γ' L)^2 = ∫ μ, ((γ μ:ℝ)-γ' μ)^2 ∂logMes p := by
  have m := D.isFinEqReal
  rw [D.mes2 (by have := h.seven_le; omega)] at m
  have := m.1
  rw [hγ.sSupE m.2.1 hγ', intIoi, ← matEqPow, ← matEqPow, matEqMes h hγ hγ hL, matEqMes h hγ' hγ' hL,
    matEqMes h hγ hγ' hL]
  ring
end ConjSpace
/-- 由单调性证积分为零 -/
private theorem intEqZero5 {γ γ':ℝ → ℝ≥0} {m:Measure ℝ} (e:γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ:ℝ)-γ' μ)^2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X:Type} [MetricSpace X] {x y:ℕ → X} {a b:X}
/-- 化简证x的收敛性 -/
private theorem tendstoTop12 {r:ℕ → ℝ} (hr:Tendsto r atTop (𝓝 0)) (hx: ∀ n, dist (x n) a^2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [RMA X]
/-- 由comp_def推得tendstoGtLim -/
private theorem tendstoGtLim (hx:Tendsto x atTop (𝓝 a)) (b:X) :
    Tendsto (fun n => cPair (x n) b) atTop (𝓝 (cPair a b)) := by
  simpa only [Function.comp_def] using (contGtMat.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
/-- 由comp_def推得tendstoGeDist -/
private theorem tendstoGeDist [CAT0 X] (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => (APF.RMA.box (x n) (y n))) atTop (𝓝 (APF.RMA.box a b)) := by
  simpa only [Function.comp_def] using (contGt.tendsto (a, b)).comp (hx.prodMk_nhds hy)
/-- 双向比较得IsAsymptotic Ξ a b -/
private theorem leGeTendsto {K:Type} [Field K] {M:FMS.{0} K} {Ξ a b:M.F} {x y:ℕ → M.F}
    (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b)) (h: ∀ n, IsAsymptotic Ξ (x n) (y n)):IsAsymptotic Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a+dist (y n) b) ?_ fun n => ?_)
    (distMesNonneg _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := distMesBd Ξ a (x n) b
    have h₂ := distMesBd Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [distLeDist Ξ a (x n), distLeDist Ξ (y n) b, dist_comm a (x n)]
end Limits
namespace LiftingModel
open IsDnsTop hiding star5
open ConjSpace
variable [W.IsDense] (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 化简得O.Lift 1 0 (G.up (j+1)) -/
theorem lift2:O.Lift 1 0 (G.up (j+1)) where
  isBddWt := IsBddWt.const 0
  ctrEqv := (hG.matGtBase h j.le_succ).1
  le := by simpa using (hG.matGtBase h j.le_succ).2.2.1
  conePairing_up_eq L hL := by simpa using matEqMul25 h hG hL
  embed_eq := by rw [O.Z.valEqZero25 (by simp), one_smul, boxEqTop]
  isAsymptoticFil L hL := (hG.mat207 h hL).2
/-- 化简得O.Lift 1 1 (lowExt G) -/
theorem lift5:O.Lift 1 1 (lowExt G) where
  isBddWt := IsBddWt.const 1
  ctrEqv := hG.eqvInd
  le := by simpa using hG.eqvEqv h
  conePairing_up_eq L hL := by simpa using (hG.mat57 h hL).1
  embed_eq := by rw [O.xLeExp h hG (zNeZero2 0), zEqFinsupp, one_smul]
  isAsymptoticFil L hL := (hG.mat207 h hL).1
variable {O} {ϱ real38:ℝ≥0} {γ γ':ℝ → ℝ≥0} {q q':PPF W (j+1)}
/-- 把O.embed化为APF.RMA.box -/
theorem Lift.smEqMod (hq:O.Lift ϱ γ q) {a:VecPow p j} (ha:reduceP a ≠ 0) :
    O.embed (q (evenFm a)) = (APF.RMA.box (ϱ • O.G' a) (O.Z.F γ (reduceP a))) := by
  obtain ⟨g, rfl⟩ := rkEqA ha
  have move: ∀ {x:PPF W (j+1)}, Eqv x → O.T.b.smul g (O.embed (x (evenFm (bVec 0)))) = O.embed (x (evenFm (column g 0))) :=
    fun hx => by rw [O.T.stepEq, sgEqMod, hx.matEqMod g (zNeZero2 0)]
  rw [← move hq.ctrEqv.eqv, hq.embed_eq, ← O.actEqMove h hG hq.isBddWt g (zNeZero2 0), zEqFinsupp, G',  G',
    ← move (O.lift2 h hG).ctrEqv.eqv, Action.smul, coneE, cone2]
  rfl
/-- 验证素幂滤过的AtTopMat -/
theorem Lift.finsuppSingle2 (hq:O.Lift ϱ γ q) (g:stabPow p j) (i:ℕ):AtTopMat G g (Finsupp.single i ϱ) (q (evenFm (column g i))) :=
  finsuppSingle4 h hG g i hq.ctrEqv.eqv hq.le hq.conePairing_up_eq
/-- 将cPair化为和 -/
theorem Lift.lowE (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') {L} (hL:LocU L) :
    cPair (q L) (q' L) = ϱ*real38*(j*winMass η) + ∫ μ, (γ μ*γ' μ:ℝ) ∂logMes p := by
  have d := zNeZero (1:stabPow p j) 0
  rw [hq.ctrEqv.eqv.lowE hq'.ctrEqv.eqv (smZMod15 d) hL, ← O.matE227 h hG (hq.finsuppSingle2 h hG 1 0).zModIff (hq'.finsuppSingle2 h hG 1 0).zModIff,
    hq.smEqMod h hG d, hq'.smEqMod h hG d,
    (O.mat230 h hG (O.sgEvalIff h hG 1 hq.isBddWt d) (O.sgEvalIff h hG 1 hq'.isBddWt d) _ _).1,
    O.Z.matEqInt hq.isBddWt hq'.isBddWt d, O.castGtNeSec h hG]
/-- 将dist化为距离 -/
theorem Lift.dist11 (hq:O.Lift ϱ γ q) (hq':O.Lift ϱ γ' q') {L} (hL:LocU L) :
    dist (q L) (q' L) = dist (liftFil D η l j ϱ γ L) (liftFil D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, ← matEqPow, ← matEqPow, ← matEqPow, ← matEqPow,
    hq.lowE h hG hq hL, hq'.lowE h hG hq' hL, hq.lowE h hG hq' hL, matEqMes h hq.isBddWt hq.isBddWt hL,
    matEqMes h hq'.isBddWt hq'.isBddWt hL, matEqMes h hq.isBddWt hq'.isBddWt hL]
/-- 改写得q L=q' L -/
theorem Lift.isomorphicA (hq:O.Lift ϱ γ q) (hq':O.Lift ϱ γ' q') (e:γ =ᵐ[logMes p] γ') {L} (hL:LocU L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist11 h hG hq' hL, ← sq_eq_zero_iff, distEqMes hq.isBddWt hq'.isBddWt hL h,
    intEqZero5 e]
/-- 将q值化为q L -/
theorem Lift.mvPE (hq:O.Lift ϱ γ q) (β:(ZMod (p^(j+1)))ˣ) {L} (hL:LocU L) :
    q (fun ω => β*L ω) = q L := by
  have eqv:Eqv fun E:MSS → ZMod (p^(j+1)) => q (β.mulLeft ∘ E) := hq.ctrEqv.eqv.comp (uniqueSymmApply _)
  have d := zNeZero (1:stabPow p j) 0
  obtain ⟨σ, rfl⟩ := (smZMod15 d).conj hL
  refine (eqv σ _ (smZMod15 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.ctrEqv.eqv σ _ (smZMod15 d)))
  have hβ:digitAt p 0 (β:ZMod (p^(j+1))) ≠ 0 := (isUnitIffMod _).1 β.isUnit
  have d':reduceP ((β:ZMod (p^(j+1))) • column (1:stabPow p j) 0) ≠ 0 := by
    rw [zMod11]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := rkEqA d'
  have form:evenFm (column g 0) = β.mulLeft ∘ evenFm (column 1 0) := by rw [hg]; exact mulEqMvP _ _ _
  have theta:AddIsFm W evenEmb g (Finsupp.single 0 (ϱ:ℝ)) = AddIsFm W evenEmb (1:stabPow p j) (Finsupp.single 0 (ϱ:ℝ)) := by
    rw [htLeC, htLeC, form]
    exact congrArg _ (leBdEq (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit:O.G' (column g 0) = O.G' (column 1 0) := by
    rw [G', form]
    exact congrArg O.embed ((hG.matGtBase h j.le_succ).2.2.2.1 β _ (smZMod15 d))
  beta_reduce
  rw [← form]
  refine O.uId3 h hG ((hq.finsuppSingle2 h hG g 0).congr theta).zModIff (hq.finsuppSingle2 h hG 1 0).zModIff ?_
  rw [hq.smEqMod h hG (zNeZero g 0), hq.smEqMod h hG d, unit, hg, zMod11, O.Z.smulEqSmulEq hq.isBddWt hβ]
omit h hG in
/-- 化简证O.Lift对数乘的封闭性 -/
theorem Lift.smul (hq:O.Lift ϱ γ q) (c:ℝ≥0):O.Lift (c*ϱ) (c • γ) fun E => c • q E where
  isBddWt := hq.isBddWt.smul c
  ctrEqv := ⟨hq.ctrEqv.eqv.smul c, fun E hE => (hq.ctrEqv.isCentered E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  conePairing_up_eq L hL := by rw [mat4, hq.conePairing_up_eq L hL, NNReal.coe_mul, mul_assoc]
  embed_eq := by rw [O.huMatEq, hq.embed_eq, boxE, mul_smul, O.Z.smulEq hq.isBddWt c (by simp)]
  isAsymptoticFil L hL := by rw [ConjSpace.star5 hq.isBddWt hL, IsAsymptotic, distMes, hq.isAsymptoticFil L hL, mul_zero]
/-- 构造IsAsymptotic所需见证 -/
private theorem Lift.mat149 (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') {L} (hL:LocU L) :
    IsAsymptotic (truncSum W (j+1) L) (APF.RMA.box (q L) (q' L)) (liftFil D η l j (ϱ+real38) (γ+γ') L) := by
  obtain ⟨B, hB⟩ := hL.exIndRange
  obtain ⟨topA, -, -, comapBd, -⟩ := matRange (D := D) hL hB
  rw [totalLeA hq.isBddWt hq'.isBddWt hL]
  exact (mat107 topA (comapBd _ (exactsConst hq.isBddWt)) (comapBd _ (exactsConst hq'.isBddWt)) (hq.isAsymptoticFil L hL)
    (hq'.isAsymptoticFil L hL)).2 (by rw [hq.lowE h hG hq' hL, ← liftFil, ← liftFil, matEqMes h hq.isBddWt hq'.isBddWt hL])
/-- 整数运算传递O.Lift条件 -/
theorem Lift.box (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q'):O.Lift (ϱ+real38) (γ+γ') fun E => (APF.RMA.box (q E) (q' E)) := by
  have coneMemNe := hq.isBddWt.add hq'.isBddWt
  have eqv := hq.ctrEqv.eqv.box hq'.ctrEqv.eqv
  have top2: ∀ L, LocU L → IsPolar (APF.RMA.box (q L) (q' L)) := fun L hL => by
    simpa using (IsAsymptotic.zMod3 hL (by have := h.seven_le; omega) (exactsConst coneMemNe) (hq.mat149 h hG hq' hL)).1 0
  have d := zNeZero (1:stabPow p j) 0
  have grA:O.embed (APF.RMA.box (q (evenFm (column 1 0))) (q' (evenFm (column 1 0)))) =
      (APF.RMA.box ((ϱ+real38) • O.G' (column 1 0)) (O.Z.F (γ+γ') (reduceP (column (1:stabPow p j) 0)))) := by
    rw [O.huMatEq2 h hG (hq.finsuppSingle2 h hG 1 0).zModIff (hq'.finsuppSingle2 h hG 1 0).zModIff, hq.smEqMod h hG d, hq'.smEqMod h hG d,
      (O.mat230 h hG (O.sgEvalIff h hG 1 hq.isBddWt d) (O.sgEvalIff h hG 1 hq'.isBddWt d) _ _).2,
      O.Z.add13 hq.isBddWt hq'.isBddWt d]
  refine ⟨coneMemNe, ⟨eqv, top2⟩, fun E E' hE => ?_, fun L hL => ?_, zEqFinsupp (p := p) (j := j) 0 ▸ grA,
    fun L hL => hq.mat149 h hG hq' hL⟩
  ·
    have split: ∀ L, LocU (pairV L E') → (APF.RMA.box (APF.RMA.box (q L) (q' L)) ((ϱ+real38) • entF W E')) =
        (APF.RMA.box (APF.RMA.box (q L) (ϱ • entF W E')) (APF.RMA.box (q' L) (real38 • entF W E'))) := fun L hL => by
      have fix: ∀ c:ℝ≥0, StabFix E' (c • entF W E') := fun c => (smMatCl E').1.smul c _ (smMat3 hL.snd.1)
      rw [(dist2 hL.pEqZero (hq.ctrEqv.isCentered L hL.computableGt) (hq'.ctrEqv.isCentered L hL.computableGt) (top2 L hL.computableGt) (hq.ctrEqv.eqv.evalEqU hL.computableGt)
        (hq'.ctrEqv.eqv.evalEqU hL.computableGt) (fix ϱ) (fix real38)).2.2, add5]
    exact (split _ (hE.addGt id)).trans
      ((congrArg₂ APF.RMA.box (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.finsuppSingle2 h hG 1 0).box h hG (hq'.finsuppSingle2 h hG 1 0)).zModIff
    have prod := (O.mat230 h hG (O.sgEvalIff h hG 1 coneMemNe d) (O.evalIffSmul7 h hG 1).zero (ϱ+real38) 1).1
    rw [eqv.lowE (O.lift2 h hG).ctrEqv.eqv (smZMod15 d) hL, ← O.matE227 h hG mem (finsuppGeMod h hG 1 0).zModIff, grA]
    simpa using prod
/-- 由同余性得∃q,O.Lift ϱ γ q -/
theorem exLift2 {hZeroGe_2:ℕ → ℝ → ℝ≥0} {qs:ℕ → PPF W (j+1)} (hq: ∀ n, O.Lift ϱ (hZeroGe_2 n) (qs n))
    (hγ:IsBddWt p γ) (e:Tendsto (fun n => ∫ μ, ((hZeroGe_2 n μ:ℝ)-γ μ)^2 ∂logMes p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have degreesLeUniv: ∀ L, LocU L → Tendsto (fun n => liftFil D η l j ϱ (hZeroGe_2 n) L) atTop (𝓝 (liftFil D η l j ϱ γ L)) :=
    fun L hL => tendstoTop12 e fun n => distEqMes (hq n).isBddWt hγ hL h
  obtain ⟨q, lim⟩: ∃ q:PPF W (j+1), ∀ L, LocU L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (degreesLeUniv L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).dist11 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).ctrEqv.eqv g E hE] using lim _ (hE.locA g)
  · exact clMat2.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).ctrEqv.isCentered E hE)
  · refine tendsto_nhds_unique (tendstoGeDist (lim _ (hE.addGt id).computableGt) tendsto_const_nhds) ?_
    exact (tendstoGeDist (lim E hE.computableGt) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendstoGtLim (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).conePairing_up_eq L hL).symm
  · refine tendsto_nhds_unique (((lipschitzWith3 O.T.embed).continuous.tendsto _).comp (lim _ (smSF 0))) ?_
    refine (tendstoGeDist tendsto_const_nhds (tendstoTop12 e fun n => ?_)).congr fun n => (hq n).embed_eq.symm
    rw [O.Z.distEqInt3 (hq n).isBddWt hγ (by simp), O.castGtNeSec h hG]
  · exact leGeTendsto (lim L hL) (degreesLeUniv L hL) fun n => (hq n).isAsymptoticFil L hL
/-- 线性组合，将cPair化为和 -/
theorem Lift.eNNRealLeMetric (hq:O.Lift ϱ γ q) {L} (hL:LocU L) :
    cPair (entF W L) (q L) = ϱ*(j*winMass η) + ∫ μ, (γ μ:ℝ) ∂logMes p := by
  have d := zNeZero (1:stabPow p j) 0
  have up := hG.matGtBase h j.le_succ
  have is := smRk2 (1:stabPow p j) 0
  have low: ∀ u ∈ sub15 G 1, ϱ*cPair u (G.up (j+1) (evenFm (column 1 0))) +
      cPair (O.embed u) (O.Z.F γ (reduceP (column (1:stabPow p j) 0))) ≤ cPair u (q (evenFm (column 1 0))) := fun u hu => by
    rw [← O.matE227 h hG hu (hq.finsuppSingle2 h hG 1 0).zModIff, ← O.matE227 h hG hu (finsuppGeMod h hG 1 0).zModIff, hq.smEqMod h hG d,
      ← matE2]
    exact matBd _ _ _
  have top := low _ (finsuppGeMod2 h hG 1 0).zModIff
  have neg := low _ (finsupp8 (W := W) (1:stabPow p j) 0 ▸ (monoPar (G := G) 1 _).zModIff)
  have topA := (matMod evenEmb (1:stabPow p j) 0).topA (W := W)
  have comapBd := (topA.sEqStep _).1 (InrD.topA3 ((up.1.eqv.evalEqU (smZMod15 d)).on is.ge))
  have le := topA.matNonpos (q (evenFm (column 1 0)))
  obtain ⟨m₁, m₂⟩ := O.eNNRealLeMetric h hG hq.isBddWt 1 0 0
  have mG := up.2.2.2.2.1 _ (smZMod15 d)
  rw [ite_eq_left rfl, O.castGtNeSec h hG] at m₁ m₂
  rw [is.top] at m₁ comapBd le
  rw [matE (G.up _ _), matE (G.up _ _), mG] at comapBd
  rw [matE (q _), matE (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right comapBd] at neg
  rw [eqvSm.lowE hq.ctrEqv.eqv (smZMod15 d) hL]
  linarith
end LiftingModel
end APF.ResGeo
end
end

/- P.M27266 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 取函数hMap_5作上确界 -/
theorem ClPure.contGtOver {M:FMS.{0} ℚ} {T:CSys} (b:ClPure M T) (hm:M.mass = 1) :
    ∃ hMap_5:M.F → T.X, Continuous hMap_5 ∧ ∀ y:M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β:ℝ => T.scale (-β) (b.grpOver (y.step β))) (hMap_5 y).pt.1 :=
  T.contGtOver (𝔏 := M.Sub Unit) hm b.grpOver (fun S => (b.pure S).1) fun S => (b.pure S).2
/-- 由T和realize构造surjIffVal -/
def ClPure.surjIffVal {M:FMS.{0} ℚ} {T:CSys} (b:ClPure M T) (hm:M.mass = 1):GeoPlace (M.Sub Unit) where
  T := T
  totalRank_eq_one := hm
  realize := b.grpOver
  pure S := (b.pure S).1
  rank_realize S := (b.pure S).2
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Pt.o, trivial⟩⟩
  realizeFiltration := (b.contGtOver hm).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (b.contGtOver hm).choose_spec.1
  isLUB_realizeFilt := (b.contGtOver hm).choose_spec.2
/-- 按定义证AGG非空 -/
theorem PowModel.nonemparModel (Z:PowModel):Nonempty AGG := by
  have D: ∀ ℓ:Nat.Primes, Z.LocAux ℓ := fun ℓ => (Z.psEqMvP ℓ.2).some
  have r: ∀ P:Nat.Primes, NumRk Z.massRep (D P).grpPrimes2 (AlgClosZMod P) :=
    fun P => ((D P).surjEqCone P).some
  exact ⟨{
    toGsGeo := Z.massRep
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).grpPrimes2.surjIffVal Z.rep.mass
    B_pl_eq_univ := fun _ => rfl
    map_smul_eq_scale_padicValInt := fun ℓ => (D ℓ).sgProd ℓ.2
    realize := fun ℓ => (D ℓ).grpPrimes2.grpOver
    realize_eq_pl := fun _ _ => rfl
    isPurerank := fun ℓ => (D ℓ).grpPrimes2.pure
    realize_directSum := fun ℓ => (D ℓ).grpPrimes2.dirSubmodules
    realize_inf_comap := fun ℓ => (D ℓ).grpPrimes2.comap
    map_realize_le := fun ℓ => (D ℓ).grpPrimes2.map
    localAct := fun ℓ => (D ℓ).act
    localAct_realize := fun ℓ g _ _ S => (D ℓ).act2 ℓ.2 g S
    primeDefectBound := Z.matLeReal D
    res := fun P => (r P).res
    red := fun P => (r P).red
    rank_red := fun P => (r P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (r P).polynomialIdentityMemResidueField
    red_act := fun P => (r P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (r P).poly3
    map_red_le_and_rel_le := fun P => (r P).polyIdBd }⟩
/-- 高斯模型中AGG非空 -/
theorem nonempbinModel (m:BinGauss):Nonempty AGG :=
  let ⟨m'⟩ := m.toSeedModel.nonempbin
  let ⟨P⟩ := m'.nonempseed
  let ⟨Z⟩ := P.nonemppowModel
  Z.nonemparModel
end APF
end
end

/- P.M89833 -/
section
open Filter Topology MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section ExpSr
variable {p:ℕ} [Fact p.Prime] [NeZero p] (W:ResGG p)
/-- 要求StepSub W y∧StabFix Z y -/
def SmComb {Γ:Type} (Z:MSS → Γ) (y:W.M.F):Prop := StepSub W y ∧ StabFix Z y
/-- ExpSr含comb及add7 -/
structure ExpSr (n:ℕ) (η:ℝ) (Λ:Finset ℝ) where
  comb: ∀ {σ:Type} [Fintype σ], (σ → MSS → ZMod (p^n)) → (σ × Λ × Fin n → ℝ≥0) → W.M.F
  add7: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a b,
    LocU (fun ω α => E α ω) → comb E (a+b) = (APF.RMA.box (comb E a) (comb E b))
  spanEq: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (t:ℝ≥0) a,
    LocU (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a b, LocU (fun ω α => E α ω) →
    cPair (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j)*b (α, l, j'):ℝ)*(min (j:ℕ) j'+1)*winMass η
  sub: ∀ {σ τ:Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E:σ → MSS → ZMod (p^n)) (i:τ ↪ σ) a,
    LocU (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  zMod_5: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (g:MixRen),
    LocU (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  spanEqTop: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E E':σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → LocU (fun ω α => E' α ω) →
    (∀ α l (j:Fin n), a (α, l, j) ≠ 0 → ∀ ω, (p:ZMod (p^n))^((j:ℕ)+1) ∣ E α ω-E' α ω) →
    comb E a = comb E' a
  mvPDvdEval: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (α γ:σ) (β:(ZMod (p^n))ˣ)
    (χ:ZMod (p^n)) (i:Fin 2), α ≠ γ → LocU (fun ω α => E α ω) →
    (∀ l (m:ℕ), ∑ j:Fin n, (if m+i ≤ (j:ℕ) then a (α, l, j) else 0) ≤
      ∑ j:Fin n, if m ≤ (j:ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β*E α ω+(p:ZMod (p^n))^(i:ℕ)*χ*E γ ω) a = comb E a
  submoduleZMod_22: ∀ {Δ:Type} (E:MSS → ZMod (p^n)) (Z:MSS → Δ) (κ:Δ → ZMod (p^n)) a (ϱ:ℝ≥0),
    LocU E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    (APF.RMA.box (comb (fun _:Unit => fun ω => E ω+κ (Z ω)) a) (ϱ • entF W Z)) = (APF.RMA.box (comb (fun _:Unit => E) a) (ϱ • entF W Z))
  mass: ∀ (E:MSS → ZMod (p^n)) a, LocU E →
    cPair (comb (fun _:Unit => E) a) (entF W E) = ∑ l, ∑ j, (a ((), l, j):ℝ)*(j+1)*winMass η
  submoduleZMod_40: ∀ {Δ:Type} (E:MSS → ZMod (p^n)) (Z:MSS → Δ) a, LocU E → Indep E Z →
    cPair (comb (fun _:Unit => E) a) (entF W fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j):ℝ)*(j+1)*winMass η
  yMembership: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → StepSub W (comb E a)
  prod: ∀ {σ Δ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (Z:MSS → Δ) a b
    (y y':W.M.F), LocU (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → SmComb W Z y → SmComb W Z y' →
    dist (APF.RMA.box (comb E a) y) (APF.RMA.box (comb E b) y')^2 = dist (comb E a) (comb E b)^2+dist y y'^2
  pos: ∀ {Δ:Type} (E:MSS → ZMod (p^n)) (Z:MSS → Δ) a (y:W.M.F), LocU E → Loc Z → SmComb W Z y →
    0 ≤ cPair (comb (fun _:Unit => E) a) y
  moment: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (k:ℕ),
    LocU (fun ω α => E α ω) → Integrable (fun t:ℝ => t^(2*k)) (comb E a).rankMes ∧
      ∫ t, t^(2*k) ∂(comb E a).rankMes ≤ (Nat.doubleFactorial (2*k-1):ℝ)*radius (comb E a)^(2*k)
  powDivisibility_3: ∀ (E E':MSS → ZMod (p^n)) a (ϱ:ℝ≥0), LocU E → LocU E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _:Unit => E) a) (comb (fun _:Unit => E') a) ≤ 4*ϱ * √(H fun ω => E ω-E' ω)
  mean: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → (comb E a).mom1 = 0
  unit: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (β:σ → (ZMod (p^n))ˣ),
    LocU (fun ω α => E α ω) → comb (fun α ω => β α*E α ω) a = comb E a
variable {W}
open Classical in
/-- 用和定义poly2 -/
def ExpSr.poly2 {n η Λ} (𝒥:ExpSr W n η Λ) (l:Λ) (j:Fin n) (E₁ E₂:MSS → ZMod (p^n)) (s:OnePoint (ZMod p)) :
    W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s:ZMod p) => ![fun ω => E₁ ω+s.val*E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2:ℕ)+q.1 = j then 1 else 0
open Classical in
/-- 定义SmMod2 -/
def ExpSr.SmMod2 {n η Λ} (𝒥:ExpSr W n η Λ):Prop :=
  ∀ (l:Λ) (j:Fin n) (E₁ E₂:MSS → ZMod (p^n)) (N:Finset (OnePoint (ZMod p))) (s:OnePoint (ZMod p)),
    LocU (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := frobLim p (N.map (ptEmb p))
      (fun v => (lo η l).toNNReal • 𝒥.poly2 l j E₁ E₂ (Function.invFun (ptEmb p) v)) (ptEmb p s)
    radius h^2 = N.card^2*lo η l^2*(2*j+1)*winMass η-2*N.card*lo η l*(hiEnd η l-lo η l) +
      (hiEnd η l^2-lo η l^2) ∧
    dist h (((N.card:ℝ≥0)*(lo η l).toNNReal) • 𝒥.poly2 l j E₁ E₂ s)^2 = hiEnd η l^2-lo η l^2
end ExpSr
end APF.ResGeo
end
end
