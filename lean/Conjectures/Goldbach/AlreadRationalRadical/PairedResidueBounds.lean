import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients
import Conjectures.Goldbach.AlreadRationalRadical.LiftedCoordinateForms
import Conjectures.Goldbach.AlreadRationalRadical.ReductionDistanceEstimates

/-! 在稠密剩余域模型中比较成对变量与其和对应的滤过，推导局部估计。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M47297 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PrP3
open RMA CAT0
variable {Γ Δ Θ:Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
/-- 用外延性证使和与x相等 -/
private theorem fEqCoeff (φ:Γ →+ Δ) (hφ:Function.Surjective φ): ∃ (s:Δ → Γ) (ψ:Γ → φ.ker),
    (∀ x, s (φ x)+ψ x = x) ∧ (∀ x (k:φ.ker), ψ (x+k) = k+ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker: ∀ k:φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x-s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k+s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y-s ·) e₂.symm))
  · simp [ker, hs _]
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E':MSS → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
/-- 由单调性传递LocU条件 -/
private theorem indep20 (hE:LocU E) {ψ:Γ → Θ} {φ:Γ → Δ} (bij:Function.Bijective fun x => (ψ x, φ x))
    {Λ:Type} {Z:MSS → Λ} (h:Indep Z E):LocU (ψ ∘ E) ∧ Indep (ψ ∘ E) (pairV Z (φ ∘ E)) := by
  have parts:LocU (pairV (ψ ∘ E) (φ ∘ E)) := hE.comp (uniqueSymmApply (Equiv.ofBijective _ bij))
  exact ⟨parts.computableGt, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).elimA parts.pEqZero).2⟩
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense]
/-- 用外延性核对stabProj的等式 -/
theorem add142 {φ:Γ →+ Δ} (hφ:Function.Surjective φ) {χ:Γ →+ Θ} (hχ:Function.Surjective χ) {μ:Γ →+ Γ}
    (maps: ∀ x, χ x = 0 → φ (μ x) = 0) (gEqInl: ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE:LocU (pairV E E'))
    (c:ℝ≥0) {y:W.M.F} (hy:StabFix (χ ∘ E') y):stabProj E (APF.RMA.box (c • entF W (fun ω => E ω+μ (E' ω))) y) =
      stabProj (φ ∘ E) (APF.RMA.box (c • entF W (fun ω => φ (E ω+μ (E' ω)))) y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := fEqCoeff φ hφ
  obtain ⟨s', ψ', sum, -, hSum_6⟩ := fEqCoeff χ hχ
  let μ':χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have coeffEqP:Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := gEqInl y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', algebraicIndependentNeZero⟩ := indep20 hE.snd hSum_6 hE.pEqZero
  have high:Indep (fun ω => ψ (E ω+μ (E' ω))) (pairV E (χ ∘ E')) := by
    convert ((algebraicIndependentNeZero.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).mvPDvdEval (u'.comp (cardEqSubtype μ' coeffEqP))
      fun a => Equiv.addRight (ψ (a.1+μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low:DetBy (fun ω => φ (E ω+μ (E' ω))) (pairV (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω-E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have relativeInequalityAt_6:DetBy (pairV (χ ∘ E') (φ ∘ E)) (pairV E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split:entF W (fun ω => E ω+μ (E' ω)) =
      (APF.RMA.box (entF W (fun ω => ψ (E ω+μ (E' ω)))) (entF W fun ω => φ (E ω+μ (E' ω)))) := by
    rw [← (entropyindep (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (relativeInequalityAt_6 _ _ e))).1]
    exact leBdEq (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (indep20 hE.computableGt bij (hE.pEqZero.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have zMemF := (smMatCl _).1.smul c _ ((smMat3 (W := W) (ind.2.1.rootConjecture low)).mono low)
  have hSmEqMono11:StabFix (pairV (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (smMatCl _).1.box _ zMemF _ hSmEqMono11
  have top2 := (matH (W := W) high.1).smul c
  have fix' := (smMatCl _).1.smul c _ (smMat3 (W := W) high.1)
  have zero:IsPolar (0:W.M.F) := fun u _ => (matEqZero2 u).le
  have drop := distUEq (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (smMatCl _).1.zero fix
  rw [xIdL, xIdL] at drop
  rw [split, boxE, ← (dist3 high top2 fix' (StabFix.mono zMemF relativeInequalityAt_6) (hSmEqMono11.mono relativeInequalityAt_6)).2,
    projMatEq high (fun _ _ e => congrArg Prod.fst e) top2 fix' (StabFix.mono fix relativeInequalityAt_6), ← drop]
  exact projMonoEq (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _
/-- 由单调性核对shiftProj的等式 -/
theorem hEIndGt {φ:Γ →+ Δ} (hφ:Function.Surjective φ) {y:(MSS → Δ) → W.M.F} (hy:Eqv y) (c:ℝ≥0)
    (hE:LocU E):shiftProj W c (fun E => y (φ ∘ E)) E = shiftProj W c y (φ ∘ E) := by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  have bal := cardEqSubtype φ hφ
  have u:LocU (pairV E E') := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  have u':LocU (pairV (φ ∘ E) (φ ∘ E')) := indepIff.2 ⟨hE.comp bal, hEImpl.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := add142 (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.evalEqU u'.snd)
  rw [add17 (hy.comp bal) c u, add17 hy c u', boxMidEqL, boxMidEqL (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this
end APF.ResGeo.PrP3
end
end

/- P.M80197 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PrP3
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {i j n:ℕ}
/-- 通过mk'构造zMod84 -/
def zMod84 (h:j ≤ n):ZMod (p^n) →+ ZMod (p^j) := AddMonoidHom.mk' (lowDigits p j) (polyId2L h)
/-- 素幂滤过中zMod84为满射 -/
theorem surjMod2 (h:j ≤ n):Function.Surjective (zMod84 (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (polyEqMod h x).trans hx
/-- 改写证zMod84 h x为零的判据 -/
theorem zModIff6 (h:j ≤ n) (x:ZMod (p^n)):zMod84 h x = 0 ↔ (p:ZMod (p^n))^j ∣ x := by
  rw [← map_zero (zMod84 h), ← sub_zero x, ← polyIffCoeff h, sub_zero]
  rfl
/-- 将lowDigits值化为m -/
theorem polyEqV (h:j ≤ n) (m:ℕ):lowDigits p j (m:ZMod (p^n)) = m := by rw [polyEqMod h, map_natCast]
variable {E E':MSS → ZMod (p^n)}
/-- 推出LocU (lowDigits p j∘E) -/
theorem poly4 (h:j ≤ n) (hE:LocU E):LocU (lowDigits p j ∘ E) := hE.comp (polyMod h)
/-- 由单调性传递LocU条件 -/
theorem polyE8 (h:i ≤ n) (h':j ≤ n) (hE:LocU (pairV E E')):LocU (pairV (lowDigits p i ∘ E) (lowDigits p j ∘ E')) :=
  indepIff.2 ⟨poly4 h hE.computableGt, poly4 h' hE.snd,
    hE.pEqZero.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
/-- 逐点证核对和与lowDigits相等 -/
theorem poly12 (h:j ≤ n) (E E':MSS → ZMod (p^n)) :
    (lowDigits p j ∘ fun ω => E ω+E' ω) = fun ω => (lowDigits p j ∘ E) ω+(lowDigits p j ∘ E') ω := funext fun _ => polyId2L h _ _
/-- 逐点证核对和与lowDigits相等 -/
theorem poly25 (h:j ≤ n) (E E':MSS → ZMod (p^n)) :
    (lowDigits p j ∘ fun ω => E ω+(p:ZMod (p^n))*E' ω) =
      fun ω => (lowDigits p j ∘ E) ω+(p:ZMod (p^j))*(lowDigits p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, polyId2L h, polyIdL h, polyEqV h]
variable {x y:PPF W j}
/-- 逐点得(x.up j).up n=x.up n -/
theorem add22 (h:i ≤ j) (h':j ≤ n) (x:PPF W i):(x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => poly5 h h' _)
/-- 逐点得x.up n E=x.up n E' -/
theorem eqvTopEq (h:j ≤ n) (x:PPF W j) (e: ∀ ω, (p:ZMod (p^n))^j ∣ E ω-E' ω):x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (polyIffCoeff h _ _).2 (e ω))
/-- 素幂滤过中有CtrEqv (x.up n) -/
theorem eqvTop (h:j ≤ n) (hx:CtrEqv x):CtrEqv (x.up n) :=
  ⟨hx.eqv.comp (polyMod h), fun _ hE => hx.isCentered _ (poly4 h hE)⟩
/-- 改写得Le (x.up n) (y.up n) -/
theorem xLePow3 (h:j ≤ n) (le:Le x y):Le (x.up n) (y.up n) := fun E E' hE => by
  rw [PPF.up, poly12 h]
  exact le _ _ (polyE8 h h hE)
/-- 将up值化为x.up n E -/
theorem mul112 (h:j ≤ n) (hx: ∀ (β:(ZMod (p^j))ˣ) E, LocU E → x (fun ω => β*E ω) = x E)
    (β:(ZMod (p^n))ˣ) (hE:LocU E):x.up n (fun ω => β*E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := isUnitPoly h β.isUnit
  simpa only [PPF.up, Function.comp_def, polyIdL h, hβ] using hx β' _ (poly4 h hE)
/-- 改写证替换box第1项x.up n E -/
theorem add77 (h:j ≤ n)
    (hx: ∀ L L', LocU (pairV L L') → (APF.RMA.box (x (fun ω => L ω+p*L' ω)) (y L')) = (APF.RMA.box (x L) (y L'))) (hE:LocU (pairV E E')) :
    (APF.RMA.box (x.up n (fun ω => E ω+p*E' ω)) (y.up n E')) = (APF.RMA.box (x.up n E) (y.up n E')) := by
  rw [PPF.up, poly25 h]
  exact hx _ _ (polyE8 h h hE)
/-- 对s归纳核对lab的等式 -/
theorem lab4 (h:j ≤ n) (x y:PPF W j) (E₁ E₂:MSS → ZMod (p^n)) :
    lab (x.up n) (y.up n) E₁ E₂ = lab x y (lowDigits p j ∘ E₁) (lowDigits p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (fun t => APF.RMA.box (x t) _) (funext fun ω => ?_)
    simp only [oneMod, Function.comp_apply, polyId2L h, polyIdL h, polyEqV h]
variable [W.IsDense]
/-- 改写证Le对数乘的封闭性 -/
theorem polyGtGt (h:j ≤ n) (hx:Eqv x) {ϱ:ℝ≥0} (le:Le x fun E => ϱ • entF W E) :
    Le (x.up n) fun E => ϱ • entF W E := fun E E' hE => by
  rw [PPF.up, poly12 h]
  exact add10 hx le (poly4 h hE.computableGt) (hE.pEqZero.mono (fun _ _ => congrArg _) fun _ _ e => e) (lowDigits p j)
/-- 化简得Le (x.up n) (entF W) -/
theorem oneEqv (h:j ≤ n) (hx:Eqv x) (le:Le x (entF W)):Le (x.up n) (entF W) := by
  simpa only [one_smul] using polyGtGt h hx (ϱ := 1) (by simpa only [one_smul] using le)
/-- 核对shiftProj的等式 -/
theorem poly10 (h:j ≤ n) (hy:Eqv y) (c:ℝ≥0) (hE:LocU E) :
    shiftProj W c (y.up n) E = shiftProj W c y (lowDigits p j ∘ E) :=
  hEIndGt (surjMod2 h) hy c hE
/-- 逐点，将stabProj化为数乘 -/
theorem add171 {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) (hn:j+1 ≤ n)
    {c ϱ:ℝ≥0} (hLamBd3:c ≤ ϱ) (hE:LocU (pairV E E')) :
    stabProj E (APF.RMA.box (c • entF W (fun ω => E ω+p*E' ω)) (ϱ • G.up n E')) = c • (lowExt G).up n E := by
  have hj := j.le_succ.trans hn
  have u := polyE8 hn hj hE
  have maps: ∀ x, zMod84 hj x = 0 → zMod84 hn (AddMonoidHom.mulLeft (p:ZMod (p^n)) x) = 0 := fun x hx => by
    rw [zModIff6] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have gEqInl: ∀ y, zMod84 hn y = 0 → ∃ x, zMod84 hj x = 0 ∧ AddMonoidHom.mulLeft (p:ZMod (p^n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (zModIff6 hn y).1 hy
      exact ⟨p^j*t, (zModIff6 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix:StabFix (zMod84 hj ∘ E') (ϱ • G.up n E') := (smMatCl _).1.smul ϱ _ (hG.ctrEqv.eqv.evalEqU u.snd)
  have low:(fun ω => zMod84 hn (E ω+AddMonoidHom.mulLeft (p:ZMod (p^n)) (E' ω))) =
      fun ω => (lowDigits p (j+1) ∘ E) ω+up p j ((lowDigits p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← poly5 j.le_succ hn, polyEqMul]
    exact congrFun (poly25 hn E E') ω
  have drop := add142 (surjMod2 hn) (surjMod2 hj) maps gEqInl hE c fix
  rw [low] at drop
  exact drop.trans (hG.add122 h hLamBd3 u)
end APF.ResGeo.PrP3
end
end

/- P.M93186 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} (ι:ℕ ↪ ℕ)
/-- 由linearForm构造isHomE -/
abbrev isHomE (a:VecPow p m):MSS → ZMod (p^(m+1)) := linearForm _ ι a
/-- 取smZMod58为isHomE ι a.1 ω -/
def smZMod58 (N:sr5 p m):MSS → N → ZMod (p^(m+1)) := fun ω a => isHomE ι a.1 ω
/-- 由a和b构造polyMvP30 -/
private def polyMvP30 (ω:MSS):VecPow p m →ₗ[ZMod (p^(m+1))] ZMod (p^(m+1)) where
  toFun a := isHomE ι a ω
  map_add' a b := congrFun (fmEqSym ι a b) ω
  map_smul' c a := congrFun (mulEqMvP ι c a) ω
/-- 逐坐标求和定义线性映射 -/
private def smMod3 {d:ℕ} (x:Fin d → ZMod (p^(m+1))):VecPow p m →ₗ[ZMod (p^(m+1))] ZMod (p^(m+1)) :=
  ∑ l:Fin d, x l • Finsupp.lapply (l:ℕ)
/-- 构造和zMod129 -/
private def zMod129 (N:sr5 p m) (d:ℕ):(Fin d → ZMod (p^(m+1))) →+ N → ZMod (p^(m+1)) :=
  .mk' (fun x a => smMod3 x a.1) fun x y => funext fun a => by simp [smMod3, add_mul, Finset.sum_add_distrib]
variable {ι} [Fact p.Prime] {N N':sr5 p m} {g:stabPow p m} {d:ℕ} {j:Fin d → ℕ}
/-- 滤过系中有2≤p^(m+1) -/
private theorem powBd21:2 ≤ p^(m+1) := (Fact.out:p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
omit [Fact (Nat.Prime p)] in
/-- 逐点证smZMod58的等价判据 -/
private theorem smIffEqLocus {ω ω':MSS}:smZMod58 ι N ω = smZMod58 ι N ω' ↔ N ≤ (polyMvP30 ι ω).eqLocus (polyMvP30 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩
omit [Fact (Nat.Prime p)] in
/-- 将smMod3值化为ψ a -/
private theorem smSF11 (ψ:VecPow p m →ₗ[ZMod (p^(m+1))] ZMod (p^(m+1))) {a:VecPow p m} (ha:a ∈ low p m d) :
    smMod3 (fun l:Fin d => ψ (bVec l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩: ∃ l':Fin d, (l':ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [smMod3, Finsupp.single_apply, Fin.val_inj]
omit [Fact (Nat.Prime p)] in
/-- 逐点证属于核的判据 -/
private theorem zModIff11 {x:Fin d → ZMod (p^(m+1))}:x ∈ (zMod129 N d).ker ↔ ∀ a ∈ N, smMod3 x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩
omit [Fact (Nat.Prime p)] in
/-- 逐点，将smZMod58化为复合 -/
private theorem smEqMod5 (h:N ≤ low p m d) :
    smZMod58 ι N = zMod129 N d ∘ fun ω (l:Fin d) => coordVar (p^(m+1)) (ι l) ω := by
  funext ω a
  simp only [← finsuppEqCoord]
  exact (smSF11 (polyMvP30 ι ω) (h a.2)).symm
/-- 双向比较，把核化为并 -/
private theorem zMod160 (h:N ≤ low p m d) (h':N' ≤ low p m d) :
    (zMod129 (N ⊓ N') d).ker = (zMod129 N d).ker ⊔ (zMod129 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, hNatCastEqNatCastIff, hNatCastEqNatCastIff_2⟩ := ExtBaer.isHomIffCl (smMod3 x) (zModIff11.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x-fun l:Fin d => ψ (bVec l), ?_, fun l => ψ (bVec l), ?_, sub_add_cancel _ _⟩
    · exact (zMod129 N d).sub_mem_ker_iff.2 (funext fun a => ((smSF11 ψ (h a.2)).trans (hNatCastEqNatCastIff a a.2)).symm)
    · exact zModIff11.2 fun a ha => (smSF11 ψ (h' ha)).trans (hNatCastEqNatCastIff_2 a ha)
  · exact zModIff11.2 fun a ha => zModIff11.1 hx a ha.1
  · exact zModIff11.2 fun a ha => zModIff11.1 hx a ha.2
/-- 用lowDigits刻画积 -/
private theorem zIffPoly {i:ℕ} (hi:i ≤ m+1) (x y:ZMod (p^(m+1))) :
    (p:ZMod (p^(m+1)))^(m+1-i)*x = (p:ZMod (p^(m+1)))^(m+1-i)*y ↔
      lowDigits p i x = lowDigits p i y := by
  have split:p^(m+1) = p^(m+1-i)*p^i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast: ∀ z:ZMod (p^(m+1)),
      (p:ZMod (p^(m+1)))^(m+1-i)*z = (p^(m+1-i)*z.val:ℕ) := fun z => by simp
  rw [cast, cast, lowDigits, lowDigits, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out:p.Prime).ne_zero)
/-- 用量化式刻画smZMod58 -/
private theorem smIffPoly (hj: ∀ l, j l ≤ m+1) {ω ω':MSS}:smZMod58 ι (wittVec3 g j) ω = smZMod58 ι (wittVec3 g j) ω' ↔
    ∀ l, lowDigits p (j l) (isHomE ι (ResGeo.column g l) ω) = lowDigits p (j l) (isHomE ι (ResGeo.column g l) ω') := by
  rw [smIffEqLocus, wittVec3, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [isHomMap, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact zIffPoly (hj l) _ _
/-- 按定义验证LocU -/
theorem matModGt (g:stabPow p m) (d:ℕ):LocU fun ω (l:Fin d) => isHomE ι (ResGeo.column g l) ω := by
  convert (coordGt (powBd21 (p := p) (m := m)) (Fin.valEmbedding.trans ι)).locA (stabRenaming _ ι g) using 1
  funext ω l
  rw [isHomE, ResGeo.column, ← matZModE2 ι powBd21, finsuppEqCoord]
  rfl
/-- 按定义得LocU (isHomE ι a) -/
theorem lowDepends {a:VecPow p m} (h:SgRk a):LocU (isHomE ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (iffIndep.1 (matModGt g 1)).1 0
omit [Fact (Nat.Prime p)] in
/-- 逐点验证DependsOn -/
theorem dependsMod (h:N ≤ low p m d):DependsOn (smZMod58 ι N) (coordIndices (p^(m+1)) ι d:Set MAI) :=
  fun _ _ agree => funext fun a => dependsIm ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
omit [Fact (Nat.Prime p)] in
/-- 验证滤过系的DetBy -/
theorem smZMod76 (h:N ≤ N'):DetBy (smZMod58 ι N) (smZMod58 ι N') :=
  fun _ _ e => smIffEqLocus.2 (h.trans (smIffEqLocus.1 e))
/-- 构造DetBy所需见证 -/
theorem smGtPoly (hj: ∀ l, j l ≤ m+1) :
    DetBy (smZMod58 ι (wittVec3 g j)) (fun ω (l:Fin d) => lowDigits p (j l) (isHomE ι (ResGeo.column g l) ω)) ∧
    DetBy (fun ω (l:Fin d) => lowDigits p (j l) (isHomE ι (ResGeo.column g l) ω)) (smZMod58 ι (wittVec3 g j)) :=
  ⟨fun _ _ e => (smIffPoly hj).2 (congrFun e), fun _ _ e => funext ((smIffPoly hj).1 e)⟩
/-- 把moveVar化为isHomE -/
theorem loc17 (g:stabPow p m) (a:VecPow p m):moveVar (stabRenaming _ ι g) (isHomE ι a) = isHomE ι (g.1 a) := matZModE2 ι powBd21 g a
/-- 用subIffSg推出CondallyIndep -/
theorem smZMod82 (h:N.FG) (h':N'.FG):CondallyIndep (smZMod58 ι N) (smZMod58 ι N') (smZMod58 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := lowIff.1 (h.sup h')
  obtain ⟨hLow4, hLow5⟩ := sup_le_iff.1 hd
  rw [smEqMod5 hLow4, smEqMod5 hLow5, smEqMod5 (inf_le_left.trans hLow4)]
  exact ExtBaer.subIffSg (coordGt powBd21 (Fin.valEmbedding.trans ι)) _ _ _ (zMod160 hLow4 hLow5)
end APF.PPM
end
end

/- P.M38313 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.InsertMinSelf
open ResGeo
variable {p m:ℕ} {ι:ℕ ↪ ℕ} {g:stabPow p m} {d:ℕ} {a:VecPow p m}
/-- 化简证属于low p m d的判据 -/
theorem valEqZero244:a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
/-- 分类，将a展开为有限和 -/
theorem aEqSum3 (h:a ∈ low p m d):a = ∑ l:Fin d, a l • bVec l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk:k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [valEqZero244.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm
/-- 把isHomE ι a化为和式 -/
theorem rk11 (h:g.1.symm a ∈ low p m d) :
    isHomE ι a = fun ω => ∑ l:Fin d, g.1.symm a l*isHomE ι (ResGeo.column g l) ω := by
  have sum: ∀ (s:Finset (Fin d)) (b:Fin d → VecPow p m), isHomE ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, isHomE ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [linearForm]
    | insert l s hl ih => simp only [Finset.sum_insert hl, fmEqSym, ih]
  have coords:a = ∑ l:Fin d, g.1.symm a l • ResGeo.column g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, aEqSum3 h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [mulEqMvP]
/-- 改写得g.1 a∈low p m d -/
theorem lowMem2 (hg:stabGL.ActsBelow g d) (h:a ∈ low p m d):g.1 a ∈ low p m d := by
  rw [aEqSum3 h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)
variable [Fact p.Prime]
omit [Fact (Nat.Prime p)] in
/-- 用外延性，将low化为和 -/
theorem lowEqAdd (hg:stabGL.ActsBelow g d) (hg':stabGL.ActsBelow g⁻¹ d):low p m d = wittVec3 g fun _:Fin d => m+1 := by
  ext a
  rw [valEqZero195 fun _ => le_rfl, ← valEqZero244]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨lowMem2 hg', fun h => g.1.apply_symm_apply a ▸ lowMem2 hg h⟩
/-- 用sum_congr推出DetBy -/
theorem smGtRk (hg:stabGL.ActsBelow g d) (hg':stabGL.ActsBelow g⁻¹ d) :
    DetBy (smSz (coordIndices (p^(m+1)) ι d)) (fun ω (l:Fin d) => isHomE ι (ResGeo.column g l) ω) ∧
    DetBy (fun ω (l:Fin d) => isHomE ι (ResGeo.column g l) ω) (smSz (coordIndices (p^(m+1)) ι d)) := by
  have two:2 ≤ p^(m+1) := (Fact.out:p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one: ∀ l:Fin d, (bVec l:VecPow p m) ∈ low p m d := fun l =>
    valEqZero244.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (rangeGtCoord ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← finsuppEqCoord, show linearForm _ ι (Finsupp.single (l:ℕ) 1) = _ from rk11 (lowMem2 hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact dependsIm ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩
/-- 选取g控制j l -/
theorem addEqVec2 {N:sr5 p m} (h:N.FG) :
    ∃ (g:stabPow p m) (d:ℕ) (j:Fin d → ℕ), (∀ l, j l ≤ m+1) ∧ N = wittVec3 g j :=
  let ⟨d, hd⟩ := lowIff.1 h
  let ⟨g, j, _, _, hj, e⟩ := tendstoBd2 hd
  ⟨g, d, j, hj, e⟩
end APF.PPM.InsertMinSelf
end
end

/- P.M76533 -/
section
noncomputable section
namespace APF.PPM
open ResGeo
variable {p n:ℕ} [Fact p.Prime] {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ × Bool → MSS → ZMod (p^n)}
/-- 化简传递LocU条件 -/
theorem polyIdGt {τ:Type} [Fintype τ] [DecidableEq τ] {E:τ → MSS → ZMod (p^n)}
    (hE:LocU fun ω α => E α ω) {k:τ → ℕ} (hk: ∀ α, k α ≤ n):LocU fun ω α => lowDigits p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p^k α))
  have := hE.comp (cardEqSubtype
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _:τ => ZMod (p^n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [polyEqMod (hk _)]
  exact this
/-- 逐点传递LocU条件 -/
theorem addGt26 (hE:LocU fun ω α => E α ω) (β:σ) (y:ZMod (p^n)) :
    LocU fun ω (_:Unit) => (E (β, false)+y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _:σ × Bool => ZMod (p^n)) α
  refine hE.comp (cardEqSubtype (AddMonoidHom.pi fun _:Unit => ev (β, false)+y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩
/-- 按定义传递LocU条件 -/
theorem amHomGt (hE:LocU fun ω α => E α ω) (β:σ):LocU fun ω (_:Unit) => E (β, true) ω :=
  hE.comp (cardEqSubtype (AddMonoidHom.pi fun _:Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p^n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)
/-- 选取函数ι分解复合映射 -/
theorem pairwiseGtDisjoint {j:σ → ℕ} (hj: ∀ β, j β < n) (hE:LocU fun ω α => E α ω) :
    ∃ (ι:σ → ℕ ↪ ℕ) (g:MixRen), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, moveVar g (coordVar (p^(j β+1)) (ι β (Bool.toNat b))) = lowDigits p (j β+1) ∘ E (β, b) := by
  let c:σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι:σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep: ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx:σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := Ultralimits.OfDiscreteIco.coordGt3 (fun α:σ × Bool => p^(j α.1+1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out:p.Prime).one_lt) idx
  have ackGt_2 := polyIdGt hE (k := fun α => j α.1+1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 ackGt_2.1 (ExpDep.bothA names ackGt_2)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩
omit [Fact p.Prime] in
/-- 由同余性证明disjointA -/
theorem disjointA {ι ι':ℕ ↪ ℕ} (h: ∀ l l', ι l ≠ ι' l') (q q' d d':ℕ) :
    Disjoint (coordIndices q ι d) (coordIndices q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm
variable {m:ℕ}
/-- 滤过系中有SgRk a -/
theorem isUnitOneLike {a:VecPow p m} {l:ℕ} (h:a l = 1):SgRk a := by
  refine iffIffVal.2 fun e => (isUnitIffMod (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l
/-- 验证和满足SgRk -/
theorem smSF16 (y:ZMod (p^(m+1))):SgRk (bVec 0+y • bVec 1:VecPow p m) :=
  isUnitOneLike (l := 0) (by simp)
/-- 化简验证SgRk -/
theorem smSF19:SgRk (bVec 1:VecPow p m) := isUnitOneLike (l := 1) (by simp)
end APF.PPM
end
end

/- P.M72616 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 多项式估算证明oneLeLog -/
theorem oneLeLog {z:ℝ} (hz:0 ≤ z) :
    1 ≤ expSubIff z ∧ z/2-1 ≤ Real.log (expSubIff z) ∧ Real.log (expSubIff z) ≤ z/2 := by
  have h₁:1 ≤ Real.exp (z/2) := Real.one_le_exp (by linarith)
  have hQ:1 ≤ expSubIff z := Nat.le_floor (by exact_mod_cast h₁)
  have hQ':(1:ℝ) ≤ expSubIff z := by exact_mod_cast hQ
  refine ⟨hQ, ?_, (Real.log_le_iff_le_exp (by linarith)).2 (Nat.floor_le (by linarith))⟩
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
  have h₂:Real.exp (z/2) < expSubIff z+1 := Nat.lt_floor_add_one _
  nlinarith [Real.add_one_le_exp 1]
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
end APF.ResGeo.TranscendentalEval
end
end

/- P.M34694 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 选取α控制1-r*h -/
theorem mulBd20 {P:ℕ → ℝ → ℝ → Prop} {Δ Z h:ℝ} {N:ℕ} (hΔ:0 ≤ Δ) (hh:0 ≤ h)
    (base: ∀ r z, 10*Δ ≤ z → z ≤ 30*Δ → P r 1 z)
    (step: ∀ r < N, ∀ α z, 30*Δ ≤ z → z ≤ Z → 1-r*h ≤ α → α ≤ 1 → P r α (z/2+Δ) → P (r+1) (α-h) z) :
    ∀ r ≤ N, ∀ z, 10*Δ ≤ z → z ≤ Z → z ≤ 30*Δ*(5/3)^r → ∃ α, 1-r*h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₂ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₂)⟩
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30*Δ) with hz | hz
    · exact ⟨1, sub_le_self _ (by positivity), le_rfl, base _ z h₁ hz⟩
    · rw [pow_succ] at h₃
      obtain ⟨α, a₁, a₂, hP⟩ := ih (by omega) (z/2+Δ) (by linarith) (by linarith) (by linarith)
      exact ⟨α-h, by push_cast; linarith, by linarith, step r hr α z hz h₂ a₁ a₂ hP⟩
/-- 用(j+1)*z+n*(Δ+1)控制和 -/
theorem addBd51 {j n z Δ q:ℝ} (hMulLeAdd:0 ≤ j) (hj:j+1 ≤ n) (hΔ:0 ≤ Δ) (h₁:z/2-1 ≤ q) (h₂:q ≤ z/2) :
    (j+1)*(z/2+Δ)+j*(z-q)+q ≤ (j+1)*z+n*(Δ+1) := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ hMulLeAdd, mul_le_mul_of_nonneg_right hj hΔ]
end APF.ResGeo.TranscendentalEval
end
end

/- P.M19725 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 要求NumHt含和及le -/
structure NumHt (p n:ℕ) (l θ R:ℝ≥0) (t J:ℝ):Prop where
  idealLeOne:7 ≤ p
  sum:θ+R = 3*l
  le:θ ≤ 2*l ∧ l ≤ R ∧ R ≤ 2*l
  existsNeZeroInjective:n*Real.log p ≤ t^2 ∧ 4 ≤ t ∧ t^2 ≤ J
  binBd:16*l * √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J) ≤ 1
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {j:ℕ}
/-- 由APF.RMA.box构造pre -/
def pre (c:ℝ≥0) (x:PPF W j):PPF W (j+1) := fun L => (APF.RMA.box (c • entF W (digitAt p 0 ∘ L)) (x (down p j ∘ L)))
/-- 逐分支定义logLeRk3 -/
def logLeRk3 {D:DigMod W} {η l:ℝ} (L:GoodTower D η l):ℕ → ∀ j, PPF W j
  | i+1, j+1 => lowExt (logLeRk3 L i j)
  | _, j => L.G j
/-- 要求EqvSource含eqvRefl及le -/
structure EqvSource (l θ R:ℝ≥0) (t:ℝ) (x:PPF W (j+1)) (x':PPF W j) (q:PPF W (j+1)):Prop where
  eqvRefl:CtrEqv x ∧ CtrEqv x' ∧ CtrEqv q
  le:Le x (entF W) ∧ Le x' (entF W) ∧ Le q fun E => R • entF W E
  split: ∀ {Δ:Type} A₁ A₂ (Z:MSS → Δ) (c:Fin 3 → W.M.F), LocU (pairV A₁ A₂) → Indep (pairV A₁ A₂) Z → (∀ v, StabFix Z (c v)) →
    dist (isDnsSm θ fun v => (APF.RMA.box (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (l • x'.up (j+1) A₂)) (c v)))
      (APF.RMA.box (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (R • x'.up (j+1) A₂)) (isDnsSm θ c))^2 ≤ 20*l*t*radius (polyIff (isDnsSm θ c))
/-- 由isDnsSm构造eqv7 -/
def eqv7 (θ:ℝ≥0) (y:PPF W (j+1)) (y':PPF W j) (E E₂:MSS → ZMod (p^(j+1))):W.M.F :=
  isDnsSm θ fun v => (APF.RMA.box (y (isHomMap E E₂ ((toNNRealSubm v:ℤ)-6))) (y'.up (j+1) E₂))
/-- 要求核对y₄ E与stabProj相等 -/
def EqvEqvH (θ:ℝ≥0) (y:PPF W (j+1)) (y':PPF W j) (y₄:PPF W (j+1)):Prop :=
  Eqv y₄ ∧ ∀ E E₂, LocU (pairV E E₂) → y₄ E = stabProj E (eqv7 θ y y' E E₂)
section Source
variable {Δ:Type} {Q:ℕ} [NeZero Q] (Z:MSS → Δ) (x:Δ → ZMod Q) (a:W.M.F)
/-- 要求LocSource含loc及valE2 -/
structure LocSource (j:ℕ) (m J:ℝ):Prop where
  loc:Loc Z
  valE2:LocU (x ∘ Z)
  fix:StabFix Z a
  size:2*(p:ℝ)^j ≤ m ∧ m*J^5 ≤ Q ∧ Real.log Q ≤ J
/-- 由stabProj构造eqvIndep -/
def eqvIndep (l:ℝ≥0) (V:MSS → ℤ):W.M.F := stabProj V (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) V)))
/-- 要求核对Y E与eqvIndep相等 -/
def EqvIndep (l:ℝ≥0) (Y:PPF W j):Prop := Eqv Y ∧ ∀ E, LocU E → Indep E Z → Y E = eqvIndep Z x a l (lieLeNorm E)
/-- 验证幂满足moveVar -/
def LocSm2 {Γ:Type} (J:ℝ) (T:MSS → Γ) (S:Γ → ℤ) (g:MixRen):Prop :=
  moveVar g T = T ∧ eventProb (fun ω => moveVar g (x ∘ Z) ω ≠ mvPPoly2 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹^3
/-- 要求存在g满足有界条件 -/
def PderivGt (j:ℕ) (m J d:ℝ):Prop := ∀ {Γ:Type} (T:MSS → Γ) (S:Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω):ℝ)| ≤ m ∧ (p:ℤ)^j ∣ S (T ω)) → ∃ g, LocSm2 Z x J T S g ∧ dist (g • a) a ≤ d
/-- 要求存在g满足有界条件 -/
def SmIndepH (q:PPF W j) (m J d:ℝ):Prop := ∀ {Γ:Type} (T:MSS → Γ) (S:Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω):ℝ)| ≤ m) →
  LocU (sm2 (p^j) (S ∘ T)) → ∃ g, LocSm2 Z x J T S g ∧ dist (APF.RMA.box (g • a) (q (sm2 _ (S ∘ T)))) (APF.RMA.box a (q (sm2 _ (S ∘ T)))) ≤ d
/-- 验证尺度的IndepDist -/
def idealMvP2 (r:PPF W j) (d:ℝ):Prop := IndepDist d r Z (fun z => ((x z).val:ZMod (p^j))) a
end Source
/-- 用数乘定义univA -/
def univA {D:DigMod W} {η l:ℝ} (L:GoodTower D η l) (n:ℕ) (E:MSS → Fin n → ZMod (p^n)):W.M.F :=
  boxSum Finset.univ fun i:Fin n => toNNRealSubm2 η l • (L.G (n-i)).up n fun ω => E ω i
/-- MvPCases含idx及box -/
structure MvPCases (n:ℕ) (q:ℕ → ℕ) where
  idx:ℕ → ℕ
  box: ∀ i:Fin n, Box (q i) (q (i+1))
  topE: ∀ i:Fin n, (box i).natural3 = idx i ∧ (box i).natural2 = idx (i+1)
/-- 由coordVar构造X -/
abbrev MvPCases.X {n q} (c:MvPCases n q) (i:ℕ):MSS → ZMod (q i) := coordVar (q i) (c.idx i)
/-- 由coordIdx构造name -/
abbrev MvPCases.name {n q} (c:MvPCases n q) (i:ℕ):MAI := coordIdx (q i) (c.idx i)
/-- 用δ控制距离 -/
def HermiteH {D:DigMod W} {η l:ℝ} (L:GoodTower D η l) {n q} (c:MvPCases n q) (I:Finset MAI) (δ:ℝ) (u:W.M.F):Prop :=
  ∀ E:MSS → Fin n → ZMod (p^n), LocU E → Indep E (smSz I) →
    dist (APF.RMA.box (univA L n (fun ω i => E ω i+sm2 _ (lieLeNorm (c.X i)) ω)) u) (APF.RMA.box (univA L n E) u) ≤ δ
end Arithmetic.E.DnsEstimates
end
end

/- P.M74285 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 要求存在g满足各项条件 -/
def SmIndep2:Prop := ∀ {Γ Δ Θ:Type} {T:MSS → Γ} {Z:MSS → Δ} {E:MSS → Θ}, Indep T Z → Loc E →
  ∃ g:MixRen, moveVar g T = T ∧ Indep (pairV (moveVar g E) T) Z
/-- 用e控制距离 -/
def PrNeZero25:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n:ℕ} {lam η e:ℝ} {Γ Δ:Type}
  (S:DenseD sm29 n lam η) {Z:MSS → Γ} {T:MSS → Δ} {y:S.W.M.F} {r:sm29.M.F}, Loc Z → Loc T → StabFix T y →
  (∀ g:MixRen, moveVar g Z = Z → dist r (S.evalEqZero2 (g • y)) ≤ e) → dist r (S.evalEqZero2 (stabProj Z y)) ≤ e
/-- 要求IndepDist (2*a+2*b) x Z f z -/
def PrNeZero26:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {Γ Δ:Type} [Fintype Γ]
  [AddCommGroup Γ] {x y:(MSS → Γ) → W.M.F} {Z:MSS → Δ} {f:Δ → Γ} {z:W.M.F} {a b:ℝ}, Eqv x → CtrEqv y → StabFix Z z →
  DistSm a x y → IndepDist b y Z f z → IndepDist (2*a+2*b) x Z f z
/-- 验证数乘满足NumHt -/
def PrNeZero49:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j:ℕ} {l ρ:ℝ≥0}
  {t J η:ℝ} {D:DigMod W} (L:GoodTower D η l), NumHt p n l (toNNRealSubm3 η l) (hiN η l) t J → ResGeo.WinOK p η l → j < n →
  1 ≤ ρ → EqvSource l (toNNRealSubm3 η l) (hiN η l) t (lowExt (L.G j)) (L.G j) (L.q j) ∧
    CtrEqv (shiftProj W l fun E => ρ • L.q j E) ∧ Le (shiftProj W l fun E => ρ • L.q j E) fun E => l • L.G (j+1) E
/-- 要求合并和与数乘的条件 -/
def PrNeZero31:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j:ℕ} {l ρ:ℝ≥0}
  {t J η η':ℝ} {D:DigMod W} (L:GoodTower D η' l), NumHt p n l (toNNRealSubm3 η l) (hiN η l) t J → ResGeo.WinOK p η l →
  ResGeo.WinOK p η' l → 1 ≤ ρ → η = η'+2/ρ → j < n →
  ∃ q, EqvSource l (toNNRealSubm3 η l) (hiN η l) t (L.G (j+1)) (L.G j) q ∧ Le (fun E => l • L.G (j+1) E) fun E => ρ • q E
/-- 在稠密几何中要求存在y₄ -/
def PrNeZero37:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} (θ:ℝ≥0)
  {y:PPF W (j+1)} {y':PPF W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, EqvEqvH θ y y' y₄
/-- 定义PrNeZero42 -/
def PrNeZero42:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {l θ R:ℝ≥0} {t d π:ℝ}
  {x y q y₄:PPF W (j+1)} {x' y':PPF W j}, 7 ≤ p → EqvSource l θ R t x x' q → Eqv y → Eqv y' → EqvEqvH θ y y' y₄ →
  0 ≤ t → (∀ E E₂, LocU (pairV E E₂) → radius (polyIff (eqv7 θ y y' E E₂)) ≤ π) →
  (DistSm d (fun E => l • x E) y → DistSm d (fun E => l • x' E) y' → DistSm (6*d+2 * √(20*l*t*π)) q y₄) ∧
  (DistSm d y (fun E => l • x E) → DistSm d y' (fun E => l • x' E) → DistSm (6*d+2 * √(20*l*t*π)) y₄ q)
/-- 用和控制幂 -/
def PrNeZero2:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {l:ℝ≥0} {d η η' ν:ℝ}
  {D:DigMod W} (L:GoodTower D η l) (L':GoodTower D η' l) {y:PPF W j}, ResGeo.WinOK p η l → ResGeo.WinOK p η' l →
  j*winMass η ≤ 1 → j*winMass η' ≤ 1 → Eqv y → DistSm d (fun E => l • L'.G j E) y → (DistSm d y fun E => l • L.G j E) →
  (∀ E, LocU E → radius (polyIff (y E)) ≤ ν) → ∀ E, LocU E →
  dist (y E) (l • L'.G j E)^2 ≤ l^2*(j*(winMass η-winMass η'))+(d+ν)*(4*l+(d+ν))
/-- 要求核对APF.RMA.box的等式 -/
def PrNeZero15:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {c:ℝ≥0} {x x':PPF W j},
  CtrEqv x → (Le x fun E => c • entF W E) → CtrEqv x' → ∀ A₁ A₂, LocU (pairV A₁ A₂) → ∀ s:ℤ,
  (APF.RMA.box (pre c x (isHomMap A₁ A₂ s)) (pre c x' A₂)) =
    (APF.RMA.box (c • entF W (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))) (APF.RMA.box (x (isHomMap (down p j ∘ A₁) (down p j ∘ A₂) s)) (x' (down p j ∘ A₂))))
/-- 要求Le (pre c x) (pre c x') -/
def PrNeZero8:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {c:ℝ≥0} {x:PPF W j},
  CtrEqv x → (Le x fun E => c • entF W E) →
  CtrEqv (pre c x) ∧ Le (pre c x) (fun E => c • entF W E) ∧ ∀ x', CtrEqv x' → Le x x' → Le (pre c x) (pre c x')
/-- 验证lowExt满足EqvSource -/
def PrNeZero53:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {l θ R:ℝ≥0} {t:ℝ}
  {x q:PPF W (j+1)} {x':PPF W j}, 7 ≤ p → θ+R = 3*l → EqvSource l θ R t x x' q →
  EqvSource l θ R t (lowExt x) (lowExt x') (pre R q)
/-- 要求shiftProj与pre换序 -/
def PrNeZero52:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {l R ρ:ℝ≥0} {q:PPF W j},
  l ≤ ρ*R → CtrEqv q → ∀ E, LocU E → shiftProj W l (fun E => ρ • pre R q E) E = pre l (shiftProj W l fun E => ρ • q E) E
/-- 要求logLeRk3 L j j E=entF W E -/
def PrNeZero20:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ} {l:ℝ≥0} {η:ℝ}
  {D:DigMod W} (L:GoodTower D η l) (E:MSS → ZMod (p^j)), LocU E → logLeRk3 L j j E = entF W E
/-- 验证数乘满足NumHt -/
def PrNeZero10:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n i j:ℕ} {l ρ:ℝ≥0}
  {t J η:ℝ} {D:DigMod W} (L:GoodTower D η l), NumHt p n l (toNNRealSubm3 η l) (hiN η l) t J → ResGeo.WinOK p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, EqvSource l (toNNRealSubm3 η l) (hiN η l) t (logLeRk3 L (i+1) (j+1)) (logLeRk3 L i j) q ∧
    CtrEqv (shiftProj W l fun E => ρ • q E) ∧ Le (shiftProj W l fun E => ρ • q E) fun E => l • logLeRk3 L i (j+1) E
/-- 要求存在Y使EqvIndep Z x a l Y -/
def PrNeZero12:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j Q:ℕ} [NeZero Q] {Δ:Type}
  (l:ℝ≥0) {J m:ℝ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F}, LocSource Z x a j m J → ∃ Y:PPF W j, EqvIndep Z x a l Y
/-- 用d+1控制距离 -/
def PrNeZero35:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j Q:ℕ} [NeZero Q] {Δ:Type}
  {l θ R:ℝ≥0} {t J m d:ℝ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} {Y:PPF W j}, NumHt p n l θ R t J → j ≤ n →
  LocSource Z x a j m J → EqvIndep Z x a l Y → PderivGt Z x a j m J d → ∀ V:MSS → ℤ, Indep V Z → (∀ ω, 2 * |(V ω:ℝ)| ≤ m) →
  ∀ E, LocU E → eventProb (fun ω => E ω ≠ sm2 _ V ω) ≤ J⁻¹^4 → dist (eqvIndep Z x a l V) (Y E) ≤ d+1
/-- 验证数乘满足NumHt -/
def PrNeZero32:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j Q:ℕ} [NeZero Q] {Δ:Type}
  {l θ R:ℝ≥0} {t J m d:ℝ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} {Y:PPF W j}, NumHt p n l θ R t J → j ≤ n →
  LocSource Z x a j m J → EqvIndep Z x a l Y → PderivGt Z x a j m J d → DistSm (d+1) Y fun E => l • entF W E
/-- 要求DistSm (d+1) r Y -/
def PrNeZero13:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j Q:ℕ} [NeZero Q] {Δ:Type}
  {l θ R:ℝ≥0} {t J m d:ℝ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} {Y r:PPF W j}, NumHt p n l θ R t J → j ≤ n →
  LocSource Z x a j m J → EqvIndep Z x a l Y → CtrEqv r → (Le r fun E => l • entF W E) → idealMvP2 Z x a r d → DistSm (d+1) r Y
/-- 验证稠密几何的DistSm -/
def PrNeZero46:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j Q:ℕ} [NeZero Q] {Δ:Type}
  {l θ R ρ:ℝ≥0} {t J m d ν:ℝ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} {Y q:PPF W j}, NumHt p n l θ R t J →
  j ≤ n → LocSource Z x a j m J → EqvIndep Z x a l Y → CtrEqv q → 1 ≤ ρ → (∀ E, LocU E → radius (q E) ≤ 2*ρ*l*t) →
  CtrEqv (shiftProj W l q) → SmIndepH Z x a q m J d → (∀ E, LocU E → radius (polyIff (Y E)) ≤ ν) →
  DistSm (d+1+2 * √(6*ρ*l*t*ν)) Y (shiftProj W l q)
/-- 验证稠密几何的SmIndepH -/
def PrNeZero23:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j Q:ℕ} [NeZero Q]
  {l θ R:ℝ≥0} (ρ:ℝ≥0) {t J m e:ℝ} {X:MSS → ZMod Q} {a:W.M.F} {y:PPF W j}, NumHt p n l θ R t J → j ≤ n →
  LocSource X id a j m J → Eqv y → (p:ℝ)^n ≤ m →
  (∀ E:MSS → ZMod (p^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^4/2 → dist a (y.up n E) ≤ e) →
  PderivGt X id (ρ • a) j m J (2*ρ*e) ∧
  (∀ (r:PPF W j) (c:ℝ), Eqv r → Le r (fun E => l • entF W E) → DistSm c r (fun E => ρ • y E) →
    idealMvP2 X id (ρ • a) r (c+2*ρ*e+1)) ∧
  ∀ (q:PPF W j) (b:ℝ), DistSm b y q → SmIndepH X id (ρ • a) (fun E => ρ • q E) m J (ρ*(b+2*e))
/-- 验证稠密几何的HermiteH -/
def PrNeZero19:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n:ℕ} {l θ R:ℝ≥0} {t J η:ℝ}
  {D:DigMod W} (L:GoodTower D η l) {q:ℕ → ℕ} [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI},
  NumHt p n l θ R t J → ResGeo.WinOK p η l → (∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) → (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  HermiteH L c I 0 (toNNRealSubm2 η l • entF W fun ω (i:Fin n) => c.X i ω)
/-- 要求核对boxSum s x与box相等 -/
def PrNeZero6:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {σ Γ:Type} [Fintype σ] [DecidableEq σ]
  {Z:σ → MSS → Γ} {x:σ → W.M.F} {s:Finset σ} {i:σ}, MutuallyIndep Z → (∀ α, IsPolar (x α) ∧ StabFix (Z α) (x α)) → i ∈ s →
  boxSum s x = (APF.RMA.box (x i) (boxSum (s.erase i) x))
/-- 要求hZImpl与box换序 -/
def PrNeZero33:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j k:ℕ} {l:ℝ≥0} {η:ℝ} {Δ:Type}
  {D:DigMod W} (L:GoodTower D η l) {c:Fin k → ℤ} {E:MSS → ZMod (p^n)} {Z:MSS → Δ} {y:Fin k → W.M.F},
  ResGeo.WinOK p η l → j ≤ n → (Function.Injective fun i => (c i:ZMod p)) → LocU E → Indep E Z → (∀ v, StabFix Z (y v)) →
  ∀ (α:ℝ≥0) (s:ℤ), hZImpl p c (fun v => (APF.RMA.box (α • (L.G j).up n E) (y v))) s = (APF.RMA.box (((k:ℝ≥0)*α) • (L.G j).up n E) (hZImpl p c y s))
/-- 验证差满足hZImpl -/
def PrNeZero34:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j k:ℕ} {l:ℝ≥0} {η:ℝ} {Δ:Type}
  {D:DigMod W} (L:GoodTower D η l) {c:Fin k → ℤ} {E₁ E₂:MSS → ZMod (p^n)} {Z:MSS → Δ} {y:Fin k → W.M.F}
  {x:ℤ → W.M.F}, ResGeo.WinOK p η l → j < n → 3 ≤ k → (Function.Injective fun i => (c i:ZMod p)) →
  LocU (pairV E₁ E₂) → Indep (pairV E₁ E₂) Z → (∀ v, StabFix Z (y v)) →
  (∀ s, x s = (APF.RMA.box (toNNRealSubm2 η l • (L.G (j+1)).up n (isHomMap E₁ E₂ s)) (toNNRealSubm2 η l • (L.G j).up n E₂))) → ∀ s:ℤ,
  hZImpl p c (fun v => (APF.RMA.box (x (c v)) (y v))) s = (APF.RMA.box (hZImpl p c (fun v => x (c v)) s) (hZImpl p c y s)) ∧
    dist (hZImpl p c (fun v => x (c v)) s) ((k:ℝ≥0) • x s)^2 = hiEnd η l^2-lo η l^2
/-- 按条件分段定义smZMod26 -/
def smZMod26 {N n:ℕ} (E:MSS → Fin (n+1) → ZMod N) (i:Fin n) (v:ℤ):MSS → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc+v*E ω i.succ else E ω a.castSucc
/-- 用2/t控制距离 -/
def PrNeZero47:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n k:ℕ} {l:ℝ≥0} {t η:ℝ}
  {Δ:Type} {D:DigMod W} (L:GoodTower D η l) {c:Fin k → ℤ} {E:MSS → Fin (n+1) → ZMod (p^n)} {Z:MSS → Δ}
  {y:Fin k → W.M.F} (i:Fin n), ResGeo.WinOK p η l → 0 < t → η ≤ t⁻¹^2 → 3 ≤ k → (l:ℝ) ≤ k →
  (Function.Injective fun a => (c a:ZMod p)) → LocU E → Indep E Z → (∀ v, StabFix Z (y v)) →
  dist ((k:ℝ≥0)⁻¹ • hZImpl p c (fun v => (APF.RMA.box (univA L n (smZMod26 E i (c v))) (y v))) 0)
    (APF.RMA.box (univA L n (smZMod26 E i 0)) ((k:ℝ≥0)⁻¹ • hZImpl p c y 0)) ≤ 2/t
/-- 用δ+1/2控制距离 -/
def PrNeZero43:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n:ℕ} {l θ R:ℝ≥0}
  {t J η δ:ℝ} {D:DigMod W} (L:GoodTower D η l) {q:ℕ → ℕ} [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI}
  {u:W.M.F} (i:Fin n) (v:ℕ) {E:MSS → Fin (n+1) → ZMod (p^n)}, NumHt p n l θ R t J → ResGeo.WinOK p η l →
  (∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) → StabFix (smSz I) u →
  HermiteH L c I δ u → (v:ℝ) ≤ J^40 → LocU E → Indep E (smSz I) →
  dist (APF.RMA.box (univA L n (smZMod26 (fun ω a => E ω a+sm2 _ (lieLeNorm (c.X a)) ω) i v)) ((c.box i).g v • u))
    (APF.RMA.box (univA L n (smZMod26 E i v)) ((c.box i).g v • u)) ≤ δ+1/2
/-- 验证smSz满足StabFix -/
def PrNeZero9:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n k:ℕ} {l θ R:ℝ≥0}
  {t J η δ:ℝ} {D:DigMod W} (L:GoodTower D η l) {q:ℕ → ℕ} [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI}
  {u:W.M.F} (i:Fin n) (v:Fin k → ℕ), NumHt p n l θ R t J → ResGeo.WinOK p η l →
  (∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹^2 → (∀ i ≤ n, c.name i ∈ I) → StabFix (smSz I) u →
  HermiteH L c I δ u → 3 ≤ k → (l:ℝ) ≤ k → (∀ a, (v a:ℝ) ≤ J^40) → (Function.Injective fun a => (v a:ZMod p)) →
  StabFix (smSz I) ((k:ℝ≥0)⁻¹ • hZImpl p (fun a => (v a:ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    HermiteH L c I (δ+2) ((k:ℝ≥0)⁻¹ • hZImpl p (fun a => (v a:ℤ)) (fun a => (c.box i).g (v a) • u) 0)
/-- 验证稠密几何的PderivGt -/
def PrNeZero24:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n:ℕ} {l θ R:ℝ≥0}
  {t J m η δ e:ℝ} {D:DigMod W} (L:GoodTower D η l) {q:ℕ → ℕ} [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI}
  {u:W.M.F}, NumHt p n l θ R t J → ResGeo.WinOK p η l → (∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → StabFix (smSz I) u → HermiteH L c I δ u →
  (∀ k:Fin n, dist ((c.box k).g p • u) u ≤ e) → m*J^5 ≤ q n → (n:ℝ) ≤ J → ∀ (i:Fin n) (x:_ → ZMod (q i)),
  x ∘ smSz (insert (c.name n) I) = c.X i →
  PderivGt (smSz (insert (c.name n) I)) x ((l/toNNRealSubm2 η l) • u) (n-i) m J (4*n*e) ∧
    idealMvP2 (smSz (insert (c.name n) I)) x ((l/toNNRealSubm2 η l) • u) (fun E => l • L.G (n-i) E) (2*δ)
end Arithmetic.E.DnsEstimates
end
end

/- P.M01995 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero24
/-- 推出DetBy (coordVar q l) (smSz J) -/
theorem coord10 {q l:ℕ} {J:Finset MAI} (h:coordIdx q l ∈ J):DetBy (coordVar q l) (smSz J) :=
  ILeSqLe.smSz2 ((dependsCoord q l).mono (by simpa using h))
/-- 用funext推出DetBy -/
theorem keyA3 {g:MixRen} {J:Finset MAI} (h:Renaming g.1 J):DetBy (moveVar g (smSz J)) (smSz J) :=
  fun ω ω' e => by
    have key := (ILeSqLe.iffRenaming.1 h.fderivE).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2
/-- 对b归纳得q b<q a -/
theorem succStepLt2 {n:ℕ} {q:ℕ → ℕ} {J:ℝ} (hJA:1 < J) (hq: ∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i)
    (hq2Aux: ∀ i, 2 ≤ q i) {a b:ℕ} (hab:a < b) (hb:b ≤ n):q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step:q (b+1) < q b := by
      have h1 := hq b (by omega)
      have pos:(0:ℝ) < q (b+1) := by exact_mod_cast (by linarith [hq2Aux (b+1)]:0 < q (b+1))
      have facBd:(1:ℝ) < J^45 := one_lt_pow₀ hJA (by norm_num)
      exact_mod_cast (show (q (b+1):ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step
/-- 选取γ控制eventProb -/
theorem pow17 {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {q:ℕ → ℕ}
    [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI} {u:W.M.F} {e m J:ℝ} (hJA:1 < J)
    (hq: ∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) (hq2Aux: ∀ i, 2 ≤ q i) (hI: ∀ i < n, c.name i ∈ I)
    (he: ∀ k:Fin n, dist ((c.box k).g p • u) u ≤ e) (hm:m*J^5 ≤ q n) :
    ∀ r ≤ n, ∃ γ:MixRen, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r*e ∧
      (∀ k < n-r, moveVar γ (c.X k) = c.X k) ∧
      ∀ {Γ:Type} (T:MSS → Γ) (S:Γ → ℤ) (τ:MixRen), Indep T (smSz (insert (c.name n) I)) →
        (∀ ω, |(((p:ℤ)^r*S (T ω):ℤ):ℝ)| ≤ m) → moveVar τ (smSz I) = smSz I →
        moveVar τ (c.X n) = mvPPoly2 (c.X n) (S ∘ T) →
        eventProb (fun ω => moveVar τ (moveVar γ (c.X (n-r))) ω ≠ mvPPoly2 (moveVar γ (c.X (n-r))) (fun ω => (p:ℤ)^r*S (T ω)) ω)
          ≤ r*J⁻¹^5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.ackMem _, by simp, fun k _ => rfl, fun T S τ _ _ _ hPowNeLeftNeZeroOfMul => ?_⟩
    refine (ENNIsDns.mesSmLe fun ω h => ?_).trans (le_of_eq (by simp [eventProb]):eventProb (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, ILeSqLe.locEqZ2, hPowNeLeftNeZeroOfMul]
    simp [mvPPoly2]
  | succ r ih =>
    intro hr
    obtain ⟨γ, hCard18, hPow38, hEval44, hGamEqMeasRealToNNReal⟩ := ih (by omega)
    set k := n-(r+1) with hk
    have hknAux:k < n := by omega
    have hk1Aux:n-r = k+1 := by omega
    let i:Fin n := ⟨k, hknAux⟩
    let B := c.box i
    have natural3:B.natural3 = c.idx k := (c.topE i).1
    have natural2:B.natural2 = c.idx (k+1) := (c.topE i).2
    have mvPolynomialInl:moveVar (B.g p) (c.X k) = mvPPoly2 (c.X k) fun ω => (p:ℤ)*lieLeNorm (c.X (k+1)) ω := by
      have := B.mvPolynomialInl p
      rw [natural3, natural2] at this
      simpa using this
    have sub:({coordIdx (q k) B.natural3, coordIdx (q (k+1)) B.natural2}:Finset MAI) ⊆ insert (c.name n) I := by
      rw [natural3, natural2]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k hknAux)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k+1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k+1) h)
        · have:k+1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ*B.g p, hCard18.mul ((B.suppAlg p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1:dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u)+dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e+r*e := by linarith
        _ = ((r+1:ℕ):ℝ)*e := by push_cast; ring
    · rw [ILeSqLe.loc4]
      have hNeA:c.name k' ∉ ({coordIdx (q k) B.natural3, coordIdx (q (k+1)) B.natural2}:Finset MAI) := by
        rw [natural3, natural2]
        have a1 := PrNeZero24.succStepLt2 hJA hq hq2Aux (show k' < k by omega) (by omega)
        have a2 := PrNeZero24.succStepLt2 hJA hq hq2Aux (show k' < k+1 by omega) (by omega)
        have b1A := hq2Aux k
        have b2A := hq2Aux (k+1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [MvPCases.name, coordIdx] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [MvPCases.name, coordIdx] at this
          omega
      rw [Renaming.zId2 (B.suppAlg p) (Finset.disjoint_singleton_right.2 hNeA) (dependsCoord _ _)]
      exact hEval44 k' (by omega)
    · intro Γ T S τ hT hS hSiegelEqBy hPowNeLeftNeZeroOfMul
      set Y := moveVar γ (c.X (k+1)) with hY
      have hValEq4:moveVar γ (c.X k) = c.X k := hEval44 k (by omega)
      have hFixingEqSg:moveVar τ (c.X k) = c.X k := vIdL hSiegelEqBy (PrNeZero24.coord10 (hI k hknAux))
      have form:moveVar (γ*B.g p) (c.X k) = fun ω => c.X k ω+(((p:ℤ)*lieLeNorm Y ω:ℤ):ZMod (q k)) := by
        rw [ILeSqLe.loc4, mvPolynomialInl]
        funext ω
        have := congrFun hValEq4 ω
        simp only [moveVar, Function.comp_apply, mvPPoly2] at this ⊢
        rw [this]
        rfl
      have hS': ∀ ω, |(((p:ℤ)^r*S (T ω):ℤ):ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1:(1:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity:(0:ℝ) ≤ (p:ℝ)^r),
          abs_of_nonneg (by positivity:(0:ℝ) ≤ (p:ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity:(0:ℝ) ≤ (p:ℝ)^r) (abs_nonneg ((S (T ω):ℝ))))
        linarith
      have hHS3 := hGamEqMeasRealToNNReal T S τ hT hS' hSiegelEqBy hPowNeLeftNeZeroOfMul
      rw [hk1Aux] at hHS3
      have hCoord3:LocU Y := (AbsLeEqCard.coord2 (hq2Aux (k+1)) _).locA γ
      have hInsertEqBy:DetBy Y (smSz (insert (c.name n) I)) := by
        have hinAux:c.name (k+1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k+1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k+1) h)
          · have:k+1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact ENNIsDns.zA2 (DependsA.loc14 (PrNeZero24.coord10 hinAux) γ)
          (PrNeZero24.keyA3 hCard18)
      have hIndep30:Indep Y fun ω => (p:ℤ)^r*S (T ω) :=
        Indep.mono hT.symm hInsertEqBy (ExpDep.dependsGt T fun g => (p:ℤ)^r*S g)
      have hHS4 := smLePow hCoord3 hIndep30 hS'
      have hAddEqBy_30:(q n:ℝ) ≤ q (k+1) := by
        rcases Nat.lt_or_ge (k+1) n with h | h
        · exact_mod_cast (PrNeZero24.succStepLt2 hJA hq hq2Aux h le_rfl).le
        · have:k+1 = n := by omega
          rw [this]
      have qPos:(0:ℝ) < q (k+1) := by exact_mod_cast (by linarith [hq2Aux (k+1)]:0 < q (k+1))
      have hNameA:(0:ℝ) < J := by linarith
      have wrap:m/q (k+1) ≤ J⁻¹^5 := by
        rw [div_le_iff₀ qPos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (ENNIsDns.mesSmLe fun ω h => ?_).trans ((ENNIsDns.addBd10 hHS3 (hHS4.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs:moveVar τ (fun ω => c.X k ω+(((p:ℤ)*lieLeNorm Y ω:ℤ):ZMod (q k))) ω =
          c.X k ω+(((p:ℤ)*lieLeNorm (moveVar τ Y) ω:ℤ):ZMod (q k)) := by
        have := congrFun hFixingEqSg ω
        simp only [moveVar, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have e3A:lieLeNorm (moveVar τ Y) ω = lieLeNorm Y ω+(p:ℤ)^r*S (T ω) := by
        rw [← e2]
        simp only [lieLeNorm]
        rw [show moveVar τ Y ω = mvPPoly2 Y (fun ω => (p:ℤ)^r*S (T ω)) ω from e1]
      simp only [mvPPoly2, e3A]
      push_cast
      ring
/-- 构造PderivGt所需见证 -/
theorem insertName {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {q:ℕ → ℕ}
    [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI} {u:W.M.F} {e m J:ℝ} (hJA:1 < J)
    (hq: ∀ i < n, (q (i+1):ℝ)*J^45 ≤ q i) (hq2Aux: ∀ i, 2 ≤ q i) (hI: ∀ i < n, c.name i ∈ I)
    (hnI:c.name n ∉ I) (hu:StabFix (smSz I) u) (he: ∀ k:Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm:m*J^5 ≤ q n) (real56:(n:ℝ) ≤ J) (i:Fin n) (x:_ → ZMod (q i))
    (hx:x ∘ smSz (insert (c.name n) I) = c.X i) {a:ℝ≥0} (ha:(a:ℝ) ≤ 2) :
    PderivGt (smSz (insert (c.name n) I)) x (a • u) (n-i) m J (4*n*e) := by
  intro Γ T S hT hS
  set Z := smSz (insert (c.name n) I) with hZImpl
  have hinAux:n-(n-(i:ℕ)) = (i:ℕ) := by omega
  obtain ⟨γ, hCard18, hPow38, -, hGamEqMeasRealToNNReal⟩ := pow17 c hJA hq hq2Aux hI he hm (n-i) (by omega)
  rw [hinAux] at hGamEqMeasRealToNNReal
  set S':Γ → ℤ := fun g => S g/(p:ℤ)^(n-(i:ℕ))
  have hdivAux: ∀ ω, (p:ℤ)^(n-(i:ℕ))*S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have hSmSz3:LocU Z := smSz4 _
  have hIndep33:Indep (moveVar γ Z) T := Indep.mono hT.symm (keyA3 hCard18) (ExpDep.smInjSm T)
  obtain ⟨γ₁, hLoc_3, hLoc_2⟩ := ExpDep.residualEqLog (hSmSz3.1.evalEqZero hT.1) ((hSmSz3.locA γ).1.evalEqZero hT.1)
    (ExpDep.extIffHE hT.symm hIndep33 (ExpDep.bothA hSmSz3 (hSmSz3.locA γ)) fun _ => rfl)
  have hIndep36:Indep (c.X n) (smSz I) :=
    indepA (dependsCoord _ _) (ExpDep.dependsSz I) (Finset.disjoint_singleton_left.2 hnI)
  have hIndep31:Indep (pairV (c.X n) (smSz I)) T :=
    Indep.mono hT.symm (ENNIsDns.zAux (coord10 (Finset.mem_insert_self _ _))
      (UnionSdiff.smSz2 (Finset.subset_insert _ _))) (ExpDep.smInjSm T)
  have hIndep37:Indep (c.X n) (pairV T (smSz I)) :=
    Indep.mono (indepGt2 hIndep36 hIndep31) (ExpDep.smInjSm _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, hPowNeLeftNeZeroOfMul, hCoreEqBy⟩ := add34 (f := fun ω => ((S' (T ω):ℤ):ZMod (q n)))
    (AbsLeEqCard.coord2 (hq2Aux n) _) hIndep37
    (ENNIsDns.zA2 (ExpDep.dependsGt T fun g => ((S' g:ℤ):ZMod (q n)))
      (ExpDep.smInj T (smSz I)))
  have hMulBd29:moveVar τ T = T := funext fun ω => congrArg Prod.fst (congrFun hCoreEqBy ω)
  have hSiegelEqBy:moveVar τ (smSz I) = smSz I := funext fun ω => congrArg Prod.snd (congrFun hCoreEqBy ω)
  have hBlockEqMat:moveVar γ₁⁻¹ T = T := by
    calc moveVar γ₁⁻¹ T = moveVar γ₁⁻¹ (moveVar γ₁ T) := by rw [hLoc_2]
      _ = T := zId8 γ₁ T
  have h1:moveVar γ₁ (c.X i) = moveVar γ (c.X i) := by
    rw [← hx]
    show x ∘ moveVar γ₁ Z = x ∘ moveVar γ Z
    rw [hLoc_3]
  have hGt_2:LocU (c.X i) := AbsLeEqCard.coord2 (hq2Aux i) _
  have hJ0Aux:(0:ℝ) < J := by linarith
  refine ⟨γ₁⁻¹*τ*γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [ILeSqLe.loc4, ILeSqLe.loc4, hLoc_2, hMulBd29, hBlockEqMat]
  · have hDLeG:mvPPoly2 (c.X i) (S ∘ T) = moveVar γ₁⁻¹ (mvPPoly2 (moveVar γ₁ (c.X i)) (S ∘ T)) := by
      calc mvPPoly2 (c.X i) (S ∘ T) = mvPPoly2 (moveVar γ₁⁻¹ (moveVar γ₁ (c.X i))) (S ∘ moveVar γ₁⁻¹ T) := by rw [zId8, hBlockEqMat]
        _ = moveVar γ₁⁻¹ (mvPPoly2 (moveVar γ₁ (c.X i)) (S ∘ T)) := rfl
    have monoIterateAddApply:Loc fun ω => moveVar τ (moveVar γ₁ (c.X i)) ω ≠ mvPPoly2 (moveVar γ₁ (c.X i)) (S ∘ T) ω :=
      AbsLeEqCard.locGt ((hGt_2.locA γ₁).locA τ).1 ((hGt_2.locA γ₁).1.evalEqZero hT.1)
        fun a b => a ≠ b.1+((S b.2:ℤ):ZMod (q i))
    rw [hx, ILeSqLe.loc4, ILeSqLe.loc4, hDLeG]
    rw [show (fun ω => moveVar γ₁⁻¹ (moveVar τ (moveVar γ₁ (c.X i))) ω ≠ moveVar γ₁⁻¹ (mvPPoly2 (moveVar γ₁ (c.X i)) (S ∘ T)) ω) =
      moveVar γ₁⁻¹ (fun ω => moveVar τ (moveVar γ₁ (c.X i)) ω ≠ mvPPoly2 (moveVar γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      locE2 γ₁⁻¹ monoIterateAddApply, h1]
    have hS': ∀ ω, |(((p:ℤ)^(n-(i:ℕ))*S' (T ω):ℤ):ℝ)| ≤ m := fun ω => by
      rw [hdivAux]; exact (hS ω).1
    have key := hGamEqMeasRealToNNReal T S' τ hT hS' hSiegelEqBy hPowNeLeftNeZeroOfMul
    rw [show (fun ω => (p:ℤ)^(n-(i:ℕ))*S' (T ω)) = S ∘ T from funext hdivAux] at key
    refine key.trans ?_
    have hc:((n-(i:ℕ):ℕ):ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans real56
    calc ((n-(i:ℕ):ℕ):ℝ)*J⁻¹^5 ≤ J*J⁻¹^5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹^4 := by field_simp
      _ ≤ J⁻¹^3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA.le) (by norm_num)
  · have hMono7:StabFix Z u := hu.mono (UnionSdiff.smSz2 (Finset.subset_insert _ _))
    have hName4:γ₁ • u = γ • u := by
      have := hMono7 (γ⁻¹*γ₁) (by rw [ILeSqLe.loc4, hLoc_3, zId8])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have hSuppEqBy:τ • u = u := hu τ hSiegelEqBy
    have e0:0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd:dist ((γ₁⁻¹*τ*γ₁) • u) u ≤ 2*(n*e) := by
      have conj:dist ((γ₁⁻¹*τ*γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← dist_smul γ₁, smul_inv_smul]
      rw [conj, hName4]
      have t1:dist (τ • γ • u) (τ • u) = dist (γ • u) u := dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, hSuppEqBy, dist_comm u] at t2
      have hr:((n-(i:ℕ):ℕ):ℝ)*e ≤ n*e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, RMA.distE]
    have a0:(0:ℝ) ≤ a := a.2
    have mvPolynomialNeZero_2:0 ≤ (n:ℝ)*e := by positivity
    calc (a:ℝ)*dist ((γ₁⁻¹*τ*γ₁) • u) u ≤ a*(2*(n*e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2*(2*(n*e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4*n*e := by ring
/-- 由coe_pos推得valPos79 -/
theorem valPos79 {p:ℕ} {η:ℝ} {l:ℝ≥0} (h:ResGeo.WinOK p η l) :
    0 < toNNRealSubm2 η l ∧ ((l/toNNRealSubm2 η l:ℝ≥0):ℝ) ≤ 2 := by
  have l2A:(2:ℝ) ≤ l := h.two_le_l
  have mulBd2:(l:ℝ)/2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt, h.eta_pos]
  have valPos9:0 < lo η l := by linarith
  have coe:((toNNRealSubm2 η l:ℝ≥0):ℝ) = lo η l := Real.coe_toNNReal _ valPos9.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact valPos9, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ valPos9]
  linarith
/-- 构造idealMvP2所需见证 -/
theorem insertGtMul {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n:ℕ} {l:ℝ≥0} {η δ:ℝ}
    {D:DigMod W} (L:GoodTower D η l) {q:ℕ → ℕ} [∀ i, NeZero (q i)] (c:MvPCases n q) {I:Finset MAI}
    {u:W.M.F} (hparA:ResGeo.WinOK p η l) (hI: ∀ i < n, c.name i ∈ I) (hu:StabFix (smSz I) u)
    (hA:HermiteH L c I δ u) (nameA2:PrNeZero6) (i:Fin n) (x:_ → ZMod (q i))
    (hx:x ∘ smSz (insert (c.name n) I) = c.X i) :
    idealMvP2 (smSz (insert (c.name n) I)) x ((l/toNNRealSubm2 η l) • u) (fun E => l • L.G (n-i) E) (2*δ) := by
  set Z := smSz (insert (c.name n) I) with hZImpl
  have hMono7:StabFix Z u := hu.mono (UnionSdiff.smSz2 (Finset.subset_insert _ _))
  obtain ⟨E', hEImpl, hHEZMod⟩ := isRatLeSqrt (Fin n → ZMod (p^n)) (smSz4 (insert (c.name n) I)).1
  let xs:(MSS → Fin n → ZMod (p^n)) → Fin n → W.M.F :=
    fun E k => toNNRealSubm2 η l • (L.G (n-k)).up n fun ω => E ω k
  have comp: ∀ {E:MSS → Fin n → ZMod (p^n)}, LocU E → ∀ k, LocU fun ω => E ω k :=
    fun {E} hE k => ((iffIndep (E := fun k ω => E ω k)).1 hE).1 k
  have hxs: ∀ {E:MSS → Fin n → ZMod (p^n)}, LocU E → ∀ k, IsPolar (xs E k) ∧ StabFix (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).ctrEqv.isCentered _ (PrP3.poly4 (Nat.sub_le _ _) (comp hE k))).smul _,
      smMat7 (((L.good (n-k)).ctrEqv.eqv.evalEqU (PrP3.poly4 (Nat.sub_le _ _) (comp hE k))).mono
        (ExpDep.dependsGt (fun ω => E ω k) (lowDigits p (n-k)))) _⟩
  have hName3:stabProj Z u = u := CAT0.projEqX ((smMatCl Z).1.projSmul (smMatCl Z).2) hMono7
  have proj: ∀ {E:MSS → Fin n → ZMod (p^n)}, LocU E → Indep E Z →
      stabProj (pairV (fun ω => E ω i) Z) (APF.RMA.box (univA L n E) u) = (APF.RMA.box (xs E i) u) := by
    intro E hE hEZ
    have lamAbs := ((iffIndep (E := fun k ω => E ω k)).1 hE).2
    have peel:univA L n E = (APF.RMA.box (xs E i) (boxSum (Finset.univ.erase i) (xs E))) :=
      nameA2 lamAbs (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, span19, hmem, hN⟩ := matCondMem lamAbs (hxs hE)
    have top2:IsPolar (boxSum (Finset.univ.erase i) (xs E)) :=
      hN _ (BoxSum.spanA ⟨span19.zero, span19.smul, span19.box⟩ fun k _ => hmem k)
    have fMemRange:StabFix (fun ω (β:{β // β ≠ i}) => E ω β) (boxSum (Finset.univ.erase i) (xs E)) :=
      BoxSum.spanA (smMatCl _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have hIndepGtE := IsDnsEqv2.indepGt2 (E := fun k ω => E ω k) hE i
    have hIndep29:Indep (pairV (fun ω => E ω i) fun ω (β:{β // β ≠ i}) => E ω β) Z :=
      Indep.mono hEZ (fun ω ω' e => by
        show (E ω i, fun β:{β // β ≠ i} => E ω β) = (E ω' i, fun β:{β // β ≠ i} => E ω' β)
        rw [e]) (ExpDep.smInjSm Z)
    rw [peel, indepGtMonoEq hIndepGtE hIndep29 (ExpDep.smInjSm Z) (hxs hE i).1 (hxs hE i).2 top2 fMemRange hMono7,
      hName3]
  have hSm23:DetBy (fun ω (k:Fin n) => sm2 (p^n) (lieLeNorm (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk:c.X k ω = c.X k ω' := coord10 (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [sm2, lieLeNorm]
    rw [hk]
  obtain ⟨hF₀, hShiftHE⟩ := ENNIsDns.shift hEImpl hHEZMod hSm23
  have hF:LocU fun ω (k:Fin n) => E' ω k+sm2 (p^n) (lieLeNorm (c.X k)) ω := hF₀
  have logHt10:Indep (fun ω (k:Fin n) => E' ω k+sm2 (p^n) (lieLeNorm (c.X k)) ω) Z := hShiftHE
  have single50:DetBy (fun ω => sm2 (p^n) (lieLeNorm (c.X i)) ω) Z := fun ω ω' e => congrFun (hSm23 ω ω' e) i
  have congr: ∀ w:W.M.F, stabProj (pairV (fun ω => E' ω i+sm2 (p^n) (lieLeNorm (c.X i)) ω) Z) w =
      stabProj (pairV (fun ω => E' ω i) Z) w := fun w => projMonoEq
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3A := single50 ω ω' e2
      simp only at e3A
      exact Prod.ext (show E' ω i+sm2 (p^n) (lieLeNorm (c.X i)) ω = E' ω' i+sm2 (p^n) (lieLeNorm (c.X i)) ω' by
        rw [e1, e3A]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3A := single50 ω ω' e2
      simp only at e3A
      rw [e3A] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' hEImpl (Indep.mono hHEZMod (ExpDep.smInjSm _) (UnionSdiff.smSz2 (Finset.subset_insert _ _)))
  have key:dist (APF.RMA.box (xs (fun ω k => E' ω k+sm2 (p^n) (lieLeNorm (c.X k)) ω) i) u) (APF.RMA.box (xs E' i) u) ≤ δ := by
    rw [← proj hF logHt10, ← proj hEImpl hHEZMod, congr]
    exact (distBd12 _ _ _).trans above
  set E₀:MSS → ZMod (p^(n-i)) := lowDigits p (n-i) ∘ fun ω => E' ω i with dist12
  have hSm32:(lowDigits p (n-i) ∘ fun ω => E' ω i+sm2 (p^n) (lieLeNorm (c.X i)) ω) =
      fun ω => E₀ ω+(((x (Z ω)).val:ℕ):ZMod (p^(n-i))) := by
    funext ω
    have hName2:x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, dist12, hName2, sm2, lieLeNorm, Int.cast_natCast]
    rw [polyId2L (Nat.sub_le _ _), PrP3.polyEqV (Nat.sub_le _ _)]
  obtain ⟨hLogEqLogPos_2, xMemDetLog_2⟩ := valPos79 hparA
  have hSubLe:LocU E₀ := PrP3.poly4 (Nat.sub_le _ _) (comp hEImpl i)
  have hAlgIndepId3:Indep E₀ Z :=
    Indep.mono hHEZMod (fun ω ω' e => by simp only [dist12, Function.comp_apply, e]) (ExpDep.smInjSm Z)
  refine hEHi (eqvSmul (L.good _).ctrEqv.eqv l) (smMat7 hMono7 _) hSubLe hAlgIndepId3 ?_
  have scale: ∀ y:W.M.F, (APF.RMA.box (l • y) ((l/toNNRealSubm2 η l) • u)) = (l/toNNRealSubm2 η l) • (APF.RMA.box (toNNRealSubm2 η l • y) u) := fun y => by
    rw [boxE, smul_smul, div_mul_cancel₀ _ hLogEqLogPos_2.ne']
  have d0:0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, RMA.distE]
  have keyA:dist (APF.RMA.box (toNNRealSubm2 η l • L.G (n-i) (fun ω => E₀ ω+(((x (Z ω)).val:ℕ):ZMod (p^(n-i))))) u)
      (APF.RMA.box (toNNRealSubm2 η l • L.G (n-i) E₀) u) ≤ δ := by
    rw [← hSm32]
    exact key
  calc ((l/toNNRealSubm2 η l:ℝ≥0):ℝ)*_ ≤ ((l/toNNRealSubm2 η l:ℝ≥0):ℝ)*δ := mul_le_mul_of_nonneg_left keyA (by positivity)
    _ ≤ 2*δ := mul_le_mul_of_nonneg_right xMemDetLog_2 d0
end PrNeZero24
/-- 构造PderivGt所需见证 -/
theorem insertNamePos (nameA2:PrNeZero6):PrNeZero24 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum hparA hq hq2Aux hI hnI hu hA he hm real56 i x hx
  have hJA:1 < J := by nlinarith [hnum.existsNeZeroInjective.2.1, hnum.existsNeZeroInjective.2.2]
  exact ⟨PrNeZero24.insertName c hJA hq hq2Aux hI hnI hu he hm real56 i x hx (PrNeZero24.valPos79 hparA).2,
    PrNeZero24.insertGtMul L c hparA hI hu hA nameA2 i x hx⟩
end Arithmetic.E.DnsEstimates
end
end

/- P.M97183 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA ENNIsDns
namespace PrNeZero42
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {j:ℕ} {l θ R:ℝ≥0} {t π:ℝ}
  {x q y y₄:PPF W (j+1)} {x' y':PPF W j}

omit [NeZero p] in
/-- 逐点，把eqv7化为isDnsSm -/
theorem eqvEqAdd (θ:ℝ≥0) (y:PPF W (j+1)) (y':PPF W j) (E₁ E₂:MSS → ZMod (p^(j+1))) :
    eqv7 θ y y' (isHomMap E₁ E₂ 6) E₂ = isDnsSm θ fun v => (APF.RMA.box (y (isHomMap E₁ E₂ (toNNRealSubm v))) (y'.up (j+1) E₂)) := by
  have step (s:ℤ):isHomMap (isHomMap E₁ E₂ 6) E₂ (s-6) = isHomMap E₁ E₂ s := by
    funext ω
    simp only [isHomMap]
    push_cast
    ring
  simp only [eqv7, step]
/-- 推出Eqv (z.up (j+1)) -/
theorem eqv11 {z:PPF W j} (hz:Eqv z):Eqv (z.up (j+1)) := hz.comp (polyMod (Nat.le_succ j))
/-- 由单调性验证StabFix -/
theorem smMat89 (hy:Eqv y) (hy':Eqv y') {E₁ E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E₁ E₂)) (v:ℤ) :
    StabFix (pairV E₁ E₂) (APF.RMA.box (y (isHomMap E₁ E₂ v)) (y'.up (j+1) E₂)) :=
  smMatGt ((hy.evalEqU (indepIff.1 (shiftMod hE v)).1).mono (shiftMod2 (smInj _ _) (smInj2 _ _) v))
    (((eqv11 hy').evalEqU (indepIff.1 hE).2.1).mono (smInj2 _ _))
variable [W.IsDense]
/-- 把box嵌套改为右结合 -/
theorem suppLeDist4 (hd:EqvSource l θ R t x x' q) (hy:Eqv y) (hy':Eqv y')
    {A₁ A₂ E₁ E₂:MSS → ZMod (p^(j+1))} (hA:LocU (pairV A₁ A₂)) (hE:LocU (pairV E₁ E₂))
    (hi:Indep (pairV A₁ A₂) (pairV E₁ E₂)) (v:ℤ) :
    (APF.RMA.box (APF.RMA.box (l • x (isHomMap A₁ A₂ v)) (l • x'.up (j+1) A₂)) (APF.RMA.box (y (isHomMap E₁ E₂ v)) (y'.up (j+1) E₂))) =
      (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ v)) (y (isHomMap E₁ E₂ v)))) := by
  obtain ⟨affA, hIndepIff3, iL⟩ := indepIff.1 (shiftMod hA v)
  have hx' := PrP3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  refine indepGtEq iL (indep11 hi v) ((hd.eqvRefl.1.isCentered _ affA).smul _) (smMat7 (hd.eqvRefl.1.eqv.evalEqU affA) _)
    ((hx'.isCentered _ hIndepIff3).smul _) (smMat7 (hx'.eqv.evalEqU hIndepIff3) _)
    ((hy.evalEqU (indepIff.1 (shiftMod hE v)).1).mono (shiftMod2 (smInj _ _) (smInj2 _ _) v))
    (((eqv11 hy').evalEqU (indepIff.1 hE).2.1).mono (smInj2 _ _))
/-- 以平方根项估计距离 -/
theorem distBd48 (hp:7 ≤ p) (hd:EqvSource l θ R t x x' q) (hy:Eqv y) (hy':Eqv y') (ht:0 ≤ t)
    (hπ: ∀ E E₂, LocU (pairV E E₂) → radius (polyIff (eqv7 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂:MSS → ZMod (p^(j+1))} (hA:LocU (pairV A₁ A₂)) (hE:LocU (pairV E₁ E₂))
    (hi:Indep (pairV A₁ A₂) (pairV E₁ E₂)) (σ:MixRen) {δ:ℝ}
    (hσ: ∀ v:Fin 3,
      dist (σ • (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))))
        (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))) ≤ δ) :
    dist (σ • (APF.RMA.box (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (R • x'.up (j+1) A₂)) (eqv7 θ y y' (isHomMap E₁ E₂ 6) E₂)))
      (APF.RMA.box (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (R • x'.up (j+1) A₂)) (eqv7 θ y y' (isHomMap E₁ E₂ 6) E₂)) ≤
        3*δ+2 * √(20*l*t*π) := by
  have hx' := PrP3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  have split := hd.split A₁ A₂ (pairV E₁ E₂) (fun v => (APF.RMA.box (y (isHomMap E₁ E₂ (toNNRealSubm v))) (y'.up (j+1) E₂))) hA hi
    fun v => smMat89 hy hy' hE _
  have hπ' := hπ _ _ (shiftMod hE 6)
  rw [eqvEqAdd] at hπ' ⊢
  set u := (APF.RMA.box (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (R • x'.up (j+1) A₂)) (isDnsSm θ fun v => (APF.RMA.box (y (isHomMap E₁ E₂ (toNNRealSubm v))) (y'.up (j+1) E₂))))
  set w := isDnsSm θ fun v => (APF.RMA.box (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (l • x'.up (j+1) A₂)) (APF.RMA.box (y (isHomMap E₁ E₂ (toNNRealSubm v))) (y'.up (j+1) E₂)))
  have opTgt:dist w u ≤ √(20*l*t*π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have:(0:ℝ) ≤ 20*l*t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have hZImpl:Loc (pairV (pairV A₁ A₂) (pairV E₁ E₂)) := hA.1.evalEqZero hE.1
  have fl: ∀ v:Fin 3, StabFix (pairV (pairV A₁ A₂) (pairV E₁ E₂))
      (APF.RMA.box (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (l • x'.up (j+1) A₂)) (APF.RMA.box (y (isHomMap E₁ E₂ (toNNRealSubm v))) (y'.up (j+1) E₂))) := fun v => by
    obtain ⟨affA, hIndepIff3, -⟩ := indepIff.1 (shiftMod hA (toNNRealSubm v))
    refine smMatGt (smMatGt ?_ ?_) ((smMat89 hy hy' hE _).mono (smInj2 _ _))
    · exact ((smMat7 (hd.eqvRefl.1.eqv.evalEqU affA) _).mono (shiftMod2 (smInj _ _) (smInj2 _ _) _)).mono
        (smInj _ _)
    · exact ((smMat7 (hx'.eqv.evalEqU hIndepIff3) _).mono (smInj2 _ _)).mono (smInj _ _)
  have move:dist (σ • w) w ≤ 3*δ := by
    refine (distBd92 hp hZImpl fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [suppLeDist4 hd hy hy' hA hE hi]
    exact hσ v
  have triA := dist_triangle4 (σ • u) (σ • w) w u
  rw [dist_smul, dist_comm u w] at triA
  linarith
/-- 把stabProj化为APF.RMA.box -/
theorem eqv4 (hp:7 ≤ p) (hd:EqvSource l θ R t x x' q) (hy:Eqv y) (hy':Eqv y') (hr:EqvEqvH θ y y' y₄)
    {A₁ A₂ E₁ E₂:MSS → ZMod (p^(j+1))} (hA:LocU (pairV A₁ A₂)) (hE:LocU (pairV E₁ E₂))
    (hi:Indep (pairV A₁ A₂) (pairV E₁ E₂)) :
    stabProj (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) (APF.RMA.box (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (R • x'.up (j+1) A₂)) (eqv7 θ y y' (isHomMap E₁ E₂ 6) E₂)) =
      (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (y₄ (isHomMap E₁ E₂ 6))) := by
  obtain ⟨affA, hIndepIff3, iL⟩ := indepIff.1 (shiftMod hA 6)
  have hx' := PrP3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  rw [hr.2 _ _ (shiftMod hE 6)]
  refine indepGtMonoEq iL (indep11 hi 6) (shiftMod2 (smInj _ _) (smInj2 _ _) 6) (hd.eqvRefl.2.2.isCentered _ affA)
    (hd.eqvRefl.2.2.eqv.evalEqU affA) ((hx'.isCentered _ hIndepIff3).smul _) (smMat7 (hx'.eqv.evalEqU hIndepIff3) _) ?_
  rw [eqvEqAdd]
  exact smLoc hp hE.1 (fun v => smMat89 hy hy' hE _) θ
/-- 以平方根项估计距离 -/
theorem distLeAdd41 (hp:7 ≤ p) (hd:EqvSource l θ R t x x' q) (hy:Eqv y) (hy':Eqv y')
    (hr:EqvEqvH θ y y' y₄) (ht:0 ≤ t) (hπ: ∀ E E₂, LocU (pairV E E₂) → radius (polyIff (eqv7 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂:MSS → ZMod (p^(j+1))} (hA:LocU (pairV A₁ A₂)) (hE:LocU (pairV E₁ E₂))
    (hi:Indep (pairV A₁ A₂) (pairV E₁ E₂)) (σ:MixRen) {δ:ℝ}
    (keep:DetBy (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))) (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)))
    (keep':DetBy (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))))
    (hσ: ∀ v:Fin 3,
      dist (σ • (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))))
        (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))) ≤ δ) :
    dist (σ • (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (y₄ (isHomMap E₁ E₂ 6)))) (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (y₄ (isHomMap E₁ E₂ 6))) ≤
      3*δ+2 * √(20*l*t*π) := by
  rw [← eqv4 hp hd hy hy' hr hA hE hi]
  exact (distBd57 keep keep' _).trans (distBd48 hp hd hy hy' ht hπ hA hE hi σ hσ)
end PrNeZero42
open PrNeZero42 in
/-- 由loc7推得hyZMod2 -/
theorem hyZMod2:PrNeZero42 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := isRatLeSqrt (ZMod (p^(j+1)) × ZMod (p^(j+1))) (⟨∅, fun _ _ _ => rfl⟩:Loc fun _:MSS => ())
  set E₁:MSS → ZMod (p^(j+1)) := fun ω => (E ω).1
  set E₂:MSS → ZMod (p^(j+1)) := fun ω => (E ω).2
  replace hE:LocU (pairV E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p^(j+1)) × ZMod (p^(j+1))) hE.1
  set A₁:MSS → ZMod (p^(j+1)) := fun ω => (A ω).1
  set A₂:MSS → ZMod (p^(j+1)) := fun ω => (A ω).2
  replace hA:LocU (pairV A₁ A₂) := hA
  replace hi:Indep (pairV A₁ A₂) (pairV E₁ E₂) := hi
  have hx := hd.eqvRefl.1
  have hx' := PrP3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  have hq := hd.eqvRefl.2.2
  have hIndepIff3 := (indepIff.1 hA).2.1
  have hIndepIff4 := (indepIff.1 hE).2.1
  have affA: ∀ s, LocU (isHomMap A₁ A₂ s) := fun s => (indepIff.1 (shiftMod hA s)).1
  have hIndepIff5: ∀ s, LocU (isHomMap E₁ E₂ s) := fun s => (indepIff.1 (shiftMod hE s)).1
  have fL: ∀ s, DetBy (isHomMap A₁ A₂ s) (pairV A₁ A₂) := shiftMod2 (smInj _ _) (smInj2 _ _)
  have fL': ∀ s, DetBy (isHomMap E₁ E₂ s) (pairV E₁ E₂) := shiftMod2 (smInj _ _) (smInj2 _ _)
  have hMono10: ∀ s, LocU (pairV (isHomMap A₁ A₂ s) (isHomMap E₁ E₂ s)) := fun s => finLI (affA s) (hIndepIff5 s) (hi.mono (fL s) (fL' s))
  have hFLAux: ∀ s, LocU (pairV (isHomMap E₁ E₂ s) (isHomMap A₁ A₂ s)) := fun s =>
    finLI (hIndepIff5 s) (affA s) (hi.symm.mono (fL' s) (fL s))
  have lamSm:LocU (pairV (lowDigits p j ∘ A₂) (lowDigits p j ∘ E₂)) := PrP3.polyE8 (Nat.le_succ j) (Nat.le_succ j)
    (finLI hIndepIff3 hIndepIff4 (hi.mono (smInj2 _ _) (smInj2 _ _)))
  have u₂':LocU (pairV (lowDigits p j ∘ E₂) (lowDigits p j ∘ A₂)) := PrP3.polyE8 (Nat.le_succ j) (Nat.le_succ j)
    (finLI hIndepIff4 hIndepIff3 (hi.symm.mono (smInj2 _ _) (smInj2 _ _)))
  have hZModE: ∀ z:PPF W j, z.up (j+1) (fun ω => A₂ ω+E₂ ω) = z fun ω => (lowDigits p j ∘ A₂) ω+(lowDigits p j ∘ E₂) ω :=
    fun z => congrArg z (PrP3.poly12 (Nat.le_succ j) _ _)
  have hAddEqPoly: ∀ z:PPF W j, z.up (j+1) (fun ω => E₂ ω+A₂ ω) = z fun ω => (lowDigits p j ∘ E₂) ω+(lowDigits p j ∘ A₂) ω :=
    fun z => congrArg z (PrP3.poly12 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, intermediateFieldEquivOfEq⟩ := add70 hA hi (smInj E₁ E₂) (smInj2 E₁ E₂)
    have trivSqZeroExtToRingHom: ∀ s, moveVar σ (isHomMap A₁ A₂ s) = fun ω => isHomMap A₁ A₂ s ω+isHomMap E₁ E₂ s ω := fun s => by
      rw [loc7, σ₁, σ₂, add87]
    have hLocEqV2: ∀ s, moveVar σ (isHomMap E₁ E₂ s) = isHomMap E₁ E₂ s := fun s => vIdL intermediateFieldEquivOfEq (fL' s)
    have hLocEqV4:moveVar σ E₂ = E₂ := vIdL intermediateFieldEquivOfEq (smInj2 _ _)
    have part:moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) =
        pairV (fun ω => isHomMap A₁ A₂ 6 ω+isHomMap E₁ E₂ 6 ω) (isHomMap E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqV2 6) ω)
    have keep:DetBy (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))) (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have keep':DetBy (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ: ∀ v:Fin 3,
        dist (σ • (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))))
          (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))) ≤ 2*d := by
      intro v
      rw [isoWithEq, isoWithEq, isoWithEq, smul_comm σ l, smul_comm σ l, (eqv11 hd.eqvRefl.2.1.eqv) σ _ hIndepIff3, hx.eqv σ _ (affA _),
        trivSqZeroExtToRingHom, σ₂, (eqv11 hy').evalEqU hIndepIff4 σ hLocEqV4, hy.evalEqU (hIndepIff5 _) σ (hLocEqV2 _), hZModE]
      exact (distBd _ _ _ _).trans ((add_le_add (h₂ _ _ lamSm) (h₁ _ _ (hMono10 _))).trans_eq (by ring))
    have main := distLeAdd41 hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [isoWithEq, hq.eqv σ _ (affA 6), trivSqZeroExtToRingHom, hr.1.evalEqU (hIndepIff5 6) σ (hLocEqV2 6)] at main
    exact sumA3 hq.eqv hr.1 (hMono10 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := add70 hE hi.symm (smInj A₁ A₂) (smInj2 A₁ A₂)
    have hLocEqV2: ∀ s, moveVar σ (isHomMap E₁ E₂ s) = fun ω => isHomMap E₁ E₂ s ω+isHomMap A₁ A₂ s ω := fun s => by
      rw [loc7, σ₁, σ₂, add87]
    have trivSqZeroExtToRingHom: ∀ s, moveVar σ (isHomMap A₁ A₂ s) = isHomMap A₁ A₂ s := fun s => vIdL σA (fL s)
    have hLocEqV3:moveVar σ A₂ = A₂ := vIdL σA (smInj2 _ _)
    have part:moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) =
        pairV (isHomMap A₁ A₂ 6) (fun ω => isHomMap E₁ E₂ 6 ω+isHomMap A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqV2 6) ω)
    have keep:DetBy (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))) (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have keep':DetBy (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) (moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ: ∀ v:Fin 3,
        dist (σ • (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))))
          (APF.RMA.box (APF.RMA.box (l • x'.up (j+1) A₂) (y'.up (j+1) E₂)) (APF.RMA.box (l • x (isHomMap A₁ A₂ (toNNRealSubm v))) (y (isHomMap E₁ E₂ (toNNRealSubm v))))) ≤ 2*d := by
      intro v
      rw [isoWithEq, isoWithEq, isoWithEq, smul_comm σ l, smul_comm σ l, (eqv11 hd.eqvRefl.2.1.eqv).evalEqU hIndepIff3 σ hLocEqV3,
        hx.eqv.evalEqU (affA _) σ (trivSqZeroExtToRingHom _), (eqv11 hy') σ _ hIndepIff4, hy σ _ (hIndepIff5 _), σ₂, hLocEqV2, hAddEqPoly]
      refine (distBd _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [boxMidEqL (l • _), boxMidEqL (l • _)]
        exact h₂ _ _ u₂'
      · rw [boxMidEqL (l • _), boxMidEqL (l • _)]
        exact h₁ _ _ (hFLAux _)
    have main := distLeAdd41 hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [isoWithEq, hq.eqv.evalEqU (affA 6) σ (trivSqZeroExtToRingHom 6), hr.1 σ _ (hIndepIff5 6), hLocEqV2, boxMidEqL (q _), boxMidEqL (q _)] at main
    exact sumA3 hr.1 hq.eqv (hFLAux 6) (main.trans_eq (by ring))
end Arithmetic.E.DnsEstimates
end
end

/- P.M14952 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense]
/-- 线性组合得radius (entF W E)≤t -/
private theorem sqrtBd7 {n j:ℕ} {l θ R:ℝ≥0} {t J:ℝ} (hN:NumHt p n l θ R t J) (hj:j ≤ n)
    {E:MSS → ZMod (p^j)} (hE:LocU E):radius (entF W E) ≤ t := by
  refine (logBd37 sm64 sm68 hE).trans ?_
  have hp:(0:ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht:(0:ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.existsNeZeroInjective.1)
/-- 线性组合证积不超过一 -/
private theorem distLeOne4 {n j Q:ℕ} [NeZero Q] {l θ R:ℝ≥0} {t J:ℝ} (hN:NumHt p n l θ R t J)
    (hj:j ≤ n) (hQ:Real.log Q ≤ J) {U U':MSS → ZMod (p^j) × ZMod Q} (hU:LocU U) (hU':LocU U')
    (hpr:eventProb (fun ω => U ω ≠ U' ω) ≤ J⁻¹^3):l*dist (entF W U) (entF W U') ≤ 1 := by
  obtain ⟨hNormLeX, h4, htJ⟩ := hN.existsNeZeroInjective
  have hJA:16 ≤ J := by nlinarith
  have hJ0Aux:0 < J := by linarith
  have inl57:0 ≤ J⁻¹^3 := by positivity
  have hτ:J⁻¹^3 ≤ 1/16 := by
    have:J⁻¹ ≤ 1/16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hJA
    calc J⁻¹^3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1/16 := this
  have opTgt := distLeBinEnt2 (x := entF W) eqvSm (ENNIsDns.oneSmulGe sm68) hU hU' hpr (by linarith)
  have hp:(0:ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card:Real.log (Fintype.card (ZMod (p^j) × ZMod Q)) ≤ 2*J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj) hp]
  have existsNeZeroInjective:Real.binEntropy (J⁻¹^3) ≤ Real.binEntropy (2*J⁻¹^3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨inl57, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root: √(Real.binEntropy (J⁻¹^3)+J⁻¹^3*Real.log (Fintype.card (ZMod (p^j) × ZMod Q))) ≤
      √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card inl57])
  have binBd := hN.binBd
  have hl:(0:ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)
  calc (l:ℝ)*dist (entF W U) (entF W U') ≤ l*(4 * √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)) := by
        refine mul_le_mul_of_nonneg_left (opTgt.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith
/-- 把box嵌套改为左结合 -/
private theorem zMod8 {j:ℕ} {Δ Γ:Type} {q:PPF W j} (hq:CtrEqv q) (l:ℝ≥0) {A B:MSS → ZMod (p^j)}
    {K:MSS → Δ} {V:MSS → Γ} (hAB:LocU (pairV A B)) (hK:Indep (pairV A B) K) (hV:DetBy V K) {a:W.M.F}
    (ha:StabFix K a):(APF.RMA.box (APF.RMA.box (q B) (l • entF W (fun ω => A ω+B ω))) (APF.RMA.box a (l • entF W V))) =
      (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) V))) := by
  obtain ⟨powMemMem, hComapEqHB, hHB⟩ := indepIff.1 hAB
  obtain ⟨uS, algebraMapIdeal⟩ := ENNIsDns.shift powMemMem hHB (ENNIsDns.smInjSm B)
  have hK':Indep (pairV (fun ω => A ω+B ω) B) K := hK.mono (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq])) (ENNIsDns.smInjSm K)
  have locFinrankCondition:Loc V := hK.2.1.rootConjecture hV
  rw [boxMidEqL (q B) (l • entF W _), boxMidEqL a (l • entF W V),
    indepGtEq algebraMapIdeal hK' ((matH uS.1).smul l) (smMat7 (smMat3 uS.1) l) (hq.isCentered B hComapEqHB) (hq.eqv.evalEqU hComapEqHB)
      (smMat7 ((smMat3 locFinrankCondition).mono hV) l) ha, ← boxE, ← (entropyindep (hK'.mono (ENNIsDns.smInj _ _) hV)).1]
/-- 用isCentered推出DistSm -/
theorem locLoc2:PrNeZero46 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hqnAux hm hH hν
  have hZImpl:Loc Z := hS.loc
  obtain ⟨E, sub14, hBddDeg2⟩ := isRatLeSqrt (ZMod (p^j)) hZImpl
  obtain ⟨U, spanUniv_9, iU⟩ := isRatLeSqrt (ZMod (p^j) × ZMod (p^j)) (sub14.1.evalEqZero hZImpl)
  obtain ⟨A, B, rfl⟩: ∃ A B:MSS → ZMod (p^j), U = pairV A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨powMemMem, hComapEqHB, hHB⟩ := indepIff.1 spanUniv_9
  obtain ⟨sm74, hSmShift⟩ := ENNIsDns.shift powMemMem hHB (ENNIsDns.smInjSm B)
  obtain ⟨hIndepEqMvP, hElim_2⟩ := iU.elimA hBddDeg2
  have hIndepEqMono_19:Indep (pairV A B) Z := iU.mono (ENNIsDns.smInjSm _) (ENNIsDns.smInj2 E Z)
  obtain ⟨inlInr_6, fractionRingMvPolynomial_13⟩ := ENNIsDns.shift (f := A) sub14 hElim_2 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have hIndep105:Indep (pairV A B) (pairV Z fun ω => E ω+A ω) :=
    (fractionRingMvPolynomial_13.elimA hIndepEqMono_19).2.mono (ENNIsDns.smInjSm _) (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have hIndepEqMono_13:Indep (pairV A B) (pairV Z E) := iU.mono (ENNIsDns.smInjSm _) (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have hIndepEqMono_17:Indep (fun ω => E ω+A ω) Z := fractionRingMvPolynomial_13.mono (ENNIsDns.smInjSm _) (ENNIsDns.smInj2 _ _)
  have hBinEnt:LocU (pairV E A) :=
    indepIff.2 ⟨sub14, powMemMem, (iU.mono (ENNIsDns.smInj A B) (ENNIsDns.smInj E Z)).symm⟩
  have hLamBd4:(1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht:(0:ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  set matrixLog := (APF.RMA.box (q B) (l • entF W (fun ω => A ω+B ω)))
  have fx:StabFix (pairV A B) matrixLog :=
    smMatGt ((hq.eqv.evalEqU hComapEqHB).mono (ENNIsDns.smInj2 _ _)) (smMat7 ((smMat3 sm74.1).mono (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))) l)
  have casesZero:IsPolar matrixLog :=
    (polyIffMat hSmShift.symm (hq.isCentered B hComapEqHB) (hq.eqv.evalEqU hComapEqHB) (smMat7 (smMat3 sm74.1) l)).2 ((matH sm74.1).smul l)
  have hD:radius matrixLog ≤ 3*ρ*l*t := by
    have h₁ := hqnAux B hComapEqHB
    have h₂ := sqrtBd7 (W := W) hN hj sm74
    have hl:(0:ℝ) ≤ l := l.coe_nonneg
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right hLamBd4 (mul_nonneg hl ht)]
  have toSm2:shiftProj W l q A = stabProj A matrixLog := add17 hq.eqv l spanUniv_9
  have key: ∀ {E':MSS → ZMod (p^j)}, LocU E' → Indep E' Z → Indep (pairV A B) (pairV Z E') →
      dist (stabProj (pairV A E') (APF.RMA.box matrixLog (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E')))))) (APF.RMA.box (shiftProj W l q A) (Y E')) ≤
        √(6*ρ*l*t*ν) := by
    intro E' u' i' h'
    have fVA:DetBy (mvPPoly2 (x ∘ Z) (lieLeNorm E')) (pairV Z E') := by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at heq ⊢; simp [heq])
    have hy:StabFix (pairV Z E') (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E')))) :=
      smMatGt (hS.fix.mono (ENNIsDns.smInj _ _)) (smMat7 ((smMat3 ((hZImpl.evalEqZero u'.1).rootConjecture fVA)).mono fVA) l)
    have ye:Y E' = stabProj E' (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E')))) := by
      rw [hY.2 E' u' i', eqvIndep, projMonoEq (fun ω ω' e => by simp [lieLeNorm, e]) (ENNIsDns.zInj E')]
    have := ENNIsDns.distLeMul17 h' (ENNIsDns.smInj A B) (ENNIsDns.smInj2 Z E') fx hy casesZero (D := 3*ρ*l*t) (ν := ν)
      (by rw [← toSm2]; exact hm.isCentered A powMemMem) hD (by rw [← ye]; exact hν E' u')
    rwa [← toSm2, ← ye, show 2*(3*(ρ:ℝ)*l*t)*ν = 6*ρ*l*t*ν by ring] at this
  let S:(ZMod (p^j) × ZMod (p^j)) × ZMod (p^j) → ℤ := fun v =>
    ((v.1.1+v.1.2).val:ℤ)+(v.2.val:ℤ)-((v.2+v.1.1).val:ℤ)
  have hVal2: ∀ ω, |(S ((pairV (pairV A B) E) ω):ℝ)| ≤ m := fun ω => by
    have h₁ := ENNIsDns.qBd3 (fun ω => A ω+B ω) ω
    have h₂ := ENNIsDns.qBd3 E ω
    have h₃ := ENNIsDns.qBd3 (fun ω => E ω+A ω) ω
    have h₄ := ENNIsDns.neZeroSmLe (fun ω => A ω+B ω) ω
    have h₅ := ENNIsDns.neZeroSmLe E ω
    have h₆ := ENNIsDns.neZeroSmLe (fun ω => E ω+A ω) ω
    have e:(S ((pairV (pairV A B) E) ω):ℝ) = lieLeNorm (fun ω => A ω+B ω) ω+lieLeNorm E ω-lieLeNorm (fun ω => E ω+A ω) ω := by
      simp [S, pairV, lieLeNorm]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs:sm2 (p^j) (S ∘ (pairV (pairV A B) E)) = B := funext fun ω => by
    simp only [sm2, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨dualNumberModel, mvPolynomialInl⟩, valLtOne⟩ := hH (pairV (pairV A B) E) S hIndepEqMvP hVal2 (by rw [hrs]; exact hComapEqHB)
  rw [hrs] at valLtOne
  have hSm5: ∀ {Γ':Type} {V:MSS → Γ'}, DetBy V (pairV (pairV A B) E) → moveVar g V = V := fun hV => vIdL dualNumberModel hV
  have gAA:moveVar g A = A := hSm5 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have gBA:moveVar g B = B := hSm5 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have inlA2:moveVar g E = E := hSm5 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have hIndepEqMono_21:Indep (x ∘ Z) (pairV (pairV A B) E) := hIndepEqMvP.symm.mono (fun ω ω' e => by simp [e]) (ENNIsDns.smInjSm _)
  obtain ⟨u₁, i₁⟩ := ENNIsDns.indep7 (V := lieLeNorm fun ω => E ω+A ω) hS.valE2 hIndepEqMono_21 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq, lieLeNorm] at heq ⊢; simp [heq]))
  obtain ⟨u₃, i₃⟩ :=
    ENNIsDns.indep7 (V := fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω) hS.valE2 hIndepEqMono_21 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq, lieLeNorm] at heq ⊢; simp [heq]))
  have hC:DetBy (fun ω => A ω+B ω) (pairV (pairV A B) E) := by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq])
  have hAdd136:LocU (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))) :=
    indepIff.2 ⟨sm74, u₁, (i₁.mono (ENNIsDns.smInjSm _) hC).symm⟩
  have hAdd119:LocU (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω)) :=
    indepIff.2 ⟨sm74, u₃, (i₃.mono (ENNIsDns.smInjSm _) hC).symm⟩
  have hg₁:moveVar g (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))) =
      pairV (fun ω => A ω+B ω) (mvPPoly2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => E ω+A ω)) := by
    show pairV (fun ω => moveVar g A ω+moveVar g B ω) (mvPPoly2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => moveVar g E ω+moveVar g A ω)) = _
    rw [gAA, gBA, inlA2]
  have signE:(l:ℝ)*dist (entF W (moveVar g (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω)))))
      (entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω))) ≤ 1 := by
    refine distLeOne4 hN hj hS.size.2.2 (hAdd136.locA g) hAdd119 ?_
    rw [hg₁]
    refine (ENNIsDns.mesSmLe fun ω hNeA e => hNeA (Prod.ext rfl ?_)).trans mvPolynomialInl
    show moveVar g (x ∘ Z) ω+_ = (x ∘ Z) ω+_
    rw [e]
    simp only [mvPPoly2, Function.comp_apply]
    push_cast
    ring
  have hV₃: ∀ ω, mvPPoly2 (x ∘ Z) (fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω) ω =
      mvPPoly2 (x ∘ Z) (lieLeNorm E) ω+(((A ω+B ω).val:ℤ):ZMod Q) := fun ω => by
    simp only [mvPPoly2, S, pairV, lieLeNorm]
    push_cast
    ring
  have iooCarrier:entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω)) =
      entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm E))) := by
    refine leBdEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁:A ω+B ω = A ω'+B ω' := congrArg Prod.fst e
      have e₂:mvPPoly2 (x ∘ Z) (lieLeNorm E) ω = mvPPoly2 (x ∘ Z) (lieLeNorm E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show mvPPoly2 (x ∘ Z) (fun ω => S (pairV (pairV A B) E ω)+lieLeNorm (fun ω => E ω+A ω) ω) ω =
          mvPPoly2 (x ∘ Z) (fun ω => S (pairV (pairV A B) E ω)+lieLeNorm (fun ω => E ω+A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁:A ω+B ω = A ω'+B ω' := congrArg Prod.fst e
      have e₃:mvPPoly2 (x ∘ Z) (fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω) ω =
          mvPPoly2 (x ∘ Z) (fun ω => S ((pairV (pairV A B) E) ω)+lieLeNorm (fun ω => E ω+A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have subA6:g • (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))))) =
      (APF.RMA.box (APF.RMA.box (q B) (g • a)) (l • entF W (moveVar g (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω)))))) := by
    rw [isoWithEq, isoWithEq, (hq.eqv.evalEqU hComapEqHB) g gBA, smul_comm, locE g hAdd136.1]
  have move:dist (g • (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))))))
      (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm E))))) ≤ d+1 := by
    rw [subA6, ← iooCarrier]
    refine (distBd _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [boxMidEqL (q B), boxMidEqL (q B)]
      exact valLtOne
    · rw [RMA.distE]
      exact signE
  have k₁ := key inlInr_6 hIndepEqMono_17 hIndep105
  have k₂ := key sub14 hBddDeg2 hIndepEqMono_13
  rw [zMod8 (V := mvPPoly2 (x ∘ Z) (lieLeNorm (fun ω => E ω+A ω))) hq l spanUniv_9 hIndep105 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [mvPPoly2, lieLeNorm, heq])) (hS.fix.mono (ENNIsDns.smInj _ _)),
    projMonoEq (Z' := pairV A E) (fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [zMod8 (V := mvPPoly2 (x ∘ Z) (lieLeNorm E)) hq l spanUniv_9 hIndepEqMono_13 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [mvPPoly2, lieLeNorm, heq])) (hS.fix.mono (ENNIsDns.smInj _ _))] at k₂
  have towResolveRightMem := smMat11 (pairV A E)
    (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))))) g (hSm5 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq])))
  rw [loc3, hSm5 (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))] at towResolveRightMem
  have mid := (distBd12 (pairV A E) _ _).trans move
  rw [towResolveRightMem] at mid
  refine sumA3 hY.1 (eqv6 hq.eqv l) hBinEnt ?_
  rw [boxMidEqL (Y _), boxMidEqL (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (APF.RMA.box (shiftProj W l q A) (Y fun ω => E ω+A ω))
    (stabProj (pairV A E) (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm fun ω => E ω+A ω))))))
    (stabProj (pairV A E) (APF.RMA.box (APF.RMA.box (q B) a) (l • entF W (pairV (fun ω => A ω+B ω) (mvPPoly2 (x ∘ Z) (lieLeNorm E))))))
    (APF.RMA.box (shiftProj W l q A) (Y E))]
end Arithmetic.E.DnsEstimates
end
end

/- P.M23321 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero47
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n:ℕ}
/-- 取imEqLm为E ω b -/
def imEqLm {N:ℕ} (E:MSS → Fin (n+1) → ZMod N) (T:Finset (Fin (n+1))):MSS → T → ZMod N :=
  fun ω b => E ω b
/-- 由单调性传递Indep条件 -/
theorem indepGt3 {N:ℕ} [NeZero N] {Δ:Type} {E:MSS → Fin (n+1) → ZMod N} {Z:MSS → Δ} (hE:LocU E)
    (hEZ:Indep E Z) {T:Finset (Fin (n+1))} {b:Fin (n+1)} (hb:b ∉ T) :
    Indep (fun ω => E ω b) (pairV (imEqLm E T) Z) :=
  indepGt2 (LocU.indepGt4 (E := fun α ω => E ω α) hE (i := fun t:T => t.1) fun t h => hb (h ▸ t.2))
    (hEZ.mono (fun _ _ e => congrArg (fun f:Fin (n+1) → ZMod N => (f b, fun t:T => f t)) e) fun _ _ e => e)
/-- 逐点得LocU (smZMod26 E i v) -/
theorem zHom {N:ℕ} [NeZero N] {E:MSS → Fin (n+1) → ZMod N} (hE:LocU E) (i:Fin n) (v:ℤ) :
    LocU (smZMod26 E i v) := by
  let f:(Fin (n+1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc+v*e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha:a = i <;> simp [ha]
      ring
  have hs:i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ:i.castSucc < i.succ).ne'
  have hf:Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0:Fin (n+1) → ZMod N) b -
      if b = i.castSucc then v*(Fin.snoc u 0:Fin (n+1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha:a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (cardEqSubtype f hf)
variable {l:ℝ≥0} {η:ℝ} {D:DigMod W}
/-- 构造IsPolar所需见证 -/
theorem smMat51 (L:GoodTower D η l) (hparA:ResGeo.WinOK p η l) {j:ℕ} (hj:j ≤ n) {E:MSS → ZMod (p^n)}
    (hE:LocU E):IsPolar (toNNRealSubm2 η l • (L.G j).up n E) ∧ StabFix E (toNNRealSubm2 η l • (L.G j).up n E) :=
  have h := ((L.good j).matGtBase hparA hj).1
  ⟨(h.isCentered E hE).smul _, smMat7 (h.eqv.evalEqU hE) _⟩
/-- 对T归纳证hZImpl与box换序 -/
theorem span97 (nameA2:PrNeZero6) (castSucc3:PrNeZero33) (L:GoodTower D η l) {k:ℕ} {c:Fin k → ℤ}
    {E:MSS → Fin (n+1) → ZMod (p^n)} {Δ:Type} {Z:MSS → Δ} {y:Fin k → W.M.F} (J:Fin n → W.M.F)
    (hJA: ∀ a, J a = toNNRealSubm2 η l • (L.G (n-a)).up n fun ω => E ω a.castSucc) (hparA:ResGeo.WinOK p η l)
    (hc:Function.Injective fun a => (c a:ZMod p)) (hE:LocU E) (hEZ:Indep E Z) (hy: ∀ v, StabFix Z (y v))
    (T:Finset (Fin n)):hZImpl p c (fun v => (APF.RMA.box (boxSum T J) (y v))) 0 = (APF.RMA.box ((k:ℝ≥0) • boxSum T J) (hZImpl p c y 0)) := by
  have hunif: ∀ b:Fin (n+1), LocU fun ω => E ω b := fun b => LocU.ackMem (E := fun α ω => E ω α) hE b
  have hJLeIsRing: ∀ a, IsPolar (J a) ∧ StabFix (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJA]; exact smMat51 L hparA (Nat.sub_le n a) (hunif _)
  have hind:MutuallyIndep fun a (ω:MSS) => E ω (Fin.castSucc a) :=
    (iffIndep.1 (LocU.reindexA (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc':Function.Injective fun a => ((c a:ℤ):AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [boxSum]
  | insert a T ha ih =>
    have hi:Indep (fun ω => E ω a.castSucc) (pairV (imEqLm E (T.image Fin.castSucc)) Z) :=
      indepGt3 hE hEZ (by simpa [Fin.castSucc_inj] using ha)
    have hT:StabFix (pairV (imEqLm E (T.image Fin.castSucc)) Z) (boxSum T J) := (smMatCl _).1.spanA fun b hb =>
      (hJLeIsRing b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy': ∀ v, StabFix (pairV (imEqLm E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH:StabFix (pairV (imEqLm E (T.image Fin.castSucc)) Z) (hZImpl p c y 0) := injCl hc' hy' 0
    rw [nameA2 hind (fun b => hJLeIsRing b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist3 hi (hJLeIsRing a).1 (hJLeIsRing a).2 hT (hy' v)).2.symm]
    rw [hJA a, castSucc3 L hparA (Nat.sub_le n a) hc (hunif _) hi (fun v => smMatGt hT (hy' v)) _ 0, ih, boxE,
      mul_smul, ← hJA a]
    exact (dist3 hi ((hJLeIsRing a).1.smul k) (smMat7 (hJLeIsRing a).2 k) (smMat7 hT k) hH).2
end PrNeZero47
open PrNeZero47 in
/-- 用2/t控制距离 -/
theorem hunifAckMem (nameA2:PrNeZero6) (castSucc3:PrNeZero33) (castSucc4:PrNeZero34):PrNeZero47 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i hparA ht hη hk hlk hc hE hEZ hy
  have hunif: ∀ b:Fin (n+1), LocU fun ω => E ω b := fun b => LocU.ackMem (E := fun α ω => E ω α) hE b
  have hinAux := i.isLt
  obtain ⟨O, hO⟩: ∃ O:Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a:ℕ) ≠ i+1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a:ℕ) ≠ i+1, fun a => by simp⟩
  have hsucc:i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast:i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ:i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂:Indep (fun ω => E ω i.castSucc)
      (pairV (fun ω => E ω i.succ) (pairV (imEqLm E (O.image Fin.castSucc)) Z)) :=
    (indepGt3 hE hEZ hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind:Indep (pairV (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (pairV (imEqLm E (O.image Fin.castSucc)) Z) := (h₁₂.elimA (indepGt3 hE hEZ hsucc)).1
  have hupAux:LocU (pairV (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    indepIff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩: ∃ x:ℤ → W.M.F, ∀ s, x s = (APF.RMA.box (toNNRealSubm2 η l • (L.G (n-(i+1)+1)).up n
      (isHomMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s)) (toNNRealSubm2 η l • (L.G (n-(i+1))).up n fun ω => E ω i.succ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJA⟩: ∃ J:Fin n → W.M.F, ∀ a, J a = toNNRealSubm2 η l • (L.G (n-a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hJLeIsRing: ∀ a, IsPolar (J a) ∧ StabFix (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJA]; exact smMat51 L hparA (Nat.sub_le n a) (hunif _)
  have hSmEqSpan:StabFix (pairV (imEqLm E (O.image Fin.castSucc)) Z) (boxSum O J) := (smMatCl _).1.spanA fun b hb =>
    (hJLeIsRing b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln: ∀ v:ℤ, (fun ω => smZMod26 E i v ω i) = isHomMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [smZMod26, isHomMap]
  have hSmMat2: ∀ v, StabFix (pairV (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((iffIndep (E := fun a ω => smZMod26 E i v ω a)).1 (zHom hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine smMatGt ((smMat51 L hparA (by omega) hS).2.mono fun ω ω' e => ?_)
      ((smMat51 L hparA (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [isHomMap, pairV, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit: ∀ v:ℤ, IsPolar (x v) ∧ univA L n (smZMod26 E i v) = (APF.RMA.box (x v) (boxSum O J)) := fun v => by
    obtain ⟨hS, isInt185⟩ := (iffIndep (E := fun a ω => smZMod26 E i v ω a)).1 (zHom hE i v)
    obtain ⟨castAddNatAdd, hJvAux⟩: ∃ castAddNatAdd:Fin n → W.M.F, castAddNatAdd = fun a:Fin n => toNNRealSubm2 η l • (L.G (n-a)).up n fun ω => smZMod26 E i v ω a :=
      ⟨_, rfl⟩
    have hm: ∀ a, IsPolar (castAddNatAdd a) ∧ StabFix (fun ω => smZMod26 E i v ω a) (castAddNatAdd a) := fun a => by
      rw [hJvAux]; exact smMat51 L hparA (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, span19, hmem, hN⟩ := matCondMem isInt185 hm
    have hSrNeVal:univA L n (smZMod26 E i v) = boxSum Finset.univ castAddNatAdd := by rw [hJvAux]; rfl
    have hon:castAddNatAdd i = toNNRealSubm2 η l • (L.G (n-(i+1)+1)).up n
        (isHomMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [hJvAux]; dsimp only
      rw [hln, show n-(↑i+1)+1 = n - ↑i by omega]
    have hO':boxSum O castAddNatAdd = boxSum O J := by
      simp only [boxSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [hJvAux, hJA]
      simp [smZMod26, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [hSrNeVal, nameA2 isInt185 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i+1) n with h | h
    · have hi':(⟨i+1, h⟩:Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hrestA:(Finset.univ.erase i).erase ⟨i+1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have mat954:castAddNatAdd ⟨i+1, h⟩ = toNNRealSubm2 η l • (L.G (n-(i+1))).up n fun ω => E ω i.succ := by
        rw [hJvAux]
        simp only [smZMod26, show (⟨i+1, h⟩:Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv:x v = (APF.RMA.box (castAddNatAdd i) (castAddNatAdd ⟨i+1, h⟩)) := by rw [hx, hon, mat954]
      refine ⟨hxv ▸ hN _ (span19.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [nameA2 isInt185 hm hi', ← SmulInfixl.elimA span19 (hmem i) (hmem _)
        (BoxSum.spanA ⟨span19.zero, span19.smul, span19.box⟩ fun a _ => hmem a), hrestA, hO', hxv]
    · have hrestA:Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv:x v = castAddNatAdd i := by
        rw [hx, ← hon, show n-(↑i+1) = 0 by omega, L.zero]
        simp only [PPF.up, RMA.valEqZero10, boxEqTop]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [hrestA, hO', hxv]⟩
  have hkeyAux: ∀ (v:ℤ) (w:W.M.F), StabFix Z w → (APF.RMA.box (univA L n (smZMod26 E i v)) w) = (APF.RMA.box (x v) (APF.RMA.box (boxSum O J) w)) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist3 hind (hsplit v).1 (hSmMat2 v) hSmEqSpan (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc':Function.Injective fun a => ((c a:ℤ):AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH:StabFix Z (hZImpl p c y 0) := injCl hc' hy 0
  have hyZ: ∀ v, StabFix (pairV (imEqLm E (O.image Fin.castSucc)) Z) (APF.RMA.box (boxSum O J) (y v)) := fun v =>
    smMatGt hSmEqSpan ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have pair27 := castSucc4 L hparA (by omega) hk hc hupAux hind hyZ hx 0
  have hk0Aux:(k:ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => (APF.RMA.box (univA L n (smZMod26 E i (c v))) (y v))) = fun v => (APF.RMA.box (x (c v)) (APF.RMA.box (boxSum O J) (y v))) from
      funext fun v => hkeyAux _ _ (hy v), pair27.1, span97 nameA2 castSucc3 L J hJA hparA hc hE hEZ hy O,
    hkeyAux 0 _ (smMat7 hH _), boxE, boxE, smul_smul, inv_mul_cancel₀ hk0Aux, one_smul]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k:ℝ≥0)⁻¹ • (k:ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ hk0Aux, one_smul], dist_smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hValueEqZero_15:(0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have algMap172:η*t^2 ≤ 1 := by
    calc η*t^2 ≤ t⁻¹^2*t^2 := by gcongr
      _ = 1 := by field_simp
  have hsq:dist (hZImpl p c (fun v => x (c v)) 0) ((k:ℝ≥0) • x 0)^2*t^2 ≤ (2*k)^2 := by
    rw [pair27.2, hiEnd, lo]
    have hPowEqPowLePowLeft_18:(l:ℝ)^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l:ℝ)*(1+η/2))^2-((l:ℝ)*(1-η/4))^2)*t^2 =
          ((l:ℝ)^2*(η*t^2))*(3/2+3*η/16) := by ring
      _ ≤ ((l:ℝ)^2*1)*2 := mul_le_mul (mul_le_mul_of_nonneg_left algMap172 (sq_nonneg _))
          (by linarith [hparA.eta_lt]) (by linarith [hparA.eta_pos]) (by positivity)
      _ ≤ (2*k)^2 := by nlinarith
  have hdd:dist (hZImpl p c (fun v => x (c v)) 0) ((k:ℝ≥0) • x 0) ≤ 2*k/t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := hZImpl p c (fun v => x (c v)) 0) (y := (k:ℝ≥0) • x 0)]
  calc (k:ℝ)⁻¹*dist (hZImpl p c (fun v => x (c v)) 0) ((k:ℝ≥0) • x 0) ≤ (k:ℝ)⁻¹*(2*k/t) :=
        mul_le_mul_of_nonneg_left hdd (by positivity)
    _ = 2/t := by field_simp
end Arithmetic.E.DnsEstimates
end
end

/- P.M43721 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n j Q:ℕ} [NeZero Q] {J m e:ℝ}
  {X:MSS → ZMod Q} {a:W.M.F} {y:PPF W j}
/-- 改写得m/Q≤J⁻¹^5 -/
private theorem powBd384 (hJA:0 < J) (hQ:m*J^5 ≤ Q):m/Q ≤ J⁻¹^5 := by
  have hAevalGtElim:(0:ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hAevalGtElim, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ
/-- 推出J⁻¹^5+J⁻¹^5≤J⁻¹^4/2 -/
private theorem powBd513 (hJA:16 ≤ J):J⁻¹^5+J⁻¹^5 ≤ J⁻¹^4/2 := by
  have h0:0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1:J⁻¹ ≤ 1/16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have:J⁻¹^5 = J⁻¹^4*J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]
omit [Fact p.Prime] in
/-- 选取函数E满足Indep -/
private theorem zLePow7 {Δ:Type} {Z:MSS → Δ} (hX:LocU X) (hi:Indep X Z) (hJA:1 ≤ J)
    (hm:(p:ℝ)^n ≤ m) (hQ:m*J^5 ≤ Q) :
    ∃ E:MSS → ZMod (p^n), LocU E ∧ Indep E Z ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^5 := by
  have hpn:(p:ℝ)^n*J^5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ:p^n ≤ Q := by
    have:(p:ℝ)^n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJA)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hEi, hpr⟩ := AbsLeEqCard.sgEqApp (m := p^n) hpQ hX hi
  refine ⟨E, hE, hEi, le_trans (le_of_eq (ENNIsDns.propextSmEq fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [sm2, lieLeNorm]
  · push_cast
    exact powBd384 (by linarith) hpn
/-- 选取g满足LocSm2 -/
private theorem zLeDist {Γ:Type} {T:MSS → Γ} {S:Γ → ℤ} (hX:LocU X) (hT:Indep T X)
    (hS: ∀ ω, |(S (T ω):ℝ)| ≤ m) (hjn:j ≤ n) (hJA:16 ≤ J) (hm:(p:ℝ)^n ≤ m) (hQ:m*J^5 ≤ Q)
    (hy:Eqv y)
    (opTgt: ∀ E:MSS → ZMod (p^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^4/2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, LocSm2 X id J T S g ∧ ∃ E:MSS → ZMod (p^n), LocU E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => lowDigits p j (E ω)+((S (T ω):ℤ):ZMod (p^j))) ≤ e := by
  have hNormLeT := hT.symm
  obtain ⟨g, hSmSF2, hgT⟩ := add34 (f := fun ω => ((S (T ω):ℤ):ZMod Q)) hX hNormLeT
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, dist12, hWrap_2, hSmEqBy2⟩ := zLePow7 hX hNormLeT (by linarith) hm hQ
  have isCM4:J⁻¹^5 ≤ J⁻¹^4/2 := by
    have := powBd513 hJA
    have:0 ≤ J⁻¹^5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hIndepEqLoc:Indep (moveVar g E₀) T := hgT ▸ hWrap_2.locA g
  obtain ⟨hCoeffMemBd, hIndepGtZMod_2⟩ := ENNIsDns.indepGt6 (f := fun ω => ((S (T ω):ℤ):ZMod (p^n))) (dist12.locA g) hIndepEqLoc
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hgT, ?_⟩, _, hCoeffMemBd, hIndepGtZMod_2, opTgt _ hCoeffMemBd ?_, ?_⟩
  · rw [ENNIsDns.valEqZero28 fun ω h => h (congrFun hSmSF2 ω)]
    positivity
  · have hloc:Loc fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X) ω :=
      AbsLeEqCard.locGt dist12.1 (hX.1.rootConjecture fun ω ω' h => by simp [sm2, lieLeNorm, h]) fun u v => u ≠ v
    have exMatFull := locE2 g hloc
    have wrap := smLePow (V := fun ω => S (T ω)) hX
      (ENNIsDns.indep2 hNormLeT fun ω ω' h => by simp only [h]) hS
    refine (ENNIsDns.addBd5 (exMatFull.trans_le hSmEqBy2)
      (wrap.trans (powBd384 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (powBd513 hJA)
    simp only [not_not, moveVar, Function.comp_apply] at h₁ h₂ ⊢
    have hx:X (g.1.symm ω) = X ω+((S (T ω):ℤ):ZMod Q) := congrFun hSmSF2 ω
    simp only [sm2, lieLeNorm] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω+((S (T ω):ℤ):ZMod Q)).val:ℕ):ℤ) = ((X ω).val:ℤ)+S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := opTgt E₀ dist12 (hSmEqBy2.trans isCM4)
    have hred:(fun ω => lowDigits p j ((fun ω => moveVar g E₀ ω-((S (T ω):ℤ):ZMod (p^n))) ω) +
        ((S (T ω):ℤ):ZMod (p^j))) = moveVar g (lowDigits p j ∘ E₀) := funext fun ω => by
      simp only [polyEqMod hjn, map_sub, map_intCast, sub_add_cancel, moveVar, Function.comp_apply]
    rw [hred, ← hy g _ (dist12.comp (polyMod hjn)), dist_smul]
    exact h₀
/-- 构造PderivGt所需见证 -/
private theorem insertName (ρ:ℝ≥0) (hX:LocU X) (hjn:j ≤ n) (hJA:16 ≤ J) (hm:(p:ℝ)^n ≤ m)
    (hQ:m*J^5 ≤ Q) (hy:Eqv y)
    (opTgt: ∀ E:MSS → ZMod (p^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^4/2 →
      dist a (y.up n E) ≤ e) :
    PderivGt X id (ρ • a) j m J (2*ρ*e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zLeDist hX hT (fun ω => (hS ω).1) hjn hJA hm hQ hy opTgt
  refine ⟨g, hg, ?_⟩
  have zero:(fun ω => lowDigits p j (E ω)+((S (T ω):ℤ):ZMod (p^j))) = lowDigits p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [sClassGe W g ρ a, dist_smul_eq_mul]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ:ℝ)*dist (g • a) a ≤ ρ*(e+e) := by gcongr
    _ = 2*ρ*e := by ring
/-- 构造SmIndepH所需见证 -/
private theorem addGt45 (ρ:ℝ≥0) (hX:LocU X) (hjn:j ≤ n) (hJA:16 ≤ J) (hm:(p:ℝ)^n ≤ m)
    (hQ:m*J^5 ≤ Q) (hy:Eqv y)
    (opTgt: ∀ E:MSS → ZMod (p^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^4/2 →
      dist a (y.up n E) ≤ e) {q:PPF W j} {b:ℝ} (hq:DistSm b y q) :
    SmIndepH X id (ρ • a) (fun E => ρ • q E) m J (ρ*(b+2*e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hEi, h₁, h₂⟩ := zLeDist hX hT hS hjn hJA hm hQ hy opTgt
  refine ⟨g, hg, ?_⟩
  have hind:Indep (lowDigits p j ∘ E) (sm2 (p^j) (S ∘ T)) :=
    ENNIsDns.indep3 (ENNIsDns.indep2 hEi fun ω ω' h => by simp [sm2, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (ENNIsDns.finLI (hE.comp (polyMod hjn)) hB hind)
  rw [sClassGe W g ρ a, ← boxE, ← boxE, dist_smul_eq_mul]
  gcongr
  set B := sm2 (p^j) (S ∘ T)
  calc dist (APF.RMA.box (g • a) (q B)) (APF.RMA.box a (q B))
      ≤ dist (APF.RMA.box (g • a) (q B)) (APF.RMA.box (y (fun ω => (lowDigits p j ∘ E) ω+B ω)) (q B)) +
        dist (APF.RMA.box (y (fun ω => (lowDigits p j ∘ E) ω+B ω)) (q B)) (APF.RMA.box (y (lowDigits p j ∘ E)) (q B)) +
        dist (APF.RMA.box (y (lowDigits p j ∘ E)) (q B)) (APF.RMA.box a (q B)) := dist_triangle4 _ _ _ _
    _ ≤ e+b+e :=
        (add_le_add) (add_le_add ((distBd17 _ _ _).trans h₂) hle)
          ((distBd17 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b+2*e := by ring
/-- 用inv_anti₀推出idealMvP2 -/
private theorem insertGtMul (res21:SmIndep2) [W.IsDense] {l θ R ρ:ℝ≥0} {t:ℝ} (hN:NumHt p n l θ R t J)
    (hX:LocU X) (hjn:j ≤ n) (hJA:16 ≤ J) (hm:(p:ℝ)^n ≤ m) (hQ:m*J^5 ≤ Q)
    (opTgt: ∀ E:MSS → ZMod (p^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^4/2 →
      dist a (y.up n E) ≤ e) {r:PPF W j} {c:ℝ} (hr:Eqv r) (hGt_12:Le r fun E => l • entF W E)
    (hc:DistSm c r fun E => ρ • y E):idealMvP2 X id (ρ • a) r (c+2*ρ*e+1) := by
  intro E hE hEX
  obtain ⟨E₁, hCoeffMemBd, -, hWrap_3⟩ := zLePow7 hX hEX.symm (by linarith) hm hQ
  obtain ⟨h, hAdd31, hind⟩ := res21 (T := X) (Z := E) (E := E₁) hEX.symm hCoeffMemBd.1
  set E₀ := moveVar h E₁ with loc72
  have dist12:LocU E₀ := hCoeffMemBd.locA h
  have hSmEqBy2:eventProb (fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X) ω) ≤ J⁻¹^5 := by
    have hloc:Loc fun ω => E₁ ω ≠ sm2 _ (lieLeNorm X) ω :=
      AbsLeEqCard.locGt hCoeffMemBd.1 (hX.1.rootConjecture fun ω ω' h => by simp [sm2, lieLeNorm, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((locE2 h hloc).trans_le hWrap_3)
    refine ENNIsDns.propextSmEq fun ω => ?_
    have hx:X (h.1.symm ω) = X ω := congrFun hAdd31 ω
    simp only [loc72, moveVar, Function.comp_apply, sm2, lieLeNorm, hx]
  have isCM4:J⁻¹^5 ≤ J⁻¹^4/2 := by
    have := powBd513 hJA
    have:0 ≤ J⁻¹^5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := lowDigits p j ∘ E₀
  have hD:LocU D := dist12.comp (polyMod hjn)
  have hEi:Indep E (pairV E₀ X) := hind.symm
  have hSumSupp := ENNIsDns.shift (f := fun ω => (((id (X ω)).val:ZMod (p^j)))) hE hEi
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have boundedDegree_140 := ENNIsDns.shift (f := D) hE hEi fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have pair27:LocU (pairV E D) :=
    ENNIsDns.finLI hE hD (ENNIsDns.indep2 hEi fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ:(2:ℝ)*J⁻¹^3 ≤ 1/2 := by
    have h1:J⁻¹ ≤ 1/16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
    have h0:0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have diffExp:Real.log (Fintype.card (ZMod (p^j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp:0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨hNormLeX, -, hJt⟩ := hN.existsNeZeroInjective
    calc (j:ℝ)*Real.log p ≤ n*Real.log p := by gcongr
      _ ≤ J := hNormLeX.trans hJt
  have hCardEqBy:BinLog (ZMod (p^j)) (2*J⁻¹^3)
      (4 * √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)) := by
    refine ⟨hτ, ?_⟩
    have:0 ≤ 2*J⁻¹^3 := by positivity
    gcongr
  have hagreeA:eventProb (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))) ≠ E ω+D ω) ≤ 2*J⁻¹^3 := by
    have pt: ∀ ω, E ω+(((id (X ω)).val:ZMod (p^j))) ≠ E ω+D ω → E₀ ω ≠ sm2 _ (lieLeNorm X) ω := by
      intro ω hNeA heq
      refine hNeA ?_
      simp only [D, Function.comp_apply, heq, sm2, lieLeNorm, polyEqMod hjn, map_intCast, id]
      push_cast
      rfl
    refine (ENNIsDns.mesSmLe pt).trans (hSmEqBy2.trans ?_)
    · have h1:J⁻¹ ≤ 1/16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
      have h0:0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have:J⁻¹^5 = J⁻¹^3*(J⁻¹*J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hCardEqBy.distLeMul2 hr hGt_12 hSumSupp.1 boundedDegree_140.1 hagreeA
  have hl:(l:ℝ)*(4 * √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)) ≤ 1 := by
    have := hN.binBd
    have:0 ≤ (l:ℝ) * √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J) := by positivity
    nlinarith
  have ha:dist (ρ • a) (ρ • y D) ≤ ρ*e := by
    rw [dist_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (opTgt E₀ dist12 (hSmEqBy2.trans isCM4)) ρ.2
  have hComputableGt := hc E D pair27
  calc dist (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • a)) (APF.RMA.box (r E) (ρ • a))
      ≤ dist (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • a))
          (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • y D)) +
        dist (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • y D))
          (APF.RMA.box (r (fun ω => E ω+D ω)) (ρ • y D)) +
        dist (APF.RMA.box (r (fun ω => E ω+D ω)) (ρ • y D)) (APF.RMA.box (r E) (ρ • y D)) +
        dist (APF.RMA.box (r E) (ρ • y D)) (APF.RMA.box (r E) (ρ • a)) := by
        linarith [dist_triangle4 (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • a))
          (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • y D))
          (APF.RMA.box (r (fun ω => E ω+D ω)) (ρ • y D)) (APF.RMA.box (r E) (ρ • y D)),
          dist_triangle (APF.RMA.box (r (fun ω => E ω+(((id (X ω)).val:ZMod (p^j))))) (ρ • a)) (APF.RMA.box (r E) (ρ • y D))
            (APF.RMA.box (r E) (ρ • a))]
    _ ≤ ρ*e+1+c+ρ*e :=
        (add_le_add) (add_le_add (add_le_add ((distBd18 _ _ _).trans ha)
          ((distBd17 _ _ _).trans (hF.trans hl))) hComputableGt)
          ((distBd18 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c+2*ρ*e+1 := by ring
/-- 构造SmIndepH所需见证 -/
theorem valSz (res21:SmIndep2):PrNeZero23 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn wrap2 hy hpmAux opTgt
  have hJA:16 ≤ J := by obtain ⟨-, h4, hJA⟩ := hN.existsNeZeroInjective; nlinarith
  have hX:LocU X := wrap2.valE2
  obtain ⟨-, hQ, -⟩ := wrap2.size
  exact ⟨insertName ρ hX hjn hJA hpmAux hQ hy opTgt, fun r c hr hGt_12 hc => insertGtMul res21 hN hX hjn hJA hpmAux hQ opTgt hr hGt_12 hc,
    fun q b hq => addGt45 ρ hX hjn hJA hpmAux hQ hy opTgt hq⟩
end Arithmetic.E.DnsEstimates
end
end

/- P.M48471 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero19
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {D:DigMod W} {η:ℝ} {l:ℝ≥0} {n:ℕ}
/-- 验证数乘满足CtrEqv -/
theorem zGtSub (h:ResGeo.WinOK p η l) (L:GoodTower D η l) (i:Fin n) :
    CtrEqv (fun A:MSS → ZMod (p^n) => toNNRealSubm2 η l • (L.G (n-i)).up n A) ∧
      Le (fun A:MSS → ZMod (p^n) => toNNRealSubm2 η l • (L.G (n-i)).up n A) fun A => toNNRealSubm2 η l • entF W A := by
  obtain ⟨eqvRefl, -, le, -⟩ := IsGoodRule.matGtBase h (L.good (n-i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, eqvRefl.eqv g E hE], fun E hE => (eqvRefl.isCentered E hE).smul _⟩, le.smul _⟩
/-- 改写得Eqv (univA L n) -/
theorem eqvUniv (h:ResGeo.WinOK p η l) (L:GoodTower D η l):Eqv (univA L n) := fun g E hE => by
  rw [univA, univA, span2]
  exact spanE fun i _ => (zGtSub h L i).1.eqv g _ (((iffIndep (E := fun i ω => E ω i)).1 hE).1 i)
/-- 验证数乘满足Le -/
theorem univBd3 (h:ResGeo.WinOK p η l) (L:GoodTower D η l):Le (univA L n) fun E => toNNRealSubm2 η l • entF W E :=
    fun E E' hE => by
  have mvPLeCard:LocU fun ω (i:Fin n) => (E ω i, E' ω i) :=
    ExpDep.smIndep hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨valE2, ind⟩ := (iffIndep (E := fun i ω => (E ω i, E' ω i))).1 mvPLeCard
  have one := fun i => indepIff.1 (valE2 i)
  have exMatFull := fun i => ENNIsDns.shift (one i).1 (one i).2.2 (ENNIsDns.smInjSm (fun ω => E' ω i))
  beta_reduce
  rw [span18 (W := W) (e := fun i ω => E' ω i) (indepIff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split: ∀ A:MSS → Fin n → ZMod (p^n), (∀ i, LocU (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      DetBy (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      (APF.RMA.box (univA L n A) (toNNRealSubm2 η l • boxSum Finset.univ (fun i => entF W fun ω => E' ω i))) =
        boxSum Finset.univ fun i:Fin n => (APF.RMA.box (toNNRealSubm2 η l • (L.G (n-i)).up n (fun ω => A ω i)) (toNNRealSubm2 η l • entF W fun ω => E' ω i)) :=
    fun A hA => by
    have hx := fun i => (zGtSub h L i).1.eqv.evalEqU (hA i).1
    have hV := fun i => smMat3 (W := W) (one i).2.1.1
    refine span41 ind (fun i => ⟨(zGtSub h L i).1.isCentered _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨matH (one i).2.1.1, (hV i).mono (ENNIsDns.smInj2 _ _)⟩) (fun i => ?_) _
    exact (polyIffMat (hA i).2.1 ((zGtSub h L i).1.isCentered _ (hA i).1) (hx i) (hV i)).2 (matH (one i).2.1.1)
  rw [split (fun ω => E ω+E' ω) fun i => ⟨(exMatFull i).1, (exMatFull i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, ENNIsDns.smInj _ _⟩]
  exact spanE fun i _ => add10 (zGtSub h L i).1.eqv (zGtSub h L i).2 (one i).1 (one i).2.2 id
end PrNeZero19
/-- 用add10推出HermiteH -/
theorem namesSz:PrNeZero19 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names:DetBy (fun ω (i:Fin n) => ch.X i ω) (smSz I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i):ℕ):ZMod (q i)) = ((ω' (ch.name i):ℕ):ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact add10 (PrNeZero19.eqvUniv h L) (PrNeZero19.univBd3 h L) hE (hind.mono (ENNIsDns.smInjSm E) names)
    fun z i => (((z i).val:ℤ):ZMod (p^n))
end Arithmetic.E.DnsEstimates
end
end
