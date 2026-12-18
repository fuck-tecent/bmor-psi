import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates

/-! 构造模素数向量空间上的群作用，并估计滤过迭代过程中的距离。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M74226 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable (p:ℕ) [Fact p.Prime]
/-- 取FpSpace为ℕ→₀ ZMod p -/
abbrev FpSpace := ℕ →₀ ZMod p
/-- 由Module.Dual构造FpDual -/
abbrev FpDual := Module.Dual (ZMod p) (FpSpace p)
/-- 取e为Finsupp.single n 1 -/
def e (n:ℕ):FpSpace p := Finsupp.single n 1
/-- 取coordFn为Finsupp.lapply n -/
def coordFn (n:ℕ):FpDual p := Finsupp.lapply n
/-- 化简证最终有(g*h) (e p n)=e p n -/
theorem mul551 {g h:FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg: ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh: ∀ᶠ n in atTop, h (e p n) = e p n): ∀ᶠ n in atTop, (g*h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [mul_apply_eq_comp, h₁, h₂]
/-- 核验模型公理中的¹ -/
theorem atTop23 {g:FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg: ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
/-- 由carrier构造evGL -/
def evGL:Subgroup (FpSpace p ≃ₗ[ZMod p] FpSpace p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := mul551 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := atTop23 p
/-- 要求模型公理中传递φ条件 -/
def NZFS (φ:FpDual p):Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
/-- 用复合定义toLinOnePt -/
abbrev toLinOnePt (g:evGL p) (φ:FpDual p):FpDual p := φ ∘ₗ g.1.symm.toLinearMap
/-- 逐分支定义ptVec -/
def ptVec:OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 1
  | (s:ZMod p) => e p 0+s • e p 1
/-- 逐分支定义ptCovec -/
def ptCovec:OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFn p 0
  | (s:ZMod p) => s • coordFn p 0-coordFn p 1
/-- 模型公理中有f=g -/
private theorem fEqG22 {M:Type*} [AddCommGroup M] [Module (ZMod p) M] {f g:FpSpace p →ₗ[ZMod p] M}
    (h: ∀ n, f (e p n) = g (e p n)):f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)
/-- 用外延性得g=h -/
private theorem evGL.fEqG22 {g h:evGL p} (H: ∀ n, g.1 (e p n) = h.1 (e p n)):g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (APF.ResGeo.fEqG22 H))
/-- 按定义得coordFn p n v=v n -/
private theorem finModEq (n:ℕ) (v:FpSpace p):coordFn p n v = v n := rfl
/-- 按定义求toLinOnePt的值 -/
private theorem evGeTopEq2 (g:evGL p) (φ:FpDual p) (v:FpSpace p):toLinOnePt g φ v = φ (g.1.symm v) := rfl
/-- 用量化式刻画toLinOnePt -/
private theorem iffSymmApply {g:evGL p} {φ ψ:FpDual p}:toLinOnePt g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [evGeTopEq2, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [evGeTopEq2, ← h, LinearEquiv.apply_symm_apply]
/-- 推出toLinOnePt g φ=ψ -/
private theorem linFunEq7 {g:evGL p} {φ ψ:FpDual p} (h: ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    toLinOnePt g φ = ψ :=
  iffSymmApply.2 (LinearMap.congr_fun (fEqG22 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))
/-- 按定义核对toLinOnePt的等式 -/
private theorem mul586 (g h:evGL p) (φ:FpDual p):toLinOnePt (g*h) φ = toLinOnePt g (toLinOnePt h φ) := rfl
/-- 最终有v n=0 -/
private theorem valEqZero426 (v:FpSpace p): ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn
/-- 模型公理中e p n非零 -/
theorem valNeZero3 (n:ℕ):e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
/-- 化简求coordFn的值 -/
@[simp] theorem finsuppLapplyE2 (i j:ℕ):coordFn p i (e p j) = if i = j then 1 else 0 := by
  simp [coordFn, e, Finsupp.single_apply, eq_comm]
/-- 化简得NZFS p (coordFn p n) -/
theorem evMono (n:ℕ):NZFS p (coordFn p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
/-- 改写得NZFS p (toLinOnePt g φ) -/
theorem NZFS.toLinOnePt {φ:FpDual p} (h:NZFS p φ) (g:evGL p):NZFS p (toLinOnePt g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (iffSymmApply.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, atTop23 p g.2] with n h₁ h₂
  rw [evGeTopEq2, show g.1.symm (e p n) = e p n from h₂, h₁]
/-- 改写得NZFS p (c•φ) -/
theorem NZFS.smul {φ:FpDual p} (h:NZFS p φ) {c:ZMod p} (hc:c ≠ 0):NZFS p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, smul_zero]
/-- 用和定义zMod161 -/
private def zMod161:(Fin 2 → ZMod p) →ₗ[ZMod p] FpSpace p :=
  (LinearMap.proj 1).smulRight (e p 0)+(LinearMap.proj 0).smulRight (e p 1)
/-- 逐坐标组装线性映射 -/
private def zMod188:FpSpace p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordFn p 1, coordFn p 0]
/-- 按定义，将zMod161化为和 -/
private theorem zEqAdd14 (x:Fin 2 → ZMod p):zMod161 x = x 1 • e p 0+x 0 • e p 1 := rfl
/-- 用外延性得zMod188 (zMod161 x)=x -/
private theorem zModEqX6 (x:Fin 2 → ZMod p):zMod188 (zMod161 x) = x := by
  ext i
  fin_cases i <;> simp [zMod188, zEqAdd14]
/-- 用外延性得zMod188 (e p n)=0 -/
private theorem zEqZero12 {n:ℕ} (hn:2 ≤ n):zMod188 (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [zMod188] <;> omega
/-- 化简得coordFn p n (zMod161 x)=0 -/
private theorem finsuppLapplyEqZero2 {n:ℕ} (hn:2 ≤ n) (x:Fin 2 → ZMod p):coordFn p n (zMod161 x) = 0 := by
  have h₀:n ≠ 0 := by omega
  have h₁:n ≠ 1 := by omega
  simp [zEqAdd14, h₀, h₁]
/-- 推出ptVec s=zMod161 (GenJac2.rep s) -/
private theorem rep8 (s:OnePoint (ZMod p)):ptVec s = zMod161 (GenJac2.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [zEqAdd14]
  · rename_i s
    change e p 0+s • e p 1 = _
    simp [zEqAdd14]
/-- 把ptCovec s v化为GenJac2.dim4 -/
private theorem dim23 (s:OnePoint (ZMod p)) (v:FpSpace p) :
    ptCovec s v = GenJac2.dim4 (GenJac2.rep s) (zMod188 v) := by
  induction s using OnePoint.rec
  · change coordFn p 0 v = _
    simp [zMod188, GenJac2.dim4]
  · rename_i s
    change (s • coordFn p 0-coordFn p 1) v = _
    simp [zMod188, GenJac2.dim4]
/-- 改写证ptCovec为零的判据 -/
private theorem iffRep {s t:OnePoint (ZMod p)}:ptCovec s (ptVec t) = 0 ↔ s = t := by
  rw [dim23, rep8, zModEqX6, GenJac2.dimIff]
/-- 对s归纳得∃t,t≠s -/
private theorem tNeS (s:OnePoint (ZMod p)): ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩
/-- 改写证ptVec s非零 -/
theorem valNeZero5 (s:OnePoint (ZMod p)):ptVec s ≠ 0 := by
  obtain ⟨t, ht⟩ := tNeS s
  exact fun h => ht (iffRep.1 (by rw [h, map_zero]))
/-- 化简得NZFS p (ptCovec s) -/
theorem linZeroApply (s:OnePoint (ZMod p)):NZFS p (ptCovec s) := by
  obtain ⟨t, ht⟩ := tNeS s
  refine ⟨fun h => ht (iffRep.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [dim23, zEqZero12 hn, GenJac2.dim4]
/-- 推出ptCovec s (ptVec t)=0↔s=t -/
theorem iffTop {s t:OnePoint (ZMod p)}:ptCovec s (ptVec t) = 0 ↔ s = t := iffRep
/-- 整数运算核对toLinOnePt条件 -/
theorem evGL.finsuppLapplyE4 (g:evGL p): ∀ᶠ n in atTop, toLinOnePt g (coordFn p n) = coordFn p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp: ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => valEqZero426 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNBd4
  refine linFunEq7 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [finModEq, hn i (Finset.mem_range.2 hi), finsuppLapplyE2, ite_eq_right (by omega)]
  · rw [hN i hi]
/-- 使g.1 (v i)与w i相等 -/
private theorem evGL.xE55 {n:ℕ} (v w:Fin n → FpSpace p) (φ ψ:Fin n → FpDual p)
    (hφ: ∀ i, NZFS p (φ i)) (hψ: ∀ i, NZFS p (ψ i))
    (incA: ∀ i j, φ i (v j) = if i = j then 1 else 0) (inc3: ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw: ∀ i j, φ i (w j) = 0) (incA2: ∀ i j, ψ i (v j) = 0) :
    ∃ g:evGL p, ∀ i, g.1 (v i) = w i ∧ APF.ResGeo.toLinOnePt g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := GenJac2.xE55 v w φ ψ incA inc3 hφw incA2
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2
/-- 使g.1 (e p i)与v i相等 -/
theorem evGL.derE {n:ℕ} (v:Fin n → FpSpace p) (φ:Fin n → FpDual p) (hφ: ∀ i, NZFS p (φ i))
    (h: ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g:evGL p, ∀ i:Fin n, g.1 (e p i) = v i ∧ toLinOnePt g (coordFn p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => valEqZero426 (v i))).and (eventually_ge_atTop n))
  have hnN:n ≤ N := (hN N le_rfl).2
  have hfarAux: ∀ i j:Fin n, coordFn p (N+i) (e p (N+j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := evGL.xE55 (fun i:Fin n => e p i) (fun i => e p (N+i))
    (fun i => coordFn p i) (fun i => coordFn p (N+i)) (fun i => evMono _) (fun i => evMono _)
    (fun i j => by simp [Fin.ext_iff]) hfarAux
    (fun i j => by rw [finsuppLapplyE2, ite_eq_right (by omega)]) (fun i j => by rw [finsuppLapplyE2, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := evGL.xE55 (fun i:Fin n => e p (N+i)) v (fun i => coordFn p (N+i)) φ
    (fun i => evMono _) hφ hfarAux h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂*g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [mul586, (hg₁ i).2, (hg₂ i).2]
/-- 逐项证使ψ (e p n)与0相等 -/
private theorem tendsto3 (φ:FpDual p) (N:ℕ): ∃ ψ:FpDual p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v:FpSpace p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v hvAux => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ:φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := fEqG22 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (hvAux n h)), ← hφ]
/-- 选取函数φ满足NZFS -/
theorem ringEqSm {n:ℕ} (v:Fin n → FpSpace p) (hvAux:LinearIndependent (ZMod p) v) :
    ∃ φ:Fin n → FpDual p, (∀ i, NZFS p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := GenJac2.mvPNeEval3 v hvAux
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => valEqZero426 (v i))
  choose ψ hfin hψ using fun i => tendsto3 (φ i) N
  have hSpanGtWithLp: ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using hSpanGtWithLp i i, hfin i⟩, hSpanGtWithLp⟩
/-- 选取v实现φ i (v j)等式 -/
theorem exSgOnePt {n:ℕ} (φ:Fin n → FpDual p) (hφ:LinearIndependent (ZMod p) φ) :
    ∃ v:Fin n → FpSpace p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := GenJac2.exHsurjMap φ hφ
/-- 选取g满足π -/
theorem evGL.finsuppLapply6 {s t u s' t' u':OnePoint (ZMod p)} (h₁:s ≠ t) (h₂:s ≠ u) (h₃:t ≠ u)
    (h₁':s' ≠ t') (h₂':s' ≠ u') (h₃':t' ≠ u') :
    ∃ (g:evGL p) (γ:Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π:Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ toLinOnePt g (coordFn p n) = coordFn p n) ∧
      ∀ c, (∃ r:ZMod p, r ≠ 0 ∧ g.1 (ptVec c) = r • ptVec (π c)) ∧
        ∃ r:ZMod p, r ≠ 0 ∧ toLinOnePt g (ptCovec c) = r • ptCovec (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := GenJac2.addEqCoprime h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := GenJac2.incE (zModEqX6 (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA: ∀ v, ρ A v = v+zMod161 (γ.val.mulVec (zMod188 v)-zMod188 v) := hρ A
  have hfix: ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, zEqZero12 hn]
  have hpr: ∀ v, zMod188 (ρ A v) = γ.val.mulVec (zMod188 v) := fun v => by
    rw [hA, map_add, zModEqX6, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, iffSymmApply.2 fun v => ?_⟩, fun c => ?_⟩
  · change coordFn p n (ρ A v) = _
    rw [hA, map_add, finsuppLapplyEqZero2 hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := GenJac2.rNeRep γ c
  have hdetAux:γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r/γ.val.det, div_ne_zero hr hdetAux, iffSymmApply.2 fun v => ?_⟩
  · change ρ A (ptVec c) = r • ptVec (γ • c)
    rw [hA, rep8, rep8, zModEqX6, map_sub, add_sub_cancel, hγ, map_smul]
  · change (r/γ.val.det)*ptCovec (γ • c) (ρ A v) = _
    have := GenJac2.dimEqDet γ.val (GenJac2.rep c) (zMod188 v)
    rw [hγ, GenJac2.dim9] at this
    rw [dim23, dim23, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hdetAux]
/-- 化简证domLCongr属于evGL p -/
theorem finsuppCongr3 (σ:Equiv.Perm ℕ) (h: ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ evGL p := by
  filter_upwards [h] with n hn
  simp [e, hn]
/-- 组合evGL数据得到sgZMod18 -/
def sgZMod18 (σ:Equiv.Perm ℕ) (h: ∀ᶠ n in atTop, σ n = n):evGL p := ⟨_, finsuppCongr3 σ h⟩
/-- 最终有Equiv.swap i j n=n -/
theorem equivEqN (i j:ℕ): ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
/-- 由sgZMod18构造sgZMod5 -/
def sgZMod5 (p:ℕ) [Fact p.Prime] (i j:ℕ):evGL p := sgZMod18 (Equiv.swap i j) (equivEqN i j)
/-- 核对sgZMod18与e p (σ n)相等 -/
@[simp] theorem sgZMod9 (σ h n):(sgZMod18 (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [sgZMod18, e]
/-- 把toLinOnePt化为coordFn -/
@[simp] theorem sgZMod10 (σ h n):toLinOnePt (sgZMod18 (p := p) σ h) (coordFn p n) = coordFn p (σ n) :=
  linFunEq7 fun m => by simp
/-- 通过lmapDomain构造zMod14 -/
def zMod14 (ι:ℕ ↪ ℕ):FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lmapDomain _ _ ι
/-- 用复合定义finsuppDom -/
def finsuppDom (ι:ℕ ↪ ℕ) (φ:FpDual p):FpDual p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
/-- 以Nat.succ为首项构造succInj -/
def succInj:ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
/-- 按定义得succInj n=n+1 -/
@[simp] theorem add72 (n:ℕ):succInj n = n+1 := rfl
/-- 通过lcomapDomain构造zMod183 -/
private def zMod183 (ι:ℕ ↪ ℕ):FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lcomapDomain ι ι.injective
/-- 按定义得zMod183 ι v n=v (ι n) -/
private theorem zMod63 (ι:ℕ ↪ ℕ) (v:FpSpace p) (n:ℕ):zMod183 ι v n = v (ι n) := rfl
/-- 逐点得zMod183 ι (zMod14 ι v)=v -/
private theorem lamEqT (ι:ℕ ↪ ℕ) (v:FpSpace p):zMod183 ι (zMod14 ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n
/-- 逐点得zMod183 ι (e p n)=0 -/
private theorem zEqZero15 (ι:ℕ ↪ ℕ) {n:ℕ} (h:n ∉ Set.range ι):zMod183 ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩
/-- 按定义求finsuppDom的值 -/
private theorem zMod162 (ι:ℕ ↪ ℕ) (φ:FpDual p) (v:FpSpace p):finsuppDom ι φ v = φ (zMod183 ι v) := rfl
/-- 改写得finsuppDom ι φ (e p n)=0 -/
private theorem valEqZero456 (ι:ℕ ↪ ℕ) (φ:FpDual p) {n:ℕ} (h:n ∉ Set.range ι):finsuppDom ι φ (e p n) = 0 := by
  rw [zMod162, zEqZero15 ι h, map_zero]
/-- 推出coordFn p n (zMod14 ι v)=0 -/
private theorem finsuppEqZero3 (ι:ℕ ↪ ℕ) {n:ℕ} (h:n ∉ Set.range ι) (v:FpSpace p):coordFn p n (zMod14 ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h
/-- 反证得∀ᶠ n in atTop,P n -/
private theorem atTop29 (ι:ℕ ↪ ℕ) {P:ℕ → Prop} (h: ∀ᶠ n in atTop, P (ι n))
    (h': ∀ n ∉ Set.range ι, P n): ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩:n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩
/-- 推出zMod14 ι (e p n)=e p (ι n) -/
@[simp] theorem zMod10 (ι:ℕ ↪ ℕ) (n):zMod14 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
/-- 把finsuppDom化为coordFn -/
@[simp] theorem finsuppLapply (ι:ℕ ↪ ℕ) (n):finsuppDom ι (coordFn p n) = coordFn p (ι n) :=
  LinearMap.ext fun v => zMod63 ι v n
/-- 将finsuppDom值化为φ v -/
@[simp] theorem zMod18 (ι:ℕ ↪ ℕ) (φ:FpDual p) (v):finsuppDom ι φ (zMod14 ι v) = φ v := by
  rw [zMod162, lamEqT]
/-- 模型公理中zMod14为单射 -/
theorem inj8 (ι:ℕ ↪ ℕ):Function.Injective (zMod14 (p := p) ι) :=
  Function.LeftInverse.injective (lamEqT ι)
/-- 改写得NZFS p (finsuppDom ι φ) -/
theorem NZFS.finsuppDom {φ:FpDual p} (h:NZFS p φ) (ι:ℕ ↪ ℕ):NZFS p (finsuppDom ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), atTop29 ι ?_ fun n hn => valEqZero456 ι φ hn⟩
  · rw [← zMod18 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← zMod10, zMod18, hn]
/-- 选取ρ满足各项条件 -/
theorem zMod90 (ι:ℕ ↪ ℕ): ∃ ρ:evGL p →* evGL p, ∀ g,
    (∀ v, (ρ g).1 (zMod14 ι v) = zMod14 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := GenJac2.incE (lamEqT (p := p) ι)
  have hupAux: ∀ g v, ρ g (zMod14 ι v) = zMod14 ι (g v) := fun g v => by
    rw [hρ, lamEqT, map_sub, add_sub_cancel]
  have hout: ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, zEqZero15 ι hn]
  have hmem: ∀ g:evGL p, ρ g.1 ∈ evGL p := fun g => by
    refine atTop29 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← zMod10, hupAux, hn]
  exact ⟨(ρ.comp (evGL p).subtype).codRestrict _ hmem, fun g => ⟨hupAux g.1, hout g.1⟩⟩
/-- 取valEqOne7为(zMod90 ι).choose -/
def valEqOne7 (p:ℕ) [Fact p.Prime] (ι:ℕ ↪ ℕ):evGL p →* evGL p := (zMod90 ι).choose
/-- 核对valEqOne7与zMod14相等 -/
theorem zMod22 (ι:ℕ ↪ ℕ) (g:evGL p) (v):(valEqOne7 p ι g).1 (zMod14 ι v) = zMod14 ι (g.1 v) :=
  ((zMod90 ι).choose_spec g).1 v
/-- 核对valEqOne7与e p n相等 -/
theorem sgRangeEq (ι:ℕ ↪ ℕ) (g:evGL p) {n} (h:n ∉ Set.range ι):(valEqOne7 p ι g).1 (e p n) = e p n :=
  ((zMod90 ι).choose_spec g).2 n h
/-- toLinOnePt与finsuppDom换序 -/
theorem rangeEquivEq (ι:ℕ ↪ ℕ) (g:evGL p) (φ):toLinOnePt (valEqOne7 p ι g) (finsuppDom ι φ) = finsuppDom ι (toLinOnePt g φ) := by
  refine linFunEq7 fun n => ?_
  by_cases h:n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← zMod10, zMod22, zMod18, zMod18, evGeTopEq2, LinearEquiv.symm_apply_apply]
  · rw [sgRangeEq ι g h, valEqZero456 ι _ h, valEqZero456 ι _ h]
/-- 将toLinOnePt值化为coordFn p n -/
theorem finsuppLapply5 (ι:ℕ ↪ ℕ) (g:evGL p) {n} (h:n ∉ Set.range ι) :
    toLinOnePt (valEqOne7 p ι g) (coordFn p n) = coordFn p n := by
  refine linFunEq7 fun m => ?_
  by_cases hm:m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← zMod10, zMod22, finsuppEqZero3 ι h, finsuppEqZero3 ι h]
  · rw [sgRangeEq ι g hm]
/-- 分类得valEqOne7 p ι g=h -/
private theorem hId6 {ι:ℕ ↪ ℕ} {g h:evGL p} (h₁: ∀ n, h.1 (e p (ι n)) = zMod14 ι (g.1 (e p n)))
    (h₂: ∀ n ∉ Set.range ι, h.1 (e p n) = e p n):valEqOne7 p ι g = h := by
  refine evGL.fEqG22 fun n => ?_
  by_cases hn:n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← zMod10, zMod22]
  · rw [h₂ n hn, sgRangeEq ι g hn]
/-- 把valEqOne7化为sgZMod5 -/
theorem sgZModE (ι:ℕ ↪ ℕ) (i j):valEqOne7 p ι (sgZMod5 p i j) = sgZMod5 p (ι i) (ι j) := by
  refine hId6 (fun n => ?_) fun n hn => ?_
  · rw [sgZMod5, sgZMod5, sgZMod9, sgZMod9, zMod10, ι.injective.swap_apply]
  · rw [sgZMod5, sgZMod9, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]
/-- 化简得n∉Set.range succInj↔n=0 -/
private theorem rangeIff16 {n:ℕ}:n ∉ Set.range succInj ↔ n = 0 := by
  cases n <;> simp
/-- 用外延性，将zMod14值化为v -/
private theorem zModEqV {v:FpSpace p} (h:coordFn p 0 v = 0):zMod14 succInj (zMod183 succInj v) = v := by
  ext n
  cases n with
  | zero => exact (finsuppEqZero3 succInj (rangeIff16.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (lamEqT succInj (zMod183 succInj v)) n
/-- 推出∃g',valEqOne7 p succInj g'=g -/
theorem gE12 (g:evGL p) (h:g.1 (e p 0) = e p 0) (h':toLinOnePt g (coordFn p 0) = coordFn p 0) :
    ∃ g', valEqOne7 p succInj g' = g := by
  have h0: ∀ v, coordFn p 0 (zMod14 succInj v) = 0 := finsuppEqZero3 succInj (rangeIff16.2 rfl)
  have hg: ∀ v, zMod14 succInj (zMod183 succInj (g.1 (zMod14 succInj v))) = g.1 (zMod14 succInj v) := fun v =>
    zModEqV ((iffSymmApply.1 h' _).trans (h0 v))
  have hg': ∀ v, zMod14 succInj (zMod183 succInj (g.1.symm (zMod14 succInj v))) = g.1.symm (zMod14 succInj v) := fun v =>
    zModEqV ((LinearMap.congr_fun h' _).trans (h0 v))
  let A:FpSpace p ≃ₗ[ZMod p] FpSpace p := LinearEquiv.ofLinearMap (zMod183 succInj ∘ₗ g.1.toLinearMap ∘ₗ zMod14 succInj)
    (zMod183 succInj ∘ₗ g.1.symm.toLinearMap ∘ₗ zMod14 succInj)
    (LinearMap.ext fun v => by simp [hg', lamEqT]) (LinearMap.ext fun v => by simp [hg, lamEqT])
  have hA: ∀ v, zMod14 succInj (A v) = g.1 (zMod14 succInj v) := hg
  refine ⟨⟨A, ?_⟩, hId6 (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact inj8 succInj (by rw [hA, zMod10, add72, hn])
  · rw [← zMod10, ← hA]
  · rw [rangeIff16.1 hn, h]
/-- 对n归纳证使σ i与ι i相等 -/
private theorem atTopIdentity_2P1289 (ι:ℕ ↪ ℕ) (n:ℕ) :
    ∃ σ:Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n)*σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, equivEqN (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]
/-- 用inl推出σ -/
private theorem range96 {ι:ℕ ↪ ℕ} {n:ℕ} {σ:Equiv.Perm ℕ} (hσ: ∀ i < n, σ i = ι i) {k:ℕ} (hk:n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h:σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h
/-- 核对sgZMod18与zMod14 ι v相等 -/
private theorem sgEqMod3 {ι:ℕ ↪ ℕ} {n:ℕ} {σ:Equiv.Perm ℕ} (hfin) (hσ: ∀ i < n, σ i = ι i) {v:FpSpace p}
    (hvAux: ∀ m ≥ n, v m = 0):(sgZMod18 σ hfin).1 v = zMod14 ι v := by
  have h:(sgZMod18 (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    fEqG22 fun m => (sgZMod9 σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (hvAux m hnm)
/-- 选取函数c满足ℕ -/
theorem tendstoE (ι:ℕ ↪ ℕ): ∃ c:ℕ → evGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = zMod14 ι v) ∧
    (∀ φ, NZFS p φ → ∀ᶠ n in atTop, toLinOnePt (c n) φ = finsuppDom ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n*g*(c n)⁻¹ = valEqOne7 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f:ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ toLinOnePt (c n) (coordFn p (f n)) = coordFn p m := by
  choose σ hfin hσ using atTopIdentity_2P1289 ι
  refine ⟨fun n => sgZMod18 (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (valEqZero426 v)] with n hn
    exact sgEqMod3 (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine linFunEq7 fun k => ?_
    rw [sgZMod9]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← zMod10, zMod18]
    rcases range96 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [valEqZero456 ι φ h, hn k hk]
    · rw [h, ← zMod10, zMod18, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp: ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (valEqZero426 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNBd4
    rw [mul_inv_eq_iff_eq_mul]
    refine evGL.fEqG22 fun k => ?_
    change (sgZMod18 (σ n) (hfin n)).1 (g.1 (e p k)) = (valEqOne7 p ι g).1 ((sgZMod18 (σ n) (hfin n)).1 (e p k))
    rw [sgZMod9]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← zMod10, zMod22]
      rcases lt_or_ge k N with hkN | hkN
      · exact sgEqMod3 (hfin n) (hσ n) (hn k (Finset.mem_range.2 hkN))
      · rw [hN k hkN, sgZMod9, zMod10, hσ n k hk]
    rw [hN k (hNBd4.trans hk), sgZMod9]
    rcases range96 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [sgRangeEq ι g h]
    · rw [h, ← zMod10, zMod22, hN j (hNBd4.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩
/-- 给出模型公理条件 -/
def finsuppCombination (u:FpSpace p):FpDual p := Finsupp.linearCombination (ZMod p) u
/-- 化简证明evGeTopEq3 -/
private theorem evGeTopEq3 (u:FpSpace p) (n:ℕ):finsuppCombination u (e p n) = u n := by simp [finsuppCombination, e]
/-- 由evGeTopEq3推得inj152 -/
private theorem inj152:Function.Injective (finsuppCombination (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← evGeTopEq3, h, evGeTopEq3]
/-- 验证valEqZero637 -/
private theorem valEqZero637:finsuppCombination (0:FpSpace p) = 0 := fEqG22 fun n => evGeTopEq3 0 n
/-- 改写得∃u,finsuppCombination u=φ -/
private theorem exCofiniteEqTopEv {φ:FpDual p} (h: ∀ᶠ n in atTop, φ (e p n) = 0): ∃ u, finsuppCombination u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, fEqG22 fun n => evGeTopEq3 _ n⟩
/-- 选取u满足所列等式 -/
theorem exImpAbsurd (φ:FpDual p): ∃ u:FpSpace p, NZFS p φ → finsuppCombination u = φ := by
  by_cases h:NZFS p φ
  · exact (exCofiniteEqTopEv h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
/-- 选取满足条件的injMono2 -/
def injMono2 (φ:FpDual p):FpSpace p := (exImpAbsurd φ).choose
/-- 核验模型公理中的injMono2 -/
theorem injMono3 {φ:FpDual p} (h:NZFS p φ):finsuppCombination (injMono2 φ) = φ := (exImpAbsurd φ).choose_spec h
/-- 推出NZFS p (finsuppCombination u) -/
theorem injectiveMono {u:FpSpace p} (h:u ≠ 0):NZFS p (finsuppCombination u) :=
  ⟨fun h₀ => h (inj152 (h₀.trans valEqZero637.symm)),
    (valEqZero426 u).mono fun n hn => (evGeTopEq3 u n).trans hn⟩
/-- 将injMono2值化为u -/
theorem injEqU {u:FpSpace p} (h:u ≠ 0):injMono2 (finsuppCombination u) = u :=
  inj152 (injMono3 (injectiveMono h))
/-- 改写证injMono2 φ非零 -/
theorem injNeZero {φ:FpDual p} (h:NZFS p φ):injMono2 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← injMono3 h, h₀, valEqZero637])
/-- 由evGeTopEq3推得add67 -/
theorem add67 (u v:FpSpace p):finsuppCombination (u+v) = finsuppCombination u+finsuppCombination v :=
  fEqG22 fun n => by simp [evGeTopEq3]
/-- 由evGeTopEq3推得finsuppCongrEq -/
theorem finsuppCongrEq (c:ZMod p) (u:FpSpace p):finsuppCombination (c • u) = c • finsuppCombination u :=
  fEqG22 fun n => by simp [evGeTopEq3]
/-- 由evGeTopEq3推得finsuppLapply3 -/
@[simp] theorem finsuppLapply3 (n):finsuppCombination (e p n) = coordFn p n :=
  fEqG22 fun m => by rw [evGeTopEq3, ← finModEq, finsuppLapplyE2, finsuppLapplyE2, if_congr eq_comm rfl rfl]
/-- 由toFun构造zMod191 -/
private def zMod191:FpSpace p →ₗ[ZMod p] FpDual p where
  toFun := finsuppCombination
  map_add' := add67
  map_smul' := finsuppCongrEq
/-- 由congr_fun推得zFlipEq -/
theorem zFlipEq (u v:FpSpace p):finsuppCombination u v = finsuppCombination v u := by
  have h:zMod191.flip v = finsuppCombination v := fEqG22 fun n => by
    change finsuppCombination (e p n) v = _
    rw [finsuppLapply3, evGeTopEq3, finModEq]
  exact LinearMap.congr_fun h u
/-- 改写得injMono2 (coordFn p n)=e p n -/
@[simp] theorem injMono (n):injMono2 (coordFn p n) = e p n := by
  rw [← finsuppLapply3, injEqU (valNeZero3 n)]
/-- 由evGeTopEq3推得zMod140 -/
theorem zMod140 (ι:ℕ ↪ ℕ) (u:FpSpace p):finsuppCombination (zMod14 ι u) = finsuppDom ι (finsuppCombination u) := by
  refine fEqG22 fun n => ?_
  by_cases h:n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [evGeTopEq3, ← zMod63, lamEqT, ← zMod10, zMod18, evGeTopEq3]
  · rw [evGeTopEq3, valEqZero456 ι _ h, ← finModEq, finsuppEqZero3 ι h]
/-- 选取T满足等式 -/
private theorem exZMod6 (g:evGL p) :
    ∃ T:FpSpace p →ₗ[ZMod p] FpSpace p, ∀ v, finsuppCombination (T v) = toLinOnePt g (finsuppCombination v) := by
  choose t ht using fun n => exCofiniteEqTopEv ((evMono (p := p) n).toLinOnePt g).2
  have h:zMod191 ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ zMod191 :=
    fEqG22 fun n => by
      change finsuppCombination (Finsupp.linearCombination (ZMod p) t (e p n)) = toLinOnePt g (finsuppCombination (e p n))
      rw [finsuppLapply3, ← ht, e, Finsupp.linearCombination_single, one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩
/-- 选取τ实现toLinOnePt等式 -/
theorem suppMonomialBd: ∃ τ:evGL p →* evGL p, ∀ g u, toLinOnePt (τ g) (finsuppCombination u) = finsuppCombination (g.1 u) := by
  choose T hT using exZMod6 (p := p)
  have hmul: ∀ g h v, T (g*h) v = T g (T h v) := fun g h v =>
    inj152 (by rw [hT, hT, hT, mul586])
  have honeA: ∀ v, T 1 v = v := fun v => inj152 (hT 1 v)
  let E:evGL p → (FpSpace p ≃ₗ[ZMod p] FpSpace p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact honeA v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact honeA v))
  have hmem: ∀ g, E g ∈ evGL p := fun g => by
    filter_upwards [evGL.finsuppLapplyE4 g] with n hn
    exact inj152 ((hT g _).trans (by rw [finsuppLapply3, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => iffSymmApply.2 fun v => ?_⟩
  change finsuppCombination (g.1 u) (T g v) = finsuppCombination u v
  rw [zFlipEq, hT, evGeTopEq2, LinearEquiv.symm_apply_apply, zFlipEq]
/-- 取值为suppMonomialBd.choose -/
def rankLeMinpoly (p:ℕ) [Fact p.Prime]:evGL p →* evGL p := suppMonomialBd.choose
/-- 核验模型公理中的toLinOnePt -/
theorem evGeTopEq (g:evGL p) (u):toLinOnePt (rankLeMinpoly p g) (finsuppCombination u) = finsuppCombination (g.1 u) := suppMonomialBd.choose_spec g u
/-- 由zFlipEq推得evGeTopEq4 -/
private theorem evGeTopEq4 (g:evGL p) (v:FpSpace p):finsuppCombination ((rankLeMinpoly p g).1 v) = toLinOnePt g (finsuppCombination v) := by
  refine (iffSymmApply.2 fun u => ?_).symm
  rw [zFlipEq, iffSymmApply.1 (evGeTopEq g u), zFlipEq]
/-- 改写得rankLeMinpoly p g=h -/
private theorem primesReal {g h:evGL p} (H: ∀ n, toLinOnePt g (coordFn p n) = finsuppCombination (h.1 (e p n))):rankLeMinpoly p g = h :=
  evGL.fEqG22 fun n => inj152 (by rw [evGeTopEq4, finsuppLapply3, H])
/-- 将rankLeMinpoly值化为g -/
theorem starEqV (g:evGL p):rankLeMinpoly p (rankLeMinpoly p g) = g := primesReal fun n => by rw [← finsuppLapply3, evGeTopEq]
/-- 由evGeTopEq4推得injMonoId2 -/
theorem injMonoId2 (g:evGL p) {φ} (h:NZFS p φ):(rankLeMinpoly p g).1 (injMono2 φ) = injMono2 (toLinOnePt g φ) :=
  inj152 (by rw [evGeTopEq4, injMono3 h, injMono3 (h.toLinOnePt g)])
/-- rankLeMinpoly与valEqOne7换序 -/
theorem rangeEq (ι:ℕ ↪ ℕ) (g:evGL p):rankLeMinpoly p (valEqOne7 p ι g) = valEqOne7 p ι (rankLeMinpoly p g) := by
  refine primesReal fun n => ?_
  by_cases h:n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← zMod10, zMod22, zMod140, evGeTopEq4, finsuppLapply3, ← rangeEquivEq, finsuppLapply]
  · rw [finsuppLapply5 ι g h, sgRangeEq ι _ h, finsuppLapply3]
end APF.ResGeo
end
end

/- P.M59060 -/
section
open Filter
namespace APF.ResGeo.PairIffSmul
section Plane
variable {k V X:Type*} [Field k] [AddCommGroup V] [Module k V] {P:Submodule k V} {B:V → V → X}
  (symm: ∀ u v, B u v = B v u) (scale: ∀ (c:k) u v, c ≠ 0 → B (c • u) v = B u v)
  (mvPDvdEval: ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u+v) v = B u v)
include symm scale mvPDvdEval
/-- 改写得B (a•u+b•v) v=B u v -/
theorem add430 {u v:V} (hu:u ∈ P) (hvAux:v ∈ P) (h:LinearIndependent k ![u, v]) {a:k} (ha:a ≠ 0)
    (b:k):B (a • u+b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h':LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := mvPDvdEval _ (P.smul_mem a hu) _ (P.smul_mem b hvAux) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this
/-- 清分母，将B值化为B u v -/
theorem add432 {u v:V} (hu:u ∈ P) (hvAux:v ∈ P) (h:LinearIndependent k ![u, v]) {a b c d:k}
    (ha:a ≠ 0) (det:a*d ≠ b*c):B (a • u+b • v) (c • u+d • v) = B u v := by
  have h':LinearIndependent k ![v, a • u+b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e:c • u+d • v = ((a*d-b*c)/a) • v+(c/a) • (a • u+b • v) := by
    match_scalars <;> field_simp
    ring
  rw [← add430 symm scale mvPDvdEval hu hvAux h ha b, symm _ v, symm, e]
  exact add430 symm scale mvPDvdEval hvAux (P.add_mem (P.smul_mem a hu) (P.smul_mem b hvAux)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _
/-- 化简证线性组合得B u v=B u' v' -/
theorem span32 {u v u' v':V} (hu:u ∈ P) (hvAux:v ∈ P) (h:LinearIndependent k ![u, v])
    (hs:Submodule.span k {u, v} = Submodule.span k {u', v'}):B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a'*a+b'*c) (t := a'*b+b'*d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c'*a+d'*c) (t := c'*b+d'*d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det:a*d ≠ b*c := fun e => one_ne_zero (α := k) (by
    linear_combination (a'*d'-b'*c')*e-(c'*b+d'*d)*h₁-h₄+(c'*a+d'*c)*h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb:b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      add432 symm scale mvPDvdEval hvAux hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [add432 symm scale mvPDvdEval hu hvAux h ha det]
end Plane
variable {p:ℕ} [Fact p.Prime] {u v:FpSpace p} {φ ψ:FpDual p}
/-- 要求frameA含eq₁及eq₂ -/
structure frameA (u v:FpSpace p) (φ ψ:FpDual p):Prop where
  hIntegrableOnGtRel_2:NZFS p φ
  hIntegrableOnGtRel:NZFS p ψ
  hValueNeZero_3:φ u ≠ 0
  hValueNeZero_6:ψ v ≠ 0
  eq₁:φ v = 0
  eq₂:ψ u = 0
/-- 推出frameA v u ψ φ -/
theorem frameA.symm (h:frameA u v φ ψ):frameA v u ψ φ := ⟨h.hIntegrableOnGtRel, h.hIntegrableOnGtRel_2, h.hValueNeZero_6, h.hValueNeZero_3, h.eq₂, h.eq₁⟩
/-- 构造frameA所需见证 -/
theorem frame53 {i j:ℕ} (h:i ≠ j):frameA (e p i) (e p j) (coordFn p i) (coordFn p j) :=
  ⟨evMono i, evMono j, by simp, by simp, by simp [h], by simp [h.symm]⟩
/-- 构造frameA所需见证 -/
theorem frame56 {s t:OnePoint (ZMod p)} (h:s ≠ t):frameA (ptVec s) (ptVec t) (ptCovec t) (ptCovec s) :=
  ⟨linZeroApply t, linZeroApply s, mt iffTop.1 h.symm, mt iffTop.1 h, iffTop.2 rfl,
    iffTop.2 rfl⟩
/-- 按定义，比较span第2个输入 -/
theorem smId98 {k V:Type*} [Field k] [AddCommGroup V] [Module k V] (x y:V) (c:k) :
    Submodule.span k {x, y} = Submodule.span k {x+c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
/-- 比较span第2个输入 -/
theorem smId67 (c:ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {ptVec c, ptVec OnePoint.infty} :=
  smId98 _ _ c
/-- 按定义，比较span第2个输入 -/
theorem smId60 (c:ZMod p) :
    Submodule.span (ZMod p) {coordFn p 0, coordFn p 1} = Submodule.span (ZMod p) {ptCovec OnePoint.infty, ptCovec c} := by
  have e:ptCovec c = -(coordFn p 1 + -c • coordFn p 0) := by
    change c • coordFn p 0-coordFn p 1 = _
    module
  rw [Set.pair_comm, smId98 _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl
/-- 选取g满足g.1 -/
theorem frameA.exDerTwo (h:frameA u v φ ψ) (h₁:φ u = 1) (h₂:ψ v = 1): ∃ g:evGL p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ toLinOnePt g (coordFn p 0) = φ ∧ toLinOnePt g (coordFn p 1) = ψ := by
  obtain ⟨g, hg⟩ := evGL.derE ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.hIntegrableOnGtRel_2, h.hIntegrableOnGtRel⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩
/-- 选取φ满足frameA -/
theorem frame3 (h:LinearIndependent (ZMod p) ![u, v]): ∃ φ ψ, frameA u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := ringEqSm _ h
  have h₁:φ 0 u = 1 := dual 0 0
  have h₂:φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩
/-- 选取u满足frameA -/
theorem frameE (hφ:NZFS p φ) (hψ:NZFS p ψ) (h:LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, frameA u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := exSgOnePt _ h
  have h₁:φ (v 0) = 1 := dual 0 0
  have h₂:ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩
/-- 由同余性证k线性无关 -/
theorem li19 {k V:Type*} [Field k] [AddCommGroup V] [Module k V] (l:V →ₗ[k] k) {x y:V}
    (hx:l x ≠ 0) (hy:y ≠ 0) (h:l y = 0):LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs:s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩
/-- 化简证ZMod线性无关 -/
theorem frameA.pEqZero (h:frameA u v φ ψ):LinearIndependent (ZMod p) ![u, v] :=
  li19 φ h.hValueNeZero_3 (fun e => h.hValueNeZero_6 (by simp [e])) h.eq₁
/-- 模型公理中ZMod线性无关 -/
theorem frameA.indep' (h:frameA u v φ ψ):LinearIndependent (ZMod p) ![φ, ψ] :=
  li19 (LinearMap.applyₗ u) h.hValueNeZero_3 h.hIntegrableOnGtRel.1 h.eq₂
/-- 选取ψ使frameA u v φ ψ -/
theorem exFrame3 (hφ:NZFS p φ) (hu:φ u ≠ 0) (hvAux:v ≠ 0) (h:φ v = 0): ∃ ψ, frameA u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := frame3 (li19 φ hu hvAux h)
  exact ⟨ψ, hφ, fr.hIntegrableOnGtRel, hu, fr.hValueNeZero_6, h, fr.eq₂⟩
/-- 选取v使frameA u v φ ψ -/
theorem exFrame5 (hφ:NZFS p φ) (hu:φ u ≠ 0) (hψ:NZFS p ψ) (h:ψ u = 0) :
    ∃ v, frameA u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := frameE hφ hψ (li19 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.hValueNeZero_6, fr.eq₁, h⟩
/-- 选取v使frameA u v φ ψ -/
theorem exFrame4 (hφ:NZFS p φ) (hu:φ u ≠ 0): ∃ v ψ, frameA u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exFrame3 hφ hu (valNeZero3 n) hn⟩
/-- 选取u使φ u≠0 -/
theorem valNeZero163 (hφ:NZFS p φ): ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1
/-- 选取v使frameA u v φ ψ -/
theorem exFrame7 (hu:u ≠ 0): ∃ v φ ψ, frameA u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exFrame4 (u := u) (evMono n) hn
  exact ⟨v, _, ψ, h⟩
/-- 选取u使frameA u v φ ψ -/
theorem exFrame8 (hφ:NZFS p φ): ∃ u v ψ, frameA u v φ ψ :=
  (valNeZero163 hφ).imp fun _ hu => exFrame4 hφ hu
/-- 选取u使frameA u v φ ψ -/
theorem exFrame6 (hφ:NZFS p φ) (hvAux:v ≠ 0) (h:φ v = 0): ∃ u ψ, frameA u v φ ψ :=
  (valNeZero163 hφ).imp fun _ hu => exFrame3 hφ hu hvAux h
/-- 用条件集定义smZMod84 -/
def smZMod84 (p:ℕ) [Fact p.Prime]:Submodule (ZMod p) (FpDual p) := {
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}, add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero] }
/-- 选取N满足NZFS -/
theorem atTopE {χ:FpDual p} (hχ:χ = 0 ∨ NZFS p χ) (hψ:NZFS p ψ) (h:ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', NZFS p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁: ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂: ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn hvAux hNorm22
  have ne:(ψ+coordFn p n) v ≠ 0 := by rwa [LinearMap.add_apply, coordFn, Finsupp.lapply_apply, hvAux, add_zero]
  exact ⟨hn, ψ+coordFn p n, ⟨fun e => ne (by simp [e]), (smZMod84 p).add_mem hψ.2 (evMono n).2⟩, ne,
    by simp [hNorm22]⟩
end APF.ResGeo.PairIffSmul
end

/- P.M29062 -/
section
open Filter
noncomputable section
namespace APF.ResGeo.ContTwo
variable {p:ℕ} [Fact p.Prime]
/-- 由同余性证e p 0+e p 1非零 -/
theorem addNeZero3:e p 0+e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
/-- 由add67推得add239 -/
theorem add239:finsuppCombination (e p 0+e p 1) = coordFn p 0+coordFn p 1 := by rw [add67, finsuppLapply3, finsuppLapply3]
/-- 用injectiveMono推出NZFS -/
theorem addZMod:NZFS p (coordFn p 0+coordFn p 1) := by
  rw [← add239]; exact injectiveMono addNeZero3
/-- 将injMono2值化为e p 0+e p 1 -/
theorem add188:injMono2 (coordFn p 0+coordFn p 1) = e p 0+e p 1 := by
  rw [← add239, injEqU addNeZero3]
/-- 化简得NZFS p (c•φ)↔NZFS p φ -/
theorem iffSmulInvCancel {c:ZMod p} (hc:c ≠ 0) {φ:FpDual p}:NZFS p (c • φ) ↔ NZFS p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
/-- 证明injMono2与数乘相容 -/
theorem convNeZeroEq {c:ZMod p} (hc:c ≠ 0) {φ:FpDual p} (h:NZFS p φ):injMono2 (c • φ) = c • injMono2 φ := by
  conv_lhs => rw [← injMono3 h, ← finsuppCongrEq]
  exact injEqU (smul_ne_zero hc (injNeZero h))
/-- 证明finsuppDom与数乘相容 -/
theorem smulEqIteEq (ι:ℕ ↪ ℕ) (c:ZMod p) (φ:FpDual p):finsuppDom ι (c • φ) = c • finsuppDom ι φ := rfl
/-- 选取i使coordFn p i v≠0 -/
theorem valNeZero90 {v:FpSpace p} (hvAux:v ≠ 0): ∃ i, coordFn p i v ≠ 0 := Finsupp.ne_iff.1 hvAux
/-- 选取v使φ v≠0 -/
theorem valNeZero148 {φ:FpDual p} (hφ:NZFS p φ): ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1
/-- 化简证使toLinOnePt与数乘相等 -/
theorem algCard {v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (h:φ v ≠ 0) :
    ∃ g:evGL p, g.1 (e p 0) = v ∧ toLinOnePt g (coordFn p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := evGL.derE (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩
/-- 化简证使g.1 v与zMod14 ι v相等 -/
theorem iciBd (ι:ℕ ↪ ℕ): ∃ g:evGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0+e p 1], g.1 v = zMod14 ι v) ∧
    ∀ φ ∈ [coordFn p 0, coordFn p 1, coordFn p 0+coordFn p 1], toLinOnePt g φ = finsuppDom ι φ := by
  obtain ⟨c, hvAux, hφ, -⟩ := tendstoE (p := p) ι
  obtain ⟨n, h⟩ := (((hvAux (e p 0)).and ((hvAux (e p 1)).and (hvAux (e p 0+e p 1)))).and
    ((hφ _ (evMono 0)).and ((hφ _ (evMono 1)).and (hφ _ addZMod)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩
/-- 定义matGroup -/
def matGroup (p:ℕ) [Fact p.Prime]:Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
/-- 核对数乘与0:ZMod p相等 -/
theorem onePtEqMod:matGroup p • (OnePoint.infty:OnePoint (ZMod p)) = (0:ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [matGroup]
/-- 将数乘写作OnePoint.infty值 -/
theorem zEqOnePt2:matGroup p • ((0:ZMod p):OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [matGroup]
/-- 把数乘化为相反数 -/
theorem oneEqMod2 {s:ZMod p} (hs:s ≠ 0):matGroup p • (s:OnePoint (ZMod p)) = (-s⁻¹:ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [matGroup, hs, div_eq_mul_inv]
/-- 由onePtEqMod推得zModNe2 -/
theorem zModNe2 (s:OnePoint (ZMod p)) :
    (∃ c:ZMod p, c ≠ 0 ∧ finsuppCombination (ptVec s) = c • ptCovec (matGroup p • s)) ∧
      ∃ c:ZMod p, c ≠ 0 ∧ ptCovec s = finsuppCombination (c • ptVec (matGroup p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [onePtEqMod]
    exact ⟨⟨-1, by simp, by simp [ptVec, ptCovec]⟩, 1, one_ne_zero, by simp [ptVec, ptCovec]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zEqOnePt2]
      exact ⟨⟨1, one_ne_zero, by simp [ptVec, ptCovec]⟩, -1, by simp,
        by rw [finsuppCongrEq]; simp [ptVec, ptCovec]; exact (neg_one_smul (ZMod p) (coordFn p 1)).symm⟩
    · rw [oneEqMod2 hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [ptVec, ptCovec, add67, finsuppCongrEq, smul_sub, smul_smul, hs]
      · rw [finsuppCongrEq]
        simp only [ptVec, ptCovec, add67, finsuppCongrEq, finsuppLapply3, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]
end APF.ResGeo.ContTwo
end
end

/- P.M21460 -/
section
open Filter Module Submodule
noncomputable section
namespace APF.ResGeo.Top
variable {p:ℕ} [Fact p.Prime]
/-- 用子模定义smSMon -/
abbrev smSMon (p:ℕ) [Fact p.Prime] := Submodule (ZMod p) (FpSpace p)
/-- 用张成空间定义evNIdl -/
abbrev evNIdl (d:FpSpace p):smSMon p := span (ZMod p) {d}
/-- 通过supported构造coordA -/
abbrev coordA (p:ℕ) [Fact p.Prime] (s:Finset ℕ):smSMon p := Finsupp.supported (ZMod p) (ZMod p) (s:Set ℕ)
/-- 由coordA构造A -/
abbrev A (p:ℕ) [Fact p.Prime] (n:ℕ):smSMon p := coordA p (Finset.range n)
/-- 推出v∈coordA p s↔∀i∉s,v i=0 -/
theorem coordIff6 {s:Finset ℕ} {v:FpSpace p}:v ∈ coordA p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
/-- 化简得v∈A p n↔∀i≥n,v i=0 -/
theorem iffCoordIffFinDim {n:ℕ} {v:FpSpace p}:v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [coordIff6]
/-- 按定义得coordFn p i v=v i -/
theorem finModEq (i:ℕ) (v:FpSpace p):coordFn p i v = v i := rfl
/-- 给出模型公理条件 -/
instance (s:Finset ℕ):FiniteDimensional (ZMod p) (coordA p s) := by
  rw [coordA, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
/-- 化简得coordA p ∅=⊥ -/
theorem coordEqBot:coordA p ∅ = ⊥ := by simp [coordA]
/-- 按定义，将coordA化为并 -/
theorem coord6 (i:ℕ) (s:Finset ℕ):coordA p (insert i s) = evNIdl (e p i) ⊔ coordA p s := by
  rw [coordA, coordA, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
/-- 反证得e p i∈coordA p s↔i∈s -/
theorem coordIff2 {i:ℕ} {s:Finset ℕ}:e p i ∈ coordA p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => coordIff6.2 fun j hj => ?_⟩
  · simpa [e] using coordIff6.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
/-- 用外延性，将交写作coordA值 -/
theorem coord7 (s:Finset ℕ) (i:ℕ):coordA p s ⊓ LinearMap.ker (coordFn p i) = coordA p (s.erase i) := by
  ext v
  simp only [mem_inf, coordIff6, LinearMap.mem_ker, finModEq, Finset.mem_erase]
  grind
/-- 反证得∀ᶠ n in atTop,v∈A p n -/
theorem vMem12 (v:FpSpace p): ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine iffCoordIffFinDim.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
/-- 按定义证最终有B≤A p n -/
theorem bBd21 (B:smSMon p) [FiniteDimensional (ZMod p) B]: ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => vMem12 v] with n hn using span_le.2 hn
/-- 转换数域，将finrank化为和 -/
theorem rk9 {B:smSMon p} [FiniteDimensional (ZMod p) B] {d:FpSpace p} (hd:d ∉ B) :
    (finrank (ZMod p) ↥(evNIdl d ⊔ B):ℝ) = finrank (ZMod p) B+1 := by
  have sum := finrank_sup_add_finrank_inf_eq (evNIdl d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h:d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
/-- 双向比较，将并写作B值 -/
theorem linEqB {B:smSMon p} {d:FpSpace p} {φ:FpDual p} (hd:d ∈ B) (h:φ d ≠ 0) :
    evNIdl d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hvAux => ?_
  refine mem_sup.2 ⟨(φ v/φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v-(φ v/φ d) • d,
    ⟨sub_mem hvAux (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
/-- 将finrank化为和 -/
theorem rk14 {B:smSMon p} [FiniteDimensional (ZMod p) B] {d:FpSpace p} {φ:FpDual p} (hd:d ∈ B) (h:φ d ≠ 0) :
    (finrank (ZMod p) B:ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ)+1 := by
  rw [← rk9 (d := d) fun h' => h (mem_inf.1 h').2, linEqB hd h]
/-- 化简得u∉evNIdl v⊔C -/
theorem uNotMem {C:smSMon p} {u v:FpSpace p} (hu:u ∉ C) (hvAux:v ∉ evNIdl u ⊔ C):u ∉ evNIdl v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine hvAux (((evNIdl u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
/-- 对t归纳得P B -/
theorem submFgIffFinDim {P:smSMon p → Prop} {C B:smSMon p} [FiniteDimensional (ZMod p) B] (le:C ≤ B) (base:P C)
    (step: ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (evNIdl d ⊔ D)):P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all: ∀ t:Finset (FpSpace p), (t:Set (FpSpace p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd:d ∈ span (ZMod p) (t:Set (FpSpace p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)
/-- 选取φ满足NZFS -/
theorem isHomIffCl {B:smSMon p} [FiniteDimensional (ZMod p) B] {d:FpSpace p} (hd:d ∉ B) :
    ∃ φ:FpDual p, NZFS p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((bBd21 B).and (vMem12 d)).exists
  let φ:FpDual p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n:Set ℕ)
  have on: ∀ v ∈ A p n, φ v = (ψ d)⁻¹*ψ v := fun v hvAux => by
    have:Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n:Set ℕ) v = ⟨v, hvAux⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n:Set ℕ)) ⟨v, hvAux⟩
    simp [φ, this]
  have one:φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v hvAux => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB hvAux), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem hvAux), mul_zero]
/-- 分类证使g.1 (e p 0)与d相等 -/
theorem atTopE {B:smSMon p} [FiniteDimensional (ZMod p) B] {d:FpSpace p} (hd:d ∉ B): ∃ g:evGL p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (sgZMod5 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := isHomIffCl hd
  obtain ⟨g, hg⟩ := evGL.derE ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [bBd21 (B.map (g⁻¹).1.toLinearMap)] with n hn v hvAux
  have signE:v n = 0 := iffCoordIffFinDim.1 (hn hvAux) n le_rfl
  have opTgt:v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := hvAux
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
/-- 使g.1 (e p 0)与u相等 -/
theorem algEqDep {u v:FpSpace p} (hvAux:v ≠ 0) (hu:u ∉ evNIdl v) :
    ∃ g:evGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind:LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' hvAux).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := ringEqSm _ ind
  obtain ⟨g, hg⟩ := evGL.derE _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩
/-- 由carrier和v构造adjLeSm -/
def adjLeSm (B:smSMon p):Subgroup (evGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
/-- 化简证最终有g∈adjLeSm (A p n) -/
theorem gMem12 (g:evGL p): ∀ᶠ n in atTop, g ∈ adjLeSm (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evGL.finsuppLapplyE4 g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine iffCoordIffFinDim.trans (.trans (forall₂_congr fun i hi => ?_) iffCoordIffFinDim.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, finModEq] at this
  rw [this]
/-- 用外延性，把映射化为交 -/
theorem linMap2 {B:smSMon p} {g:evGL p} (hg:g ∈ adjLeSm B) (φ:FpDual p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (toLinOnePt g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
/-- 化简得B.map g.1.toLinearMap=B -/
theorem toLinEqB {B:smSMon p} {g:evGL p} (hg:g ∈ adjLeSm B):B.map g.1.toLinearMap = B := by
  simpa using linMap2 hg 0
end APF.ResGeo.Top
end
end

/- P.M92882 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.IdemStab
variable {K:Type} [Field K] {M:FMS.{0} K} (G:SASupp2 M) {f g:M.toSMS.saEnd}
/-- 点与超平面中有f=g -/
theorem fEqG3 (h: ∀ a b, G.π a*f*G.π b = G.π a*g*G.π b):f = g :=
  G.fEqG2 fun a => G.fEqG (h a)
/-- 改写得f*g=∑c∈s,f*G.π c*g -/
theorem mulEqSupp (s:Finset ℤ) (h: ∀ c ∉ s, f*G.π c*g = 0):f*g = ∑ c ∈ s, f*G.π c*g := by
  refine sub_eq_zero.1 (fEqZero3 G.tendstoGtTop14 ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (FMS.mulBd19 _ _).1.trans (FMS.mulBd19 _ _).2
/-- 改写得f*g=f*G.π c*g -/
theorem mul167 (c:ℤ) (h: ∀ d ≠ c, f*G.π d*g = 0):f*g = f*G.π c*g := by
  rw [mulEqSupp G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]
/-- 点与超平面中有f*g=0 -/
theorem mulEqZero7 (h: ∀ d, f*G.π d*g = 0):f*g = 0 := mulEqSupp G ∅ fun d _ => h d
/-- 改写得G.π a*f=0 -/
theorem mulEqZero46 {s:Set ℤ} (h:intgGtNorm f ≤ intgGtNorm (G.degMinpoly s)) {a:ℤ} (ha:a ∉ s):G.π a*f = 0 := by
  rw [← (mulIff (G.mul67 s)).1 h, ← mul_assoc, SASupp2.degMinpoly, G.mul78, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]
/-- 化简得G.π a*f=0 -/
theorem mulEqZero42 {c a:ℤ} (h:intgGtNorm f ≤ G.valStrictBd2 c) (ha:c ≤ a):G.π a*f = 0 :=
  mulEqZero46 G (h.trans (G.iioE c).le) (by simpa using ha)
/-- 化简得G.π a*f=0 -/
theorem mulEqZero14 {c a:ℤ} (h:intgGtNorm f ≤ G.oneLeRk c) (ha:a < c):G.π a*f = 0 :=
  mulEqZero46 G (h.trans (G.iciE c).le) (by simpa using ha)
/-- 把积化为数乘 -/
theorem mul164 (φ ψ:ℤ → K) (f:M.toSMS.saEnd) (a b:ℤ) :
    G.π a*(G.instMulIdCard φ*f*G.instMulIdCard ψ)*G.π b = (φ a*ψ b) • (G.π a*f*G.π b) := by
  calc G.π a*(G.instMulIdCard φ*f*G.instMulIdCard ψ)*G.π b = G.π a*G.instMulIdCard φ*f*(G.instMulIdCard ψ*G.π b) := by noncomm_ring
    _ = _ := by rw [G.mul78, G.mul39, smul_mul_assoc, smul_mul_smul_comm]
/-- 改写验证Stab -/
theorem stab8 (φ:ℤ → K) (j:ℤ):Stab (G.instMulIdCard φ) (G.oneLeRk j) :=
  (G.mul142 _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.mul39]
    exact (SMS.Sub.smulMemLe _ _ _).trans (G.leSupLeLe hl))
/-- 核对valStrictBd2与oneLeRk相等 -/
theorem leSupEq2 (i:ℤ):G.evalEqZero8.valStrictBd2 i = G.oneLeRk (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.leSupLeLe (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l-1) (by omega) (by simp [SASupp2.evalEqZero8]))
/-- 推出G.evalEqZero8.π (-i-1)=G.π i -/
theorem sub104 (i:ℤ):G.evalEqZero8.π (-i-1) = G.π i := by simp [SASupp2.evalEqZero8]
/-- 由mul39推得subE64 -/
theorem subE64 (φ:ℤ → K):G.evalEqZero8.instMulIdCard φ = G.instMulIdCard fun i => φ (-i-1) := G.fEqG fun i => by
  rw [G.mul39, ← sub104, G.evalEqZero8.mul39]
/-- 把差化为秩 -/
theorem add554 (i:ℤ):FMS.rank (G.oneLeRk i)-FMS.rank (G.oneLeRk (i+1)) = FMS.rank (intgGtNorm (G.π i)) := by
  have := FMS.add145 (G.idem i) (G.mul67 (Set.Ici (i+1)))
    (mulEqZero46 G le_rfl (by simp)) (by rw [G.mul88, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.ici2 i)] at this
  rw [G.iciE, G.iciE, stabEq, stabEq, stabEq, this, add_sub_cancel_right]
/-- 化简证使G'.oneLeRk与P i相等 -/
theorem algCard {P:ℤ → M.Sub Unit} (anti:Antitone P) (c: ∀ i, IsCompl (P i) (G.valStrictBd2 i)) :
    ∃ G':SASupp2 M, (∀ i, G'.oneLeRk i = P i) ∧ ∀ i, G'.valStrictBd2 i = G.valStrictBd2 i := by
  have hLim: ∀ i, FMS.rank (P i) = FMS.rank (G.oneLeRk i) := fun i => by
    linarith [FMS.add64 (c i), FMS.add64 (G.isComplMap i)]
  refine SASupp2.exImIdem anti G.monotone21 c ?_ ?_ (by simpa only [hLim, add554] using G.sq)
  · have lim := CRL.tendstoGtTop7 (a := fun i => G.oneLeRk (-i)) fun i j h => G.antitone7 (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.oneLeRk, G.top18] at lim
    exact FMS.aEqB4 le_top
      (le_of_tendsto' lim fun i => (hLim (-i)).ge.trans (FMS.powSucc (le_iSup P (-i))))
  · have lim := CRL.tendstoGtTop6 G.antitone7
    rw [G.bot15, CRL.val_bot] at lim
    exact CRL.aEqBot (ge_of_tendsto' lim fun i => (FMS.powSucc (iInf_le P i)).trans (hLim i).le)
section Pair
variable {G} {G':SASupp2 M} (h: ∀ i, G'.valStrictBd2 i = G.valStrictBd2 i)
include h
/-- 推出G.π a*G'.π b=0 -/
theorem mulEqZero18 {a b:ℤ} (hab:b < a):G.π a*G'.π b = 0 :=
  mulEqZero42 G ((G'.leSupLeLe2 hab).trans (h a).le) le_rfl
/-- 改写得G.π i*G'.π i*G.π i=G.π i -/
theorem mul297 (i:ℤ):G.π i*G'.π i*G.π i = G.π i := by
  rw [← mul167 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [mulEqZero18 h hd, zero_mul]
  · rw [mul_assoc, mulEqZero18 (fun i => (h i).symm) hd, mul_zero]
variable {u w:M.toSMS.saEnd} (hu: ∀ i, u*G.π i = G'.π i*G.π i)
include hu
/-- 改写得w*u=1 -/
theorem mulEqOne43 (hw: ∀ i, w*G'.π i = G.π i*G'.π i):w*u = 1 := G.fEqG fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, mul297 h, one_mul]
/-- 把sub3化为G'.oneLeRk -/
theorem mulSupCongrEq (i:ℤ):(G.oneLeRk i).sub3 u = G'.oneLeRk i := by
  rw [G.mul142]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ mulBd24 _ _) ?_
  rw [hu]
  exact (congrArg intgGtNorm (mul297 (fun i => (h i).symm) l)).ge.trans (mulBd24 _ _)
/-- 改写得G.π a*u*G.π b=0 -/
theorem mulEqZero20 {a b:ℤ} (hab:b < a):G.π a*u*G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, mulEqZero18 h hab, zero_mul]
/-- 改写得G.π a*u*G.π a=G.π a -/
theorem mul269 (a:ℤ):G.π a*u*G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, mul297 h]
omit hu in
/-- 分情形得G.π a*w*G.π b=0 -/
theorem mulEqZero16 (hw: ∀ i, w*G'.π i = G.π i*G'.π i) {a b:ℤ} (hab:b < a) :
    G.π a*w*G.π b = 0 := mulEqZero7 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, mulEqZero18 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.suppE a d hd, zero_mul, zero_mul]
end Pair
end APF.ResGeo.IdemStab
end
end

/- P.M96492 -/
section
open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace APF.ResGeo.DiracFin
/-- 要求ν (Ico a (a+g))≤m -/
def UnivFilterH (ν:Measure ℝ) (g:ℝ) (m:ℝ≥0∞):Prop := ∀ a, ν (Ico a (a+g)) ≤ m
/-- 线性组合得UnivFilterH ν g' m -/
theorem UnivFilterH.mono {ν:Measure ℝ} {g g':ℝ} {m:ℝ≥0∞} (h:UnivFilterH ν g m) (le:g' ≤ g):UnivFilterH ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)
/-- 用外延性，将Ico展开为积分 -/
theorem ico7 (μ ν:Measure ℝ) [SFinite ν] (a g:ℝ) :
    (μ ∗ ν) (Ico a (a+g)) = ∫⁻ x, ν (Ico (a-x) (a-x+g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
/-- 化简得UnivFilterH (μ ∗ ν) g m -/
theorem UnivFilterH.icoMono {ν:Measure ℝ} [SFinite ν] {g:ℝ} {m:ℝ≥0∞} (h:UnivFilterH ν g m) (μ:Measure ℝ)
    [IsProbabilityMeasure μ]:UnivFilterH (μ ∗ ν) g m := fun a => by
  rw [ico7]
  simpa using lintegral_mono (μ := μ) fun x => h (a-x)
/-- 线性组合传递UnivFilterH条件 -/
theorem UnivFilterH.mesAux19 {ν:Measure ℝ} [SFinite ν] {c:ℝ} (hc:0 ≤ c) {m:ℝ≥0∞} (h:UnivFilterH ν (2*c) m) :
    UnivFilterH (ν ∗ mes8 (c*(1/2))) c (m/2) := fun a => by
  have split:ν (Ico (a-c*(1/2)) (a-c*(1/2)+c))+ν (Ico (a+c*(1/2)) (a+c*(1/2)+c)) =
      ν (Ico (a-c*(1/2)) (a-c*(1/2)+2*c)) := by
    rw [show a+c*(1/2) = a-c*(1/2)+c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, ico7, mes8, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2
/-- 逐分支定义mes15 -/
def mes15 (c:ℕ → ℝ):ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => mes15 c n ∗ mes8 (c n*(1/2))
/-- 给出点与超平面条件 -/
instance instIsProbMeasMeas (c:ℕ → ℝ): ∀ n, IsProbabilityMeasure (mes15 c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n+1 => have := instIsProbMeasMeas c n; inferInstanceAs (IsProbabilityMeasure (mes15 c n ∗ _))
variable {c:ℕ → ℝ} (pos: ∀ n, 0 ≤ c n) (sFinA: ∀ n, 2*c (n+1) ≤ c n)
include pos sFinA
/-- 由单调性验证UnivFilterH -/
theorem mesAux21 (n:ℕ):UnivFilterH (mes15 c n) (2*c n) (2⁻¹^n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹:ℝ≥0∞) n ▸ (ih.mesAux19 (pos n)).mono (sFinA n)
/-- 用mesAux21推出UnivFilterH -/
theorem mesAux13 {n m:ℕ} (h:n ≤ m):UnivFilterH (mes15 c m) (2*c n) (2⁻¹^n) := by
  induction m, h using Nat.le_induction with
  | base => exact mesAux21 pos sFinA n
  | succ m _ ih => rw [mes15, Measure.conv_comm]; exact ih.icoMono _
end APF.ResGeo.DiracFin
end
end

/- P.M90368 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K]
/-- 规定Action的结构 -/
structure Action (G:Type) [Group G] (M:FMS.{0} K) extends SMS.Action G M.toSMS where
  rank_hom_app: ∀ g ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := M) ((hom g).app ι S) = FMS.rank S
variable {G G':Type} [Group G] [Group G'] {M N P:FMS.{0} K}
/-- 由FMS.mapF构造smul -/
def Action.smul (a:Action G M) (g:G) (x:M.F):M.F := FMS.mapF (a.hom g) (a.rank_hom_app g Unit) x
/-- 由g和A构造comp -/
def Action.comp (a:Action G M) (ρ:G' →* G):Action G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  rank_hom_app g := a.rank_hom_app (ρ g)
/-- 按定义，将smul写作a.smul值 -/
@[simp] theorem Action.subAppEq (a:Action G M) (ρ:G' →* G) (g x):(a.comp ρ).smul g x = a.smul (ρ g) x := rfl
/-- ZCom含zMod_5等字段 -/
structure ZCom (a:Action G M) (b:Action G N) extends FMS.LaxHom M N where
  zMod_5: ∀ g ι [Fintype ι] (S:M.Sub ι), app ι ((a.hom g).app ι S) = (b.hom g).app ι (app ι S)
/-- ZApp含hom及logAbs -/
structure ZApp (a:Action G M) (b:Action G N) where
  hom:M.toSMS.Hom N.toSMS
  logAbs: ∀ ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := N) (hom.app ι S) = FMS.rank S
  zMod_5: ∀ g ι [Fintype ι] (S:M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a:Action G M} {b:Action G N} {c:Action G P}
/-- 取lmIff为d.toLaxHom.mapF x -/
def ZCom.lmIff (d:ZCom a b) (x:M.F):N.F := d.toLaxHom.mapF x
/-- 由FMS.mapF构造lmIff -/
def ZApp.lmIff (i:ZApp a b) (x:M.F):N.F := FMS.mapF i.hom (i.logAbs Unit) x
/-- 把φ.app化为直和 -/
theorem app42 (φ:M.toSMS.Hom N.toSMS) {ι κ:Type} [Fintype ι] [Fintype κ] (A:M.Sub ι) (B:M.Sub κ) :
    φ.app (ι ⊕ κ) (A.directSum B) = (φ.app ι A).directSum (φ.app κ B) := φ.app9 A B
/-- 由rank_app和A构造valPolyLe -/
def ZApp.valPolyLe (i:ZApp a b):ZCom a b where
  app ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  rank_app := i.logAbs
  app_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.app_map t A).ge
  le_comap t B := (i.hom.app_comap t B).le
  app_directSum A B := app42 i.hom A B
  zMod_5 := i.zMod_5
/-- 推出i.valPolyLe.lmIff x=i.lmIff x -/
@[simp] theorem ZApp.appGt (i:ZApp a b) (x):i.valPolyLe.lmIff x = i.lmIff x := rfl
/-- 以映射复合构造trans -/
def ZCom.trans (d:ZCom a b) (d':ZCom b c):ZCom a c where
  app ι _ := (d'.app ι).comp (d.app ι)
  rank_app ι _ A := (d'.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, d'.app_top]
  map_le t A := (d'.map_le t _).trans ((d'.app _).mono (d.map_le t A))
  le_comap t B := ((d'.app _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, d'.app_directSum]
  zMod_5 g ι _ S := by simp [d.zMod_5, d'.zMod_5]
/-- 按定义，将lmIff写作d'.lmIff值 -/
@[simp] theorem ZCom.appEq (d:ZCom a b) (d':ZCom b c) (x) :
    (d.trans d').lmIff x = d'.lmIff (d.lmIff x) := rfl
/-- 以映射复合构造trans -/
def ZApp.trans (i:ZApp a b) (i':ZApp b c):ZApp a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           app_map t A := by simp [i.hom.app_map, i'.hom.app_map]
           app_comap t A := by simp [i.hom.app_comap, i'.hom.app_comap] }
  logAbs ι _ S := (i'.logAbs ι _).trans (i.logAbs ι S)
  zMod_5 g ι _ S := by simp [i.zMod_5, i'.zMod_5]
/-- 按定义，将lmIff写作i'.lmIff值 -/
@[simp] theorem ZApp.appEq (i:ZApp a b) (i':ZApp b c) (x):(i.trans i').lmIff x = i'.lmIff (i.lmIff x) := rfl
/-- 由hom构造reflA -/
def ZApp.reflA (a:Action G M):ZApp a a where
  hom := { app _ι _ := BoundedLatticeHom.id _, app_map _ _ := rfl, app_comap _ _ := rfl }
  logAbs _ _ _ := rfl
  zMod_5 _ _ _ _ := rfl
/-- 按定义得(ZApp.reflA a).lmIff x=x -/
@[simp] theorem ZApp.reflEqX (x):(ZApp.reflA a).lmIff x = x := rfl
/-- 定义rkBd -/
def ZCom.rkBd (d:ZCom a b) (ρ:G' →* G):ZCom (a.comp ρ) (b.comp ρ) :=
  { d.toLaxHom with zMod_5 := fun g => d.zMod_5 (ρ g) }
/-- 定义rkBd -/
def ZApp.rkBd (i:ZApp a b) (ρ:G' →* G):ZApp (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, logAbs := i.logAbs, zMod_5 := fun g => i.zMod_5 (ρ g) }
/-- 推出(d.rkBd ρ).lmIff x=d.lmIff x -/
@[simp] theorem ZCom.rkBd6 (d:ZCom a b) (ρ:G' →* G) (x):(d.rkBd ρ).lmIff x = d.lmIff x := rfl
/-- 推出(i.rkBd ρ).lmIff x=i.lmIff x -/
@[simp] theorem ZApp.rkBd6 (i:ZApp a b) (ρ:G' →* G) (x):(i.rkBd ρ).lmIff x = i.lmIff x := rfl
/-- 逐点得a.smul 1 x=x -/
theorem Action.xId9 (x:M.F):a.smul 1 x = x := L2F.ext (funext fun _ => a.one Unit _)
/-- 逐点核对a.smul的等式 -/
theorem Action.mul47 (g h) (x:M.F):a.smul (g*h) x = a.smul g (a.smul h x) :=
  L2F.ext (funext fun _ => a.mul g h Unit _)
/-- 用外延性求d.lmIff的值 -/
theorem ZCom.zModEq (d:ZCom a b) (g x):d.lmIff (a.smul g x) = b.smul g (d.lmIff x) :=
  L2F.ext (funext fun _ => d.zMod_5 g Unit _)
/-- 用外延性求i.lmIff的值 -/
theorem ZApp.zModEq (i:ZApp a b) (g x):i.lmIff (a.smul g x) = b.smul g (i.lmIff x) :=
  L2F.ext (funext fun _ => i.zMod_5 g Unit _)
/-- 改写得N.mass=M.mass -/
theorem subAppEq2 (d:FMS.LaxHom M N):N.mass = M.mass := by
  rw [FMS.mass, FMS.mass, ← d.rank_app Unit ⊤, d.app_top]
section rep9
variable (φ:M.toSMS.Hom N.toSMS) (h: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
/-- 推出Isometry (FMS.mapF φ h) -/
theorem isoCone2:Isometry (FMS.mapF φ h) := FMS.isoCone φ h
/-- 映射后cPair不变 -/
theorem mat20 (x y):cPair (FMS.mapF φ h x) (FMS.mapF φ h y) = cPair x y := FMS.mat20 φ h x y
/-- 核对mapF对半径的影响 -/
theorem coneE4 (x):radius (FMS.mapF φ h x) = radius x := (L2F.mat18 _ _ _ x x).2
/-- mapF与box换序 -/
theorem coneE (x y):FMS.mapF φ h (APF.RMA.box x y) = (APF.RMA.box (FMS.mapF φ h x) (FMS.mapF φ h y)) := FMS.coneE φ h x y
/-- 证明mapF与数乘相容 -/
theorem cone2 (t:ℝ≥0) (x):FMS.mapF φ h (t • x) = t • FMS.mapF φ h x := L2F.lipschitzOneEq _ _ _ t x
/-- 推出FMS.mapF φ h 0=0 -/
theorem coneEqZero:FMS.mapF φ h 0 = 0 := FMS.coneEqZero φ h
/-- 推出(FMS.mapF φ h x).mom1=x.mom1 -/
theorem coneE5 (x):(FMS.mapF φ h x).mom1 = x.mom1 := FMS.coneE5 φ h x
/-- 把FMS.mapF化为L2F.ofLatEl -/
theorem coneEqApp2 (S):FMS.mapF φ h (L2F.ofLatEl S) = L2F.ofLatEl (φ.app Unit S) := L2F.stepIteEq _ _ _ S
/-- mapF与truncate换序 -/
theorem cone6 (A x):FMS.mapF φ h (L2F.truncate A x) = L2F.truncate A (FMS.mapF φ h x) :=
  L2F.stepIteEq2 _ _ _ A x
/-- 用L2F.IsOpp x y刻画L2F.IsOpp -/
theorem cone5 {x y}:L2F.IsOpp (FMS.mapF φ h x) (FMS.mapF φ h y) ↔ L2F.IsOpp x y := FMS.coneIff φ h
/-- 用L2F.stepCan x y z刻画stepCan -/
theorem cone4 {x y z} :
    L2F.stepCan (FMS.mapF φ h x) (FMS.mapF φ h y) (FMS.mapF φ h z) ↔ L2F.stepCan x y z := by
  refine forall_congr' fun t => ?_
  rw [L2F.PairingsAt, L2F.PairingsAt, FMS.coneEqApp, ← coneEqApp2 φ h, mat20, mat20]
end rep9
section leComap
variable (d:FMS.LaxHom M N)
/-- 用cPair控制cPair x y -/
theorem matBd10 (x y):cPair x y ≤ cPair (d.mapF x) (d.mapF y) := (L2F.mat18 _ _ _ x y).1
/-- d.mapF x换成x不改变半径 -/
theorem matWithEq (x):radius (d.mapF x) = radius x := (L2F.mat18 _ _ _ x x).2
/-- 推出LipschitzWith 1 d.mapF -/
theorem lipschitzWith3:LipschitzWith 1 d.mapF := L2F.lipschitzWithA _ (d.rank_app Unit) (d.app_top Unit)
/-- 证明mapF与数乘相容 -/
theorem matEq (t:ℝ≥0) (x):d.mapF (t • x) = t • d.mapF x := L2F.lipschitzOneEq _ _ _ t x
/-- 推出(d.mapF x).mom1=x.mom1 -/
theorem matAntisymmEq (x):(d.mapF x).mom1 = x.mom1 := L2F.msSndEq _ _ _ x
/-- 推出(d.mapF x).rankMes=x.rankMes -/
theorem matAntisymmEq2 (x):(d.mapF x).rankMes = x.rankMes := L2F.stepIdEq _ _ _ x
/-- 双向比较证mapF与box换序 -/
theorem antisymmBdEq {x y} (h:cPair (d.mapF x) (d.mapF y) ≤ cPair x y):d.mapF (APF.RMA.box x y) = (APF.RMA.box (d.mapF x) (d.mapF y)) :=
  L2F.distIdEq _ _ _ x y (h.antisymm (matBd10 d x y))
/-- 改写得L2F.IsOpp x y -/
theorem matMatBd {x y} (h:L2F.IsOpp (d.mapF x) (d.mapF y)):L2F.IsOpp x y := by
  obtain ⟨hn, hi, -⟩ := mat21 h
  rw [matWithEq, matWithEq] at hn
  rw [matWithEq] at hi
  exact valEqZero68 hn (hi ▸ matBd10 d x y)
/-- 线性组合传递L2F.stepCan条件 -/
theorem mat36 {x x' z} (h:L2F.IsOpp (d.mapF x) (d.mapF x')) (hz:L2F.stepCan x x' z) :
    L2F.stepCan (d.mapF x) (d.mapF x') (d.mapF z) ∧ cPair (d.mapF z) (d.mapF x) = cPair z x ∧
      cPair (d.mapF z) (d.mapF x') = cPair z x' := by
  have h₀ := ((matMatBd d h).sEqStep z).1 hz
  have h₁ := h.matNonpos (d.mapF z)
  have h₂ := matBd10 d z x
  have h₃ := matBd10 d z x'
  exact ⟨(h.sEqStep _).2 (by linarith), by linarith, by linarith⟩
end leComap
/-- 线性组合传递L2F.stepCan条件 -/
theorem matNonposMat {L:Type*} [CRL L] {x x' n n':L2F L} (hx:L2F.IsOpp x x') (hn:L2F.IsOpp n n')
    (h:L2F.stepCan n n' x) (h':L2F.stepCan n n' x'):L2F.stepCan x x' n ∧ L2F.stepCan x x' n' := by
  have h₁ := (hn.sEqStep x).1 h
  have h₂ := (hn.sEqStep x').1 h'
  have h₃ := hx.matNonpos n
  have h₄ := hx.matNonpos n'
  rw [matE x, matE x] at h₁
  rw [matE x', matE x'] at h₂
  exact ⟨(hx.sEqStep n).2 (by linarith), (hx.sEqStep n').2 (by linarith)⟩
/-- FamInter含M及a -/
structure FamInter (K:Type) [Field K] (G:Type) [Group G]:Type 1 where
  M:FMS.{0} K
  a:Action G M
  one:M.mass = 1
/-- 以映射复合构造rkBd -/
abbrev FamInter.rkBd (O:FamInter K G) (ρ:G' →* G):FamInter K G' := ⟨O.M, O.a.comp ρ, O.one⟩
/-- MetDep含src及tgt -/
structure MetDep (K:Type) [Field K] (G:Type) [Group G]:Type 1 where
  src:FamInter K G
  tgt:FamInter K G
  d:ZCom src.a tgt.a
/-- 组合MetDep数据得到rkBd -/
abbrev MetDep.rkBd (S:MetDep K G) (ρ:G' →* G):MetDep K G' := ⟨S.src.rkBd ρ, S.tgt.rkBd ρ, S.d.rkBd ρ⟩
/-- 以O为首项构造dAt -/
abbrev FamInter.dAt (O:FamInter K G):MetDep K G := ⟨O, O, (ZApp.reflA O.a).valPolyLe⟩
/-- Ext含i及i' -/
structure Ext (S T:MetDep K G) where
  i:ZApp S.src.a T.src.a
  i':ZApp S.tgt.a T.tgt.a
  comm: ∀ x, T.d.lmIff (i.lmIff x) = i'.lmIff (S.d.lmIff x)
/-- 组合Ext数据得到reflA -/
def Ext.reflA (S:MetDep K G):Ext S S := ⟨ZApp.reflA _, ZApp.reflA _, fun _ => rfl⟩
/-- 组合Ext数据得到trans -/
def Ext.trans {S T U:MetDep K G} (E:Ext S T) (E':Ext T U):Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
/-- 组合Ext数据得到rkBd -/
def Ext.rkBd {S T:MetDep K G} (E:Ext S T) (ρ:G' →* G):Ext (S.rkBd ρ) (T.rkBd ρ) :=
  ⟨E.i.rkBd ρ, E.i'.rkBd ρ, E.comm⟩
/-- 要求存在N满足各项条件 -/
def SublatticeIsCompl (a:Action G M):Prop :=
  ∀ u:M.F, (∀ g, a.smul g u = u) → ∃ (N:FMS.{0} K) (φ:M.toSMS.Hom N.toSMS)
    (h: ∀ ι [Fintype ι] (A:M.Sub ι), FMS.rank (M := N) (φ.app ι A) = FMS.rank A) (u':N.F),
    L2F.IsOpp (FMS.mapF φ (h Unit) u) u' ∧ ∀ x, L2F.stepCan (FMS.mapF φ (h Unit) u) u' (FMS.mapF φ (h Unit) x)
end APF.ResGeo
end
end

/- P.M65106 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X Y:Type*} [MetricSpace X] [RMA X] [CAT0 X] [MetricSpace Y] [RMA Y] [CAT0 Y]
/-- 要求存在f满足各项条件 -/
def IsoEquiv (x:ℕ → X):Prop :=
  ∀ i j, ∃ f:X → X, Isometry f ∧ (∀ (c:ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
/-- 给出模型公理条件 -/
def trdegEqCardinal (x:ℕ → X):X := haveI:Nonempty X := ⟨0⟩; limUnder atTop (distUnder x)
/-- 逐分支定义succAdd -/
def succAdd (x:ℕ → X):ℕ → X
  | 0 => 0
  | n+1 => (APF.RMA.box (succAdd x n) (x n))
/-- 归纳得succAdd x n=succBoxMem x n -/
theorem succAddEq (x:ℕ → X) (n:ℕ):succAdd x n = succBoxMem x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succAdd, succBoxMem, ih]
/-- 将succAdd化为数乘 -/
theorem add294 (x:ℕ → X) (n:ℕ):succAdd x (n+1) = ((n:ℝ≥0)+1) • distUnder x n := by
  rw [add52, succAddEq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
/-- 用cPair控制和式 -/
theorem rangeLeMat3 (x:ℕ → X) (n:ℕ) (ξ:X): ∑ i ∈ Finset.range n, cPair (x i) ξ ≤ cPair (succAdd x n) ξ := by
  simpa only [succAddEq, matE ξ] using rangeLeMat ξ x n
variable {x:ℕ → X}
/-- 要求DistEqVar含dist_eq及var -/
private structure DistEqVar (x:ℕ → X) (p:X):Prop where
  dist_eq: ∀ i, dist p (x i) = dist p (x 0)
  var: ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p^2+dist p (x 0)^2 ≤ r^2
omit [CAT0 X] in
/-- 化简得f 0=0 -/
private theorem valEqZero691 {f:X → X} (hs: ∀ (c:ℝ≥0) y, f (c • y) = c • f y):f 0 = 0 := by
  simpa using hs 0 0
omit [CAT0 X] in
/-- 改写得radius (x i)=radius (x 0) -/
theorem IsoEquiv.amEqSupp (h:IsoEquiv x) (i:ℕ):radius (x i) = radius (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [radius, radius, ← hf.dist_eq (x 0), hx, valEqZero691 hs, Equiv.swap_apply_left]
omit [RMA X] [CAT0 X] in
/-- 改写得dist y (x i)=dist y (x j) -/
private theorem dist115 {f:X → X} (hf:Isometry f) {i j:ℕ} (hx: ∀ n, f (x n) = x (Equiv.swap i j n))
    {y:X} (hy:f y = y):dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]
/-- 由haveI构造grpOverP1299 -/
private def grpOverP1299 (x:ℕ → X) (n:ℕ):X :=
  haveI:Nonempty X := ⟨0⟩; distInter (Finset.range (n+1)) (fun _ => 1/((n:ℝ)+1)) x
/-- 改写证有限和为一 -/
private theorem rangeEqOne3 (n:ℕ): ∑ _i ∈ Finset.range (n+1), 1/((n:ℝ)+1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]
/-- 分类证x i换成x 0不改变距离 -/
private theorem IsoEquiv.dist129 (h:IsoEquiv x) {n i:ℕ} (hi:i ≤ n) :
    dist (grpOverP1299 x n) (x i) = dist (grpOverP1299 x n) (x 0) := by
  have:Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist115 hf hx ?_
  have pos: ∀ k ∈ Finset.range (n+1), 0 ≤ 1/((n:ℝ)+1) := fun _ _ => by positivity
  rw [grpOverP1299, kRangeGt _ _ _ pos (rangeEqOne3 n) hf]
  simp only [hx]
  refine sumBGt _ _ _ pos (rangeEqOne3 n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega
/-- 逐项相加控制距离 -/
private theorem IsoEquiv.distLeRange4 (h:IsoEquiv x) (n:ℕ) (y:X):dist y (grpOverP1299 x n)^2+dist (grpOverP1299 x n) (x 0)^2 ≤
    1/((n:ℝ)+1) * ∑ i ∈ Finset.range (n+1), dist y (x i)^2 := by
  have:Nonempty X := ⟨0⟩
  have var:dist y (grpOverP1299 x n)^2 + ∑ i ∈ Finset.range (n+1), 1/((n:ℝ)+1)*dist (grpOverP1299 x n) (x i)^2 ≤ _ :=
    distBd36 _ _ x (fun _ _ => by positivity) (rangeEqOne3 n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.dist129 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, rangeEqOne3, one_mul, ← Finset.mul_sum] at var
  exact var
/-- 逐项时用r^2控制和 -/
private theorem IsoEquiv.distLePow49 (h:IsoEquiv x) (n:ℕ) {y:X} {r:ℝ} (hy: ∀ i ≤ n, dist y (x i) = r) :
    dist y (grpOverP1299 x n)^2+dist (grpOverP1299 x n) (x 0)^2 ≤ r^2 := by
  have var := h.distLeRange4 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, rangeEqOne3, one_mul] at var
/-- 改写得CauchySeq (grpOverP1299 x) -/
private theorem IsoEquiv.cauchyOver (h:IsoEquiv x):CauchySeq (grpOverP1299 x) := by
  have step: ∀ {n m}, n ≤ m →
      dist (grpOverP1299 x m) (grpOverP1299 x n)^2+dist (grpOverP1299 x n) (x 0)^2 ≤ dist (grpOverP1299 x m) (x 0)^2 :=
    fun hnm => h.distLePow49 _ fun i hi => h.dist129 (hi.trans hnm)
  have mono:Monotone fun n => dist (grpOverP1299 x n) (x 0)^2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (grpOverP1299 x m) (grpOverP1299 x n))]
  have bdd:BddAbove (Set.range fun n => dist (grpOverP1299 x n) (x 0)^2) := by
    refine ⟨radius (x 0)^2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.distLePow49 n (y := 0) fun i _ => (dist_comm _ _).trans (h.amEqSupp i)
    linarith [sq_nonneg (dist 0 (grpOverP1299 x n))]
  have rangeBd2 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at rangeBd2 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := rangeBd2 (ε^2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]
/-- 逐项比较得∃p,DistEqVar x p -/
private theorem IsoEquiv.evalEqMvP (h:IsoEquiv x): ∃ p, DistEqVar x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchyOver
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.dist129 hn
  · have intCoeff:Tendsto (fun i => max (dist y (x i)^2) (r^2)) atTop (𝓝 (r^2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (intCoeff.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.distLeRange4 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)
omit [RMA X] [CAT0 X] in
/-- 线性组合证双向比较得y=p -/
private theorem DistEqVar.yEqP {p y:X} (hp:DistEqVar x p)
    (hy: ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)):y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
omit [RMA X] [CAT0 X] in
/-- 改写得f p=p -/
private theorem DistEqVar.isLocRingId {p:X} (hp:DistEqVar x p) {f:X → X} (hf:Isometry f)
    (hx: ∀ᶠ i in atTop, f (x i) = x i):f p = p := by
  refine hp.yEqP ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]
/-- 最终有Equiv.swap i j n=n -/
private theorem equivEqN2 (i j:ℕ): ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
omit [CAT0 X] in
/-- 用幂控制和 -/
private theorem DistEqVar.distBd274 {p y:X} (hp:DistEqVar x p) (h:IsoEquiv x) {i:ℕ}
    (hy: ∀ᶠ j in atTop, ∀ f:X → X, Isometry f → (∀ (c:ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p^2+dist p (x i)^2 ≤ dist y (x i)^2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist115 hf hx (hj f hf hs hx)).le
/-- 用商控制幂 -/
private theorem DistEqVar.distBd148 {p:X} (hp:DistEqVar x p) (h:IsoEquiv x) (n:ℕ) :
    dist (distUnder x n) p^2 ≤ dist p (x 0)^2/(n+1) := by
  refine distLePow9 n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.distBd274 h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [succDistGt hf]
  refine distLeR3 i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]
/-- 化简证(distUnder的收敛性 -/
private theorem DistEqVar.tendstoGtTop5 {p:X} (hp:DistEqVar x p) (h:IsoEquiv x):Tendsto (distUnder x) atTop (𝓝 p) := by
  have hkjA:Tendsto (fun n:ℕ => √(dist p (x 0)^2/(n+1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0)^2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.distBd148 h n)) hkjA)
/-- 推出DistEqVar x (trdegEqCardinal x) -/
private theorem IsoEquiv.limUnderEq (h:IsoEquiv x):DistEqVar x (trdegEqCardinal x) := by
  obtain ⟨p, hp⟩ := h.evalEqMvP
  rwa [trdegEqCardinal, (hp.tendstoGtTop5 h).limUnder_eq]
/-- 用商控制幂 -/
theorem IsoEquiv.distBd148 (h:IsoEquiv x) (n:ℕ) :
    dist (distUnder x n) (trdegEqCardinal x)^2 ≤ dist (x 0) (trdegEqCardinal x)^2/(n+1) := by
  rw [dist_comm (x 0)]
  exact h.limUnderEq.distBd148 h n
/-- (distUnder的收敛性 -/
theorem IsoEquiv.tendstoGtTop5 (h:IsoEquiv x):Tendsto (distUnder x) atTop (𝓝 (trdegEqCardinal x)) := h.limUnderEq.tendstoGtTop5 h
/-- 核对f与trdegEqCardinal相等 -/
theorem IsoEquiv.isoEquivEq (h:IsoEquiv x) {f:X → X} (hf:Isometry f) (hx: ∀ᶠ i in atTop, f (x i) = x i) :
    f (trdegEqCardinal x) = trdegEqCardinal x := h.limUnderEq.isLocRingId hf hx
/-- 由单调性求f的值 -/
theorem IsoEquiv.monoMatEq (h:IsoEquiv x) {f:X → X} (hf:Isometry f) {i j:ℕ}
    (hx: ∀ n, f (x n) = x (Equiv.swap i j n)):f (trdegEqCardinal x) = trdegEqCardinal x :=
  h.isoEquivEq hf ((equivEqN2 i j).mono fun n hn => by rw [hx, hn])
/-- 线性组合，将cPair化为幂 -/
theorem IsoEquiv.matEqPow11 (h:IsoEquiv x) (i:ℕ):cPair (x i) (trdegEqCardinal x) = radius (trdegEqCardinal x)^2 := by
  have mvPEqLam: ∀ t:ℝ≥0, dist (t • trdegEqCardinal x) (trdegEqCardinal x)^2+dist (trdegEqCardinal x) (x i)^2 ≤ dist (t • trdegEqCardinal x) (x i)^2 := fun t =>
    h.limUnderEq.distBd274 h (.of_forall fun j f hf hs hx => by rw [hs, h.monoMatEq hf hx])
  have h₀ := mvPEqLam 0
  have h₂ := mvPEqLam 2
  simp only [intIoi, val3, mat4, matEqPow, matE (trdegEqCardinal x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
/-- 环化简，把幂化为差 -/
theorem IsoEquiv.distEqPow5 (h:IsoEquiv x) (i:ℕ):dist (x i) (trdegEqCardinal x)^2 = radius (x 0)^2-radius (trdegEqCardinal x)^2 := by
  rw [intIoi, h.matEqPow11, h.amEqSupp]; ring
/-- 比较radius第1参数的影响 -/
theorem IsoEquiv.leLeNonnegLe (h:IsoEquiv x):radius (trdegEqCardinal x) ≤ radius (x 0) :=
  le_of_sq_le_sq (by linarith [h.distEqPow5 0, sq_nonneg (dist (x 0) (trdegEqCardinal x))]) (valNN _)
/-- 由单调性得trdegEqCardinal x∈C -/
theorem IsoEquiv.cMem2 (h:IsoEquiv x) {C:Set X} (hC:ClNonemp C) (hx: ∀ᶠ i in atTop, x i ∈ C):trdegEqCardinal x ∈ C := by
  have:proj C (trdegEqCardinal x) = trdegEqCardinal x := by
    refine h.limUnderEq.yEqP (hx.mono fun i hi => ?_)
    have := (lipschitzProj hC).dist_le_mul (trdegEqCardinal x) (x i)
    rwa [projEqX hC hi, NNReal.coe_one, one_mul, h.limUnderEq.dist_eq] at this
  exact this ▸ projMem hC _
set_option maxHeartbeats 800000 in
/-- 验证条件集满足ClNonemp -/
theorem matBd179 {ξ:X} {t:ℝ} (ne: ∃ z, t ≤ cPair z ξ):ClNonemp {z | t ≤ cPair z ξ} := by
  refine ⟨isClosed_le continuous_const (contGtMat.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := mat147 ξ y z s hs
  simp only [Set.mem_ofPred_eq, matE _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
/-- 用cPair控制t -/
theorem IsoEquiv.tLeMat (h:IsoEquiv x) {ξ:X} {t:ℝ} (ht: ∀ᶠ i in atTop, t ≤ cPair (x i) ξ):t ≤ cPair (trdegEqCardinal x) ξ :=
  h.cMem2 (matBd179 (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
/-- 改写传递IsoEquiv条件 -/
theorem IsoEquiv.impApplyEq (h:IsoEquiv x) (ι:ℕ ↪ ℕ):IsoEquiv (x ∘ ι) ∧ trdegEqCardinal (x ∘ ι) = trdegEqCardinal x := by
  have h':IsoEquiv (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const: ∀ i, dist (trdegEqCardinal (x ∘ ι)) (x i) = dist (trdegEqCardinal (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist115 hf hx (h'.isoEquivEq hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (equivEqN2 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.limUnderEq.yEqP (.of_forall fun i => ?_)⟩
  have := h'.limUnderEq.var (trdegEqCardinal x) _ (.of_forall fun k => (h.limUnderEq.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
/-- f与trdegEqCardinal换序 -/
theorem IsoEquiv.limTendstoEq (h:IsoEquiv x) {f:X → Y} (hf:Isometry f):f (trdegEqCardinal x) = trdegEqCardinal (f ∘ x) := by
  have lim:Tendsto (distUnder (f ∘ x)) atTop (𝓝 (f (trdegEqCardinal x))) :=
    ((hf.continuous.tendsto _).comp h.tendstoGtTop5).congr fun n => succDistGt hf x n
  exact lim.limUnder_eq.symm
/-- 改写证多项式估算得t≤0 -/
theorem tNonpos {ξ:X} {C t:ℝ} (h: ∀ n, radius (succAdd x n)^2 ≤ C*n) (ht: ∀ i, t ≤ cPair (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C*radius ξ^2/t^2) 0)
  have n0:(0:ℝ) < n := (le_max_right _ _).trans_lt hn
  have facBd:C*radius ξ^2 < n*t^2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low:n*t ≤ radius (succAdd x n)*radius ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((rangeLeMat3 x n ξ).trans ((le_abs_self _).trans (matLeMul _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (radius ξ))
  nlinarith [mul_lt_mul_of_pos_left facBd n0]
/-- IsoEquiv对数乘的封闭性 -/
private theorem IsoEquiv.add445 (h:IsoEquiv x) (r:ℝ≥0) :
    IsoEquiv (fun i => (APF.RMA.box (r • trdegEqCardinal x) (x i))) ∧ trdegEqCardinal (fun i => (APF.RMA.box (r • trdegEqCardinal x) (x i))) = (r+1) • trdegEqCardinal x := by
  have h':IsoEquiv fun i => (APF.RMA.box (r • trdegEqCardinal x) (x i)) := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.monoMatEq hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩: ∃ q, q = trdegEqCardinal fun i => (APF.RMA.box (r • trdegEqCardinal x) (x i)) := ⟨_, rfl⟩
  have split: ∀ y:X, (r+1) • y = (APF.RMA.box (r • y) y) := fun y => by rw [← add5, one_smul]
  have opTgt: ∀ i, dist q (APF.RMA.box (r • trdegEqCardinal x) (x i)) ≤ dist (trdegEqCardinal x) (x 0) := fun i => by
    have := h'.limUnderEq.var ((r+1) • trdegEqCardinal x) (dist (trdegEqCardinal x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.limUnderEq.dist_eq k] using distBd (r • trdegEqCardinal x) (trdegEqCardinal x) (r • trdegEqCardinal x) (x k))
    rw [← h'.limUnderEq.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne:r+1 ≠ 0 := by positivity
  have back:(r+1)⁻¹ • q = trdegEqCardinal x := by
    refine h.limUnderEq.yEqP (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r+1:ℝ≥0):ℝ)) ?_ (by positivity)
    have h₁ := distBd (r • trdegEqCardinal x) (x i) (r • x i) (x i)
    rw [dist_self, RMA.distE, h.limUnderEq.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (APF.RMA.box (r • trdegEqCardinal x) (x i)) ((r+1) • x i)
    rw [← RMA.distE, smul_inv_smul₀ ne]
    push_cast
    linarith [opTgt i]
  rw [← hq, ← back, smul_inv_smul₀ ne]
/-- 拆配对并提取半径平方 -/
private theorem mat121 (b y:X) (r:ℝ≥0):cPair b (APF.RMA.box (r • b) y) = r*radius b^2+cPair b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e:cPair (r • b) (APF.RMA.box (r • b) y) = radius (r • b)^2+cPair (r • b) y := by
    rw [cPair, powEqMat, dist4]; ring
  rw [mat4, mat4, val3] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)
/-- 用幂控制和 -/
private theorem IsoEquiv.matLeDist8 (h:IsoEquiv x) {n:ℕ} {y:X}
    (hy: ∀ᶠ j in atTop, ∀ f:X → X, Isometry f → (∀ (c:ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r:ℝ≥0) :
    radius (x n)^2+radius y^2-2*cPair y (trdegEqCardinal x) ≤ dist (APF.RMA.box (r • trdegEqCardinal x) (x n)) (APF.RMA.box (r • trdegEqCardinal x) y)^2 := by
  obtain ⟨h', e⟩ := h.add445 r
  have le:cPair (APF.RMA.box (r • trdegEqCardinal x) (x n)) (APF.RMA.box (r • trdegEqCardinal x) y) ≤ cPair ((r+1) • trdegEqCardinal x) (APF.RMA.box (r • trdegEqCardinal x) y) := by
    refine e ▸ h'.tLeMat (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box: ∀ z, f (APF.RMA.box (r • trdegEqCardinal x) z) = (APF.RMA.box (r • trdegEqCardinal x) (f z)) := fun z => by
      rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.monoMatEq hf hx]
    rw [← mat120 hf (valEqZero691 hs) (APF.RMA.box (r • trdegEqCardinal x) (x j)), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [mat4, mat121] at le
  rw [intIoi, powEqMat, powEqMat, mat4, mat4, val3, matE _ (x n), h.matEqPow11, matE y]
  push_cast at le
  linarith
omit [RMA X] [RMA Y] in
/-- 用商控制幂 -/
private theorem distBd232 {c:X → Y} (hc:LipschitzWith 1 c) (u v:X) :
    dist (c (mid u v)) (mid (c u) (c v))^2 ≤ (dist u v^2-dist (c u) (c v)^2)/4 := by
  have mulReal:(1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist13 u v mulReal] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist16 u v mulReal] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := distBd20 (c u) (c v) (c (geodesicPt u v (1/2)))
  rw [mid] at ⊢
  linarith
section WinOK
variable {n n' y z:X} (o:(APF.RMA.box n n') = 0) (hy:BindD n n' y) (hz:BindD n n' z)
include o hy
/-- 验证模型公理的BindD -/
private theorem boxSmul (a:ℝ≥0):BindD n n' (APF.RMA.box y (a • n)) := hy.box o ((matSmul o).smul a)
/-- 改写证合并两次box运算 -/
private theorem add598 (a t:ℝ≥0):(APF.RMA.box (APF.RMA.box y (a • n)) ((a+t) • n')) = (APF.RMA.box y (t • n')) := by
  have o':(APF.RMA.box n' n) = 0 := (boxMidEqL _ _).trans o
  rw [← (BindD.add25 o' (boxSmul o hy a).symm a t).1, BindD.equivEqZero (valEqZero12 o a) (hy.stepH a)]
include hz
/-- 把box嵌套改为左结合 -/
private theorem add483 (a t:ℝ≥0):(APF.RMA.box (APF.RMA.box y (a • n)) (APF.RMA.box z (t • n))) = (APF.RMA.box (APF.RMA.box y z) ((a+t) • n)) := by
  rw [← BindD.elimA (valEqZero12 o t) ((boxSmul o hy a).stepH t) (hz.stepH t), boxMidEqL _ z,
    ← BindD.elimA (valEqZero12 o a) (hz.stepH a) (hy.stepH a), boxMidEqL z, (BindD.add25 o (hy.box o hz) a t).1]
end WinOK
/-- 要求EqnH含evalBd及smul -/
private structure EqnH (c:X → Y) (b:X) (b':Y):Prop where
  evalBd:LipschitzWith 1 c
  smul: ∀ (a:ℝ≥0) y, c (a • y) = a • c y
  amEqSupp: ∀ y, radius (c y) = radius y
  topA:(APF.RMA.box (c b) b') = 0
  par: ∀ y, BindD (c b) b' (c y)
  lowE: ∀ y, cPair (c y) (c b) = cPair y b
  dist_eq: ∀ y z, Tendsto (fun r:ℝ≥0 => dist (APF.RMA.box (r • b) y) (APF.RMA.box (r • b) z)) atTop (𝓝 (dist (c y) (c z)))
namespace EqnH
variable {c:X → Y} {b:X} {b':Y}
/-- 推出(APF.RMA.box b' (c b))=0 -/
private theorem valEqZero32 (hc:EqnH c b b'):(APF.RMA.box b' (c b)) = 0 := (boxMidEqL _ _).trans hc.topA
/-- 改写证c与box换序 -/
private theorem evalSmulEq (hc:EqnH c b b') (y:X) (r:ℝ≥0):c (APF.RMA.box y (r • b)) = (APF.RMA.box (c y) (r • c b)) := by
  rw [boxMidEq hc.evalBd hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, hc.amEqSupp, hc.amEqSupp, hc.smul, matE2,
    matE2, hc.lowE]
/-- 改写证线性组合证极限为零 -/
private theorem tendstoGeDist (hc:EqnH c b b') (y z:X):Tendsto (fun r:ℝ≥0 =>
    dist (c (APF.RMA.box (APF.RMA.box y (r • b)) (APF.RMA.box z (r • b)))) (APF.RMA.box (APF.RMA.box (c y) (c z)) ((r+r) • c b))) atTop (𝓝 0) := by
  have lim:Tendsto (fun r:ℝ≥0 => √(dist (APF.RMA.box (r • b) y) (APF.RMA.box (r • b) z)^2-dist (c y) (c z)^2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z)^2)).sqrt
    rwa [sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := distBd232 hc.evalBd (APF.RMA.box y (r • b)) (APF.RMA.box z (r • b))
  rw [hc.evalSmulEq, hc.evalSmulEq, BindD.distBd (valEqZero12 hc.topA r) ((hc.par y).stepH r) ((hc.par z).stepH r)]
    at this
  rw [← add483 hc.topA (hc.par y) (hc.par z), boxMidEqL _ y, boxMidEqL _ z]
  change dist (c ((2:ℝ≥0) • mid _ _)) ((2:ℝ≥0) • mid _ _)^2 ≤ _
  rw [hc.smul, RMA.distE, mul_pow, NNReal.coe_ofNat]
  linarith
/-- 改写证APF.RMA.box属于闭包 -/
private theorem clMem5 (hc:EqnH c b b') {𝒦:Set X} (hb: ∀ r:ℝ≥0, r • b ∈ 𝒦)
    (box: ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, (APF.RMA.box y z) ∈ 𝒦) {u v:Y}
    (hu:u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t:ℝ≥0, w = (APF.RMA.box (c y) (t • b'))})
    (hvAux:v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t:ℝ≥0, w = (APF.RMA.box (c y) (t • b'))}) :
    (APF.RMA.box u v) ∈ closure {w | ∃ y ∈ 𝒦, ∃ t:ℝ≥0, w = (APF.RMA.box (c y) (t • b'))} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := RMA.box) contGt hu hvAux ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim:Tendsto (fun r:ℝ≥0 => (APF.RMA.box (c (APF.RMA.box (APF.RMA.box y (r • b)) (APF.RMA.box z (r • b)))) ((r+r+(s+t)) • b'))) atTop
      (𝓝 (APF.RMA.box (APF.RMA.box (c y) (s • b')) (APF.RMA.box (c z) (t • b')))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendstoGeDist y z))
    rw [add483 hc.valEqZero32 (hc.par y).symm (hc.par z).symm,
      ← add598 hc.topA ((hc.par y).box hc.topA (hc.par z)) (r+r)]
    exact (distBd _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end EqnH
set_option maxHeartbeats 1000000 in
/-- 对m归纳证cPair非正 -/
private theorem IsoEquiv.matNonpos10 (h:IsoEquiv x) {c:X → Y} {b':Y} (hc:EqnH c (trdegEqCardinal x) b') (n:ℕ) :
    cPair (succAdd (fun i => (APF.RMA.box (c (x i)) b')) n) (APF.RMA.box (c (x n)) b') ≤ 0 := by
  let 𝒦:Set X := {y | ∀ f:X → X, Isometry f → (∀ (c:ℝ≥0) y, f (c • y) = c • f y) → f (trdegEqCardinal x) = trdegEqCardinal x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have mvPEqLam: ∀ r:ℝ≥0, r • trdegEqCardinal x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box: ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, (APF.RMA.box y z) ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem: ∀ m ≤ n, succAdd (fun i => (APF.RMA.box (c (x i)) b')) m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t:ℝ≥0, w = (APF.RMA.box (c y) (t • b'))} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, mvPEqLam 0, 0, by rw [hc.smul]; simp [succAdd]⟩
    | succ m ih =>
      exact hc.clMem5 mvPEqLam box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | cPair w (APF.RMA.box (c (x n)) b') ≤ 0}) ?_
    (isClosed_le (contGtMat.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var:radius (x n)^2+radius y^2-2*cPair y (trdegEqCardinal x) ≤ dist (c (x n)) (c y)^2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.matLeDist8 ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.monoMatEq hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next:BindD b' (c (trdegEqCardinal x)) (APF.RMA.box (c (x n)) b') := (hc.par _).symm.box hc.valEqZero32 (matSmul hc.valEqZero32)
  have level:cPair (APF.RMA.box (c (x n)) b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [BindD, hc.lowE, h.matEqPow11] at h₁
    rw [matE, BindD.matE15 hc.valEqZero32 (hc.par _).symm (matSmul hc.valEqZero32), matEqPow, (mat21 hc.topA).1, hc.amEqSupp,
      matE]
    linarith
  have h₂ := hc.par y
  rw [BindD, hc.lowE] at h₂
  rw [intIoi, hc.amEqSupp, hc.amEqSupp, matE (c _)] at var
  rw [Set.mem_ofPred_eq, matE, BindD.matBd (valEqZero12 hc.valEqZero32 t) ((hc.par y).symm.stepH t) (next.stepH t),
    matE2, level, matE, BindD.matBd hc.valEqZero32 (hc.par _).symm (hc.par y).symm]
  linarith
/-- 以乘n的积约束幂 -/
private theorem IsoEquiv.powLeDist9 (h:IsoEquiv x) {c:X → Y} {b':Y} (hc:EqnH c (trdegEqCardinal x) b') (n:ℕ) :
    radius (succAdd (fun i => (APF.RMA.box (c (x i)) b')) n)^2 ≤ n*dist (x 0) (trdegEqCardinal x)^2 := by
  induction n with
  | zero => simp [succAdd]
  | succ n ih =>
    have one:radius (APF.RMA.box (c (x n)) b')^2 = dist (x 0) (trdegEqCardinal x)^2 := by
      have h₁ := hc.par (x n)
      rw [BindD, hc.lowE, h.matEqPow11] at h₁
      rw [powEqMat, (mat21 hc.topA).1, hc.amEqSupp, hc.amEqSupp, h.amEqSupp, h.distEqPow5]
      linarith
    rw [succAdd, powEqMat, one]
    push_cast
    linarith [h.matNonpos10 hc n]
end Cone
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- 验证条件集满足ClNonemp -/
theorem smulStep2 {n n':M.F} (h:L2F.IsOpp n n'):ClNonemp {z | L2F.stepCan n n' z} := by
  simpa only [h.sEqStep, BindD] using clProj h
/-- 验证条件集满足ClNonemp -/
theorem matBd55 (u:M.F):ClNonemp {z | 0 ≤ cPair z u} := matBd179 ⟨0, (matEqZero2 u).ge⟩
/-- 以乘n的积约束幂 -/
theorem IsoEquiv.powLeDist6 {H:ℕ → M.F} (h:IsoEquiv H) {c:FMS.LaxHom M N} {b':N.F} (hc:FMS.TopSuccLe c (trdegEqCardinal H) b')
    (n:ℕ):radius (succAdd (fun i => (APF.RMA.box (c.mapF (H i)) b')) n)^2 ≤ n*dist (H 0) (trdegEqCardinal H)^2 :=
  h.powLeDist9 ⟨lipschitzWith3 c, matEq c, matWithEq c, hc.topA, fun y => (hc.topA.sEqStep _).1 (hc.comapBdL y),
    hc.lowE, hc.dist_eq⟩ n
end APF.ResGeo
end
end

/- P.M09226 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DistLePos
open RMA CAT0
section Lattice
variable {L:Type*} [CRL L]
/-- 验证点与超平面的z.step -/
def Step7 (z b:L2F L):Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t
/-- 分类得Step7 (x.truncate A) x -/
theorem stepH12 (A:ℝ≥0) (x:L2F L):Step7 (x.truncate A) x := fun a => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]
/-- 分情形得L2F.stepCan n n' z -/
theorem Step7.comapBdL {z b n n':L2F L} (h:Step7 z b) (hn:L2F.IsOpp n n') (hb:L2F.stepCan n n' b) :
    L2F.stepCan n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.supInc.2.1, hn.supInc.1, hb t]
/-- 分情形得L2F.PairingsAt z z' A -/
theorem infEqLeftSupEqLeft {z z':L2F L} (h:L2F.IsOpp z z') {A:L}
    (hA: ∀ a, A ≤ z.step a ∨ z.step a ≤ A):L2F.PairingsAt z z' A := by
  refine (h.sEqStep2 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.isComplMap ha).sup_eq_top, top_inf_eq]
/-- 线性组合证阶梯值的上下界 -/
theorem stepBd22 {x:L2F L} {B:ℝ} (hx:L2F.LowS x B) (y:L2F L) (s:ℝ) :
    y.step (s+B) ≤ (APF.RMA.box x y).step s ∧ (APF.RMA.box x y).step s ≤ y.step (s-B) := by
  constructor
  · have := L2F.stepBd3 x y (-B) (s+B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B+(s+B) = s by ring] at this
  · refine L2F.stepBd5 (z := y.shift B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le
/-- 点与超平面中有w=z' -/
theorem wE10 {z z' w:L2F L} (h:L2F.IsOpp z z') (hw:L2F.IsOpp z w) (hk:L2F.stepCan z z' w):w = z' :=
  h.equivEqZero hk h.constConst ((boxMidEqL _ _).trans (hw.trans ((boxMidEqL _ _).trans h).symm))
/-- 线性组合得dist z' b'=dist z b -/
theorem dist75 {b b' z z':L2F L} (hb:L2F.IsOpp b b') (hz:L2F.IsOpp z z') (h:L2F.stepCan b b' z')
    (h':L2F.stepCan z z' b):dist z' b' = dist z b := by
  have h₁ := (hb.sEqStep _).1 h
  have h₂ := (hz.sEqStep _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [intIoi, intIoi, (mat21 hb).1, (mat21 hz).1, matE z b]
  rw [matE b z'] at h₂
  linarith
/-- 逐点，把truncate化为数乘 -/
theorem mul191 {k:ℝ≥0} (hk:k ≠ 0) (A:ℝ≥0) (x:L2F L):(k • x).truncate (k*A) = k • x.truncate A := by
  have pos:(0:ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  apply APF.L2F.ext; funext a
  rw [L2F.stepBd hk, L2F.stepE, L2F.stepE, L2F.stepBd hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- 分情形证映射后cPair不变 -/
theorem Step7.lawEq (d:FMS.LaxHom M N) {x b z:M.F} (h:Step7 z b)
    (hx:cPair (d.mapF x) (d.mapF b) ≤ cPair x b):cPair (d.mapF x) (d.mapF z) = cPair x z := by
  have law:L2F.rankMeas (d.mapF x) (d.mapF b) = L2F.rankMeas x b := L2F.distEq _ _ _ hx
  have ackMembershipLeCard:L2F.rankMeas (d.mapF x) (d.mapF z) = L2F.rankMeas x z := L2F.mesE _ _ fun s t => by
    rw [L2F.jointIci, d.stepEqApp, d.stepEqApp]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.app_top, inf_top_eq, inf_top_eq]
      exact (d.rank_app Unit _).symm
    · rw [d.subEqBot9, inf_bot_eq, inf_bot_eq, CRL.val_bot, CRL.val_bot]
    · rw [← L2F.jointIci, ← law, L2F.jointIci, d.stepEqApp, d.stepEqApp]
  rw [L2F.lowE, L2F.lowE, ackMembershipLeCard]
/-- 改写得Step7 (d.mapF z) (d.mapF b) -/
theorem Step7.valPolyLe (d:FMS.LaxHom M N) {b z:M.F} (h:Step7 z b):Step7 (d.mapF z) (d.mapF b) := fun a => by
  rw [d.stepEqApp]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.app_top Unit), .inr (.inl d.subEqBot9), .inr (.inr ⟨r, rfl⟩)]
/-- 用e推出L2F.IsOpp -/
theorem mat124 (d:FMS.LaxHom M N) {x x':M.F} (h:L2F.IsOpp x x') (e:cPair (d.mapF x) (d.mapF x') ≤ cPair x x') :
    L2F.IsOpp (d.mapF x) (d.mapF x') :=
  valEqZero68 (by rw [d.matIdEq3, d.matIdEq3, (mat21 h).1]) (by rw [d.matIdEq3, ← (mat21 h).2.1]; exact e)
section StepSubmSysCond
variable {c:FMS.LaxHom M N} {V:M.F} {V':N.F} (h:FMS.TopSuccLe c V V')
include h
/-- 线性组合传递L2F.IsOpp条件 -/
theorem topDist {x x':M.F} (ho:L2F.IsOpp x x') (hk:L2F.stepCan x x' V):L2F.IsOpp (c.mapF x) (c.mapF x') ∧
    L2F.stepCan (c.mapF x) (c.mapF x') (c.mapF V) ∧ L2F.stepCan (c.mapF x) (c.mapF x') V' := by
  have zero:(APF.RMA.box x x') = 0 := ho
  have topA:L2F.IsOpp (c.mapF x) (c.mapF x') :=
    c.supComm ho (h.dist6 (by rw [zero, matEqZero, (ho.sEqStep _).1 hk]))
  have comapBd := (mat36 c topA hk).1
  refine ⟨topA, comapBd, (topA.sEqStep _).2 ?_⟩
  have h₁ := (h.topA.sEqStep _).1 (h.comapBdL x)
  have h₂ := (h.topA.sEqStep _).1 (h.comapBdL x')
  have h₃ := (topA.sEqStep _).1 comapBd
  rw [matE V', matE V']
  rw [matE (c.mapF V), matE (c.mapF V)] at h₃
  linarith
/-- 点与超平面中有c.mapF W=V' -/
theorem topBdEq {W:M.F} (ho:L2F.IsOpp V W):c.mapF W = V' :=
  wE10 h.topA (topDist h ho ho.constSmul).1 (h.comapBdL W)
end StepSubmSysCond
end APF.ResGeo.DistLePos
end
end

/- P.M19597 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DistLePos
open RMA CAT0
variable {K:Type} [Field K] {M N:FMS.{0} K} (c:BinFm.TSmul M)
/-- 验证模型公理的L2F.stepCan -/
theorem sE31 (x:M.F):L2F.stepCan c.z c.z' (c.valPolyLe.mapF x) := fun _ => c.topIntSub _
/-- 逐点得c.valPolyLe.mapF x=x -/
theorem xE69 {x:M.F} (h:L2F.stepCan c.z c.z' x):c.valPolyLe.mapF x = x :=
  L2F.ext (funext fun a => c.sId8 (h a))
/-- 用inl推出L2F.stepCan -/
theorem posNNReal {x:M.F} {B:ℝ} (hx:L2F.LowS x B) {Λ:ℝ≥0} (h₀:Λ ≠ 0) (hΛ:2*B ≤ Λ) :
    L2F.stepCan c.z c.z' (APF.RMA.box x (Λ • c.z)) := fun s => by
  have pos:(0:ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := stepBd22 hx (Λ • c.z) s
  rw [L2F.stepBd h₀] at low high
  refine infEqLeftSupEqLeft c.topA fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s-B)/Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁:((⌈(s-B)/Λ⌉ + 1:ℤ):ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s-B)/Λ)
    have h₃:(s+B)/Λ ≤ (s-B)/Λ+1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith
/-- 改写证替换box第1项x -/
theorem fixTopEq {x:M.F} {B:ℝ} (hx:L2F.LowS x B) {Λ:ℝ≥0} (h₀:Λ ≠ 0) (hΛ:2*B ≤ Λ) :
    (APF.RMA.box (c.valPolyLe.mapF x) (Λ • c.z)) = (APF.RMA.box x (Λ • c.z)) := by
  have fix:c.valPolyLe.mapF (Λ • c.z) = Λ • c.z := by rw [c.valPolyLe.contContEq2, xE69 c c.topA.constSmul]
  rw [← xE69 c (posNNReal c hx h₀ hΛ), c.valPolyLe.contContEq, fix]
  rw [fix, matE2, matE2, c.lawEq]
/-- 将mapF值化为d.mapF x -/
theorem boxMatEq (d:FMS.LaxHom M N) (hd:L2F.IsOpp (d.mapF c.z) (d.mapF c.z')) {x:M.F} {B:ℝ≥0}
    (hx:L2F.LowS x B) (hip:cPair (d.mapF x) (d.mapF c.z) = cPair x c.z)
    (hk:L2F.stepCan (d.mapF c.z) (d.mapF c.z') (d.mapF x)):d.mapF (c.valPolyLe.mapF x) = d.mapF x := by
  obtain ⟨comapBd, hMat9, -⟩ := mat36 d hd (sE31 c x)
  have box: ∀ (Λ:ℝ≥0) {y}, cPair (d.mapF y) (d.mapF c.z) = cPair y c.z →
      d.mapF (APF.RMA.box y (Λ • c.z)) = (APF.RMA.box (d.mapF y) (Λ • d.mapF c.z)) := fun Λ y hy => by
    rw [d.contContEq, d.contContEq2]
    rw [d.contContEq2, matE2, matE2, hy]
  refine (hd.smul (2*B+1)).equivEqZero (hd.smulStepH comapBd _) (hd.smulStepH hk _) ?_
  rw [← box _ hip, ← box _ hMat9, fixTopEq c hx (by positivity) (by push_cast; linarith)]
/-- 将mapF值化为d.mapF x -/
theorem clipStepEq (d:FMS.LaxHom M N) (hd:L2F.IsOpp (d.mapF c.z) (d.mapF c.z')) {x:M.F}
    (hip:cPair (d.mapF x) (d.mapF c.z) ≤ cPair x c.z) (hk:L2F.stepCan (d.mapF c.z) (d.mapF c.z') (d.mapF x)) :
    d.mapF (c.valPolyLe.mapF x) = d.mapF x := by
  have clip: ∀ A:ℝ≥0, d.mapF (c.valPolyLe.mapF (x.truncate A)) = d.mapF (x.truncate A) := fun A => by
    refine boxMatEq c d hd (L2F.lowEqLeft x A) ?_ (((stepH12 A x).valPolyLe d).comapBdL hd hk)
    rw [matE, matE (x.truncate A)]
    exact (stepH12 A x).lawEq d (by rwa [matE, matE c.z])
  have lim := L2F.tendstoGeTop x
  exact tendsto_nhds_unique ((((d.lipschitzWith2.continuous.comp c.valPolyLe.lipschitzWith2.continuous).tendsto x).comp lim).congr clip)
    ((d.lipschitzWith2.continuous.tendsto x).comp lim)
/-- 将c.valPolyLe.app化为app -/
theorem app33 {G:Type} [Group G] (a:Action G M) (g:G) (h:a.smul g c.z = c.z) (h':a.smul g c.z' = c.z')
    (ι:Type) [Fintype ι] (S:M.Sub ι) :
    c.valPolyLe.app ι ((a.hom g).app ι S) = (a.hom g).app ι (c.valPolyLe.app ι S) := by
  have sum: ∀ {y:M.F}, a.smul g y = y → ∀ t,
      (a.hom g).app ι (BinFm.piSp fun _ => y.step t) = BinFm.piSp fun _ => y.step t := fun {y} hy t => by
    have step:(a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w:M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toAction.sub109 g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).app_comap _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toAction.sub109 g ι) _).symm
  rw [SMS.Action.app26, (a.hom g).appE, (a.hom g).appE3, (a.hom g).appE, sum h, sum h, sum h']
/-- 要求ZClip含z及comapBdL -/
structure ZClip (b b':M.F) (k:ℕ) (c:BinFm.TSmul M):Prop where
  z:c.z = BinFm.roundedTruncation (k*k) ((k:ℝ≥0) • b)
  comapBdL: ∀ x, L2F.stepCan b b' x → L2F.stepCan c.z c.z' x
/-- 改写得∃c,ZClip b b' k c -/
theorem exComapInvInv {b b':M.F} (h:L2F.IsOpp b b') {k:ℕ} (hk:k ≠ 0): ∃ c, ZClip b b' k c := by
  obtain ⟨c, -, hz, comapBdL⟩ := BinFm.cellIff h (δ := (k:ℝ≥0)⁻¹) (by positivity) 0 (k*k)
  rw [inv_inv, L2F.natAbsEqX] at hz
  exact ⟨c, hz, fun x hx a => comapBdL _ (hx a)⟩
/-- mapF与roundedTruncation换序 -/
theorem zId5 (d:FMS.LaxHom M N) (R:ℕ) (x:M.F):d.mapF (BinFm.roundedTruncation R x) = BinFm.roundedTruncation R (d.mapF x) :=
  congrArg (L2F.discretize 1 0 one_pos) (L2F.stepIteEq2 _ _ _ R x)
namespace ZClip
variable {c} {b b':M.F} {k:ℕ} (hc:ZClip b b' k c) (h:L2F.IsOpp b b') (hk:k ≠ 0)
include hc hk
/-- 分类得Step7 c.z b -/
theorem sub65:Step7 c.z b := fun a => by
  rw [hc.z, BinFm.roundedTruncation, L2F.inlEqStep, L2F.stepE, L2F.stepBd (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
/-- 由截断误差控制距离 -/
theorem filterLeDist:dist ((k:ℝ≥0)⁻¹ • c.z) b ≤ √M.mass/k+dist b (b.truncate k) := by
  have hk':(k:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round:dist ((k:ℝ≥0)⁻¹ • c.z) (b.truncate k) ≤ √M.mass/k := by
    have := L2F.distLeMul (θ := 0) one_pos ((k:ℝ≥0) • b.truncate k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.truncate k)]
    rw [RMA.distE, hc.z, BinFm.roundedTruncation, Nat.cast_mul, mul191 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k:ℝ≥0)⁻¹ • c.z) b (b.truncate k)]
omit hk in
include h in
/-- 验证模型公理的L2F.stepCan -/
theorem comapBd:L2F.stepCan b b' c.z ∧ L2F.stepCan b b' c.z' :=
  matNonposMat h c.topA (hc.comapBdL b h.constSmul) (hc.comapBdL b' h.constConst)
omit hk in
include h in
/-- 将dist化为距离 -/
theorem dist_le':dist ((k:ℝ≥0)⁻¹ • c.z') b' = dist ((k:ℝ≥0)⁻¹ • c.z) b :=
  dist75 h (c.topA.smul _) (h.smulStep (hc.comapBd h).2 _) (c.topA.smulStepH (hc.comapBdL b h.constSmul) _)
/-- 选取e满足ZClip -/
theorem valPolyLe (d:FMS.LaxHom M N) (hd:L2F.IsOpp (d.mapF b) (d.mapF b')) :
    ∃ e, ZClip (d.mapF b) (d.mapF b') k e ∧ e.z = d.mapF c.z ∧ e.z' = d.mapF c.z' := by
  obtain ⟨e, he⟩ := exComapInvInv hd hk
  have hz:e.z = d.mapF c.z := by rw [he.z, hc.z, zId5, d.contContEq2]
  obtain ⟨comapBd, hip, -⟩ := mat36 d hd (hc.comapBd (matMatBd d hd)).2
  have topA:L2F.IsOpp (d.mapF c.z') (d.mapF c.z) :=
    mat124 d c.topA.symm ((hc.sub65 hk).lawEq d hip.le).le
  exact ⟨e, he, hz, (wE10 e.topA (hz ▸ topA.symm) (he.comapBdL _ comapBd)).symm⟩
/-- 将mapF值化为d.mapF x -/
theorem clipStepEq (d:FMS.LaxHom M N) (hd:L2F.IsOpp (d.mapF b) (d.mapF b')) {x:M.F}
    (hip:cPair (d.mapF x) (d.mapF b) ≤ cPair x b) (hx:L2F.stepCan (d.mapF b) (d.mapF b') (d.mapF x)) :
    d.mapF (c.valPolyLe.mapF x) = d.mapF x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.valPolyLe hk d hd
  exact DistLePos.clipStepEq c d (hz ▸ hz' ▸ e.topA) ((hc.sub65 hk).lawEq d hip).le (hz ▸ hz' ▸ he.comapBdL _ hx)
omit hk in
include h in
/-- 用congrArg推出a.smul -/
theorem isLocRingId {G:Type} [Group G] (a:Action G M) (g:G) (hb:a.smul g b = b) (hb':a.smul g b' = b') :
    a.smul g c.z = c.z ∧ a.smul g c.z' = c.z' := by
  have hz:a.smul g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (L2F.discretize 1 0 one_pos) ((cone6 _ _ _ _).trans (congrArg _ (cone2 _ _ _ _)))
  have topA:L2F.IsOpp (a.smul g c.z) (a.smul g c.z') := (cone5 _ _).2 c.topA
  have comapBd:L2F.stepCan (a.smul g b) (a.smul g b') (a.smul g c.z') := (cone4 _ _).2 (hc.comapBd h).2
  rw [hz] at topA
  rw [hb, hb'] at comapBd
  exact ⟨hz, wE10 c.topA topA (hc.comapBdL _ comapBd)⟩
end ZClip
end APF.ResGeo.DistLePos
end
end

/- P.M95458 -/
section
open Filter Topology
open scoped NNReal
namespace APF.ResGeo.PairIffSmul
open RMA CAT0
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {n n':X} {x:ℕ → X}
/-- 对k归纳得BindD n n' (succAdd x k) -/
theorem evalIffSucc (o:(APF.RMA.box n n') = 0) {k:ℕ} (h: ∀ i < k, BindD n n' (x i)):BindD n n' (succAdd x k) := by
  induction k with
  | zero => exact evalIff_2 n n'
  | succ k ih => exact BindD.box o (ih fun i hi => h i (by omega)) (h k (by omega))
/-- 对k归纳得cPair n (succAdd x k)=0 -/
theorem matEqZero76 (o:(APF.RMA.box n n') = 0) {k:ℕ} (h: ∀ i < k, BindD n n' (x i)) (h0: ∀ i < k, cPair n (x i) = 0) :
    cPair n (succAdd x k) = 0 := by
  induction k with
  | zero => exact matEqZero n
  | succ k ih =>
    rw [succAdd, BindD.matE15 o (evalIffSucc o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]
/-- 归纳得radius (succAdd x k)^2=r^2*k -/
theorem pow134 {x':ℕ → X} {r:ℝ} (o: ∀ i, (APF.RMA.box (x i) (x' i)) = 0) (hr: ∀ i, radius (x i) = r)
    (h: ∀ i k, i < k → BindD (x k) (x' k) (x i) ∧ cPair (x k) (x i) = 0) (k:ℕ):radius (succAdd x k)^2 = r^2*k := by
  induction k with
  | zero => simp [succAdd]
  | succ k ih =>
    rw [succAdd, powEqMat, ih, hr, matE,
      matEqZero76 (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring
/-- 对k归纳证succAdd与box换序 -/
theorem succStepGe (o:(APF.RMA.box n n') = 0) (h: ∀ i, BindD n n' (x i)) (k:ℕ) :
    succAdd (fun i => (APF.RMA.box (x i) n)) k = (APF.RMA.box (succAdd x k) ((k:ℝ≥0) • n)) := by
  induction k with
  | zero => simp [succAdd]
  | succ k ih =>
    have comapBd := evalIffSucc o fun i (_:i < k) => h i
    rw [succAdd, succAdd, ih, BindD.elimBoxEq2 (valEqZero12 o k) o (comapBd.stepH k) ((h k).stepH k) comapBd (h k)
      ((matSmul o).smul k), Nat.cast_succ, ← add5, one_smul]
/-- 证明distUnder与数乘相容 -/
theorem succLeOneGt (c:ℝ≥0) (x:ℕ → X) (k:ℕ):distUnder (fun i => c • x i) k = c • distUnder x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [distUnder, distUnder, ih, RMA.isoClEq _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]
/-- 逐点证(distUnder的收敛性 -/
theorem tendstoGtTop52 (o:(APF.RMA.box n n') = 0) (h: ∀ i, BindD n n' (x i)) {C:ℝ}
    (hC: ∀ k, radius (succAdd x k)^2 = C*k) (c:ℝ≥0) :
    Tendsto (distUnder fun i => c • (APF.RMA.box (x i) n)) atTop (𝓝 (c • n)) := by
  have mean: ∀ k, distUnder (fun i => (APF.RMA.box (x i) n)) k = (APF.RMA.box n (distUnder x k)) := fun k => by
    rw [add52, add52, ← succAddEq, ← succAddEq, succStepGe o h, boxE, boxMidEqL, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have hkjA: ∀ k, radius (distUnder x k) = √(C*(1/(k+1))) := fun k => by
    have := hC (k+1)
    rw [add294, val3] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (valNN _)).2 ?_).symm
    · have:0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim:Tendsto (distUnder fun i => (APF.RMA.box (x i) n)) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist4, hkjA]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (succLeOneGt c _)]
  exact (RMA.contGe.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)
end APF.ResGeo.PairIffSmul
end

/- P.M78526 -/
section
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
variable {p:ℕ} [Fact p.Prime] {L:Type} {ι ι':ℕ ↪ ℕ}
/-- 素幂滤过中有f=g -/
theorem inlEqZero {V:Type} [AddCommGroup V] [Module (ZMod p) V] {f g:FpSpace p →ₗ[ZMod p] V}
    (h: ∀ n, f (e p n) = g (e p n)):f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)
/-- 改写得finsuppDom ι φ (e p n)=0 -/
theorem valEqZero183 (φ:FpDual p) {n:ℕ} (h:n ∉ Set.range ι):finsuppDom ι φ (e p n) = 0 := by
  have:Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [finsuppDom, LinearMap.comp_apply, this, map_zero]
/-- 改写证finsuppDom为零 -/
theorem zEqZero20 (h:Disjoint (Set.range ι) (Set.range ι')) (φ:FpDual p) (v:FpSpace p) :
    finsuppDom ι φ (zMod14 ι' v) = 0 :=
  LinearMap.congr_fun (f := finsuppDom ι φ ∘ₗ zMod14 ι') (g := 0) (inlEqZero fun n => by
    rw [LinearMap.comp_apply, zMod10]
    exact valEqZero183 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v
/-- 素幂滤过中zMod14 ι v非零 -/
theorem zNeZero5 {v:FpSpace p} (h:v ≠ 0):zMod14 ι v ≠ 0 := fun e => h (inj8 ι (e.trans (map_zero _).symm))
/-- 推出g.1 (zMod14 ι v)=zMod14 ι v -/
theorem zMod152 {g:evGL p} (h: ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v:FpSpace p):g.1 (zMod14 ι v) = zMod14 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ zMod14 ι) (g := zMod14 ι) (inlEqZero fun n => by simpa using h n) v
/-- 要求(δ g).1 (e p n)=e p n -/
def ZRange (t:L → ℕ ↪ ℕ) (s:Finset L) (δ:evGL p →* evGL p):Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zMod14 (t l) v) = zMod14 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n
/-- 素幂滤过中函数两两性质 -/
abbrev OrderDualH (t:L → ℕ ↪ ℕ):Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))
/-- 选取δ使ZRange t s δ -/
theorem tendstoBd2 {t:L → ℕ ↪ ℕ} (ht:OrderDualH t) (s:Finset L): ∃ δ:evGL p →* evGL p, ZRange t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne: ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new: ∀ g v, (δ g).1 (zMod14 (t a) v) = zMod14 (t a) v := fun g => zMod152 fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have toLexE: ∀ g, ∀ l ∈ s, ∀ v, (valEqOne7 p (t a) g).1 (zMod14 (t l) v) = zMod14 (t l) v := fun g l hl => zMod152 fun n =>
      sgRangeEq _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm: ∀ g h, Commute (valEqOne7 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (inlEqZero fun n => by
        change (valEqOne7 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((valEqOne7 p (t a) g).1 _)
        by_cases h₁:n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← zMod10, new, zMod22, new]
        by_cases h₂: ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← zMod10, (hδ h).1 l hl, toLexE g l hl, toLexE g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, sgRangeEq _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => valEqOne7 p (t a) g*δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (valEqOne7 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, zMod22]
      · rw [(hδ g).1 l hl, toLexE g l hl]
    · change (valEqOne7 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), sgRangeEq _ g (hn a (Finset.mem_insert_self a s))]
/-- toLinOnePt与finsuppDom换序 -/
theorem ZRange.toLinOnePt [Fintype L] {t:L → ℕ ↪ ℕ} (ht:OrderDualH t) {δ:evGL p →* evGL p} (h:ZRange t Finset.univ δ)
    (g:evGL p) (l:L) (φ:FpDual p):toLinOnePt (δ g) (finsuppDom (t l) φ) = finsuppDom (t l) (toLinOnePt g φ) := inlEqZero fun n => by
  have inv: ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change finsuppDom (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁: ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← zMod10, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [zMod18, zMod18]; rfl
    · rw [zEqZero20 (ht ne), zEqZero20 (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, valEqZero183 _ fun h' => h₁ ⟨l, h'⟩,
      valEqZero183 _ fun h' => h₁ ⟨l, h'⟩]
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M61983 -/
section
open Finset Polynomial
namespace APF.ProdEqProdLe
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
/-- 用求和定义hcoeffA -/
noncomputable def hcoeffA (A: ∀ v, X v → Y v → ℚ[X]) (T:(∀ v, Y v) → ℚ) (x: ∀ v, X v):ℚ[X] :=
  ∑ z: ∀ v, Y v, (∏ v, A v (x v) (z v))*C (T z)
/-- 用求和定义idlEqP -/
noncomputable def idlEqP (A: ∀ v, X v → Y v → ℚ[X]):ℕ :=
  ∑ v, univ.sup fun p:X v × Y v => (A v p.1 p.2).natDegree
/-- 用idlEqP A控制次数 -/
theorem natBd19 (A: ∀ v, X v → Y v → ℚ[X]) (T:(∀ v, Y v) → ℚ) (x: ∀ v, X v) :
    (hcoeffA A T x).natDegree ≤ idlEqP A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p:X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))
omit [∀ v, Fintype (X v)] in
/-- 把求值化为applyMaps -/
theorem eval109 (A: ∀ v, X v → Y v → ℚ[X]) (T:(∀ v, Y v) → ℚ) (x: ∀ v, X v) (t:ℚ) :
    (hcoeffA A T x).eval t = applyMaps (fun v a b => (A v a b).eval t) T x := by
  simp only [hcoeffA, applyMaps, eval_finsetSum, eval_mul, eval_prod, eval_C]
/-- 用幂律，将系数展开为连乘 -/
theorem coeff137 {n e:ℕ} (p:Fin n → ℚ[X]) (hp: ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e*n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0: ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]
omit [∀ v, Fintype (X v)] in
/-- 将applyMaps化为积 -/
theorem mul307 (o:V) (c:ℚ) (B: ∀ v, X v → Y v → ℚ) (T:(∀ v, Y v) → ℚ) (x: ∀ v, X v) :
    applyMaps (fun v a b => (if v = o then c else 1)*B v a b) T x = c*applyMaps B T x := by
  simp only [applyMaps, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]
/-- 逐项，将tensPow展开为系数和 -/
theorem evalGt10 {A: ∀ v, X v → Y v → ℚ[X]} {e:ℕ} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
    (h:PolyCoeff A e S T) (n:ℕ) (x: ∀ v, Fin n → X v) :
    tensPow n S x = ∑ j:Fin (idlEqP A*n+1), (zeroNeEval j).coeff (e*n) *
      applyMaps (fun v (a:Fin n → X v) (b:Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (exMvIdeal j)) (tensPow n T) x := by
  have hlowAux: ∀ i:Fin n, ∀ d < e, (hcoeffA A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop: ∀ i:Fin n, (hcoeffA A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have hdegAux:(∏ i:Fin n, hcoeffA A T fun v => x v i).natDegree < idlEqP A*n+1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => natBd19 A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coeff36 _ hdegAux (e*n)
  rw [coeff137 _ hlowAux] at hcoeff
  simp only [htop, eval_prod, eval109] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [intId4, ← int8 (X := fun _:Fin n => X) (Y := fun _:Fin n => Y)
    (fun _ v a b => (A v a b).eval (exMvIdeal j))]
  rfl
end APF.ProdEqProdLe
end
