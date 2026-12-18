import Conjectures.Goldbach.AlreadRationalRadical.FiniteLoadBounds
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerGrowth
import Conjectures.Goldbach.AlreadRationalRadical.TensorFrameNonvanishing

/-! 研究张量乘积下多项式取值的下确界，并估计有限支撑带来的误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M41636 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open Classical in
/-- 按条件分段定义single5 -/
def single5 (x:PathP BinIdx):Finset ℝ :=
  if h: ∃ E, Renaming2 x E then h.choose.filter fun e => ∀ E, Renaming2 x E → e ∈ E else ∅
open Classical in
/-- 用差定义cProps3 -/
def cProps3 (I:Finset BinIdx) (j:ℕ) (x:PathP BinIdx) (E:Finset ℝ):mvMat (DyadSample I j) where
  L := Option E
  X := Option.rec (DyadSample I j) fun _ => OneMod I j
  hFinPlaceE := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e:E, z (some e) = ω.lab (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e*derivW j, 0]
  wt _ _ := 0
  finsuppStrictBd := -ioiUniv x I j
/-- 由cProps3构造cmFld2 -/
def cmFld2 (I:Finset BinIdx) (j:ℕ) (x:PathP BinIdx):mvMat (DyadSample I j) := cProps3 I j x (single5 x)
/-- 取elimNe为hyperfilter ℕ -/
abbrev elimNe:Ultrafilter ℕ := hyperfilter ℕ
/-- 定义TagMat4 -/
def TagMat4 (F:Flat) (r:CardMono (PathP BinIdx) (PathP BinIdx)):Prop :=
  ∀ (I:Finset BinIdx) {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
    (m:Matrix κ ι ℚ), (∀ k, TagH I (b k).c) → (∀ i, TagH I (a i).c) →
    Tendsto (fun j => (adjE 1 (fun k => (cmFld2 I j (b k).c).up (-(b k).h))
      (fun i => (cmFld2 I j (a i).c).up (a i).h) m).ex F 1) elimNe (𝓝 (r.N b a m))
open Classical in
/-- 对各项的对数加权求和 -/
def hend {q:ℕ} (n:Fin q → ℕ) (j:ℕ) (ξ:Fin q → ℝ):mvMat (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  hFinPlaceE := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i*derivW j, 0]
  wt _ _ := 0
  finsuppStrictBd := -(derivW j/2 * ∑ i, ξ i*Real.log (n i))
open Classical in
/-- 用差定义recInl3 -/
def recInl3 {A:Type} [Fintype A] (c:mvMat A) (n:ℕ) (δ h:ℝ):mvMat A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n+1)) (Fin (n+1) → A) b) fun p => c.X p.2
  hFinPlaceE := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i:Fin (n+1) := z (.inl false)
    let top:Fin (n+1) → A := z (.inl true)
    if top i = ω then ∏ p:Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  finsuppStrictBd := n*c.finsuppStrictBd
/-- 定义cProps -/
def cProps (F:Flat) (I:Finset BinIdx) (x:PathP BinIdx) (b ε:ℝ) (Ξ j:ℕ):mvMat (DyadSample I j) :=
  let τ := recInl3 ((cmFld2 I j x).evalIff (Ξ*(1+ε))) ⌊Real.exp (Ξ^2*valBd22 I x^2/2-Ξ*b)/Ξ⌋₊ 1 ε
  τ.up (-τ.mvP4 F)
/-- 要求FlatNeUF含one及two -/
structure FlatNeUF (F:Flat) (I:Finset BinIdx) (x:PathP BinIdx):Prop where
  one: ∀ y ≥ (0:ℝ), Tendsto (fun j => (evalEqZero 1 (mvMat.sub9 _) (cmFld2 I j (evalIffEvalIff x y))).ex F 1) elimNe
    (𝓝 (Real.exp (y^2*valBd22 I x^2/2)))
  two: ∀ y ≥ (0:ℝ), ∀ β, Tendsto (fun j => (adjE 1 (fun _:Unit => mvMat.sub9 _)
      (fun o:Bool => if o then (cmFld2 I j (evalIffEvalIff x y)).up β else mvMat.sub9 _) fun _ _ => 1).ex F 1) elimNe
    (𝓝 (expMax (y*valBd22 I x) β 0))
/-- 由𝒟.bind构造isHomEqMat -/
def isHomEqMat {D S:Type} (𝒟:Ultrafilter D) (𝒱:Ultrafilter S):Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)
/-- 用量化式刻画isHomEqMat -/
theorem filterIff3 {D S:Type} {𝒟:Ultrafilter D} {𝒱:Ultrafilter S} {p:D × S → Prop} :
    (∀ᶠ z in (isHomEqMat 𝒟 𝒱:Filter (D × S)), p z) ↔ ∀ᶠ m in (𝒟:Filter D), ∀ᶠ σ in (𝒱:Filter S), p (m, σ) :=
  Iff.rfl
end APF.FlatR
end
end

/- P.M53265 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open RMA
/-- 取MoveCarrier为Bool ⊕ E -/
abbrev MoveCarrier (E:Finset ℝ):Type := Bool ⊕ E
/-- 按两类分支定义MoveCarrier2 -/
abbrev MoveCarrier2 (ρ κ:Type) (I:Finset BinIdx) (j:ℕ):Type := (κ ⊕ ρ) × OneMod I j
variable {ρ κ:Type}
/-- 逐分支定义inlLab -/
def inlLab (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ) (r:ρ) (i:κ) (ω:DyadSample I j) :
    MoveCarrier E → MoveCarrier2 ρ κ I j
  | .inl false => (.inl i, ω.lab ⊥)
  | .inl true => (.inr r, ω.lab ⊥)
  | .inr e => (.inl i, ω.lab (s.x i e))
/-- 由open构造limNe -/
def limNe [Fintype ρ] [Fintype κ] (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ)
    (z:MoveCarrier E → MoveCarrier2 ρ κ I j):ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω:DyadSample I j, if z = inlLab s I E j r i ω then (s.v r i:ℚ) else 0
/-- 逐分支定义inlInr8 -/
def inlInr8 (E:Finset ℝ) (j:ℕ) (L:ℝ):MoveCarrier E → EuPl
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e*derivW j, 0]
/-- 逐分支定义inl12 -/
def inl12 (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ):MoveCarrier E → MoveCarrier2 ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i-ioiUniv (s.x i) I j
  | _, _ => 0
/-- 用积定义cardSup -/
def cardSup [Fintype ρ] [Fintype κ] {E:Finset ℝ} (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (I:Finset BinIdx)
    (j:ℕ) (L:ℝ):ℝ :=
  Fintype.card ρ*(φ.sSup2 (limNe s I E j) (inl12 s I E j)-L*(Real.log (Fintype.card ρ)+smFunc I j))
/-- 由atTop.curry构造filter2 -/
def filter2:Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ:Filter ℕ)
/-- 定义LocAux -/
def LocAux (I:Finset BinIdx) (E:Finset ℝ) (x:PathP BinIdx):Prop := x.IsNonnegativeFil ∧ x.IsFilOn I ∧ Renaming2 x E
/-- FlatMove含M及质量 -/
structure FlatMove (dualNum:Flat) where
  M:FMS.{0} ℚ
  mass:M.mass = 1
  F:PathP BinIdx → M.F
  move: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (x:κ → PathP BinIdx) (a:κ → ℝ)
    (g:Equiv.Perm (SampSpace BinIdx)), (∀ i, (x i).IsNonnegativeFil) → IsRenaming g →
    FMS.rank (colSpan v fun i => (F ((x i).move g)).step (a i)) =
      FMS.rank (colSpan v fun i => (F (x i)).step (a i))
  normal:HasGsLaw PathP.IsNonnegativeFil F
  add: ∀ (I I':Finset BinIdx) (x x':PathP BinIdx), x.IsNonnegativeFil → x'.IsNonnegativeFil → x.IsFilOn I → x'.IsFilOn I' →
    Disjoint I I' → F (x.add x') = (APF.RMA.box (F x) (F x'))
  prod:IndepMultiply PathP.IsNonnegativeFil F
  link: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ),
    s.IsAdmissible (LocAux I E) →
    Tendsto (fun p:ℕ × ℕ => cardSup (polyNonneg dualNum.toTensVal (inlInr8 E p.2 p.1)) s I p.2 p.1) filter2
      (𝓝 (integratedColRank F s))
end APF.FlatR
end
end

/- P.M66848 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I:Finset BinIdx} {E:Finset ℝ}
/-- 由zRange构造moveCarrier -/
abbrev moveCarrier (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j n:ℕ) (τ:MoveCarrier E → κ ⊕ ρ → ℕ) :
    (MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j) → ℚ :=
  zRange (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (limNe s I E j) n τ
/-- 逐分支定义inl20 -/
def inl20 (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ):MoveCarrier E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i-ioiUniv (s.x i) I j
  | _, _ => 0
/-- 通过τ构造inlInr17 -/
abbrev inlInr17 (τ:MoveCarrier E → κ ⊕ ρ → ℕ) (i:κ):ℕ := τ (.inl false) (.inl i)
/-- 通过τ构造inlInr15 -/
abbrev inlInr15 (τ:MoveCarrier E → κ ⊕ ρ → ℕ) (r:ρ):ℕ := τ (.inl true) (.inr r)
end APF.FlatR
end
end

/- P.M85937 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {ρ κ Ω Ω' M:Type} {E:Finset ℝ}
/-- 由Option构造SetoidCarrier2 -/
abbrev SetoidCarrier2 (κ:Type) (E:Finset ℝ) (Ω:Type):Type := Option (κ × E) → Setoid Ω
/-- 逐分支定义inlInr44 -/
def inlInr44:Option (κ × E) → MoveCarrier E
  | none => .inl true
  | some q => .inr q.2
/-- 逐分支定义sf21 -/
def sf21 (R:SetoidCarrier2 κ E Ω) (i:κ):MoveCarrier E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))
/-- 逐分支定义comapNe -/
def comapNe (r:ρ) (i:κ):MoveCarrier E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i
/-- 定义setoidCarrier -/
abbrev setoidCarrier (R:SetoidCarrier2 κ E Ω) (S:Finset (MoveCarrier E)) (M:Type):SetoidCarrier2 κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (inlInr44 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩
/-- 用R刻画setoidCarrier -/
theorem iffInlInr {R:SetoidCarrier2 κ E Ω} {S:Finset (MoveCarrier E)} {q} {a b:Ω × M} :
    setoidCarrier R S M q a b ↔ R q a.1 b.1 ∧ (inlInr44 q ∈ S → a.2 = b.2) := Iff.rfl
/-- 分情形证sf21的等价判据 -/
theorem iffCarrier {R:SetoidCarrier2 κ E Ω} {S:Finset (MoveCarrier E)} (ho: .inl false ∈ S) (i:κ) (p:MoveCarrier E)
    (a b:Ω × M):sf21 (setoidCarrier R S M) i p a b ↔ sf21 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl
/-- RealDep含φ及v -/
structure RealDep (ρ κ:Type) (E:Finset ℝ):Type 1 where
  φ:GNonnegNonneg (MoveCarrier E)
  v:Matrix ρ κ ℤ
  P:InjCat (MoveCarrier E)
  mvP57:P.X → ℝ
  ne:(∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0
namespace RealDep
variable (C:RealDep ρ κ E)
/-- 逐分支定义encodeBd -/
def encodeBd (R:SetoidCarrier2 κ E Ω):(ρ × κ × Ω) ⊕ C.P.U → MoveCarrier E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (comapNe r i p, {ω' | sf21 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)
/-- 用comapNe刻画C.encodeBd -/
theorem encodeIffComapNe (R:SetoidCarrier2 κ E Ω) (r r':ρ) (i i':κ) (ω ω':Ω) (p:MoveCarrier E) :
    C.encodeBd R (.inl (r, i, ω)) p = C.encodeBd R (.inl (r', i', ω')) p ↔
      comapNe r i p = comapNe r' i' p ∧ sf21 R i p ω ω' := by
  have hEvalE7 (Y:Setoid Ω):{a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [encodeBd, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs:sf21 R i' p = sf21 R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, hEvalE7]
/-- 逐点证C.encodeBd R为单射 -/
theorem injBd2 (R:SetoidCarrier2 κ E Ω):Function.Injective (C.encodeBd R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.encodeIffComapNe R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.encodeIffComapNe R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]
variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']
/-- 由U和X构造inlGt -/
def inlGt (R:SetoidCarrier2 κ E Ω):InjCat (MoveCarrier E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.encodeBd R
  inj := C.injBd2 R
/-- 按左右分支定义wt -/
def wt (R:SetoidCarrier2 κ E Ω) (β:κ → ℝ):(C.inlGt R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.mvP57
/-- 用val定义matDep2 -/
def matDep2 (R:SetoidCarrier2 κ E Ω) (β:κ → ℝ):ℝ := (C.inlGt R).val C.φ (.inl false) (C.wt R β)
/-- 分情形得∃u,(C.inlGt R).c u≠0 -/
theorem inlGtNeZero2 [Nonempty Ω] (R:SetoidCarrier2 κ E Ω): ∃ u, (C.inlGt R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩
/-- 用和控制C.matDep2 -/
theorem matDepBd3 [Nonempty Ω] (R:SetoidCarrier2 κ E Ω) {β β':κ → ℝ} {c:ℝ} (hc:0 ≤ c) (h: ∀ i, β i ≤ β' i+c) :
    C.matDep2 R β ≤ C.matDep2 R β'+c := by
  refine InjCat.addBd90 _ _ (C.inlGtNeZero2 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc
/-- 分情形，比较matDep2在R'和R处 -/
theorem matDepBd2 [Nonempty Ω'] {R':SetoidCarrier2 κ E Ω'} {R:SetoidCarrier2 κ E Ω} (e:Ω' → Ω) (he:Function.Injective e)
    (h: ∀ q a b, R q (e a) (e b) → R' q a b) (β:κ → ℝ):C.matDep2 R' β ≤ C.matDep2 R β := by
  refine InjCat.valLeMul2 (N := C.inlGt R) (N' := C.inlGt R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.inlGtNeZero2 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.encodeIffComapNe R ..).1 hp
      refine (C.encodeIffComapNe R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl:e ω' = ω := ((C.encodeIffComapNe R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl
/-- 化简证R'换成R不改变matDep2 -/
theorem matDepE [Nonempty Ω'] {R':SetoidCarrier2 κ E Ω'} {R:SetoidCarrier2 κ E Ω} (e:Ω' ≃ Ω)
    (h: ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β:κ → ℝ):C.matDep2 R' β = C.matDep2 R β :=
  have:Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.matDepBd2 e e.injective (fun q a b => (h q a b).1) β)
    (C.matDepBd2 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)
/-- 分类，将C.matDep2化为和 -/
theorem matDep3 [Nonempty Ω] [Fintype M] [Nonempty M] (R:SetoidCarrier2 κ E Ω) {S:Finset (MoveCarrier E)} (ho: .inl false ∈ S)
    (β:κ → ℝ):C.matDep2 (setoidCarrier R S M) β = C.matDep2 R fun i => β i+C.φ.g S*Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := InjCat.catEqLog (N := C.inlGt R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.inlGtNeZero2 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine InjCat.evalEqC (N := (C.inlGt R).cat Sum.isLeft ho m₀) (N' := C.inlGt (setoidCarrier R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.inlGtNeZero2 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl:m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.encodeIffComapNe R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.encodeIffComapNe (setoidCarrier R S M) ..).symm))
        rw [iffCarrier ho, and_assoc]
        by_cases hp:p ∈ S <;> simp [InjCat.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (InjCat.addBd90 _ _ (C.inlGtNeZero2 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [inlGt, wt, encodeBd, comapNe]
/-- 对q归纳，将C.matDep2化为和 -/
theorem matDepE2 [Nonempty Ω] (R:SetoidCarrier2 κ E Ω) {q:ℕ} (n:Fin q → ℕ) (hn: ∀ k, 0 < n k)
    (S:Fin q → Finset (MoveCarrier E)) (ho: ∀ k, .inl false ∈ S k) {R':SetoidCarrier2 κ E (Ω × ∀ k, Fin (n k))}
    (h: ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, inlInr44 p ∈ S k → a.2 k = b.2 k) (β:κ → ℝ) :
    C.matDep2 R' β = C.matDep2 R fun i => β i + ∑ k, C.φ.g (S k)*Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.matDepE (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0:Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq:Nonempty (∀ k:Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e:(Ω × Fin (n 0)) × (∀ k:Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.matDepE (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (setoidCarrier R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, iffInlInr, Fin.forall_fin_succ, and_assoc]),
      C.matDep3 R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring
end RealDep
end APF.FlatR.ArbitraryCat
end
end

/- P.M96105 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TypeLeSurj
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {j n:ℕ}
  {s:FCS BinIdx ρ κ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
omit [Fintype ρ] [Fintype κ] in
/-- 化简得r=r'∧i=i'∧ω=ω' -/
theorem injGtInlLab {r r':ρ} {i i':κ} {ω ω':DyadSample I j}
    (h:inlLab s I E j r i ω = inlLab s I E j r' i' ω'):r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [inlLab, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, DyadSample.injProps ho.2⟩
/-- 将limNe值化为s.v r i -/
theorem inlLabE (r:ρ) (i:κ) (ω:DyadSample I j):limNe s I E j (inlLab s I E j r i ω) = s.v r i := by
  rw [limNe, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (injGtInlLab e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (injGtInlLab e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (injGtInlLab e).1.symm
  · simp
/-- 化简证使z与inlLab相等 -/
theorem zEqInlLab {z:MoveCarrier E → MoveCarrier2 ρ κ I j} (h:limNe s I E j z ≠ 0) :
    ∃ r i ω, z = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩
/-- 化简得Integral (limNe s I E j) -/
theorem iocEqExp:Integral (limNe s I E j) := fun z => by
  rcases eq_or_ne (limNe s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := zEqInlLab h
    exact ⟨s.v r i, inlLabE r i ω⟩
/-- 逐分支定义comapNe -/
def comapNe (r:ρ) (i:κ):MoveCarrier E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i
omit [Fintype ρ] [Fintype κ] in
/-- 核对inlLab与comapNe相等 -/
theorem inlEqComapNe (r:ρ) (i:κ) (ω:DyadSample I j) (v:MoveCarrier E) :
    (inlLab s I E j r i ω v).1 = comapNe r i v := by
  rcases v with (_ | _) | _ <;> rfl
/-- 由inlLab构造evalE2 -/
def evalE2 (s:FCS BinIdx ρ κ) (E:Finset ℝ) (r:Fin n → ρ) (i:Fin n → κ) (ω:Fin n → DyadSample I j) (v:MoveCarrier E)
    (k:Fin n):MoveCarrier2 ρ κ I j :=
  inlLab s I E j (r k) (i k) (ω k) v
/-- 要求GroundFld6含type及ne -/
structure GroundFld6 (s:FCS BinIdx ρ κ) (τ:MoveCarrier E → κ ⊕ ρ → ℕ) (r:Fin n → ρ) (i:Fin n → κ):Prop where
  type: ∀ v, logLeRk (fun a => a) (fun k => comapNe (r k) (i k) v) = τ v
  ne: ∀ k, s.v (r k) (i k) ≠ 0
variable {r:Fin n → ρ} {i:Fin n → κ}
omit [Fintype ρ] [Fintype κ] in
/-- 逐点核对logLeRk的等式 -/
theorem evalEqComapNe (ω:Fin n → DyadSample I j) (v:MoveCarrier E) :
    logLeRk (fun a => a.1) (evalE2 s E r i ω v) = logLeRk (fun a => a) fun k => comapNe (r k) (i k) v :=
  funext fun _ => cardEquivEquivEq fun k => by rw [evalE2, inlEqComapNe]
/-- 将moveCarrier展开为连乘 -/
theorem GroundFld6.evalEqProd (h:GroundFld6 s τ r i) (ω:Fin n → DyadSample I j) :
    moveCarrier s I E j n τ (evalE2 s E r i ω) = ∏ k, (s.v (r k) (i k):ℚ) := by
  rw [moveCarrier, iteEqLeftEq _ _ fun v => (evalEqComapNe ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => inlLabE (r k) (i k) (ω k)
/-- 改写证moveCarrier非零 -/
theorem GroundFld6.evalNeZero6 (h:GroundFld6 s τ r i) (ω:Fin n → DyadSample I j) :
    moveCarrier s I E j n τ (evalE2 s E r i ω) ≠ 0 := by
  rw [h.evalEqProd]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)
/-- 选取r满足GroundFld6 -/
theorem evalId5 {z:MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j} (h:moveCarrier s I E j n τ z ≠ 0) :
    ∃ r i ω, GroundFld6 s τ r i ∧ z = evalE2 s E r i ω := by
  choose r i ω hz hvAux using fun k =>
    zEqInlLab (prod_ne_zero_iff.1 (valNeZero54 h) k (mem_univ k))
  obtain rfl:z = evalE2 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (evalEqComapNe ω v).symm.trans (finEquivEq h v), hvAux⟩, rfl⟩
/-- 选取函数r满足GroundFld6 -/
theorem exCMFieldProperties (h:moveCarrier s I E j n τ ≠ 0) :
    ∃ (r:Fin n → ρ) (i:Fin n → κ) (_:Fin n → DyadSample I j), GroundFld6 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := evalId5 hz
  exact ⟨r, i, ω, ho⟩
/-- 构造Integral所需见证 -/
theorem intAux14:Integral (moveCarrier s I E j n τ) := fun z => by
  rcases eq_or_ne (moveCarrier s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalId5 h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.evalEqProd, Int.cast_prod]⟩
omit [Fintype ρ] [Fintype κ] in
/-- 将logLeRk值化为inlInr17 τ -/
theorem GroundFld6.scalarIm (h:GroundFld6 s τ r i):logLeRk (fun a => a) i = inlInr17 τ := by
  funext c
  rw [inlInr17, ← h.type]
  exact cardEquivEquivEq fun _ => Sum.inl_injective.eq_iff.symm
omit [Fintype ρ] [Fintype κ] in
/-- 将logLeRk值化为inlInr15 τ -/
theorem GroundFld6.row (h:GroundFld6 s τ r i):logLeRk (fun a => a) r = inlInr15 τ := by
  funext c
  rw [inlInr15, ← h.type]
  exact cardEquivEquivEq fun _ => Sum.inr_injective.eq_iff.symm
end APF.FlatR.TypeLeSurj
end
end

/- P.M29566 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {ρ κ Ω Ω':Type} {E:Finset ℝ}
/-- 构造有限集topE -/
def topE (E:Finset ℝ):Finset (MoveCarrier E) := {.inl false, .inl true}
/-- 取值为univ.erase (.inl true) -/
def algMap (E:Finset ℝ):Finset (MoveCarrier E) := univ.erase (.inl true)
/-- 推出.inl false∈topE E -/
theorem inlMemTop: .inl false ∈ topE E := mem_insert_self ..
/-- 化简得.inl false∈algMap E -/
theorem inlMem2: .inl false ∈ algMap E := by simp [algMap]
/-- 化简得inlInr44 q∈topE E↔q=none -/
theorem topIff {q:Option (κ × E)}:inlInr44 q ∈ topE E ↔ q = none := by cases q <;> simp [inlInr44, topE]
/-- 分情形证属于algMap的判据 -/
theorem inlInrIff {q:Option (κ × E)}:inlInr44 q ∈ algMap E ↔ q ≠ none := by cases q <;> simp [inlInr44, algMap]
/-- 素数泛函中有Y a b -/
private theorem refl8 (Y:Setoid Ω) {a b:Ω} (h:a = b):Y a b := h ▸ Y.refl' a
namespace RealDep
variable (C:RealDep ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R:SetoidCarrier2 κ E Ω} {R':SetoidCarrier2 κ E Ω'} {m:ℕ} (τ:Fin m → Ω → Ω')
  (hτ: ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht: ∀ a b, R none a b → a = b)
  (ht': ∀ a b, R' none a b → a = b)
include hτ ht' in
open Classical in
/-- 用外延性估计和的上界 -/
theorem matDepBd4 {lo:ℕ} (h0:0 < lo) (hlo: ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β:κ → ℝ) :
    (C.matDep2 R' fun i => β i+C.φ.g (topE E)*Real.log lo) ≤ C.matDep2 R fun i => β i+C.φ.g univ*Real.log m := by
  have hnum (x:Ω'):Nonempty (Fin lo ↪ {c // ∃ ω, τ c ω = x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hlo x)
  let num (x:Ω') := (hnum x).some
  choose pre hpre using fun x h => (num x h).2
  have:Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have:Nonempty (Fin m) := ⟨num (Classical.arbitrary _) ⟨0, h0⟩⟩
  have key (q:Option (κ × E)) (a b:Ω' × Fin lo) (hc:(num a.1 a.2).1 = (num b.1 b.2).1)
      (h:R q (pre a.1 a.2) (pre b.1 b.2)):setoidCarrier R' (topE E) (Fin lo) q a b := by
    have h1:R' q a.1 b.1 := by
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, ← hc]
      exact (hτ ..).2 h
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := topIff.1 hq
    obtain ⟨x, h⟩ := a
    obtain ⟨x', h'⟩ := b
    obtain rfl:x = x' := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have h := C.matDepBd2 (R' := setoidCarrier R' (topE E) (Fin lo)) (R := setoidCarrier R univ (Fin m))
    (fun a => (pre a.1 a.2, (num a.1 a.2).1)) (fun a b hab => ?_) (fun q a b h => key q a b (h.2 (mem_univ _)) h.1) β
  · simpa only [C.matDep3 _ inlMemTop, C.matDep3 _ (mem_univ _), Fintype.card_fin] using h
  · have h := key none a b (Prod.ext_iff.1 hab).2 (refl8 _ (Prod.ext_iff.1 hab).1)
    exact Prod.ext (ht' _ _ h.1) (h.2 (topIff.2 rfl))
include hτ ht ht' in
open Classical in
/-- 用外延性估计和的上界 -/
theorem matDepBd [Nonempty (Fin m)] {hi:ℕ} (hhi: ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β:κ → ℝ) :
    (C.matDep2 R fun i => β i+C.φ.g (topE E)*Real.log m) ≤
      C.matDep2 R' fun i => β i+C.φ.g (algMap E)*Real.log m+C.φ.g (topE E)*Real.log hi := by
  have hnum (x:Ω'):Nonempty ({c // ∃ ω, τ c ω = x} ↪ Fin hi) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hhi x)
  let num (x:Ω') := (hnum x).some
  have hinj {x x':Ω'} (h:x = x') {c c'} (hc:num x c = num x' c'):c.1 = c'.1 := by
    subst h
    exact congrArg Subtype.val ((num x).injective hc)
  have:Nonempty (Fin hi) := ⟨num _ ⟨Classical.arbitrary _, Classical.arbitrary _, rfl⟩⟩
  have h := C.matDepBd2 (R' := setoidCarrier R (topE E) (Fin m)) (R := setoidCarrier (setoidCarrier R' (topE E) (Fin hi)) (algMap E) (Fin m))
    (fun a => ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)) (fun a b hab => ?_) (fun q a b h => ?_) β
  · simpa only [C.matDep3 _ inlMemTop, C.matDep3 _ inlMem2, Fintype.card_fin] using h
  · have hc:a.2 = b.2 := (Prod.ext_iff.1 hab).2
    have hx:τ a.2 a.1 = τ a.2 b.1 := (congrArg (fun p => p.1.1) hab).trans (by rw [hc])
    exact Prod.ext (ht _ _ ((hτ ..).1 (refl8 _ hx))) hc
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc:a.2 = b.2 := by
      by_cases hq:q = none
      · subst hq
        exact hinj (ht' _ _ h1) (h2 (topIff.2 rfl))
      · exact h3 (inlInrIff.2 hq)
    exact ⟨(hτ a.2 ..).1 (by simpa only [← hc] using h1), fun _ => hc⟩
end RealDep
end APF.FlatR.ArbitraryCat
end
end

/- P.M93599 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
open Flat (Vleft)
variable {E:Finset ℝ}
/-- 要求CoeffH含mono及zero -/
structure CoeffH (E:Finset ℝ) (n:ℕ) (e:Fin (n+1) → ℝ):Prop where
  mono:StrictMono e
  zero:e 0 = 0
  image:(univ.image fun α:Fin n => e α.succ) = E
/-- 化简得∃n e,CoeffH E n e -/
theorem strictEqUniv (hE: ∀ a ∈ E, 0 < a): ∃ n e, CoeffH E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp
namespace CoeffH
variable {n:ℕ} {e:Fin (n+1) → ℝ} (h:CoeffH E n e)
include h
/-- 选取α使e α.succ=a -/
theorem submatId5 {a:ℝ} (ha:a ∈ E): ∃ α:Fin n, e α.succ = a := by simpa [← h.image] using ha
/-- 由单调性得0≤e k -/
theorem valNonneg3 (k:Fin (n+1)):0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)
/-- 由单调性得0<a -/
theorem aId (a:ℝ) (ha:a ∈ E):0 < a := by
  obtain ⟨α, rfl⟩ := h.submatId5 ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)
/-- 由单调性得a≤e (Fin.last n) -/
theorem aLeLast (a:ℝ) (ha:a ∈ E):a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.submatId5 ha
  exact h.mono.monotone (Fin.le_last _)
/-- 分情形得e k=0∨e k∈E -/
theorem inlSuccMem (k:Fin (n+1)):e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))
/-- 将有限和化为e (Fin.last n) -/
theorem range28: ∑ α:Fin n, (e α.succ-e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]
/-- 由sum_univ_succ推得abel -/
theorem abel (l:Fin (n+2) → ℝ) (hl:l (Fin.last _) = 0) :
    ∑ k:Fin (n+1), e k*(l k.castSucc-l k.succ) =
      ∑ α:Fin n, (e α.succ-e α.castSucc)*l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k*l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]
end CoeffH
open Classical in
/-- 用条件集定义rootIff4 -/
def rootIff4 (E:Finset ℝ) (y:ℝ):Finset (MoveCarrier E) := {p | ∀ a, p = .inr a → (a:ℝ) ≤ y}
/-- 化简得.inl b∈rootIff4 E y -/
theorem inlRootIff {y:ℝ} (b:Bool): .inl b ∈ rootIff4 E y := by simp [rootIff4]
/-- 化简证属于rootIff4的判据 -/
theorem inrIff6 {y:ℝ} {a:E}: .inr a ∈ rootIff4 E y ↔ (a:ℝ) ≤ y := by
  simp only [rootIff4, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']
/-- 用外延性得topE E=rootIff4 E 0 -/
theorem topEqRootIff (hE: ∀ a ∈ E, 0 < a):topE E = rootIff4 E 0 := by
  ext (b | a)
  · cases b <;> simp [topE, inlRootIff]
  · simp [topE, inrIff6, hE a a.2]
/-- 用外延性得univ=rootIff4 E y -/
theorem univEqRootIff {y:ℝ} (hy: ∀ a ∈ E, a ≤ y):univ = rootIff4 E y := by
  ext (b | a)
  · simp [inlRootIff]
  · simp [inrIff6, hy a a.2]
/-- 素数泛函中有0≤derivW j -/
theorem valNonneg31 (j:ℕ):0 ≤ derivW j := Real.sqrt_nonneg _
/-- 用外延性证EuPl属于segment -/
private theorem segmentMem {a y:ℝ} (ha:0 < a) (hy:a ≤ y) (w:ℝ) :
    (!₂[a*w, 0]:EuPl) ∈ segment ℝ 0 !₂[y*w, 0] := by
  have h0:0 < y := ha.trans_le hy
  refine ⟨1-a/y, a/y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp
/-- 化简求dist的值 -/
private theorem dist35 (a b c d:ℝ):dist (!₂[a, b]:EuPl) !₂[c, d] = √((a-c)^2+(b-d)^2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]
/-- 用外延性证明finCasesEq13 -/
private theorem finCasesEq13:(0:EuPl) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl
variable (hE: ∀ a ∈ E, 0 < a) (j:ℕ) {L y:ℝ}
include hE
/-- 双向比较，将Vleft化为商 -/
theorem vleftEqPow3 (hL:0 ≤ L) (hy:y = 0 ∨ y ∈ E) :
    Vleft (fun v:rootIff4 E y => inlInr8 E j L v) = (L+y*derivW j + √(L^2+(y*derivW j)^2))/2 := by
  have hy0:0 ≤ y*derivW j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (valNonneg31 j)
  have h1:Vleft (fun v:rootIff4 E y => inlInr8 E j L v) = Vleft ![0, !₂[0, L], !₂[y*derivW j, 0]] := by
    refine le_antisymm (vleftBd _ _ ?_) (vleftBd _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, hvAux⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (segmentMem (hE a a.2) (inrIff6.1 hvAux) _)
    · fin_cases v
      · exact ⟨⟨_, inlRootIff false⟩, rfl⟩
      · exact ⟨⟨_, inlRootIff true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inlRootIff false⟩, by simpa [inlInr8] using finCasesEq13⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inrIff6.2 le_rfl⟩, rfl⟩
  rw [h1, vleftEqDist2, finCasesEq13, dist35, dist35, dist35]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_^2)]
  ring
/-- 用y*derivW j控制Vleft -/
theorem vleftLeMul (hy0:0 ≤ y) (hy: ∀ a ∈ E, a ≤ y) :
    Vleft (fun v:algMap E => inlInr8 E j L v) ≤ y*derivW j := by
  refine (vleftBd _ ![0, !₂[y*derivW j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hvAux⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [algMap] at hvAux
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (segmentMem (hE a a.2) (hy a a.2) _)
  · rw [vleftEqDist, finCasesEq13, dist35]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (valNonneg31 j))
omit hE
/-- 定义InlVleft -/
def InlVleft (φ:GNonnegNonneg (MoveCarrier E)) (j:ℕ) (L:ℝ):Prop :=
  ∀ S:Finset (MoveCarrier E), .inl false ∈ S → φ.g S = Vleft fun v:S => inlInr8 E j L v
namespace InlVleft
variable {j} {φ:GNonnegNonneg (MoveCarrier E)} (h:InlVleft φ j L) {n:ℕ} {e:Fin (n+1) → ℝ} (he:CoeffH E n e) (hL:0 < L)
include h he hL
/-- 清分母证φ.g的上下界 -/
theorem addLeRootIff (k:Fin (n+1)):L+e k*derivW j/2 ≤ φ.g (rootIff4 E (e k)) ∧
    φ.g (rootIff4 E (e k)) ≤ L+e k*derivW j/2+(e (Fin.last n)*derivW j)^2/(4*L) := by
  rw [h _ (inlRootIff _), vleftEqPow3 he.aId j hL.le (he.inlSuccMem k)]
  have h1:L ≤ √(L^2+(e k*derivW j)^2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k*derivW j)])
  have h2 := (powBd105 (x := e k*derivW j) hL).2
  have h3:(e k*derivW j)^2/(2*L) ≤ (e (Fin.last n)*derivW j)^2/(2*L) := by
    have := he.valNonneg3 k
    have := valNonneg31 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4:(e (Fin.last n)*derivW j)^2/(2*L) = 2*((e (Fin.last n)*derivW j)^2/(4*L)) := by
    field_simp
    ring
  constructor <;> linarith
/-- 化简得φ.g (topE E)=L -/
theorem topEqRootIff:φ.g (topE E) = L := by
  rw [ArbitraryCat.topEqRootIff he.aId, h _ (inlRootIff _), vleftEqPow3 he.aId j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]
/-- 用和控制φ.g univ -/
theorem univLeLast:φ.g univ ≤ L+e (Fin.last n)*derivW j := by
  rw [univEqRootIff he.aLeLast, h _ (inlRootIff _), vleftEqPow3 he.aId j hL.le (he.inlSuccMem _)]
  have h0 := mul_nonneg (he.valNonneg3 (Fin.last n)) (valNonneg31 j)
  have: √(L^2+(e (Fin.last n)*derivW j)^2) ≤ L+e (Fin.last n)*derivW j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith
omit hL in
/-- 用积控制φ.g -/
theorem lastBd:φ.g (algMap E) ≤ e (Fin.last n)*derivW j :=
  (h _ inlMem2).trans_le (vleftLeMul he.aId j (he.valNonneg3 _) he.aLeLast)
end InlVleft
end APF.FlatR.ArbitraryCat
end
end

/- P.M70655 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {ρ κ Ω:Type} {E:Finset ℝ} {I:Finset BinIdx} {j:ℕ} {L:ℝ}
/-- 逐分支定义cProps5 -/
abbrev cProps5 (x:κ → PathP BinIdx) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ):SetoidCarrier2 κ E (DyadSample I j)
  | none => ⊥
  | some q => Setoid.ker (DyadSample.lab (x q.1 q.2))
/-- 用积定义cProps7 -/
abbrev cProps7 (R:SetoidCarrier2 κ E Ω) (x':PathP BinIdx) (I:Finset BinIdx) (j:ℕ):SetoidCarrier2 κ E (Ω × DyadSample I j) := fun q =>
  (R q).prod (cProps5 (fun _ => x') I E j q)
/-- 按定义证cProps7的等价判据 -/
theorem iffIff15 {R:SetoidCarrier2 κ E Ω} {x':PathP BinIdx} {q} {a b:Ω × DyadSample I j} :
    cProps7 R x' I j q a b ↔ R q a.1 b.1 ∧ cProps5 (fun _ => x') I E j q a.2 b.2 := Iff.rfl
/-- 清分母时用基数控制积 -/
theorem powLeLog25 (hj: #I ≤ j):smFunc I j*derivW j^2 ≤ 2*Real.log (Fintype.card (MatAckD I)) := by
  have := DyadSample.nonempPushforward hj
  have h1:Fintype.card (DyadSample I j) ≤ Fintype.card (MatAckD I)^2^j :=
    (Fintype.card_le_of_injective (fun ω:DyadSample I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2:smFunc I j ≤ 2^j*Real.log (Fintype.card (MatAckD I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [derivW, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp
variable {n:ℕ} {e:Fin (n+1) → ℝ} {x':PathP BinIdx}
/-- 逐项证使对数和与ioiUniv相等 -/
theorem tendstoGtLog7 (he:CoeffH E n e) (hx:x'.IsNonnegativeFil) (hE:Renaming2 x' E) (hj: #I ≤ j) :
    ∃ (N:Fin (n+1) → ℕ) (fr:DyadSample I j ≃ ∀ k, Fin (N k)),
      (∀ (q:Option (κ × E)) ω ω', cProps5 (fun _ => x') I E j q ω ω' ↔
        ∀ k, inlInr44 q ∈ rootIff4 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k*derivW j/2*Real.log (N k) = ioiUniv x' I j := by
  have hmono:Monotone x' := hx.1.elim fun _ h => h.mono
  set Y:Fin (n+2) → SampPart BinIdx := Fin.snoc (α := fun _ => SampPart BinIdx) (fun k => x' (e k)) ⊤ with hY
  have hc (k:Fin (n+1)):Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl:Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have hMonotoneE:Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0:Y 0 ≤ coordPart I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := derE hj Y hMonotoneE h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inlRootIff _))⟩
    · obtain ⟨α, rfl⟩ := he.submatId5 ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inrIff6 (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logUniv2 (Y m) I j) (by rw [hl, logUnivEqZero])
    rw [succE hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring
/-- 选取γ满足L -/
theorem RealDep.matLeLast (C:RealDep ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R:SetoidCarrier2 κ E Ω)
    (hC:InlVleft C.φ j L) (he:CoeffH E n e) (hL:0 < L) (hx:x'.IsNonnegativeFil) (hE:Renaming2 x' E) (hj: #I ≤ j) :
    ∃ γ:ℝ, (∀ β, C.matDep2 (cProps7 R x' I j) β = C.matDep2 R fun i => β i+γ) ∧ L*smFunc I j+ioiUniv x' I j ≤ γ ∧
      γ ≤ L*smFunc I j+ioiUniv x' I j+e (Fin.last n)^2*Real.log (Fintype.card (MatAckD I))/L := by
  have := DyadSample.nonempPushforward hj
  obtain ⟨N, fr, hfr, hA⟩ := tendstoGtLog7 (κ := κ) he hx hE hj
  have hN (k:Fin (n+1)):0 < N k := (fr (Classical.arbitrary _) k).pos
  have diffExp (k:Fin (n+1)):0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ:smFunc I j = ∑ k, Real.log (N k) := by
    rw [smFunc, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (rootIff4 E (e k))*Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.matDepE (R' := fun q => (cProps7 R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.matDepE2 R N hN _ (fun _ => inlRootIff _) (fun q a b => iffIff15.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).1 (diffExp k)]
  · have h1: ∑ k, C.φ.g (rootIff4 E (e k))*Real.log (N k) ≤
        L*smFunc I j+ioiUniv x' I j+(e (Fin.last n)*derivW j)^2/(4*L)*smFunc I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).2 (diffExp k)]
    have h2 := mul_le_mul_of_nonneg_left (powLeLog25 hj)
      (by positivity:0 ≤ e (Fin.last n)^2/(4*L))
    have h3:0 ≤ e (Fin.last n)^2*Real.log (Fintype.card (MatAckD I))/L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4:e (Fin.last n)^2/(4*L)*(2*Real.log (Fintype.card (MatAckD I))) =
        e (Fin.last n)^2*Real.log (Fintype.card (MatAckD I))/L/2 := by
      field_simp
      ring
    have h5:(e (Fin.last n)*derivW j)^2/(4*L)*smFunc I j =
        e (Fin.last n)^2/(4*L)*(smFunc I j*derivW j^2) := by ring
    linarith
end APF.FlatR.ArbitraryCat
end
end

/- P.M08489 -/
section
noncomputable section
namespace APF.FlatR
/-- 逐点得Renaming g.symm I -/
theorem renaming2 {N:Type} [CoordAlph N] [DecidableEq N] {g:Equiv.Perm (SampSpace N)} {I:Finset N}
    (hg:Renaming g I):Renaming g.symm I := by
  have h1: ∀ ω, outsidePartL I (g.symm ω) ω := fun ω => (outsidePartL I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η:SampSpace N := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη:coordPart I η (g.symm ω') := ElimH.valBdIff.2 fun n hn => ite_eq_left hn
  have hg':g η = ω := funext fun n => by
    by_cases hn:n ∈ I
    · have := ElimH.valBdIff.1 (hg.2 _ _ hη) n hn
      rw [this, g.apply_symm_apply]
      exact (ElimH.valBdIff.1 e n hn).symm
    · rw [ElimH.iffElim.1 (hg.1 η) n hn, ← ElimH.iffElim.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]
variable {I:Finset BinIdx} {E:Finset ℝ}
/-- 改写得LocAux I E (x.move g) -/
theorem locMove {x:PathP BinIdx} (hx:LocAux I E x) {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) :
    LocAux I E (x.move g) := by
  have h := ElimH.move3 hx.2.1 hg (renaming2 hg)
  refine ⟨⟨⟨I, h⟩, fun t ht => ?_⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  · rw [PathP.move, hx.1.2 t ht]
    exact (ElimH.elimInr8 g).map_bot
  · rw [PathP.move, PathP.move, hx.2.2.2 s t hs hst he]
/-- 由单调性得LocAux I E (x.add x') -/
theorem localA {x x':PathP BinIdx} (hx:LocAux I E x) (hx':LocAux I E x'):LocAux I E (x.add x') := by
  have neg: ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [PathP.add, ht, hx.1.2 t ht, hx'.1.2 t ht]
  have pos: ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  have h:(x.add x').IsFilOn I :=
    { mono := fun s t hst => by
        rcases le_or_gt s 0 with hs | hs
        · rw [neg s hs]; exact bot_le
        · rw [pos s hs, pos t (hs.trans_le hst)]
          exact inf_le_inf (hx.2.1.mono hst) (hx'.2.1.mono hst)
      finite := ((hx.2.1.finite.image2 (· ⊓ ·) hx'.2.1.finite).insert ⊥).subset (by
        rintro _ ⟨t, rfl⟩
        rcases le_or_gt t 0 with ht | ht
        · exact Or.inl (neg t ht)
        · exact Or.inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩)
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        obtain ⟨a, ha, h⟩ := hx.2.1.left t
        obtain ⟨b, hb, h'⟩ := hx'.2.1.left t
        refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
        have m1 := min_le_left t (min a b)
        have prodEqMul := (min_le_right t (min a b)).trans (min_le_left a b)
        have maxLeMaxRightMap := (min_le_right t (min a b)).trans (min_le_right a b)
        rw [pos s (by linarith [hs.1]), pos t ht, h s ⟨by linarith [hs.1], hs.2⟩, h' s ⟨by linarith [hs.1], hs.2⟩]
      low := ⟨0, neg 0 le_rfl⟩
      high := by
        obtain ⟨a, ha⟩ := hx.2.1.high
        obtain ⟨b, hb⟩ := hx'.2.1.high
        refine ⟨max 1 (max a b), ?_⟩
        rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
        exact ⟨top_le_iff.1 (ha ▸ hx.2.1.mono ((le_max_left a b).trans (le_max_right ..))),
          top_le_iff.1 (hb ▸ hx'.2.1.mono ((le_max_right a b).trans (le_max_right ..)))⟩
      pos := fun t ht => by
        rw [pos t ht]
        exact le_inf (hx.2.1.pos t ht) (hx'.2.1.pos t ht)
      neg := fun t ht => by
        have := hx.2.1.neg t ht
        rw [PathP.restrict, hx.1.2 t ht] at this
        rwa [PathP.restrict, neg t ht] }
  refine ⟨⟨⟨I, h⟩, neg⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  rw [pos s hs, pos t (hs.trans_le hst), hx.2.2.2 s t hs hst he, hx'.2.2.2 s t hs hst he]
end APF.FlatR
end
end

/- P.M31797 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {ρ κ:Type} {E:Finset ℝ} {I I' J:Finset BinIdx} {j:ℕ} {L:ℝ}
/-- 用ω.lab Y=ω'.lab Y刻画lab -/
private theorem labIff2 (Y:SampPart BinIdx) (g:Equiv.Perm (Fin (2^j))) (ω ω':DyadSample I j) :
    (g • ω).lab Y = (g • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [DyadSample.lab9, DyadSample.lab9]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩
/-- 用cProps5刻画cProps7 -/
private theorem rkBdIff6 (h:I ⊆ J) (h':I' ⊆ J) (hJA:J ⊆ I ∪ I') (hE: ∀ a ∈ E, 0 < a)
    {x:κ → PathP BinIdx} {x':PathP BinIdx} (hx: ∀ i, (x i).IsFilOn I) (hx':x'.IsFilOn I')
    (g g':Equiv.Perm (Fin (2^j))) (q:Option (κ × E)) (a b:DyadSample J j) :
    cProps7 (cProps5 x I E j) x' I' j q (g • a.restrict h, g' • a.restrict h') (g • b.restrict h, g' • b.restrict h') ↔
      cProps5 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => DyadSample.inj25 h h' hJA (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((labIff2 ..).and (labIff2 ..)).trans
      ((DyadSample.labIffBd h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl
/-- 验证和满足Real.log -/
private theorem logBd354 {k m lo hi A B:ℝ} (hk:2 ≤ k) (hm:0 < m) (hhi:0 < hi) (hA:0 < A) (hB:0 < B)
    (h1:(1-1/k)*m*A ≤ lo*B) (h2:hi*B ≤ (1+1/k)*m*A) :
    Real.log m+Real.log A-2/k ≤ Real.log lo+Real.log B ∧
      Real.log hi+Real.log B ≤ Real.log m+Real.log A+2/k := by
  have hu:0 < 1/k := by positivity
  have hu':1/k ≤ 1/2 := one_div_le_one_div_of_le two_pos hk
  have hAddLePmin:2/k = 2*(1/k) := by ring
  have hp:0 < (1-1/k)*m*A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo:0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1+1/k by positivity)
  have h6Aux := Real.one_sub_inv_le_log_of_pos (show 0 < 1-1/k by linarith)
  have h7:(1-1/k)⁻¹ ≤ 1+2*(1/k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith
/-- 选取K控制0 -/
private theorem unionBd (hd:Disjoint I I') {n:ℕ} {e:Fin (n+1) → ℝ} (he:CoeffH E n e) :
    ∃ K:ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x':PathP BinIdx, LocAux (I ∪ I') E x → LocAux (I ∪ I') E x' →
      x.IsFilOn I → x'.IsFilOn I' → ioiUniv (x.add x') (I ∪ I') j ≤ ioiUniv x I j+ioiUniv x' I' j ∧
        ioiUniv x I j+ioiUniv x' I' j ≤ ioiUniv (x.add x') (I ∪ I') j+K*(derivW j*(j+1)) := by
  obtain ⟨C, hC⟩ := srLeUniv I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.valNonneg3 (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y:PathP BinIdx} (hy:LocAux (I ∪ I') E y) := succE hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hstepA (α:Fin n):0 ≤ e α.succ-e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α:Fin n):0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have hlab (α:Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have haddAux (α:Fin n):x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw:0 ≤ derivW j/2 := by have := valNonneg31 j; positivity
  have hK:e (Fin.last n) * |C| / 2*(derivW j*(j+1)) =
      derivW j/2 * ∑ α:Fin n, (e α.succ-e α.castSucc)*(|C| * (j+1)) := by
    rw [← sum_mul, he.range28]
    ring
  simp only [hsum (localA hx hx'), hsum hx, hsum hx', hK, haddAux, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hlab α).1 (hstepA α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((hlab α).2.trans ?_) (hstepA α)) hw⟩
  gcongr
  exact le_abs_self C
/-- 选取K满足有界条件 -/
theorem exMatDep2 [Fintype ρ] [Fintype κ] (hd:Disjoint I I') {x:κ → PathP BinIdx} {x':PathP BinIdx}
    (hx: ∀ i, LocAux (I ∪ I') E (x i)) (hx':LocAux (I ∪ I') E x') (h: ∀ i, (x i).IsFilOn I) (h':x'.IsFilOn I') :
    ∃ K K':ℝ, ∀ (j:ℕ) (L:ℝ) (C:RealDep ρ κ E) (β:κ → ℝ), #(I ∪ I')+1 ≤ j → 0 < L → InlVleft C.φ j L →
      |(C.matDep2 (cProps5 (fun i => (x i).add x') (I ∪ I') E j) fun i => β i-ioiUniv ((x i).add x') (I ∪ I') j) -
        C.matDep2 (cProps5 x I E j) fun i => β i-ioiUniv (x i) I j+L*(smFunc (I ∪ I') j-smFunc I j)| ≤
      L*(2/2^j)+K*(derivW j*(j+1))+K'/L := by
  classical
  obtain ⟨n, e, he⟩ := strictEqUniv hx'.2.2.1
  obtain ⟨K, hK, smSpan52⟩ := unionBd hd he
  obtain ⟨c, hc⟩ := equivLtCard (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY:0 ≤ Y := he.valNonneg3 _
  refine ⟨K+Y*c, Y^2*Real.log (Fintype.card (MatAckD I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, hcountA⟩ := hc j hj
  have hj': #(I ∪ I') ≤ j := by omega
  have hCardLeCard: #I ≤ j := (card_le_card subset_union_left).trans hj'
  have hCardLeCard2: #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := DyadSample.nonempPushforward hj'
  have := DyadSample.nonempPushforward hCardLeCard
  have := DyadSample.nonempPushforward hCardLeCard2
  have hw := valNonneg31 j
  have hHcountE := hcountA (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0:0 < m := (hlo.trans_le hHcountE.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi:0 < hi := hlo.trans_le (hHcountE.1.trans hHcountE.2)
  have:Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I:Finset BinIdx) [Nonempty (DyadSample I j)]:(0:ℝ) < Fintype.card (DyadSample I j) := by
    exact_mod_cast Fintype.card_pos
  have hk:(2:ℝ) ≤ 2^j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨hSc5, hLtOfLtOfLe2⟩ := logBd354 hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← smFunc, ← smFunc, ← smFunc] at hSc5 hLtOfLtOfLe2
  have hLog28:0 ≤ Real.log m := Real.log_natCast_nonneg m
  have log153:Real.log m ≤ c*(j+1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have:j*Real.log 2 ≤ j*1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have hSgEqSm:Y*derivW j*Real.log m ≤ Y*c*(derivW j*(j+1)) :=
    (mul_le_mul_of_nonneg_left log153 (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univLeLast he hL) hLog28
  have hbase := mul_le_mul_of_nonneg_right (hC.lastBd he) hLog28
  have hMulLeNonnegLeft51 := mul_le_mul_of_nonneg_left hSc5 hL.le
  have hMulLeNonnegLeft69 := mul_le_mul_of_nonneg_left hLtOfLtOfLe2 hL.le
  have hτ := fun c => rkBdIff6 subset_union_left subset_union_right subset_rfl he.aId h h' (g c).1 (g c).2
  have ht' (a b) (hab:cProps7 (cProps5 x I E j) x' I' j none a b):a = b := Prod.ext hab.1 hab.2
  have hlowAux := C.matDepBd4 _ hτ ht' hlo (fun p => by convert (hcountA p.1 p.2).1)
    fun i => β i-ioiUniv ((x i).add x') (I ∪ I') j-C.φ.g univ*Real.log m
  have cplx26 := C.matDepBd _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (hcountA p.1 p.2).2)
    fun i => β i-ioiUniv ((x i).add x') (I ∪ I') j-C.φ.g (topE E)*Real.log m
  obtain ⟨γ, hγ, hSubMemIdeal_2, vecVec⟩ := C.matLeLast (cProps5 x I E j) hC he hL hx'.1 hx'.2.2 hCardLeCard2
  simp only [sub_add_cancel, hγ, hC.topEqRootIff he hL] at hlowAux cplx26
  have e1:0 ≤ L*(2/2^j) := by positivity
  have e2:0 ≤ K*(derivW j*(j+1)) := by positivity
  have e3A:0 ≤ Y*c*(derivW j*(j+1)) := by positivity
  have e4:0 ≤ Y^2*Real.log (Fintype.card (MatAckD I'))/L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨cplx26.trans (C.matDepBd3 _ (by linarith) fun i => ?_),
    (C.matDepBd3 _ (by linarith) fun i => ?_).trans (add_le_add_left hlowAux _)⟩
  · linarith [(smSpan52 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(smSpan52 j hj' _ _ (hx i) hx' (h i) h').1]
end APF.FlatR.ArbitraryCat
end
end

/- P.M50719 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
/-- 要求存在J满足有界条件 -/
def ExpPoly (F:TensVal P) (ℓ:ℕ) (G:ℝ) (y:V → P) (T:(∀ v, X v) → ℚ) (r:ℝ):Prop :=
  ∃ (J:ℕ) (t:Fin J → (∀ v, X v) → ℚ) (m:Fin J → ℤ), (∀ j, PadicNormH ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (labT (t j) y)-m j)/G) ≤ Real.exp (r/G)
variable {F:TensVal P} {ℓ:ℕ} [hℓ:Fact ℓ.Prime] {G:ℝ} {y:V → P} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
  {r s:ℝ}
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] [(v : V) → Fintype (Y v)] in
/-- 逐点，将tensKron展开为求和 -/
theorem sum570 {ι:Type} [Fintype ι] (S:(∀ v, X v) → ℚ) (t:ι → (∀ v, Y v) → ℚ) :
    tensKron S (∑ j, t j) = ∑ j, tensKron S (t j) := funext fun z => by simp [tensKron, mul_sum]
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] [(v : V) → Fintype (Y v)] in
/-- 逐点，将tensKron展开为求和 -/
theorem sum145 {ι:Type} [Fintype ι] (t:ι → (∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) :
    tensKron (∑ j, t j) T = ∑ j, tensKron (t j) T := funext fun z => by simp [tensKron, sum_mul]
namespace ExpPoly
omit hℓ in
/-- 推出ExpPoly F ℓ G y (∑j,t j) r -/
theorem equivFinComp {ι:Type} [Fintype ι] (t:ι → (∀ v, X v) → ℚ) (m:ι → ℤ) (h: ∀ j, PadicNormH ℓ (m j) (t j))
    (hr: ∑ j, Real.exp ((F.val (labT (t j) y)-m j)/G) ≤ Real.exp (r/G)):ExpPoly F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (labT (t j) y)-m j)/G)).trans_le hr⟩
omit hℓ in
/-- 构造ExpPoly所需见证 -/
theorem aevalIff (r:ℝ):ExpPoly F ℓ G y (0:(∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩
omit hℓ in
/-- 构造ExpPoly所需见证 -/
theorem derEqSeries {m:ℤ} (h:PadicNormH ℓ m S):ExpPoly F ℓ G y S (F.val (labT S y)-m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩
/-- 推出∃r,ExpPoly F ℓ G y S r -/
theorem exProtected (S:(∀ v, X v) → ℚ): ∃ r, ExpPoly F ℓ G y S r :=
  let ⟨_, hm⟩ := exExGeRat (ℓ := ℓ) S
  ⟨_, derEqSeries hm⟩
omit hℓ in
/-- 推出ExpPoly F ℓ G y (∑i,x i) r -/
theorem mprA {ι:Type} [Fintype ι] {x:ι → (∀ v, X v) → ℚ} {w:ι → ℝ} (h: ∀ i, ExpPoly F ℓ G y (x i) (w i))
    (hr: ∑ i, Real.exp (w i/G) ≤ Real.exp (r/G)):ExpPoly F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx: ∑ i, x i = ∑ p:Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine equivFinComp _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i
variable (hG0Aux:0 < G)
include hG0Aux
omit hℓ in
/-- 推出ExpPoly F ℓ G y S s -/
theorem mono (h:ExpPoly F ℓ G y S r) (hr:r ≤ s):ExpPoly F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hG0Aux.le))⟩
omit hℓ in
/-- 逐项比较传递ExpPoly条件 -/
theorem map (L:((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL: ∀ J (t:Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k:ℤ} {c:ℝ} (hk: ∀ m t, PadicNormH ℓ m t → PadicNormH ℓ (m+k) (L t))
    (hc: ∀ t, F.val (labT (L t) y) ≤ F.val (labT t y)+c) (h:ExpPoly F ℓ G y T r) :
    ExpPoly F ℓ G y (L T) (r+(c-k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j+k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hG0Aux.le
  push_cast
  linarith [hc (t j)]
/-- 逐点得ExpPoly F ℓ G y S r -/
theorem rkBd19 (h:MaxH S T) (hT:ExpPoly F ℓ G y T r):ExpPoly F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = applyMaps (fun v a b => (A v a b:ℚ)) T from funext hA]
  simpa using hT.map hG0Aux (applyMaps fun v a b => (A v a b:ℚ)) (fun _ => sum29 _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.max3 A) fun t => by simpa using F.rkBd ⟨_, fun _ => rfl⟩ y
/-- 分类传递ExpPoly条件 -/
theorem smul (c:ℚ) (h:ExpPoly F ℓ G y S r):ExpPoly F ℓ G y (c • S) (r-padicValRat ℓ c) := by
  by_cases hc:c = 0
  · simpa [hc] using aevalIff r
  simpa [sub_eq_add_neg] using h.map hG0Aux (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]
/-- 用map推出ExpPoly -/
protected theorem kronMapEqTr (hS:ExpPoly F ℓ G y S r) (hT:ExpPoly F ℓ G y T s):ExpPoly F ℓ G y (tensKron S T) (r+s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [sum145]
  refine mprA (w := fun j => s+(F.val (labT (t j) y)-m j)) (fun j => ?_) ?_
  · exact hT.map hG0Aux (tensKron (t j)) (fun _ => sum570 _) (fun k u hu => add_comm (m j) k ▸ (hm j).kronMapEqTr hu)
      fun u => (F.mulLeMax _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
/-- 化简得ExpPoly F ℓ G y S 0 -/
theorem rkBdSub (h: ∀ x, S x = 1):ExpPoly F ℓ G y S 0 := by
  have h1:ExpPoly F ℓ G y (tensPow 0 S) 0 := by
    simpa [F.pow] using derEqSeries (F := F) (G := G) (y := y)
      (PadicNormH.mapNeZeroNeZero (ℓ := ℓ) (S := tensPow 0 S) fun _ => ⟨1, by simp [tensPow]⟩)
  exact h1.rkBd19 hG0Aux (MaxH.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, tensPow])
/-- 对s归纳证求和保持ExpPoly -/
private theorem expInt {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v, Fintype (X i v)]
    {T: ∀ i, (∀ v, X i v) → ℚ} {r:ι → ℝ} (h: ∀ i, ExpPoly F ℓ G y (T i) (r i)) (s:Finset ι) :
    ExpPoly F ℓ G y (fun z: ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact rkBdSub hG0Aux fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).kronMapEqTr hG0Aux ih).rkBd19 hG0Aux (MaxH.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)
/-- 求和保持ExpPoly -/
protected theorem intA {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v, Fintype (X i v)]
    {T: ∀ i, (∀ v, X i v) → ℚ} {r:ι → ℝ} (h: ∀ i, ExpPoly F ℓ G y (T i) (r i)) :
    ExpPoly F ℓ G y (intA T) (∑ i, r i) := expInt hG0Aux h univ
/-- 化简传递ExpPoly条件 -/
protected theorem rkEqSm (h:ExpPoly F ℓ G y S r) (n:ℕ):ExpPoly F ℓ G y (tensPow n S) (n*r) := by
  simpa [intId4] using ExpPoly.intA hG0Aux (X := fun _:Fin n => X) fun _ => h
/-- 用r控制相反数 -/
theorem padicLeR (h:ExpPoly F ℓ G y S r) {x: ∀ v, X v} (hx:S x ≠ 0): -(padicValRat ℓ (S x):ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := padicValBd hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (labT (t j) y)-m j)/G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hG0Aux] at h1
  have h2:(m j:ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.valNonneg3 (labT (t j) y)]
end ExpPoly
section dimA
variable (hG0Aux:0 < G)
include hG0Aux
omit hℓ in
/-- 构造ExpPoly所需见证 -/
private theorem logExp8 {J:ℕ} {t:Fin J → (∀ v, X v) → ℚ} {m:Fin J → ℤ} (hm: ∀ j, PadicNormH ℓ (m j) (t j))
    (h0: ∑ j, t j ≠ 0) :
    ExpPoly F ℓ G y (∑ j, t j) (G*Real.log (∑ j, Real.exp ((F.val (labT (t j) y)-m j)/G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hG0Aux.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]
/-- 换指标得sInfLog F ℓ G S y≤r -/
theorem ExpPoly.rBd13 (h:ExpPoly F ℓ G y S r) (h0:S ≠ 0):sInfLog F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s:Finset (Fin J) := {j | t j ≠ 0} with hs
  let e:Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M:Type} [AddCommMonoid M] (f:Fin J → M): ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x):ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (logExp8 hG0Aux (fun j => (hm' j).2) h0).padicLeR hG0Aux hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (labT (t j) y)-m j)/G), ← le_div_iff₀' hG0Aux,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw
/-- 由单调性得ExpPoly F ℓ G y S r -/
theorem exLtInfLtExp (h0:S ≠ 0) (h:sInfLog F ℓ G S y < r):ExpPoly F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := exExGeRat (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (logExp8 hG0Aux (fun j => (hm j).2) h0).mono hG0Aux hlt.le
end dimA
end APF.FlatR
end
end

/- P.M46767 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F:TensVal P} {ℓ:ℕ} [hℓ:Fact ℓ.Prime] {G:ℝ} {y:V → P} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
  {r s a:ℝ} (hG0Aux:0 < G)
include hG0Aux
/-- 用sInfLog控制相反数 -/
private theorem padicBd3 {x: ∀ v, X v} (hx:S x ≠ 0) :
    -(padicValRat ℓ (S x):ℝ) ≤ sInfLog F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (exLtInfLtExp hG0Aux (Function.ne_iff.2 ⟨x, hx⟩) hr).padicLeR hG0Aux hx
/-- 用商控制相反数 -/
private theorem padicBd4 {x: ∀ v, X v} (hx:S x ≠ 0) {n:ℕ} (hn:0 < n) :
    -(padicValRat ℓ (S x):ℝ) ≤ sInfLog F ℓ G (tensPow n S) y/n := by
  have hp:(tensPow n S fun v _ => x v) = S x^n := by simp [tensPow]
  have := padicBd3 (F := F) (ℓ := ℓ) (y := y) hG0Aux (hp ▸ pow_ne_zero n hx:(tensPow n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith
/-- 线性组合验证Subadditive -/
private theorem subadditiveGt (h0:S ≠ 0):Subadditive fun n => sInfLog F ℓ G (tensPow n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := exLtInfLtExp (F := F) (ℓ := ℓ) (y := y) hG0Aux (valNeZero8 h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := exLtInfLtExp (F := F) (ℓ := ℓ) (y := y) hG0Aux (valNeZero8 h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.kronMapEqTr hG0Aux hn).rkBd19 hG0Aux (singleEqMul S m n).1).rBd13 hG0Aux (valNeZero8 h0 _)]
/-- 由isAlgIsRing推得tendstoGtTop65 -/
private theorem tendstoGtTop65 (h0:S ≠ 0) :
    Tendsto (fun n:ℕ => sInfLog F ℓ G (tensPow n S) y/n) atTop (𝓝 (isAlgIsRing F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb:BddBelow (Set.range fun n:ℕ => sInfLog F ℓ G (tensPow n S) y/n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x):ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (padicBd4 hG0Aux hx hn)
  convert (subadditiveGt hG0Aux h0).tendsto_lim hb
  rw [isAlgIsRing, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩
/-- 转换数域证明atTop18 -/
theorem atTop18 (h0:S ≠ 0) (h:isAlgIsRing F ℓ G S y < a) :
    ∀ᶠ n:ℕ in atTop, ExpPoly F ℓ G y (tensPow n S) (n*a) := by
  filter_upwards [(tendstoGtTop65 hG0Aux h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hn0Aux
  exact exLtInfLtExp hG0Aux (valNeZero8 h0 n) ((div_lt_iff₀' (by exact_mod_cast hn0Aux)).1 hn)
/-- 选取n控制0 -/
theorem mulPos (h0:S ≠ 0) (h:isAlgIsRing F ℓ G S y < a): ∃ n:ℕ, 0 < n ∧ ExpPoly F ℓ G y (tensPow n S) (n*a) :=
  ((eventually_gt_atTop 0).and (atTop18 hG0Aux h0 h)).exists
/-- 推出n*isAlgIsRing F ℓ G S y≤r -/
theorem ExpPoly.mulLeR {n:ℕ} (h:ExpPoly F ℓ G y (tensPow n S) r) (h0:S ≠ 0):n*isAlgIsRing F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [tensPow] using h.padicLeR hG0Aux (x := fun _ => Fin.elim0) (by simp [tensPow])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x):ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact padicBd4 hG0Aux hx hk
  · exact div_le_div_of_nonneg_right (h.rBd13 hG0Aux (valNeZero8 h0 n)) n.cast_nonneg
/-- 推出isAlgIsRing F ℓ G S y≤a -/
theorem ExpPoly.mBd2 {n:ℕ} (h:ExpPoly F ℓ G y (tensPow n S) (n*a)) (h0:S ≠ 0) (hn:0 < n) :
    isAlgIsRing F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mulLeR hG0Aux h0) (by exact_mod_cast hn)
/-- 选取K满足ExpPoly -/
private theorem val23 (h: ∀ᶠ n:ℕ in atTop, ExpPoly F ℓ G y (tensPow n S) (n*a)) :
    ∃ K:ℝ, ∀ n:ℕ, ExpPoly F ℓ G y (tensPow n S) (n*a+K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n:ℕ => ExpPoly.exProtected (F := F) (ℓ := ℓ) (G := G) (y := y) (tensPow n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n:Fin N => r n-n*a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono hG0Aux (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono hG0Aux (by linarith [le_max_right K 0])
/-- 逐项证求和保持ExpPoly -/
private theorem intGtSum {ι:Type} [Fintype ι] [DecidableEq ι] {T:ι → (∀ v, X v) → ℚ} {K:ι → ℝ}
    (h: ∀ i (n:ℕ), ExpPoly F ℓ G y (tensPow n (T i)) (n*a+K i)) {n:ℕ} (u:Fin n → ι) :
    ExpPoly F ℓ G y (intA fun k => T (u k)) (n*a + ∑ i, K i) := by
  let e (i:ι) := Fintype.equivFin {k // u k = i}
  have hcard: ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := ExpPoly.intA hG0Aux fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.rkBd19 hG0Aux (MaxH.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [intA, intA, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [tensPow, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]
/-- 分类时用基数控制和式 -/
theorem sumLeLog2 {ι:Type} [Fintype ι] (T:ι → (∀ v, X v) → ℚ) (h: ∀ i, T i ≠ 0 → isAlgIsRing F ℓ G (T i) y ≤ s)
    (h0: ∑ i, T i ≠ 0):isAlgIsRing F ℓ G (∑ i, T i) y ≤ s+G*Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc:(0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have htRank (i:ι): ∀ᶠ n:ℕ in atTop, ExpPoly F ℓ G y (tensPow n (T i)) (n*(s+ε)) := by
    by_cases hi:T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show tensPow n (T i) = 0 from funext fun _ => by simp [tensPow, hi, hn.ne']]
      exact ExpPoly.aevalIff _
    · exact atTop18 hG0Aux hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => val23 hG0Aux (htRank i)
  refine ProdEqProdLe.aLeB2 (c := ∑ i, K i) fun n => ExpPoly.mulLeR hG0Aux ?_ h0
  rw [show tensPow n (∑ i, T i) = ∑ u:Fin n → ι, intA fun k => T (u k) from
    funext fun z => by simp only [tensPow, intA, Finset.sum_apply, Fintype.prod_sum]]
  refine ExpPoly.mprA (fun u => intGtSum hG0Aux hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring
end APF.FlatR
end
end

/- P.M55033 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F:TensVal P} {ℓ:ℕ} [hℓ:Fact ℓ.Prime] {G:ℝ} {y:V → P} {S:(∀ v, X v) → ℚ}
  {T:(∀ v, Y v) → ℚ} {r:ℝ}
/-- 取值为(poly19 A t x).coeff k -/
private def log108 (A: ∀ v, X v → Y v → Polynomial ℤ) (k:ℕ) (t:(∀ v, Y v) → ℚ) (x: ∀ v, X v):ℚ :=
  (poly19 A t x).coeff k
omit [(v : V) → Fintype (X v)] in
/-- 将log108展开为系数和 -/
private theorem logEqCoeff (A: ∀ v, X v → Y v → Polynomial ℤ) (k:ℕ) (t:(∀ v, Y v) → ℚ) (x: ∀ v, X v) :
    log108 A k t x = ∑ z: ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k:ℤ)*t z := by
  simp only [log108, poly19, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]
/-- 逐项时用对数控制F.val -/
private theorem polyBd41 (A: ∀ v, X v → Y v → Polynomial ℤ) (k:ℕ) {N:ℕ}
    (hN: ∀ (x: ∀ v, X v) (z: ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t:(∀ v, Y v) → ℚ) :
    F.val (labT (log108 A k t) y) ≤ F.val (labT t y)+F.g y*Real.log (N+1) := by
  have diffExp:0 ≤ F.g y*Real.log (N+1) := mul_nonneg (F.valNonneg17 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.const _ y fun u => hV.elim u, F.const t y fun u => hV.elim u]
    simpa using diffExp
  by_cases h0:log108 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valNonneg3 _) diffExp
  have hsum:log108 A k t = ∑ j:Fin (N+1), (ProdEqProdLe.zeroNeEval j).coeff k •
      applyMaps (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (ProdEqProdLe.exMvIdeal j)) t := funext fun x => by
    have hdegAux:(poly19 A t x).natDegree < N+1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [log108, ProdEqProdLe.coeff36 _ hdegAux, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (ProdEqProdLe.eval109 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.infLeHt _ y (s := F.val (labT t y)) (fun j _ => F.rkBd ((RatTens.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0
variable (hG:F.g y ≤ G) (hG0Aux:0 < G)
include hG hG0Aux
/-- 用sum_comm推出ExpPoly -/
private theorem ExpPoly.log108 (A: ∀ v, X v → Y v → Polynomial ℤ) (k:ℕ) {N:ℕ}
    (hN: ∀ (x: ∀ v, X v) (z: ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h:ExpPoly F ℓ G y T r) :
    ExpPoly F ℓ G y (log108 A k T) (r+G*Real.log (N+1)) := by
  refine (h.map hG0Aux (FlatR.log108 A k) (k := 0) (c := G*Real.log (N+1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.padicSumLe _ (logEqCoeff A k t)) fun t => ?_).mono hG0Aux (by simp)
  · simp only [logEqCoeff, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (polyBd41 A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))
/-- 逐点得isAlgIsRing F ℓ G S y≤r -/
theorem ExpPoly.rBd12 {A: ∀ v, X v → Y v → Polynomial ℤ} {e:ℕ} (hA:CastHom A e S T) (h0:S ≠ 0)
    (h:ExpPoly F ℓ G y T r):isAlgIsRing F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p:(∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine aLeB8 (C := G) (n := D) fun n _ => ExpPoly.mulLeR hG0Aux ?_ h0
  have hn := (h.rkEqSm hG0Aux n).log108 hG hG0Aux (fun v (a:Fin n → X v) (b:Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e*n) (N := n*D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_:i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.rkEqSm n) x _ le_rfl).trans (ite_eq_left rfl)).symm
omit hG hG0Aux in
omit [(v : V) → Fintype (X v)] in
/-- 逐点证在张量赋值中选取B -/
theorem CastHom.exPoly3 {A: ∀ v, X v → Y v → Polynomial ℤ} {e:ℕ} (hA:CastHom A e S T) (U:(∀ v, Z v) → ℚ) :
    ∃ B: ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, CastHom B e (tensKron S U) (tensKron T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, polyIff2.2 fun x => ?_⟩
  obtain ⟨q, hq, hq0Aux⟩ := polyIff2.1 hA fun v => (x v).1
  refine ⟨q*Polynomial.C (U fun v => (x v).2), ?_, by simp [hq0Aux, tensKron]⟩
  rw [← mul_assoc, ← hq, poly19, poly19, sum_mul]
  refine (Fintype.sum_of_injective (fun (z: ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, hvAux⟩: ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [hvAux]), zero_mul]
  · simp [tensKron, mul_assoc]
end APF.FlatR
end
end

/- P.M27392 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F:TensVal P} {ℓ:ℕ} [hℓ:Fact ℓ.Prime] {G:ℝ} {y:V → P} {S:(∀ v, X v) → ℚ}
  {T:(∀ v, Y v) → ℚ} {r:ℝ}
/-- 用r+B控制和式 -/
private theorem polyLeAdd (hG:F.g y ≤ G) (hG0Aux:0 < G) {J:ℕ} {t:Fin J → (∀ v, X v) → ℚ} {m:Fin J → ℤ}
    (hw: ∑ j, Real.exp ((F.val (labT (t j) y)-m j)/G) ≤ Real.exp (r/G)) {B:ℝ} {s:Finset (Fin J)}
    (hs: ∀ j ∈ s, m j ≤ B) (h0: ∑ j ∈ s, t j ≠ 0):F.val (labT (∑ j ∈ s, t j) y) ≤ r+B := by
  rw [← div_le_div_iff_of_pos_right hG0Aux, ← Real.exp_le_exp, add_div, Real.exp_add]
  refine (F.expBd30 s (nonempty_of_sum_ne_zero h0) t y hG hG0Aux).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg (s := s) fun _ => (Real.exp_pos _).le).trans hw) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [hs j hj]) hG0Aux.le
/-- 选取b满足Integral -/
theorem ExpPoly.polyBd2 (hG:F.g y ≤ G) (hG0Aux:0 < G) (h:ExpPoly F ℓ G y S r) (hS:Integral S) (B:ℝ) :
    ∃ (b:ℕ) (U:(∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k:ℤ, S x-U x = ℓ^b*k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (labT U y) ≤ r+B) := by
  classical
  obtain ⟨J, t, m, hm, ht, hw⟩ := h
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, rfl⟩, fun x => by simpa using hS x, by simpa using hB, fun h => absurd rfl h⟩
  set E := ∑ j with B ≤ m j, t j with hBall2
  set R := ∑ j with ¬B ≤ m j, t j with hSmEqMaxSm
  have hsplit:S = E+R := ht.trans (sum_filter_add_sum_filter_not _ _ _).symm
  have hE:PadicNormH ℓ ⌈B⌉₊ E := PadicNormH.mprA fun j hj => (hm j).mono <| by
    rw [Int.natCast_ceil_eq_ceil hB.le]
    exact Int.ceil_le.2 (mem_filter.1 hj).2
  have hR:PadicNormH ℓ 0 R := by
    rw [show R = S-E by rw [hsplit, add_sub_cancel_left]]
    exact (PadicNormH.mapNeZeroNeZero hS).midFldGt (hE.mono (Int.natCast_nonneg _))
  obtain ⟨M, hM, natural41⟩ := hR.cNeAbs ⌈B⌉₊
  refine ⟨⌈B⌉₊, (M:ℚ) • R, hM, PadicNormH.natAbsIff (S := S-(M:ℚ) • R) ?_ fun x => ?_, Nat.le_ceil B, fun hU => ?_⟩
  · rw [hsplit, add_sub_assoc]
    exact hE.add natural41
  · obtain ⟨a, ha⟩ := hS x
    obtain ⟨b, hb⟩ := hM x
    exact ⟨a-b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩
  · rw [F.smul (left_ne_zero_of_smul hU)]
    exact polyLeAdd hG hG0Aux hw (fun j hj => (not_le.1 (mem_filter.1 hj).2).le) (right_ne_zero_of_smul hU)
end APF.FlatR
end
end

/- P.M88238 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
/-- 选取w满足ProtectedH -/
theorem SInfD.prod13 {ι:Type} [Fintype ι] [DecidableEq ι] (z:ι → SInfD V) :
    ∃ w:SInfD V, ProtectedH w.evalEqSum (intA fun i => (z i).evalEqSum) := SInfProtected.intA fun i => .evalEqSum (z i)
section cl
variable {F:TensVal P} {ℓ:ℕ} {G:ℝ} {y:V → P} (hℓ:ℓ.Prime) (hG:F.g y ≤ G) (hG0Aux:0 < G)
  {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {U:(∀ v, Z v) → ℚ}
include hℓ hG hG0Aux
omit hG in
/-- 用F.val控制isAlgIsRing -/
theorem mBd2 (hT:Integral T) (h0:T ≠ 0):isAlgIsRing F ℓ G T y ≤ F.val (labT T y) := by
  have := Fact.mk hℓ
  refine ExpPoly.mBd2 hG0Aux ?_ h0 one_pos
  simpa [F.pow] using ExpPoly.derEqSeries (F := F) (G := G) (y := y) (PadicNormH.mapNeZeroNeZero (ℓ := ℓ) (hT.rkEqSm 1))
omit hG in
/-- 比较isAlgIsRing在S和T处 -/
theorem impSubset (h:MaxH S T) (h0:S ≠ 0):isAlgIsRing F ℓ G S y ≤ isAlgIsRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Aux (h.rkBd.lamNeZero h0) ha
  exact (hd.rkBd19 hG0Aux (h.rkEqSm n)).mBd2 hG0Aux h0 hn
omit hG in
/-- 用和控制isAlgIsRing -/
theorem addBd206 (hS:S ≠ 0) (hT:T ≠ 0):isAlgIsRing F ℓ G (tensKron S T) y ≤ isAlgIsRing F ℓ G S y+isAlgIsRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((atTop18 hG0Aux hS ha).and (atTop18 hG0Aux hT hb))).exists
  exact ExpPoly.mBd2 hG0Aux (mul_add (n:ℝ) a b ▸ (h1.kronMapEqTr hG0Aux h2).rkBd19 hG0Aux (ofIsomorphicEquiv2 S T n).1) (valNeZero9 hS hT) hn
omit hG in
/-- 将isAlgIsRing化为积 -/
theorem srId3 (h0:T ≠ 0) {n:ℕ} (hn:0 < n):isAlgIsRing F ℓ G (tensPow n T) y = n*isAlgIsRing F ℓ G T y := by
  have := Fact.mk hℓ
  have hn':(0:ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := mulPos hG0Aux h0 ha
    refine ExpPoly.mBd2 hG0Aux ?_ (valNeZero8 h0 n) hm
    rw [mul_left_comm]
    exact (hd.rkEqSm hG0Aux n).rkBd19 hG0Aux
      (MaxH.sub' (T := tensPow n (tensPow m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := mulPos hG0Aux (valNeZero8 h0 n) ha
    have := (hd.rkBd19 hG0Aux (ofIsomorphicEquiv T m n).1).mulLeR hG0Aux h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)
omit hG in
/-- 用差控制isAlgIsRing -/
private theorem padicBd2 (h0:T ≠ 0) {c:ℚ} (hc:c ≠ 0) :
    isAlgIsRing F ℓ G (c • T) y ≤ isAlgIsRing F ℓ G T y-padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Aux h0 ha
  refine ExpPoly.mBd2 hG0Aux ?_ (smul_ne_zero hc h0) hn
  rw [show tensPow n (c • T) = c^n • tensPow n T from funext fun _ => by simp [tensPow, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hG0Aux (c^n)
omit hG in
/-- 将isAlgIsRing化为差 -/
theorem padicRat2 (h0:T ≠ 0) {c:ℚ} (hc:c ≠ 0):isAlgIsRing F ℓ G (c • T) y = isAlgIsRing F ℓ G T y-padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (padicBd2 (F := F) (y := y) hℓ hG0Aux h0 hc) ?_
  have := padicBd2 (F := F) (y := y) hℓ hG0Aux (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith
/-- 比较isAlgIsRing在S和T处 -/
private theorem leGtGePosLe {A: ∀ v, X v → Y v → Polynomial ℤ} {e:ℕ} (h:CastHom A e S T) (h0:S ≠ 0) :
    isAlgIsRing F ℓ G S y ≤ isAlgIsRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Aux (h.lamNeZero h0) ha
  have := hd.rBd12 hG hG0Aux (h.rkEqSm n) (valNeZero8 h0 n)
  rw [srId3 (F := F) (y := y) hℓ hG0Aux h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)
/-- 环化简证最终满足差条件 -/
theorem polyBd2 (hT:Integral T) (h0:T ≠ 0) {ε:ℝ} (hε:0 < ε): ∀ᶠ n:ℕ in atTop, ∀ η:ℝ,
    ∃ (b:ℕ) (U:(∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k:ℤ, tensPow n T x-U x = ℓ^b*k) ∧
      n*(F.val (labT T y)-isAlgIsRing F ℓ G T y-ε)-η ≤ b ∧
      (U ≠ 0 → F.val (labT U y) ≤ n*F.val (labT T y)-η) := by
  have := Fact.mk hℓ
  filter_upwards [atTop18 (F := F) (ℓ := ℓ) (y := y) hG0Aux h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, hvAux⟩ :=
    hn.polyBd2 hG hG0Aux (hT.rkEqSm n) (n*(F.val (labT T y)-isAlgIsRing F ℓ G T y-ε)-η)
  exact ⟨b, U, hU, hc, hb, fun h => (hvAux h).trans_eq (by ring)⟩
omit hG in
/-- 用和控制isAlgIsRing -/
private theorem polyBd25 (hS:S ≠ 0) (hT:T ≠ 0) (hU:SInfProtected U) :
    isAlgIsRing F ℓ G (tensKron S (tensKron T U)) y ≤ isAlgIsRing F ℓ G (tensKron S T) y+F.val (labT U y) :=
  (impSubset (F := F) (y := y) hℓ hG0Aux (ofIsomorphicEquiv4 S T U).2 (valNeZero9 hS (valNeZero9 hT hU.lamNeZero))).trans
    ((addBd206 (F := F) (y := y) hℓ hG0Aux (valNeZero9 hS hT) hU.lamNeZero).trans
      (add_le_add le_rfl (mBd2 (F := F) (y := y) hℓ hG0Aux hU.valLeMul hU.lamNeZero)))
omit hℓ hG hG0Aux in
/-- 按定义得a≤sInfPoly F ℓ G T y -/
private theorem aBd15 {a:ℝ} (h: ∀ z:SInfD V, a ≤ isAlgIsRing F ℓ G (tensKron T z.evalEqSum) y-F.val (labT z.evalEqSum y)) :
    a ≤ sInfPoly F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z
omit hG in
/-- 选取w控制差 -/
private theorem polyLtS {ι:Type} [Fintype ι] (T:ι → (∀ v, X v) → ℚ) {s:ℝ}
    (h: ∀ i, T i ≠ 0 → sInfPoly F ℓ G (T i) y < s) :
    ∃ w:SInfD V, ∀ i, T i ≠ 0 → isAlgIsRing F ℓ G (tensKron (T i) w.evalEqSum) y-F.val (labT w.evalEqSum y) < s := by
  let d (i:ι) (z:SInfD V):ℝ := isAlgIsRing F ℓ G (tensKron (T i) z.evalEqSum) y-F.val (labT z.evalEqSum y)
  have hz (i:ι): ∃ z:SInfD V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (aBd15 fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w:SInfD V} (hw:ProtectedH w.evalEqSum (tensKron z.evalEqSum z'.evalEqSum)) (i:ι) (hi:T i ≠ 0):d i w ≤ d i z := by
    have h1 := impSubset (F := F) (y := y) hℓ hG0Aux ((MaxH.reflA (T i)).kronMapEqTr hw.1) (valNeZero9 hi w.valNeZero31)
    have h2 := polyBd25 (F := F) (y := y) hℓ hG0Aux hi z.valNeZero31 (.evalEqSum z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.valNeZero31 z'.valNeZero31)
    simp only [d]
    linarith
  have:IsTrans (SInfD V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have:Nonempty (SInfD V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir:Directed (fun z w:SInfD V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (SInfProtected.evalEqSum z).kronMapEqTr (.evalEqSum z')
    ⟨w, key hw, key ⟨hw.1.trans (ofIsomorphicEquiv5 _ _).1, (ofIsomorphicEquiv5 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩
variable (ht:lamA F ℓ G y)
include ht
omit hG in
/-- 用差控制sInfPoly -/
theorem polyBd47 (h0:T ≠ 0) (z:SInfD V) :
    sInfPoly F ℓ G T y ≤ isAlgIsRing F ℓ G (tensKron T z.evalEqSum) y-F.val (labT z.evalEqSum y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x):ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := impSubset (F := F) (y := y) hℓ hG0Aux (S := T x • w.evalEqSum) (T := tensKron T w.evalEqSum) (MaxH.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.valNeZero31)
  rw [padicRat2 (F := F) (y := y) hℓ hG0Aux w.valNeZero31 hx] at h
  linarith [ht w]
omit hG in
/-- 用差控制sInfPoly -/
private theorem polyBd38 (h0:T ≠ 0) (hU:SInfProtected U) :
    sInfPoly F ℓ G T y ≤ isAlgIsRing F ℓ G (tensKron T U) y-F.val (labT U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 w).trans
    (sub_le_sub_right (impSubset (F := F) (y := y) hℓ hG0Aux ((MaxH.reflA T).kronMapEqTr hw.1) (valNeZero9 h0 w.valNeZero31)) _)
omit hG in
/-- 用F.val控制sInfPoly -/
theorem polyBd17 (hT:Integral T) (h0:T ≠ 0):sInfPoly F ℓ G T y ≤ F.val (labT T y) := by
  let z:SInfD V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := mBd2 (F := F) (y := y) hℓ hG0Aux (hT.kronMapEqTr z.valLeMul) (valNeZero9 h0 z.valNeZero31)
  rw [F.mul _ _ y h0 z.valNeZero31] at h
  linarith [polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 z]
omit hG in
/-- 逐点，将sInfPoly化为差 -/
theorem subE60 (h0:T ≠ 0):sInfPoly F ℓ G ((ℓ:ℚ) • T) y = sInfPoly F ℓ G T y-1 := by
  have hc:(ℓ:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z:SInfD V):isAlgIsRing F ℓ G (tensKron ((ℓ:ℚ) • T) z.evalEqSum) y = isAlgIsRing F ℓ G (tensKron T z.evalEqSum) y-1 := by
    rw [show tensKron ((ℓ:ℚ) • T) z.evalEqSum = (ℓ:ℚ) • tensKron T z.evalEqSum from funext fun _ => mul_assoc _ _ _,
      padicRat2 (F := F) (y := y) hℓ hG0Aux (valNeZero9 h0 z.valNeZero31) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (aBd15 fun z => ?_)) (aBd15 fun z => ?_)
  · linarith [polyBd47 (F := F) (y := y) hℓ hG0Aux ht (smul_ne_zero hc h0) z, key z]
  · linarith [polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 z, key z]
omit hG in
/-- 比较sInfPoly在S和T处 -/
theorem aBdBdLe (h:MaxH S T) (h0:S ≠ 0):sInfPoly F ℓ G S y ≤ sInfPoly F ℓ G T y :=
  aBd15 fun z => (polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 z).trans
    (sub_le_sub_right (impSubset (F := F) (y := y) hℓ hG0Aux (h.kronMapEqTr (MaxH.reflA _)) (valNeZero9 h0 z.valNeZero31)) _)
omit hG in
/-- 用和控制sInfPoly -/
theorem addBd347 (hS:S ≠ 0) (hT:T ≠ 0) :
    sInfPoly F ℓ G (tensKron S T) y ≤ sInfPoly F ℓ G S y+sInfPoly F ℓ G T y := by
  refine sub_le_iff_le_add.1 (aBd15 fun z => sub_le_comm.1 (aBd15 fun w => ?_))
  have h1 := polyBd38 (F := F) (y := y) hℓ hG0Aux ht (valNeZero9 hS hT) ((SInfProtected.evalEqSum z).kronMapEqTr (.evalEqSum w))
  have h2 := impSubset (F := F) (y := y) hℓ hG0Aux (S := tensKron (tensKron S T) (tensKron z.evalEqSum w.evalEqSum)) (T := tensKron (tensKron S z.evalEqSum) (tensKron T w.evalEqSum))
    (MaxH.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (valNeZero9 (valNeZero9 hS hT) (valNeZero9 z.valNeZero31 w.valNeZero31))
  have h3 := addBd206 (F := F) (y := y) hℓ hG0Aux (valNeZero9 hS z.valNeZero31) (valNeZero9 hT w.valNeZero31)
  rw [F.mul _ _ y z.valNeZero31 w.valNeZero31] at h1
  linarith
omit hG in
/-- 双向比较，将sInfPoly化为积 -/
theorem mul675 (n:ℕ) (h0:T ≠ 0):sInfPoly F ℓ G (tensPow n T) y = n*sInfPoly F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (aBd15 fun z => sub_nonneg.2 ((ht z).trans (impSubset (F := F) (y := y) hℓ hG0Aux ?_ z.valNeZero31)))
    · simpa [F.pow] using polyBd17 (F := F) (y := y) hℓ hG0Aux ht (T := tensPow 0 T) (fun _ => ⟨1, by simp [tensPow]⟩) (valNeZero8 h0 0)
    · exact MaxH.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensKron, tensPow]
  have hn:(0:ℝ) < (n+1:ℕ) := by positivity
  have hp (z:SInfD V) := srId3 (F := F) (y := y) hℓ hG0Aux (valNeZero9 h0 z.valNeZero31) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (aBd15 fun z => (div_le_iff₀' hn).2 ?_)) (aBd15 fun z => ?_)
  ·
    have h1 := polyBd38 (F := F) (y := y) hℓ hG0Aux ht (valNeZero8 h0 (n+1)) ((SInfProtected.evalEqSum z).rkEqSm (n+1))
    have h2 := impSubset (F := F) (y := y) hℓ hG0Aux (ofIsomorphicEquiv2 T z.evalEqSum (n+1)).2
      (valNeZero9 (valNeZero8 h0 _) (valNeZero8 z.valNeZero31 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 z) hn.le
    have h2 := impSubset (F := F) (y := y) hℓ hG0Aux (S := tensPow (n+1) (tensKron T z.evalEqSum)) (T := tensKron (tensPow (n+1) T) (tensKron z.evalEqSum (tensPow n z.evalEqSum)))
      ((ofIsomorphicEquiv2 T z.evalEqSum (n+1)).1.trans ((MaxH.reflA _).kronMapEqTr
        (MaxH.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (valNeZero8 (valNeZero9 h0 z.valNeZero31) _)
    have h3 := polyBd25 (F := F) (y := y) hℓ hG0Aux (valNeZero8 h0 (n+1)) z.valNeZero31 ((SInfProtected.evalEqSum z).rkEqSm n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith
omit hG in
/-- 用基数控制和式 -/
theorem sumLeLog7 {ι:Type} [Fintype ι] (T:ι → (∀ v, X v) → ℚ) {s:ℝ}
    (h: ∀ i, T i ≠ 0 → sInfPoly F ℓ G (T i) y ≤ s) (h0: ∑ i, T i ≠ 0) :
    sInfPoly F ℓ G (∑ i, T i) y ≤ s+G*Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := polyLtS (F := F) (y := y) hℓ hG0Aux T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 w
  have h2 := sumLeLog2 (F := F) (ℓ := ℓ) (y := y) hG0Aux (fun i => tensKron (T i) w.evalEqSum) (s := s+ε+F.val (labT w.evalEqSum y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensKron, h]))).le)
    (sum145 T w.evalEqSum ▸ valNeZero9 h0 w.valNeZero31)
  rw [sum145] at h1
  linarith
/-- 比较sInfPoly在S和T处 -/
theorem aBdPolyLe {A: ∀ v, X v → Y v → Polynomial ℤ} {e:ℕ} (h:CastHom A e S T) (h0:S ≠ 0) :
    sInfPoly F ℓ G S y ≤ sInfPoly F ℓ G T y :=
  aBd15 fun z =>
    let ⟨_, hB⟩ := h.exPoly3 z.evalEqSum
    (polyBd47 (F := F) (y := y) hℓ hG0Aux ht h0 z).trans
      (sub_le_sub_right (leGtGePosLe hℓ hG hG0Aux hB (valNeZero9 h0 z.valNeZero31)) _)
omit hG in
/-- 双向比较，将sInfPoly化为和 -/
theorem logCard15 {M:Type} [Fintype M] [DecidableEq M] [Nonempty M] (U:Finset V) (h0:T ≠ 0) :
    sInfPoly F ℓ G (tensKron T (eqTens (A := M) U)) y =
      sInfPoly F ℓ G T y+(F.g fun v:U => y v)*Real.log (Fintype.card M) := by
  have hU:SInfProtected (eqTens (A := M) U) := .exEqNeZeroNeZero U
  rw [← F.logCard2]
  refine le_antisymm ((addBd347 (F := F) (y := y) hℓ hG0Aux ht h0 hU.lamNeZero).trans
    (add_le_add le_rfl (polyBd17 (F := F) (y := y) hℓ hG0Aux ht hU.valLeMul hU.lamNeZero))) (aBd15 fun z => ?_)
  have h1 := polyBd38 (F := F) (y := y) hℓ hG0Aux ht h0 (hU.kronMapEqTr (.evalEqSum z))
  have h2 := impSubset (F := F) (y := y) hℓ hG0Aux (ofIsomorphicEquiv4 T (eqTens (A := M) U) z.evalEqSum).2
    (valNeZero9 h0 (valNeZero9 hU.lamNeZero z.valNeZero31))
  rw [F.mul _ _ y hU.lamNeZero z.valNeZero31] at h1
  linarith
/-- 由T和G构造vleftLeRfl -/
def vleftLeRfl:GNonnegNonneg V where
  val T := sInfPoly F ℓ G T y
  G := G
  g U := F.g fun v:U => y v
  g_nonneg _ := F.valNonneg17 _
  saBd2 U := ((polyNonneg F y).saBd2 U).trans hG
  mono := aBdBdLe (F := F) (y := y) hℓ hG0Aux ht
  leAntisymmKerEq := addBd347 (F := F) (y := y) hℓ hG0Aux ht
  pow := mul675 (F := F) (y := y) hℓ hG0Aux ht
  sum_le T _ := sumLeLog7 (F := F) (y := y) hℓ hG0Aux ht T
  valPolyLe := aBdPolyLe hℓ hG hG0Aux ht
  unit := logCard15 (F := F) (y := y) hℓ hG0Aux ht
end cl
end APF.FlatR
end
end

/- P.M58553 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
open RMA CAT0
section
namespace DegDeg
end DegDeg
open ExpBd.EffIneq.FilHtBd.DegDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F} {δ R:ℝ}
/-- 分类得d.InlBd C -/
theorem finInlBd {C:ℝ} (hC:(3+4 *
    √gsRealA)*Real.pi ≤ C) :
    d.InlBd C := by
  intro x δ θ hδ a hx
  have fin:A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs:0 < x.norm+δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound: ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3+4 * √gsRealA)*(1+(b/(x.norm+δ))^2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b-θ)/δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b-θ)/δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg
      ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
/-- 化简证线性组合得d.LogLog C -/
theorem degLog3 {C:ℝ} (hC:96 ≤
    C):d.LogLog C := by
  intro y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos:0 ≤ R*Real.log (2*R/δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
end
section
namespace DegDeg
end DegDeg
open ExpBd.EffIneq.FilHtBd.DegDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A)
/-- 由单调性估计积的上界 -/
private theorem DegDeg.logBd121 {C C':ℝ} (h:C ≤ C') (H m:ℕ) :
    C*m^2*Real.log (2*H*m) ≤ C'*m^2*Real.log (2*H*m) := by
  have log:0 ≤ Real.log (2*H*m) := by exact_mod_cast Real.log_natCast_nonneg (2*H*m)
  gcongr
/-- 线性组合得d.Log6 C -/
theorem logBd58 {C:ℝ} (hC:90 ≤
    C):d.Log6 C := by
  intro k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBd121 hC E.H e]
/-- 改写证线性组合证明logBd49 -/
private theorem DegDeg.logBd49 {C:ℝ} (hC:90 ≤ C) {k:ℕ} (E:SuppDeg A k) (hR:1 ≤ E.sumR) {e:ℕ}
    (he:e ≤ 2*E.sumR+1) (s:Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e)*Real.log P ≤
      ∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBd121 hC E.H E.sumR]
/-- 改写证线性组合得d.LogDeg C -/
theorem eNNRealToRealNonneg {C:ℝ} (hC:90 ≤
    C):d.LogDeg C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e),
      fun _ => ENNReal.toReal_nonneg,
    (logBd49 d) hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBd121 hC E.H E.sumR]
/-- 逐项比较得d.EvalPrimes C -/
theorem hpLeSum {C:ℝ} (hC:90 ≤ C) :
    d.EvalPrimes C := by
  intro k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp',
        fun p hp => RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_:P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (logBd49 d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M17630 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
open RMA CAT0
namespace CastSeparable
open APF.CastSeparable
/-- 用和控制Λ/2*ϱ^2+ε+B*a*t -/
private theorem powBd274 {β B a ϱ ε t:ℝ} (hβ:1 ≤ β) (hB:β^4 = B^3) (ha:0 < a)
    (hLamBd3:0 < ϱ) (hε:0 ≤ ε) {Λ:ℝ} (hΛ:Λ = 2*β*a/ϱ)
             (ht:t^2 ≤ B*(2*a/Λ+8 * √(ε/Λ))^2) :
    Λ/2*ϱ^2+ε+B*a*t ≤ 3*β*a*ϱ+9*β^2*ε := by
  have hValuePos_27:0 < β := one_pos.trans_le hβ
  have hValueNonneg_39:0 < Λ := by rw [hΛ]; positivity
  have hs: √(ε/Λ)^2 = ε/Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε/Λ)
  set s := √(ε/Λ)
  have mvP4:B*a*t ≤ β^2*a*(2*a/Λ+8*s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B*a*t)^2 = B^2*a^2*t^2 := by ring
      _ ≤ B^2*a^2*(B*(2*a/Λ+8*s)^2) := by gcongr
      _ = B^3*(a*(2*a/Λ+8*s))^2 := by ring
      _ = _ := by rw [← hB]; ring
  have first:Λ/2*ϱ^2 = β*a*ϱ := by rw [hΛ]; field_simp
  have second:β^2*a*(2*a/Λ) = β*a*ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval:β^2*a*(8*s) ≤ β*a*ϱ+8*(β^2*ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have:(β^2*a*(8*s))^2 = 32*(β*a*ϱ)*(β^2*ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β*a*ϱ-8*(β^2*ε))]
  have:ε ≤ β^2*ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
/-- 用积控制对数 -/
private theorem logBd98 {R B a:ℝ} (hR:1 ≤ R) (hB:1 ≤ B) (ha:1 ≤ a) :
    Real.log (2*R * ⌈2*B*a^2⌉₊) ≤ 4*Real.log (2+R*B*a) := by
  have one:1 ≤ B*a^2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low:2*B*a^2 ≤ ⌈2*B*a^2⌉₊ := Nat.le_ceil _
  have high:(⌈2*B*a^2⌉₊ : ℝ) ≤ 3*(B*a^2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*B*a^2 by positivity)]
  have t0:0 ≤ R*B*a := by positivity
  rw [show (4:ℝ) = (4:ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2*R * ⌈2*B*a^2⌉₊ ≤ 2*R*(3*(B*a^2)) := by gcongr
    _ = 6*(R*B*a^2)*1 := by ring
    _ ≤ 6*(R*B*a^2)*(R*B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6*(R*B*a)^2 := by ring
    _ ≤ (2+R*B*a)^4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
/-- 构造StepLog所需见证 -/
private theorem inlInrPos {K:Type} [Field K] {M:FMS.{0} K} {y:M.F}
    {R N:ℕ} (hN:0 < N)
    (h:BinFm.IntStep y R):StepLog y (N:ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2:(0:ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type: ⌈(⌈a*N⌉ : ℝ)/N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_*_), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A:AGG} (d:ArakDeg A) (ν:A.CharZeroInj) {B:ℕ} (c:Nat.Primes → Fin B)
    {a:ℝ} {y:A.M.F}
/-- 清分母时用和控制相反数 -/
private theorem logBd112 [NeZero B] {I:Fin B → Finset MAI}
    (hI:Pairwise fun i j => Disjoint (I i) (I j))
    (fixed: ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le: ∀ i, size ν c i ≤ a)
    {C β:ℝ} (hC:d.LogLog C) (C0:0 ≤ C) (hβ:1 ≤ β) (hB:β^4 = B^3)
        (hBBd13:β ≤ B) (ha:1 ≤ a)
    {R:ℕ} (hR:(1:ℝ) ≤ R) (xEqZero:A.IsFinGenerated y) (hy:BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3*β*a*radius y.negShift+(18*C+33)*β^2*R*Real.log (2+R*B*a) := by
  have B1A:(1:ℝ) ≤ B := hβ.trans hBBd13
  have hLogBdE := logBd98 hR B1A ha
  have mulReal:1/2 ≤ Real.log (2+R*B*a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4:2*B*a^2 ≤ ⌈2*B*a^2⌉₊ := Nat.le_ceil _
  have hN:0 < ⌈2*B*a^2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2*B*a^2⌉₊
  set L := Real.log (2+R*B*a)
  have submoduleMatrix:(1:ℝ) ≤ N := by exact_mod_cast hN
  have range:((R*N:ℕ):ℝ)*(N:ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift+a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5:a*ϱ = a*radius y.negShift+1 := by rw [hLamBd3]; field_simp
  have hSizeLe:0 < ϱ := by positivity
  set Λ := 2*β*a/ϱ with hΛ
  have hValueNonneg_39:0 < Λ := by positivity
  have hMulEqBy_6:Λ*(N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2*β*a = 2*β*a*1 := by ring
      _ ≤ 2*B*a*(a*ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2*B*a^2*ϱ := by ring
      _ ≤ N*ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2*C+3)*R*L)
      (r := R*N) hC
    (δ := (N:ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBdE (show 0 ≤ C*R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0:ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0:ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrPos hN hy⟩
  have total := powBd274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty:Λ/2*radius y.negShift^2 ≤ Λ/2*ϱ^2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2:β*1*1*(1/2) ≤ β*β*R*L := by gcongr
  have split:β*(a*ϱ) = β*(a*radius y.negShift+1) := by rw [hMulEqFieldSimp_5]
  linarith
/-- 由单调性得-d.suppLog ν y≤B*R -/
private theorem mulBd70 [NeZero B] (size_le: ∀ i, size ν c i ≤ a) {R:ℕ}
    (small:a ≤ 1 ∨ R = 0)
    (xEqZero:A.IsFinGenerated y) (hy:BinFm.IntStep y R): -d.suppLog ν y ≤ B*R := by
  have a0:0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B*a*R ≤ B*1*R := by gcongr
      _ = B*R := by ring
  · simp
/-- 分类时用和控制相反数 -/
private theorem bound [NeZero B] {I:Fin B → Finset MAI}
    (hI:Pairwise fun i j => Disjoint (I i) (I j))
    (fixed: ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le: ∀ i, size ν c i ≤ a)
    {C₀ C:ℝ} (hC₀:d.LogLog C₀) (C0:0 ≤ C₀) (hC:18*C₀+33 ≤ C) {R:ℕ} (xEqZero:A.IsFinGenerated y)
    (hy:BinFm.IntStep y R): -d.suppLog ν y ≤
      5*(B:ℝ)^(3/4:ℝ)*a*radius y.negShift+C*(B:ℝ)^(3/2:ℝ)*R*Real.log
          (2+R*B*a) := by
  have a0:0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A:(1:ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ:1 ≤ (B:ℝ)^(3/4:ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBd13:(B:ℝ)^(3/4:ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num:3/4 ≤ (1:ℝ))
  have hPowEqBy_3:B ≤ (B:ℝ)^(3/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num:(1:ℝ) ≤ 3/2)
  have two:(B:ℝ)^(3/2:ℝ) = ((B:ℝ)^(3/4:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four:((B:ℝ)^(3/4:ℝ))^4 = B^3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal:1/2 ≤ Real.log (2+R*B*a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2A:2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B:ℝ)^(3/4:ℝ)
  by_cases small:a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B*R := mulBd70 d ν c size_le small xEqZero hy
      _ = 2*B*R*(1/2) := by ring
      _ ≤ C*β^2*R*Real.log (2+R*B*a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBd112 d ν c hI fixed size_le hC₀ C0 hβ four hBBd13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
section
namespace DegDeg
end DegDeg
open ExpBd.EffIneq.FilHtBd.DegDeg
open APF.ArakDeg
variable {A:AGG} (d:ArakDeg A)
/-- 改写得d.SgPrimes C -/
theorem fixSzLe {C₀ C:ℝ} (box:d.LogLog
    C₀) (C0:0 ≤ C₀)
    (hC:18*C₀+33 ≤ C):d.SgPrimes C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have:NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
/-- 加权度数中有d.SgPrimes C -/
theorem arBox {C:ℝ} (hC:18*96+33
    ≤ C) :
    d.SgPrimes C :=
  ExpBd.EffIneq.FilHtBd.fixSzLe d (box :=
      ExpBd.EffIneq.FilHtBd.degLog3 d (le_refl (96:ℝ)))
      (C0 := by norm_num) hC
end
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M17863 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.EffIneq.FilHtBd
open APF
open RMA CAT0
section
namespace DegDeg
end DegDeg
open ExpBd.EffIneq.FilHtBd.DegDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) (C:ℝ)
/-- 转换数域得0≤Real.log (2*n) -/
private theorem DegDeg.logNonneg20 (n:ℕ):0 ≤ Real.log (2*n) := by
  exact_mod_cast Real.log_natCast_nonneg (2*n)
/-- 线性组合得d.PrimesIsCoprime C -/
theorem mulLeNonnegRightNonneg {C:ℝ} (hC:200 ≤
    C):d.PrimesIsCoprime C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR:ℝ))
      (logNonneg20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν
      (fun _ => 0) fun _ => IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCondition
variable {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ}
/-- 改写得|E.exIsFac v i j|≤E.H -/
private theorem DegDeg.natAbsLeLe (v:Fin k) (i j:Fin 2): |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q:Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)
/-- 反证得1≤E.H -/
private theorem DegDeg.oneBd4 (v:Fin k):1 ≤ E.H := by
  by_contra h
  have zero:E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
/-- 构造E.sumR所需见证 -/
private theorem DegDeg.eqZeroPosRightLe:E.sumR = 0 ∨ (1:ℝ) ≤ E.sumR ∧ (1:ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
/-- 线性组合得|a*b+c*e|≤2*H*N -/
private theorem DegDeg.addLeMax6 {a b c e H N:ℤ} (ha: |a| ≤ H) (hb: |b| ≤ N) (hc: |c| ≤ H)
    (he: |e| ≤ N) :
    |a*b+c*e| ≤ 2*H*N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a*b) (c*e)
  rw [abs_mul, abs_mul] at h₃
  linarith
/-- 用和控制对数 -/
private theorem DegDeg.logBd80 (hc:IsCoprime p.1 p.2) (hp:E.saMvP (atTopElim p)) (v:Fin k) :
    Real.log |(E.u v p:ℝ)| ≤ ht p+Real.log (2*E.H) := by
  have hN:(0:ℝ) < (max p.1.natAbs p.2.natAbs:ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH:(0:ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le: |E.u v p| ≤ 2*E.H*(max p.1.natAbs p.2.natAbs:ℕ) :=
    addLeMax6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)
/-- 多项式估算证函数两两性质 -/
private theorem DegDeg.mDvd (hc:IsCoprime p.1 p.2):Pairwise fun v w => ∃ D:ℤ, D ≠ 0 ∧
    Real.log |(D:ℝ)| ≤ 2*Real.log (2*E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D
        := fun v w h => by
  have ne:E.exIsFac v 0 0*E.exIsFac w 0 1-E.exIsFac v 0 1*E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le: |E.exIsFac v 0 0*E.exIsFac w 0 1-E.exIsFac v 0 1*E.exIsFac w 0 0| ≤ (2*E.H)^2 := by
    have := addLeMax6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
/-- 选取函数𝔓满足Pairwise -/
private theorem DegDeg.primesLeInt (hc:IsCoprime p.1 p.2) (hp:E.saMvP (atTopElim p)) :
    ∃ 𝔓:Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ:ℕ):ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p:ℝ)| - k*(2*Real.log (2*E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z+k*(2*Real.log (2*E.H))*(radius z.negShift*radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg20 E.H)) (mDvd E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEnt2⟩ := h v
  have all: ∀ ℓ:Nat.Primes, ((ℓ:ℕ):ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_:ℓ ∈ 𝔔 v) => (neg_le_abs _).trans
      (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEnt2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
/-- 分情形时用d.degSupp控制对数 -/
private theorem DegDeg.Log6.logLeMul6 (h:d.Log6 C) (ν:CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v)-4*C*(E.sumR^2*Real.log
        (2*E.H)+E.sumR^2*Real.log (2*E.sumR)) ≤
      d.degSupp ν (E.sections (2*E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroPosRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2*E.H) (by positivity) (by positivity)]
    ring
/-- 逐项比较证求和保持t -/
private theorem DegDeg.sumBd21 (hp:E.saMvP (atTopElim p)) {R:ℕ} (hR: ∀ v, E.R v = R) (t:ℝ)
    {ln δ:Fin k → ℝ}
    (hδ: ∀ v, 0 ≤ δ v) (h: ∀ v, t-δ v ≤ ln v) :
    t*radius (E.rHBd (atTopElim p)).negShift^2-4*k*R^2 * ∑ v, δ v ≤ t *
        (radius (E.rHBd (atTopElim p))^2-E.sumR^2) +
      (E.sumR+(E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v-(E.z v).mom1)*ln v := by
  have dEqAdd:(E.sumR:ℝ) = k*R := by simp [BinFm.Data.sumR, hR]
  have inner:t*(E.sumR-(E.rHBd (atTopElim p)).mom1)-2*R * ∑ v, δ v ≤ ∑ v,
      (E.R v-(E.z v).mom1)*ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_:v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
end CoprimeCardCondition
/-- 线性组合得d.IsCoprimeLog C -/
theorem lowGam {C₁ C₂ C:ℝ} (gam :
    d.Log6 C₁)
    (h₁:0 ≤ C₁) (star:d.PrimesIsCoprime C₂) (h₂:0 ≤ C₂) (hC:8*C₁+C₂ ≤ C) :
    d.IsCoprimeLog C := by
  intro k E p hc hp
  have low := (Log6.logLeMul6 (h := gam)) E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroPosRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11:Real.log (2*E.H) ≤ Real.log (2*E.H*E.sumR) := Real.log_le_log
      (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6:Real.log (2*E.sumR) ≤ Real.log (2*E.H*E.sumR) := Real.log_le_log
      (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR:ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogEqLogLeLog_6
      (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg20 E.sumR).trans hLogEqLogLeLog_6))]
/-- 推出d.IsCoprimeLog C -/
theorem arGam {C:ℝ} (hC:8*90 +
    200 ≤ C) :
    d.IsCoprimeLog C :=
  ExpBd.EffIneq.FilHtBd.lowGam d (gam :=
      ExpBd.EffIneq.FilHtBd.logBd58 d
      (le_refl (90 :
          ℝ))) (h₁ := by norm_num) (star :=
              ExpBd.EffIneq.FilHtBd.mulLeNonnegRightNonneg d
                                      (le_refl (200:ℝ))) (h₂ := by norm_num) hC
/-- 用log7 C k R H控制对数 -/
private theorem DegDeg.logBd110 {C C₁ C₂:ℝ} (h₁:0 ≤ C₁) (h₂:0 ≤ C₂)
    (hC:4*C₁+C₂+10 ≤ C) (k R H:ℕ) :
    4*C₁*((k*R:ℕ)^2*Real.log (2*H)+(k*R:ℕ)^2*Real.log (2*(k*R:ℕ))) +
      C₂*(k*R:ℕ)^2*Real.log (2*(k*R:ℕ))+10 *
          (k^3*R^2*Real.log (2*H)) ≤ log7 C k R H := by
  have expE:(k:ℝ)^2 ≤ k^3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R:ℝ)) (logNonneg20 H)
  have Y := mul_nonneg (sq_nonneg ((k*R:ℕ):ℝ)) (logNonneg20 (k*R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k:ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
/-- 逐项比较得d.IsCoprimeSupp C -/
theorem dShare {C₁ C₂ C:ℝ} (gam :
    d.Log6 C₁)
    (h₁:0 ≤ C₁) (star:d.PrimesIsCoprime C₂) (h₂:0 ≤ C₂) (hC:4*C₁+C₂+10 ≤ C) :
    d.IsCoprimeSupp C := by
  intro k E R p ν hR hc hp hν
  have dEqAdd:E.sumR = k*R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecE => hν ℓ hDecE v ((share v).1 ℓ hℓ)
  have low := (Log6.logLeMul6 (h := gam)) E ν
  have err := dEqAdd ▸ logBd110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg20 E.H
  have dual3: ∀ v, radius (E.z v).negShift*radius (E.rHBd (atTopElim p)).negShift ≤ k*R^2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v))
        (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra: ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v)+2*(k^3*R^2*Real.log (2*E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dual3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid: ∀ ln hMax3:Fin k → ℝ, (∀ v, 0 ≤ hMax3 v) →
      (∀ v, ht p-hMax3 v ≤ Real.log |(E.u v p:ℝ)| + ln v) →
      ht p*radius (E.rHBd (atTopElim p)).negShift^2-4*k*R^2 * ∑ v, hMax3 v-8 *
          (k^3*R^2*Real.log (2*E.H)) ≤
        ht p*(radius (E.rHBd (atTopElim p))^2-E.sumR^2)+(E.sumR+(E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v-(E.z v).mom1)*padicLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v-(E.z v).mom1)*ln v) := by
    intro ln hMax3 pos h
    have := sumBd21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p)+ln v)
      (δ := fun v => hMax3 v+k*(2*Real.log (2*E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _-_:ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMax3: ∀ v, ht p-max (ht p-Real.log |(E.u v p:ℝ)|) 0 ≤ Real.log |(E.u v p:ℝ)| + 0
      := fun v => by
    linarith [le_max_left (ht p-Real.log |(E.u v p:ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMax3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v)
      (E.rHBd (atTopElim p)) (E.z v))
    have err := logBd110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE:(k:ℝ) ≤ k^3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R:ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBd80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dual3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node:ht p = Real.log |(E.u v₀ p:ℝ)| + Real.log |((p.2/p.1:ℚ):ℝ)| := by
      have u:E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁:(p.1:ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂:(p.2:ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2/p.1:ℚ):ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p-Real.log |(E.u v p:ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e:v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMax3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k*R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith
/-- 推出d.IsCoprimeSupp C -/
theorem arShare {C:ℝ} (hC:4*90 +
    200+10 ≤ C) :
    d.IsCoprimeSupp C :=
  ExpBd.EffIneq.FilHtBd.dShare d (gam :=
      ExpBd.EffIneq.FilHtBd.logBd58 d
      (le_refl (90 :
          ℝ))) (h₁ := by norm_num) (star :=
              ExpBd.EffIneq.FilHtBd.mulLeNonnegRightNonneg d
                                      (le_refl (200:ℝ))) (h₂ := by norm_num) hC
end
end ExpBd.EffIneq.FilHtBd
end
end
end

/- P.M21004 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 要求存在A满足有界条件 -/
def RowSide [Val] (D j:ℕ) (p:AMAlgD) (l s:ℕ):Prop := ∃ A:IsCptIsOpenCond (sm6 l), SmElim3 D j p A ∧
  ∀ row st side, smPoly s (A row st side) ∧ ∀ a, CoeffSupp j (j+1) (A row st side a) ∧ idealEqLog D (A row st side a) ≤ 2^(2*s)
/-- 要求存在A满足有界条件 -/
def Sm16 [Val] (D j:ℕ) (p:AMAlgD) (l s:ℕ) {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl:G → Equiv.Perm H) (β ld:ℕ):Prop := ∀ q:H, ∃ A:LogHt (sm6 l) H G β ld, ElimCardCard D j p fl (· + q) A ∧
  ∀ st v, smPoly s (A st v) ∧ ∀ a, CoeffSupp j (j+1) (A st v a) ∧ idealEqLog D (A st v a) ≤ 2^(2*s)
/-- 推出RowSide D j p l (1000*(s+2^l)) -/
theorem sideA [Val] {D j l s:ℕ} {p:AMAlgD} (h:arHeights3 D j p 4 (2^l) s) :
    RowSide D j p l (1000*(s+2^l)) := exRowSide h
/-- 构造Sm16所需见证 -/
def ValEquiv {k d:ℕ} (g:Fin d → zMod k) (β ld K C C' b n:ℕ) (φ:(Fin (K*n) → F) → SignType × ℤ):Prop :=
  (∀ v, |(φ v).2| ≤ ((C+C'+b)*n:ℕ)) ∧ ∀ (V:Val.{0}) (D j l:ℕ), V.SrcIffTgt j φ → (C+C'+b)*n ≤ D →
    n ∣ 2^l → K*n ≤ 2^l → Sm16 D j ⟨C*2^l/K, (C+b)*2^l, C'*2^l/K, K*2^l*logAbs (2^l)⟩ l
      (K*2^l*logAbs (2^l)) (fun i => Equiv.addRight (g i)) β ld
end
end APF.DCB.LevelRed
namespace APF.DCB.LevelRed
open MulSec (zMod)
noncomputable section
set_option maxHeartbeats 230000 in
/-- 选取K₀控制0 -/
theorem exUnfoldAddMul (h:SmSpan8): ∃ K₀:ℕ, ∀ ν k₀:ℕ, ∃ k ≥ k₀, ∃ (d:ℕ) (g:Fin d → zMod k) (β ld:ℕ),
    0 < d ∧ d^ν ≤ 2^k ∧ 0 < β ∧ (ld+1)*d ≤ K₀*β ∧ ∃ n₀ b K:ℕ, 0 < K ∧ ∀ C C' n:ℕ, 1 ≤ C →
      K*(C+b) ≤ C' → n₀*(C+C')^3 ≤ n → ∃ φ, ValEquiv g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀+1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, hLdNonneg, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := FailComp.cardLeSqrt3 b
  have hK:0 < FailComp.toXA (2^k) d β ld := by unfold FailComp.toXA; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀+n₁+2*FailComp.toXA (2^k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1:1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2: ∀ a ≤ n₀+n₁+2*FailComp.toXA (2^k) d β ld, a*(C+C')^3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  exact FailComp.smLePow5 hd (hd.trans_le hβ) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
/-- 由单调性得RowSide D j p' l s' -/
lemma RowSide.mono [Val] {D j l s s':ℕ} {p p':AMAlgD} (h:RowSide D j p l s) (h0:s ≤ s') (h1:p'.e ≤ p.e)
    (h2:p.b ≤ p'.b) (h3:p'.ζ ≤ p.ζ) (h4:p.m ≤ p'.m):RowSide D j p' l s' := by
  obtain ⟨A, ⟨ψ, triA, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (triA x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨sm27 (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
/-- 推出Sm16 D j p' l s' fl β ld -/
lemma Sm16.mono [Val] {D j l s s' β ld:ℕ} {p p':AMAlgD} {H G:Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl:G → Equiv.Perm H} (h:Sm16 D j p l s fl β ld) (h0:s ≤ s') (h1:p'.e ≤ p.e) (h2:p.b ≤ p'.b)
    (h3:p'.ζ ≤ p.ζ) (h4:p.m ≤ p'.m):Sm16 D j p' l s' fl β ld := fun q => by
  obtain ⟨A, triA, hA⟩ := h q
  exact ⟨A, fun x => (triA x).mono h1 h2 h3 h4, fun st v => ⟨sm27 (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
end
end APF.DCB.LevelRed
end
