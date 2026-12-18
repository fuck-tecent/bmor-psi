import Conjectures.Goldbach.AlreadRationalRadical.LocalColumnRankConditions
import Conjectures.Goldbach.AlreadRationalRadical.PrimeScaleSelection

/-! 利用相邻坐标的规模限制和稠密性估计，控制有限展开的宽度。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M11847 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T:Arithmetic.FinRules} {s:UFRep} {m:ℕ} {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ}
/-- 化简得RLat.rel a b=0 -/
private theorem relEqZero4 {𝔏:Type} [Lattice 𝔏] [RLat 𝔏] {a b:𝔏} (hab:a ≤ b) :
    RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]
/-- 由relEqZero4推得arNonpos -/
private theorem NumRed.arNonpos (L:NumRed T s m dp w ε)
    {r:Arithmetic.SmRules T.ι T.V} (hr:r ∈ T.rules) {f:Arithmetic.MatAct T.ι T.V} (hf:f ∈
        r.pl)
    {S S':L.carrier} (h:S ≤ S'):L.arithmeticCarrier r f S S' ≤ 0 := by
  simpa [relEqZero4 h] using L.rules2 r hr f hf S S'
/-- 推出1≤m -/
private theorem ArVal.logBd2 (h:ArVal T s m):1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.hOneLeMul
  norm_num [h0] at h1
/-- 线性组合估计7*w*ε的下界 -/
theorem NumRed.atomLeMul (L:NumRed T s m dp w ε) (h:ArVal T s m)
    (hε:0 ≤ ε) (hw:14*m^3 ≤ w) (r:Arithmetic.SmRules T.ι T.V) (hr:r ∈ T.rules)
    (f:Arithmetic.MatAct T.ι T.V) (hf:f ∈ r.pl) :
    L.arithmeticCarrier r f (L.sub57 T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.sub57 T false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))) ≤ 7*w *
          ε := by
  have hm := h.logBd2
  have hOne26:7*m^2 ≤ w := by nlinarith
  have hw1:(1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M:sm6 (DepCarrier T) := G.UFRep.M T.dep s
  set O:sm6 (DepCarrier T) := G.UFRep.psIdl T.dep s
  set Y:sm6 (DepCarrier T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true):ExpCarrier8 T) {f.ϖ}
      r.θ)
  set Y':sm6 (DepCarrier T) := .atom (G.UFRep.opTgt T.dep s (0:ExpCarrier8 T) {f.ϖ} (f.g +
      r.θ))
  have hAZ:((M ⊓ Y) ⊔ O).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T (some r.z) a) :=
    distInr T s m h r.z {f.ϖ} r.θ
      ((ruleHsize T h.valueAux2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO:((M ⊓ Y') ⊔ O).ForAllA
      (fun a => DepCarrier.NatAbsMin T m a ∧ DepCarrier.depCarrier T none a) :=
    distMono T s m h (.atom (.t T.o {f.ϖ} (f.g+r.θ)))
      ⟨((ruleUnfold2 T h.valueAux2 r hr).2 f hf).2, h.valueAux2.zero⟩
  have hsZ:saMvP2 (M ⊓ Y)+saMvP2 O ≤ 7*m^2*1 :=
    cardOneLePow T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have hSMemO:saMvP2 M+saMvP2 Y'+saMvP2 O ≤ 7*m^2*1 :=
    cardOneLePow T s m h false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))
  have cardBd14 := L.evalLeMul3 hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 (by omega)
  have cardBd43 := L.evalLeMul3 hε none M Y' hAO.1.1 hAO.1.2 (by omega)
  have opTgt:L.arithmeticCarrier r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.rulesA r hr f hf
  have split := L.hSmMem2 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.hSmMem r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have submoduleMemSupRightMem := L.hSMemL r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have mulEqZero_8 := L.hSMemL r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.arNonpos hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.arNonpos hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.arNonpos hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.arNonpos hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [sm6.eval20] at cardBd14 split
  have hLeTrans51:ε ≤ w*ε := by nlinarith
  change L.arithmeticCarrier r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7*w*ε
  linarith
end ExpBd.DepSmall
end
end

/- P.M36813 -/
section
noncomputable section
namespace ExpBd.DepSmall
open APF Arithmetic
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
section CMProps
variable {α β:Type}
/-- 推出(x⊓y).map g=x.map g⊓y.map g -/
private theorem arEq9 (g:α → β) (x y:sm6 α):(x ⊓ y).map g = x.map g ⊓ y.map g := rfl
/-- 推出(x⊔y).map g=x.map g⊔y.map g -/
private theorem arEq6 (g:α → β) (x y:sm6 α):(x ⊔ y).map g = x.map g ⊔ y.map g := rfl
/-- 按定义，把映射化为sm6.atom -/
private theorem sm99 (g:α → β) (a:α):(sm6.atom a).map g = sm6.atom (g a) := rfl
/-- 归纳，把映射化为sm6.sm118 -/
private theorem sm71 (g:α → β) (x₀:sm6 α) (l:List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih
/-- 归纳，把映射化为sm6.sm45 -/
private theorem smId66 (g:α → β) (x₀:sm6 α) (l:List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih
/-- 把映射化为x.accCard -/
private theorem accCard4 {γ:Type} (g:α → sm6 β) (h:β → γ) (x:sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  sm6.accCardE _ _ _
end CMProps
section UFRep
variable {ι:Type} {dep:ι → ℕ} (s:UFRep) {V V':Type} [Zero V] [Zero V'] (f:V → V')
  (hf:f 0 = 0)
include hf
/-- 改写证展开求a.map的值 -/
private theorem depE52 (a:G.DepTight dep V) (ha:a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩:G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]
variable [Fintype ι] [DecidableEq ι]
/-- 逐点，把映射化为G.UFRep.M -/
private theorem dep65 :
    (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDep5: ∀ b, (G.UFRep.dep7 dep s b:sm6 (G.DepTight dep V)).map (G.DepTight.map f) =
      G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depE52 f hf _ rfl))
      (congrArg sm6.atom (depE52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ:Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depE52 f hf _ rfl)
  | cons b l =>
    rw [sm71, hDep5, List.map_map,
      show sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s = G.UFRep.dep7 dep s from funext hDep5]
/-- 把映射化为G.UFRep.psIdl -/
private theorem dep73 :
    (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arEq9, dep65 s f hf, smId66, List.map_map, sm99,
    depE52 f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg sm6.atom (depE52 f hf _ rfl)
/-- 分情形，把映射化为G.UFRep.S -/
private theorem dep43 {W:Type} (g:W → V) (a:Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arEq6, arEq9, dep65 s f hf, dep73 s f hf, sm99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arEq6, arEq9, dep65 s f hf, dep73 s f hf, sm99,
      depE52 f hf _ rfl]
    rfl
end UFRep
/-- 逐点，把G.sub4化为求值 -/
theorem zMod158 (T:Arithmetic.FinRules) (s:UFRep) (p:ℕ) [Fact p.Prime] [NeZero p]
    (W:ResGeo.ResGG p) (ζ:Ultralimits.BotCases W T.n) (σ:ℝ)
    (E:G.mat2 T.dep → ResGeo.MSS → ZMod (p^T.n)) (y':T.V → T.ι → ℤ)
    (hy': ∀ l, ((y' T.o l:ℤ):ZMod (p^T.n)) = 0) (b:Bool) (x:sm6 (Arithmetic.IhCases
        T.ι T.V)) :
    G.sub4 s ζ E σ y' x =
      ((smCarrier T s b x).map
        (G.DepTight.map
            fun v:ExpCarrier8 T => fun l => ((y' v.1 l:ℤ):ZMod (p^T.n)))).eval
        (G.prodGt2 ζ E σ) := by
  unfold G.sub4 smCarrier
  rw [accCard4]
  refine congrArg (sm6.eval _) (congrArg (fun F => sm6.accCard F x) (funext fun a => ?_))
  exact (dep43 s (fun v:ExpCarrier8 T => fun l => ((y' v.1 l:ℤ):ZMod (p^T.n)))
    (funext hy') (fun v => ((v, b):ExpCarrier8 T)) a).symm
/-- 化简证y'为零 -/
theorem zEqZero2 (T:Arithmetic.FinRules) (Q:ℕ) (J:ℝ) (q:ℕ) (y:T.V → T.ι → ℤ)
    (e:T.V → T.ι → ℕ) (p:ℕ) (y':T.V → T.ι → ℤ) (hT:T.ArBd) (hV :
        Arithmetic.E.AdmRules T Q J q y e)
    (hy': ∀ v, Arithmetic.E.ZMODH q ((p:ℤ)^T.n) (y v) (e v) (y' v)) (l:T.ι) :
    ((y' T.o l:ℤ):ZMod (p^T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h
end ExpBd.DepSmall
end
end

/- P.M79209 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA val5)
section Order
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ:Type} [Fintype Γ] [AddCommGroup Γ]
/-- 改写证DistSm对数乘的封闭性 -/
private theorem mulGt30 {δ:ℝ} {x y:(MSS → Γ) → W.M.F} (h:DistSm δ x y) (c:ℝ≥0) :
    DistSm (c*δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← boxE, ← boxE, RMA.distE]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2
/-- 推出DistSm δ' x y -/
private theorem ar175 {δ δ':ℝ} {x y:(MSS → Γ) → W.M.F} (h:DistSm δ x y) (hδ:δ ≤ δ'):DistSm δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ
omit [AddCommGroup Γ] in
/-- 构造CtrEqv所需见证 -/
private theorem eqvEqvGt {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (c:ℝ≥0):CtrEqv fun E => c • x E :=
  ⟨ShareSmul.eqvSmul hx.eqv c, fun E hE => (hx.isCentered E hE).smul c⟩
variable [NeZero p] [W.IsDense]
/-- 化简得DistSm (2*b) x z -/
private theorem hEA2 (hT:PrNeZero26) {b:ℝ} {x y z:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y)
    (hz:Eqv z) (h:Le x y) (h':DistSm b y z):DistSm (2*b) x z :=
  iffIndepIff.2 fun E' hEImpl => by
    simpa using hT hx hy (hz.evalEqU hEImpl) (valIffComap.1 h) (iffIndepIff.1 h' E' hEImpl)
/-- 化简得DistSm (2*b) x z -/
private theorem hEAux (hT:PrNeZero26) {b:ℝ} {x y z:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y)
    (hz:Eqv z) (h:DistSm b x y) (h':Le y z):DistSm (2*b) x z :=
  iffIndepIff.2 fun E' hEImpl => by
    simpa using hT hx hy (hz.evalEqU hEImpl) h (iffIndepIff.1 (valIffComap.1 h') E' hEImpl)
omit [NeZero p] in
/-- 清分母时用基数控制半径 -/
private theorem logBd243 {x:(MSS → Γ) → W.M.F} {R:ℝ≥0} (hR:0 < R) (hx:CtrEqv x)
    (h:Le x fun E => R • entF W E) {E:MSS → Γ} (hE:LocU E) :
    radius (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h':Le (fun E => R⁻¹ • x E) (entF W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := ShareSmul.logBd37 (eqvEqvGt hx R⁻¹) h' hE
  rw [val3] at key
  have hR':(0:ℝ) < R := hR
  calc radius (x E) = R*(((R⁻¹:ℝ≥0):ℝ)*radius (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order
section UFRep
variable [srA] {n a:ℕ} {s:Sc}
set_option maxRecDepth 4096 in
/-- 线性组合核对sumEv条件 -/
private theorem lamBound_14P2390 (h:NatAbsMin n a s) :
    (10:ℝ)^6 ≤ sumEv s ∧ (2:ℝ)^n ≤ s.J ∧ sumEv s^2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam^530 ≤ s.J ∧
      sumEv s^((12*a+12)*(n+1)+9) ≤ s.lam := by
  obtain ⟨hT, halAux, hbe, -⟩ := h.ok
  have ht:(10:ℝ)^6 ≤ sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans hT
  have ht1Aux:1 ≤ sumEv s := le_trans (by norm_num) ht
  have hE:sumEv s^((12*a+12)*(n+1)+9) ≤ s.lam :=
    (pow_le_pow_right₀ ht1Aux h.exponent).trans halAux
  have hl1Aux:1 ≤ s.lam := (one_le_pow₀ ht1Aux).trans hE
  have hLamEqDivEqMulInv:s.lam^530 ≤ s.J := (pow_le_pow_right₀ hl1Aux srA.hBeBound).trans hbe
  have hl:s.lam ≤ s.lam^530 := le_self_pow₀ hl1Aux (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ ht1Aux (by nlinarith only [Nat.zero_le (a*n),Nat.zero_le a,Nat.zero_le n])).trans hE, hl1Aux, hLamEqDivEqMulInv, hE⟩
  calc (2:ℝ)^n ≤ sumEv s^n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ sumEv s^((12*a+12)*(n+1)+9) := pow_le_pow_right₀ ht1Aux (by nlinarith only [Nat.zero_le (a*n),Nat.zero_le a,Nat.zero_le n])
    _ ≤ s.J := hE.trans (hl.trans hLamEqDivEqMulInv)
set_option maxRecDepth 4096 in
/-- 推出MatPosBits s n 10 (lieLeNorm X) -/
private theorem lamBdLePow (h:NatAbsMin n a s) {q:ℕ} [NeZero q] {X:MSS → ZMod q} (hX:LocU X)
    (hq:s.logLeRk2 n 10 1 ≤ q):MatPosBits s n 10 (lieLeNorm X) := by
  obtain ⟨-, hZMod9, -, hl1Aux, hLamEqDivEqMulInv, -⟩ := lamBound_14P2390 h
  have hJA:1 ≤ s.J := hl1Aux.trans ((le_self_pow₀ hl1Aux (by norm_num)).trans hLamEqDivEqMulInv)
  refine ⟨hX.1.comp fun x => (x.val:ℤ), fun p => ?_⟩
  have:NeZero ((p.1:ℕ)^n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase:s.J^(10*n+60) ≤ (q:ℝ) := by
    have h1:(s.logLeRk2 n 10 1:ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.logLeRk2, Sc.algMap, pow_one]
    push_cast
    have := Nat.le_ceil (s.J^((n+4)*10+20))
    rw [show (n+4)*10+20 = 10*n+60 by ring] at this ⊢
    linarith
  have hp:((p.1:ℕ):ℝ) ≤ 2*s.J^10 := p.2.2
  have hpn:(((p.1:ℕ)^n:ℕ):ℝ)*s.J^5 ≤ q := by
    push_cast
    calc ((p.1:ℕ):ℝ)^n*s.J^5 ≤ (2*s.J^10)^n*s.J^5 := by gcongr
      _ = 2^n*s.J^(10*n+5) := by ring
      _ ≤ s.J*s.J^(10*n+5) := by gcongr
      _ = s.J^(10*n+6) := by ring
      _ ≤ s.J^(10*n+60) := pow_le_pow_right₀ hJA (by omega)
      _ ≤ q := hbase
  have hm:(p.1:ℕ)^n ≤ q := by
    have:(((p.1:ℕ)^n:ℕ):ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hJA)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := AbsLeEqCard.sgEqApp hm hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs:sm2 ((p.1:ℕ)^n) (lieLeNorm X) = fun ω => ((X ω).val:ZMod ((p.1:ℕ)^n)) :=
    funext fun ω => by simp [sm2, lieLeNorm]
  rw [hrs]
  refine hτ.trans ?_
  have hq0Aux:(0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have isCM4:(0:ℝ) < s.J^5 := by positivity
  rw [div_le_iff₀ hq0Aux, inv_pow]
  have key:(((p.1:ℕ)^n:ℕ):ℝ) ≤ q/s.J^5 := by rw [le_div_iff₀ isCM4]; exact hpn
  have:q/s.J^5 ≤ 2*(s.J^5)⁻¹*q := by
    rw [div_eq_inv_mul]
    nlinarith only [hq0Aux, inv_pos.2 isCM4]
  linarith
end UFRep
section NumHt
/-- 推出√x≤c -/
private theorem sqrtLeV {x c:ℝ} (hc:0 ≤ c) (h:x ≤ c^2): √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le
/-- 由单调性核对e条件 -/
private theorem addLePow_12P2390 {P Θ ε ρ t l J σ e d:ℝ} (ht:10^6 ≤ t) (hρ:1 ≤ ρ) (hΘ:202*ρ ≤ Θ)
    (hε:0 < ε) (h6Aux:t^6 ≤ ε^3*l) (algMap146:0 ≤ σ) (hσ1:σ ≤ 1) (hPowEqMul_4:σ^2 = t*ε) (hP:1 ≤ P)
    (hl:40*ρ*P*t^2 ≤ l) (hJA:l^530 ≤ J) (he:e = P*ε*l) (hd:d = P*σ*l) :
    30 ≤ e ∧ 3*(6*P*l*t^2) ≤ l^2 ∧ 3*(3*P*l^255) ≤ J ∧
    ρ*(6*(6*P*l*t^2)+4*l*t^2) ≤ l^2 ∧
    ρ*(6*(3*P*l^255)+2*l^255) ≤ J ∧
    ρ*(6*(6*P*l*t^2)+4*l*t^2)+l*t^2+2 ≤ 6*(P*Θ)*l*t^2 ∧
    ρ*(6*(3*P*l^255)+2*l^255)+l^138 ≤ 3*(P*Θ)*l^255 ∧
    9*P*ε+9*P*ε+(2*(9*P*ε)+l⁻¹^1)+(2*(9*P*ε)+l⁻¹^1+3*l⁻¹^1) ≤
      9*(P*Θ)*ε ∧
    2*(9*P*ε)+l⁻¹^1+2*l⁻¹^1 ≤ 9*(P*Θ)*ε ∧
    2*(ρ*(6*d+2 * √(20*l*t*(19*e))))+2*ρ*(12*e)+1+1 ≤ P*Θ*σ*l ∧
    2*(ρ*(6*d+2 * √(20*l*t*(19*e))+2*(12*e))+1 +
      2 * √(6*ρ*l*t*(ρ*(7*e)+2*ρ*(12*e)+5))) ≤ P*Θ*σ*l ∧
    ρ*(7*e)+2*ρ*(12*e)+5 ≤ 2*(P*Θ*ε*l) ∧
    ρ*(7*e)+2*ρ*(12*e)+4 ≤ P*Θ*ε*l := by
  have ht1Aux:1 ≤ t := le_trans (by norm_num) ht
  have ht2Aux:1 ≤ t^2 := one_le_pow₀ ht1Aux
  have hP0:0 ≤ P := by linarith
  have kAux:0 ≤ ρ := by linarith
  have hFrame4:0 ≤ Θ := by linarith
  have hLtOfLeOfLtE:t*ε ≤ 1 := by rw [← hPowEqMul_4]; nlinarith
  have hSubMemPow:ε ≤ 1 := by nlinarith
  have hPowLeIffLeft2:ε ≤ σ := (pow_le_pow_iff_left₀ hε.le algMap146 two_ne_zero).1 (by rw [hPowEqMul_4]; nlinarith)
  have hEvalGtElim:P*t^2 ≤ ρ*P*t^2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity:0 ≤ P*t^2)]
  have hPowEqLeMulOfOneLeRight_2:ρ*P ≤ ρ*P*t^2 := le_mul_of_one_le_right (by positivity) ht2Aux
  have hA:1 ≤ ρ*P := one_le_mul_of_one_le_of_one_le hρ hP
  have hl1Aux:1 ≤ l := by linarith
  have hAlgNeZero:0 ≤ l := by linarith
  have hPowEqMinLeRight:ε^3 ≤ ε := by
    have:ε^2 ≤ 1 := by nlinarith
    nlinarith
  have hPresheafE:t^6 ≤ ε*l := h6Aux.trans (mul_le_mul_of_nonneg_right hPowEqMinLeRight hAlgNeZero)
  have hPowEqLeTrans_17:10^6 ≤ t^6 := le_trans ht (le_self_pow₀ ht1Aux (by norm_num))
  have hMulEqLeMulOfOneLeLeft_13:ε*l ≤ P*(ε*l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have hMul25:30 ≤ P*ε*l := by linarith
  have hed:P*ε*l ≤ P*σ*l := by gcongr
  have hMul120:30 ≤ P*σ*l := hMul25.trans hed
  have hPadicNat:l*t*(P*ε*l) ≤ (P*σ*l)^2 := by
    have logHt11:P ≤ P^2 := by nlinarith
    have:l*t*(P*ε*l) = P*(σ^2*l^2) := by rw [hPowEqMul_4]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right logHt11 (by positivity:0 ≤ σ^2*l^2)]
  have hlt:30*(l*t) ≤ (P*σ*l)^2 := by
    linarith [mul_le_mul_of_nonneg_left hMul25 (by positivity:0 ≤ l*t)]
  have hs1: √(20*l*t*(19*(P*ε*l))) ≤ 20*(P*σ*l) :=
    sqrtLeV (by positivity) (by linarith [sq_nonneg (P*σ*l)])
  have hs2Aux: √(6*ρ*l*t*(ρ*(7*(P*ε*l))+2*ρ*(12*(P*ε*l))+5)) ≤
      14*(ρ*(P*σ*l)) := by
    refine sqrtLeV (by positivity) ?_
    have e1:6*ρ*l*t*(ρ*(7*(P*ε*l))+2*ρ*(12*(P*ε*l))+5) =
        186*(ρ^2*(l*t*(P*ε*l)))+ρ*(30*(l*t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left hPadicNat (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt kAux
    have f3A:ρ*(P*σ*l)^2 ≤ ρ^2*(P*σ*l)^2 := by
      have:ρ ≤ ρ^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P*σ*l))]
  have hNatBd2:P*σ*l ≤ ρ*(P*σ*l) := le_mul_of_one_le_left (by positivity) hρ
  have hErrEqMulLeMulOfNonnegRight:ρ*(P*ε*l) ≤ ρ*(P*σ*l) := mul_le_mul_of_nonneg_left hed kAux
  have hMulEqLeMulOfOneLeLeft_11:30 ≤ ρ*(P*ε*l) := hMul25.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hMulLeNonnegRight6 := mul_le_mul_of_nonneg_right hΘ (by positivity:0 ≤ P*σ*l)
  have hHasStrictFDerivAtEqCongrFderiv := mul_le_mul_of_nonneg_right hΘ (by positivity:0 ≤ P*ε*l)
  have hMulLeNonnegLeft22 := mul_le_mul_of_nonneg_left hs1 kAux
  have hinv:l⁻¹^1 ≤ P*ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε:0 ≤ P*ε := by positivity
  have hMulEqLeMulOfOneLeLeft_12:P*ε ≤ ρ*(P*ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity:0 ≤ ρ*(l*t^2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity:0 ≤ ρ*l^255)
  have hlt2:1 ≤ l*t^2 := one_le_mul_of_one_le_of_one_le hl1Aux ht2Aux
  have hPowEqOneLePow_44:1 ≤ l^255 := one_le_pow₀ hl1Aux
  have hPowEqPowLePowRight_70:l^138 ≤ l^255 := pow_le_pow_right₀ hl1Aux (by norm_num)
  have hPowEqBy_131:l*l^255 ≤ J := by
    calc l*l^255 = l^256 := by ring
      _ ≤ l^530 := pow_le_pow_right₀ hl1Aux (by norm_num)
      _ ≤ J := hJA
  have hPow178:0 ≤ ρ*P*t^2 := by positivity
  have hPowEqLeMulOfOneLeRight_4:P ≤ P*t^2 := le_mul_of_one_le_right hP0 ht2Aux
  have memComplSingletonIff_4:18*P*t^2 ≤ l := by linarith
  have memComplSingletonIff:20*(ρ*P) ≤ l := by linarith
  have h9Aux:9*P ≤ l := by linarith
  have hMulLeNonnegRight18 := mul_le_mul_of_nonneg_right memComplSingletonIff_4 hAlgNeZero
  have hOrderBd := mul_le_mul_of_nonneg_right hl hAlgNeZero
  have hMulLeNonnegRight20 := mul_le_mul_of_nonneg_right memComplSingletonIff (by positivity:0 ≤ l^255)
  have hMulLeNonnegRight19 := mul_le_mul_of_nonneg_right h9Aux (by positivity:0 ≤ l^255)
  have modA := mul_le_mul_of_nonneg_right hA (by positivity:0 ≤ l*t^2)
  have hMatEqRhs := mul_le_mul_of_nonneg_right hA (by positivity:0 ≤ l^255)
  have hSqrtBd6 := mul_le_mul_of_nonneg_right hΘ (by positivity:0 ≤ P*(l*t^2))
  have hMulLeNonnegRight17 := mul_le_mul_of_nonneg_right hΘ (by positivity:0 ≤ P*l^255)
  have hMulLeNonnegRight22 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨hMul25, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end NumHt
/-- 用q控制绝对值 -/
private theorem qBd6 {q:ℕ} [NeZero q] (X:MSS → ZMod q) (ω:MSS): |(lieLeNorm X ω:ℝ)| ≤ q := by
  simp only [lieLeNorm]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le
set_option maxRecDepth 4096 in
/-- 由单调性得EqvMvP d T (k+1) (j+1) -/
theorem lamBd25 (res18:SrSm) (res19:SrBMemH) (lam102:SrAr8)
    (nameA:SrAr4) (lam107:PrNeZero37) (lam109:PrNeZero42) (lam108:PrNeZero31)
    (lam103:PrNeZero10) (lam105:PrNeZero26) (lam106:PrNeZero23)
    (name4:PrNeZero12) (name5:PrNeZero13) (lam104:PrNeZero46):SrAr3 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, isAlgAux148, toExt19, hyL⟩ := h1
  obtain ⟨y', hLam_22, hLam_25, hLam_20⟩ := h0
  have EmptyCarrier := res18 hadm
  obtain ⟨algMap148, hLam_29, h6Aux, hsq, -, -, hAlgOfSizeEqBy_4, diffExp⟩ := res19 hadm
  obtain ⟨ht, -, hLamBd11, hl1Aux, hLamEqDivEqMulInv, hexpAux⟩ := lamBound_14P2390 hadm
  have ht1Aux:1 ≤ sumEv s := le_trans (by norm_num) ht
  have ht0Aux:0 ≤ sumEv s := by linarith
  have hBMemE:(1:ℝ) ≤ bMem n a s := by exact_mod_cast algMap148
  have hε:0 < inlEqOne n a s := pow_pos (inv_pos.2 (by linarith)) _
  have hOneBd2:1 ≤ mvP4 a s := by linarith
  have algMap146 := Real.sqrt_nonneg (sumEv s*inlEqOne n a s)
  have hσ1: √(sumEv s*inlEqOne n a s) ≤ 1 := by nlinarith only [hsq, algMap146, one_le_pow₀ (n := n+1) hOneBd2]
  have hPowEqMul_4: √(sumEv s*inlEqOne n a s)^2 = sumEv s*inlEqOne n a s := Real.sq_sqrt (by positivity)
  have hGLeLam:(s.lamE:ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn:(n:ℝ) ≤ sumEv s := (Arithmetic.Reg.xLeSr2 (n:ℝ)).trans hadm.ok.1
  have hbig:40*(bMem n a s:ℝ)*mvP4 a s^k*sumEv s^2 ≤ s.lam := by
    have val90:(bMem n a s:ℝ) = 8*n*sumEv s^(2*a) := Real.coe_toNNReal _ (by positivity)
    have hk:mvP4 a s^k ≤ sumEv s^((2*a+2)*n) := by
      rw [mvP4, ← pow_mul]
      exact pow_le_pow_right₀ ht1Aux (Nat.mul_le_mul_left _ (by omega))
    have hPowEqLeTrans_54:(320:ℝ) ≤ sumEv s^3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [val90]
    calc 40*(8*n*sumEv s^(2*a))*mvP4 a s^k*sumEv s^2
        ≤ 40*(8*sumEv s*sumEv s^(2*a))*sumEv s^((2*a+2)*n)*sumEv s^2 := by gcongr
      _ = 320*sumEv s^(2*a+(2*a+2)*n+3) := by ring
      _ ≤ sumEv s^3*sumEv s^(2*a+(2*a+2)*n+3) := by gcongr
      _ = sumEv s^(2*a+(2*a+2)*n+6) := by ring
      _ ≤ sumEv s^((12*a+12)*(n+1)+9) := pow_le_pow_right₀ ht1Aux (by nlinarith only [Nat.zero_le (a*n),Nat.zero_le a,Nat.zero_le n])
      _ ≤ s.lam := hexpAux
  obtain ⟨n1, n2A, toNNRealSubm, powBdA3, addLePow, mulLePow_4, core4, hMulEqLeTrans, hDepthEqBy, hMulEqRight, hPowCore, hNe7, hP1Distinct⟩ :=
    addLePow_12P2390 (e := mvP4 a s^k*inlEqOne n a s*s.lam) (d := mvP4 a s^k * √(sumEv s*inlEqOne n a s)*s.lam) ht hBMemE
      hLam_29 hε h6Aux algMap146 hσ1 hPowEqMul_4 (one_le_pow₀ hOneBd2) hbig hLamEqDivEqMulInv rfl rfl
  rw [← show s.tiA 1 = s.lam⁻¹^1 from rfl] at hMulEqLeTrans hDepthEqBy
  set θ := toNNRealSubm3 (srBMem n a s) s.lamE with eNNRealOfReal_14
  have h7: ∀ p:sm12 10 s.J, 7 ≤ (p.1:ℕ) := fun p => (EmptyCarrier p).1.idealLeOne
  choose y₄ lam117 using fun p => lam107 (W := (𝒮 p).W) θ (h7 p) (isAlgAux148 p) (hLam_22 p)
  have hθ:(θ:ℝ) ≤ 2*s.lam := by
    have hη:0 ≤ srBMem n a s := add_nonneg (by unfold srMem; positivity) (by positivity)
    rw [eNNRealOfReal_14, toNNRealSubm3, Real.coe_toNNReal', hGLeLam]
    exact max_le (by nlinarith only [hη,hl1Aux]) (by linarith)
  have hLam_12: ∀ {i i':ℕ}, i ≤ i' → s.logLeRk2 n 10 i ≤ s.logLeRk2 n 10 i' := fun h => by
    have hb:1 ≤ s.algMap n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have:(1:ℝ) ≤ s.J := hl1Aux.trans ((le_self_pow₀ hl1Aux (by norm_num)).trans hLamEqDivEqMulInv)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have hPowEqLeTrans_40 := s.leLeftLamLe n 10 1
  have hAdd92 := s.leLeftLamLe n 10 (2*n+50-k)
  have:NeZero (s.logLeRk2 n 10 1) := ⟨by omega⟩
  have:NeZero (s.logLeRk2 n 10 (2*n+50-k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := jBd hAdd92 hPowEqLeTrans_40 (natural3 := 0) (natural2 := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX:LocU B.X := MvPCases.coord3 hAdd92 B.natural3
  have hY:LocU B.Y := MvPCases.coord3 hPowEqLeTrans_40 B.natural2
  have hPowEqPowMul:LocU B.smZMod5 := hX.locA _
  have h1K:s.logLeRk2 n 10 1 ≤ s.logLeRk2 n 10 (2*n+50-k) := hLam_12 (by omega)
  obtain ⟨u1, hQBd7, hQBd8⟩ := hyL (lieLeNorm B.X) (lamBdLePow hadm hX h1K) (qBd6 B.X)
  obtain ⟨u0, hToSr2, hLeRfl_2⟩ := hLam_20 (lieLeNorm B.Y) (lamBdLePow hadm hY le_rfl)
    fun ω => (qBd6 B.Y ω).trans (by exact_mod_cast hLam_12 (by omega))
  obtain ⟨u, b, hu, hSmEqFix3, hbMAux⟩ := lam102 (𝒮 := 𝒮) (k := 2*n+50-k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ hQBd7 hToSr2 n2A toNNRealSubm n1 (fun p => ⟨isAlgAux148 p, hLam_22 p⟩) lam117 hQBd8 hLeRfl_2
  have hJ1:(1:ℝ) ≤ s.J := hl1Aux.trans ((le_self_pow₀ hl1Aux (by norm_num)).trans hLamEqDivEqMulInv)
  have hj1:j+1 ≤ n := hjn
  have hK':2*n+49-k+1 = 2*n+50-k := by omega
  have hpn: ∀ p:sm12 10 s.J, ((p.1:ℕ):ℝ)^n ≤ 2*(s.logLeRk2 n 10 (2*n+49-k):ℝ) := fun p =>
    (EmptyCarrier p).2.2.2.trans (by
      have:(s.logLeRk2 n 10 1:ℝ) ≤ s.logLeRk2 n 10 (2*n+49-k) := by exact_mod_cast hLam_12 (by omega)
      linarith only [this, (by positivity:(0:ℝ) ≤ s.logLeRk2 n 10 1)])
  have hsize: ∀ p:sm12 10 s.J, 2*((p.1:ℕ):ℝ)^(j+1) ≤ 2*(s.logLeRk2 n 10 (2*n+49-k):ℝ) ∧
      2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)*s.J^5 ≤ (s.logLeRk2 n 10 (2*n+50-k):ℕ) ∧
      Real.log (s.logLeRk2 n 10 (2*n+50-k):ℕ) ≤ s.J := fun p => by
    have hp1:(1:ℝ) ≤ (p.1:ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (EmptyCarrier p).2.2.2
      have h2:((p.1:ℕ):ℝ)^(j+1) ≤ ((p.1:ℕ):ℝ)^n := pow_le_pow_right₀ hp1 hj1
      have h3:(s.logLeRk2 n 10 1:ℝ) ≤ s.logLeRk2 n 10 (2*n+49-k) := by exact_mod_cast hLam_12 (by omega)
      linarith only [this, h2, h3]
    · have := hAlgOfSizeEqBy_4 (2*n+49-k)
      rw [hK'] at this
      calc 2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)*s.J^5 ≤ 2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)*s.J^45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle:(s.logLeRk2 n 10 (2*n+50-k):ℝ) ≤ (size n s 0:ℕ) := by exact_mod_cast hLam_12 (by omega)
      have hpos:(0:ℝ) < s.logLeRk2 n 10 (2*n+50-k) := by exact_mod_cast (by omega:0 < s.logLeRk2 n 10 (2*n+50-k))
      have hAlgNeZero:0 ≤ Real.log (size n s 0:ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num:1 ≤ 2) (s.leLeftLamLe n 10 (3 *       n+51-0)))
      have hn1:(1:ℝ) ≤ n := by exact_mod_cast hadm.order
      have hLamEqLeSelfPow_2:s.lam ≤ s.J := (le_self_pow₀ hl1Aux (by norm_num)).trans hLamEqDivEqMulInv
      calc Real.log (s.logLeRk2 n 10 (2*n+50-k):ℕ) ≤ Real.log (size n s 0:ℕ) := Real.log_le_log hpos hle
        _ ≤ 400*n*Real.log (size n s 0:ℕ) := le_mul_of_one_le_left hAlgNeZero (by linarith only [hn1])
        _ ≤ s.J := by linarith only [diffExp, hLamBd11, hLamEqLeSelfPow_2]
  have hSmMod8: ∀ p, LocSource B.smZMod5 id (b p) (j+1) (2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)) s.J := fun p =>
    ⟨hPowEqPowMul.1, hPowEqPowMul, hSmEqFix3 p, hsize p⟩
  have hSmMod5: ∀ p, LocSource B.smZMod5 id (bMem n a s • b p) (j+1) (2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)) s.J := fun p =>
    ⟨hPowEqPowMul.1, hPowEqPowMul, ShareSmul.smMat7 (hSmEqFix3 p) _, hsize p⟩
  have hSmZMod2 := fun p (hp: ∀ E:MSS → ZMod ((p.1:ℕ)^n), LocU E →
      eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.smZMod5) ω) ≤ s.J⁻¹^4/2 →
      dist (b p) ((y₄ p).up n E) ≤ 12*(mvP4 a s^k*inlEqOne n a s*s.lam)) =>
    lam106 (bMem n a s) (EmptyCarrier p).1 hj1 (hSmMod8 p) (lam117 p).1 (hpn p) hp
  choose Y hSgEqSm using fun p => name4 (W := (𝒮 p).W) s.lamE (hSmMod5 p)
  have hDepGtE:EvalGtNcard (2*(9*mvP4 a s^k*inlEqOne n a s)+s.tiA 1) fun p =>
      dist (A.reduceFil p.1 (bMem n a s • u)) ((𝒮 p).evalEqZero2 (bMem n a s • b p)) ≤
        bMem n a s*(7*(mvP4 a s^k*inlEqOne n a s*s.lam)) ∧
      PderivGt B.smZMod5 id (bMem n a s • b p) (j+1) (2*(s.logLeRk2 n 10 (2*n+49-k):ℝ)) s.J
        (2*bMem n a s*(12*(mvP4 a s^k*inlEqOne n a s*s.lam))) :=
    hbMAux.mono le_rfl fun p hp => ⟨by
      rw [AGG.resE, DenseD.isoEqEq, RMA.distE]
      exact mul_le_mul_of_nonneg_left hp.1 (bMem n a s).2, (hSmZMod2 p hp.2.2).1⟩
  obtain ⟨hLam_28, hLam_27⟩ := nameA (𝒮 := 𝒮) (k := 2*n+49-k) (j := j+1) (Q := s.logLeRk2 n 10 (2*n+50-k))
    (Z := B.smZMod5) (x := id) (v := bMem n a s • u) (b := fun p => bMem n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (hLam_12 (by omega)) (hu.smul hA _) powBdA3 addLePow hSmMod5 hSgEqSm hDepGtE
  refine ⟨Y, fun p => (hSgEqSm p).1, ?_, fun V hV hVbAux => ?_⟩
  swap
  · rw [show 2*n+50-(k+1) = 2*n+49-k by omega] at hVbAux
    obtain ⟨w, hw, hValuePos_33⟩ := hLam_27 V hV hVbAux
    rw [pow_succ (mvP4 a s) k]
    exact ⟨w, hw.mono mulLePow_4 core4, hValuePos_33.mono hDepthEqBy hP1Distinct⟩
  rw [pow_succ (mvP4 a s) k, Nat.add_sub_add_right]
  refine (((toExt19.depGt hLam_25).depGt hbMAux).depGt hLam_28).mono hMulEqLeTrans fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans hNe7⟩
  ·
    obtain ⟨linearMapCompLeft, hqL, hLowEmptyCarrier⟩ := lam108 (L := T.low p) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 (EmptyCarrier p).2.1 algMap148 rfl hjn
    have hLam_14 := (lam109 (h7 p) hqL (isAlgAux148 p) (hLam_22 p) (lam117 p) ht0Aux Hc.2.1).1 H1.1 H0.1
    have r := eqvEqvGt hqL.eqvRefl.1 s.lamE
    have mulEqZero_3 := hEA2 lam105 r.eqv (eqvEqvGt hqL.eqvRefl.2.2 _)
      (ShareSmul.eqvSmul (lam117 p).1 _) hLowEmptyCarrier (mulGt30 hLam_14 (bMem n a s))
    have lm := name5 (EmptyCarrier p).1 hj1 (hSmMod5 p) (hSgEqSm p) r (hqL.le.1.smul s.lamE)
      ((hSmZMod2 p Hc.2.2).2.1 _ _ r.eqv (hqL.le.1.smul s.lamE) mulEqZero_3)
    exact ar175 lm (by rw [hGLeLam]; exact hMulEqRight)
  ·
    obtain ⟨hLogBd2, hLogLeU, hEmptyCarrier, hEmptyCarrier_2⟩ := lam103 (L := T.high p) (i := j-k) (j := j) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 algMap148
      (Nat.sub_le j k) hjn
    have hLam_10 := H1.2.1
    rw [show j+1-k = j-k+1 by omega] at hLam_10
    have idealInlInr := (lam109 (h7 p) hLogLeU (isAlgAux148 p) (hLam_22 p) (lam117 p) ht0Aux Hc.2.1).2 hLam_10 H0.2.1
    have hR:(0:ℝ≥0) < hiN (srBMem n a s) s.lamE :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, hGLeLam]; linarith) (EmptyCarrier p).1.le.2.1
    have hcard: √(Real.log (Fintype.card (ZMod ((p.1:ℕ)^(j+1))))) ≤ sumEv s := by
      refine sqrtLeV ht0Aux ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0:0 ≤ Real.log ((p.1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have hJBd2:((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right hJBd2 hp0).trans (EmptyCarrier p).1.existsNeZeroInjective.1
    have sqrtLog_7: ∀ E:MSS → ZMod ((p.1:ℕ)^(j+1)), LocU E →
        radius (bMem n a s • hLogBd2 E) ≤ 2*bMem n a s*s.lamE*sumEv s := fun E hE => by
      rw [val3, hGLeLam]
      have h1 := logBd243 hR hLogLeU.eqvRefl.2.2 hLogLeU.le.2.2 hE
      have h2:(hiN (srBMem n a s) s.lamE:ℝ) ≤ 2*s.lam := by
        rw [← hGLeLam]; exact_mod_cast (EmptyCarrier p).1.le.2.2
      have h3:radius (hLogBd2 E) ≤ 2*s.lam*sumEv s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (bMem n a s:ℝ)*radius (hLogBd2 E) ≤ bMem n a s*(2*s.lam*sumEv s) :=
            mul_le_mul_of_nonneg_left h3 (bMem n a s).2
        _ = _ := by ring
    have hMulEqMulLeMulOfNonnegLeft_5 := lam104 (EmptyCarrier p).1 hj1 (hSmMod5 p) (hSgEqSm p) (eqvEqvGt hLogLeU.eqvRefl.2.2 _) algMap148 sqrtLog_7 hEmptyCarrier
      ((hSmZMod2 p Hc.2.2).2.2 hLogBd2 _ idealInlInr) Hp
    have hz:CtrEqv (logLeRk3 (T.high p) (j-k) (j+1)) := by
      rcases Nat.eq_zero_or_pos (j-k) with h | h
      · rw [h]
        exact ((T.high p).good (j+1)).ctrEqv
      · obtain ⟨i, hi⟩: ∃ i, j-k = i+1 := ⟨j-k-1, by omega⟩
        rw [hi]
        exact (lam103 (L := T.high p) (i := i) (j := j) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 algMap148 (by omega) hjn).choose_spec.1.eqvRefl.1
    have valBd25 := hEAux lam105 (hSgEqSm p).1 hEmptyCarrier (ShareSmul.eqvSmul hz.eqv _) hMulEqMulLeMulOfNonnegLeft_5 hEmptyCarrier_2
    exact ar175 valBd25 (by rw [hGLeLam]; exact hPowCore)
end Arithmetic.E.DnsEstimates
end
end

/- P.M41983 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA val5)
/-- 线性组合核对sumEv条件 -/
private theorem lamBound_14P2344 [K:srA] {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] (h:NatAbsMin n a s)
    (h6Aux:sumEv s^6 ≤ inlEqOne n a s^3*s.lam) :
    10^6*((n:ℝ)+1) ≤ sumEv s ∧ 0 < inlEqOne n a s ∧ sumEv s*inlEqOne n a s ≤ 1 ∧ sumEv s^6 ≤ inlEqOne n a s*s.lam ∧
      rankLeMinpoly n a s*sumEv s = inlEqOne n a s*s.lam ∧ 1 ≤ s.lam ∧ s.lam^6 ≤ s.J := by
  obtain ⟨hT, halAux, hbe, -⟩ := h.ok
  unfold srA.T at hT
  have hm:(n:ℝ) ≤ K.m := Reg.Bd.le
  have hm0:(0:ℝ) ≤ K.m := Nat.cast_nonneg _
  have expE:((K.m:ℝ)+1) ≤ ((K.m:ℝ)+1)^3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht:10^6*((n:ℝ)+1) ≤ sumEv s := by nlinarith
  have ht1Aux:1 ≤ sumEv s := by nlinarith
  have ht0Aux:0 < sumEv s := by linarith
  have hinv:(sumEv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1Aux
  have he0:0 < inlEqOne n a s := by unfold inlEqOne erA; positivity
  have he1:inlEqOne n a s ≤ (sumEv s)⁻¹ := by
    unfold inlEqOne erA
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4*a+4)*(n+1)+1 by omega)
  have hte:sumEv s*inlEqOne n a s ≤ 1 := by
    calc sumEv s*inlEqOne n a s ≤ sumEv s*(sumEv s)⁻¹ := mul_le_mul_of_nonneg_left he1 ht0Aux.le
      _ = 1 := mul_inv_cancel₀ ht0Aux.ne'
  have hle1:inlEqOne n a s ≤ 1 := he1.trans hinv
  have hl1Aux:1 ≤ s.lam := (one_le_pow₀ ht1Aux).trans halAux
  have e3A:inlEqOne n a s^3 ≤ inlEqOne n a s := by
    calc inlEqOne n a s^3 = inlEqOne n a s*inlEqOne n a s^2 := by ring
      _ ≤ inlEqOne n a s*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le hle1) he0.le
      _ = inlEqOne n a s := mul_one _
  refine ⟨ht, he0, hte, h6Aux.trans (mul_le_mul_of_nonneg_right e3A (by linarith)), ?_, hl1Aux, ?_⟩
  · unfold rankLeMinpoly; field_simp
  · exact (pow_le_pow_right₀ hl1Aux (by have := K.hBeBound; omega)).trans hbe
/-- 多项式估算核对τ条件 -/
private theorem addLePow_12P2344 {t ε l τ ρ N:ℝ} (ht:10^6*(N+1) ≤ t) (hN:0 ≤ N) (he:0 < ε)
    (hte:t*ε ≤ 1) (h6Aux:t^6 ≤ ε*l) (hτ:τ*t = ε*l) (hρ:ρ ≤ 2) :
    2*τ+1 ≤ √(t*ε)*l ∧ 4*N*(6*τ)+1 ≤ √(t*ε)*l ∧
      ρ*τ+4*N*(6*τ)+5 ≤ 2*(ε*l) ∧ ρ*τ+4*N*(6*τ)+4 ≤ ε*l ∧
      ρ*(2*l*t^2)+l*t^2+2 ≤ 6*l*t^2 ∧ ρ*l^5+l^138 ≤ 3*l^255 ∧
      ρ*(2*l*t^2) ≤ l^2 ∧ ρ*l^5 ≤ l^6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have ht1Aux:1 ≤ t := by nlinarith
  have ht0Aux:0 < t := by linarith
  have hle:ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le ht1Aux) hte
  have powBd10:t ≤ t^6 := le_self_pow₀ ht1Aux (by norm_num)
  have hAlgNeZero:0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6Aux)
  have hlt:t^6 ≤ l := h6Aux.trans (by nlinarith)
  have hl1Aux:1 ≤ l := ht1Aux.trans (powBd10.trans hlt)
  have hτ1:1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact powBd10.trans h6Aux) ht0Aux
  have hsq:t*ε ≤ √(t*ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos ht0Aux he])
  have key:t*(τ*t) ≤ √(t*ε)*l := by
    calc t*(τ*t) = t*ε*l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hAlgNeZero.le
  have hAddEqMulLeMulOfNonnegRight:(24*N+7)*τ ≤ t*τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hMul88:t*τ ≤ t*(τ*t) := by nlinarith
  have hMulEqMulLeMulOfNonnegRight_5:ρ*τ ≤ 2*τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2:1 ≤ t^2 := one_le_pow₀ ht1Aux
  have hMulEqMulLtOfLtOneLeft:2 ≤ l*t^2 := by nlinarith
  have impCastHomEq:ρ*(2*l*t^2) ≤ 2*(2*l*t^2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have hPowEqBy_142:4*t^2 ≤ t^6 := by
    have:4 ≤ t^4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have addBd3:0 ≤ l^5 := by positivity
  have hPowEqMulLeMulOfNonnegRight_4:ρ*l^5 ≤ 2*l^5 := mul_le_mul_of_nonneg_right hρ addBd3
  have addLePow2:2*l^5 ≤ l^6 := by
    have:2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, hl1Aux⟩
  · nlinarith [pow_le_pow_right₀ hl1Aux (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ hl1Aux (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hAlgNeZero]
    nlinarith
/-- 用2控制s.lamE -/
private theorem logHtBd3 [srA] {s:Sc} (hl:1 ≤ s.lam) (ht:1 ≤ sumEv s) :
    ((s.lamE/toNNRealSubm2 (srMem s) s.lamE:ℝ≥0):ℝ) ≤ 2 := by
  have hη:srMem s ≤ 1 := by unfold srMem; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hValueNonneg_21:0 ≤ srMem s := by unfold srMem; positivity
  have hGLeLam:(s.lamE:ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo:((toNNRealSubm2 (srMem s) s.lamE:ℝ≥0):ℝ) = s.lam*(1-srMem s/4) := by
    rw [toNNRealSubm2, hGLeLam, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, hGLeLam, div_le_iff₀ (by nlinarith)]
  nlinarith
set_option maxRecDepth 4096 in
/-- 由单调性得EqvMvP d T 0 j -/
theorem powZeroOneMul (res18:SrSm) (res19:SrBMemH) (name10:SrAr6)
    (name8:PrNeZero24) (name4:PrNeZero12) (nameA:SrAr4) (name11:PrNeZero32)
    (name5:PrNeZero13) (name6:PrNeZero20):SrAr := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [EqvMvP, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6Aux, -, -, -, htLeRk, diffExp⟩ := res19 hadm
  obtain ⟨ht, he0, hte, hMulLeOne_2, hτ, hl1Aux, hAlgSz5⟩ := lamBound_14P2344 hadm h6Aux
  have ht1Aux:1 ≤ sumEv s := by nlinarith
  have hJ1:1 ≤ s.J := (one_le_pow₀ hl1Aux).trans hAlgSz5
  have hmono:Monotone fun k => (s.logLeRk2 n 10 k:ℝ) := monotone_nat_of_le_succ fun k => by
    have := htLeRk k
    have:(1:ℝ) ≤ s.J^45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.logLeRk2 n 10 k):(0:ℝ) ≤ _)]
  have hAlgNeZero:0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0:0 ≤ √(sumEv s*inlEqOne n a s)*s.lam := mul_nonneg (Real.sqrt_nonneg _) hAlgNeZero
    refine ⟨fun _ _ => 0, fun _ g _ _ => valEqZero4 g, EvalGtNcard.filterH (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.aevalIff hA).mono (by positivity) (by positivity), EvalGtNcard.filterH (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [polyIff, CAT0.projEqX ((clAux2 (X := (𝒮 p).W.M.F)).1.projSmul clAux2.2) (fun g => valEqZero4 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.reduceFil p.1 0) ((𝒮 p).evalEqZero2 ((fun _ => (0:(𝒮 p).W.M.F)) (lowDigits p.1 0 ∘ E)))
            = radius (A.reduceFil p.1 (0:A.M.F)) := by rw [DenseD.valEqZero31]; rfl
        _ = radius (0:A.M.F) := (resE2 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := name10 T hA hadm
  let i:Fin n := ⟨n-j, by omega⟩
  have hij:n-(i:ℕ) = j := by simp only [i]; omega
  have hmem:c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x:((k: ↥(insert (c.name n) I)) → Fin (CoordAlph.size (k:MAI))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩:ℕ):ZMod (size n s i))
  have hx:x ∘ smSz (insert (c.name n) I) = c.X i := rfl
  let ρ:ℝ≥0 := s.lamE/toNNRealSubm2 (srMem s) s.lamE
  have hρ:(ρ:ℝ) ≤ 2 := logHtBd3 hl1Aux ht1Aux
  obtain ⟨hN2, hPowBd4, ext11, hPowEqLeTrans_9, ext21, hNDistinct, hR, hB, hti, -⟩ :=
    addLePow_12P2344 (N := n) ht (Nat.cast_nonneg _) he0 hte hMulLeOne_2 hτ hρ
  replace hti:s.tiA 1 ≤ inlEqOne n a s := by show s.lam⁻¹^1 ≤ _; rwa [pow_one]
  let m:ℝ := 2*s.logLeRk2 n 10 (2*n+50)
  have hq2Aux: ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc: ∀ p, LocSource (smSz (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := res18 hadm p
    have hp1:(1:ℝ) ≤ ((p.1:ℕ):ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨ExpDep.locSmSz _, hx ▸ AbsLeEqCard.coord2 (hq2Aux i) _,
      (smMatCl _).1.smul ρ _ ((hst.fix p).mono (UnionSdiff.smSz2 (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2*n+50 by omega)))
      simp only [m]
      linarith
    · have h1 := htLeRk (2*n+50)
      have h2 := hmono (show 2*n+50+1 ≤ 3*n+51-(i:ℕ) by omega)
      have h3:s.J^5 ≤ s.J^45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4:(0:ℝ) ≤ s.logLeRk2 n 10 (2*n+50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1:(0:ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (hq2Aux 0).trans' one_le_two)
      have h2:(1:ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := hq2Aux i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ sumEv s^2 := by nlinarith
        _ ≤ s.J := hnum.existsNeZeroInjective.2.2
  choose Y hY using fun p => name4 s.lamE (hsrc p)
  have hSz4: ∀ k < n, (size n s (k+1):ℝ)*s.J^45 ≤ size n s k := fun k hk => by
    have e:3*n+51-k = 3*n+51-(k+1)+1 := by omega
    have := htLeRk (3*n+51-(k+1))
    have h4:(0:ℝ) ≤ s.logLeRk2 n 10 (3*n+51-(k+1))*s.J^45 := by positivity
    show (s.logLeRk2 n 10 (3*n+51-(k+1)):ℝ)*s.J^45 ≤ s.logLeRk2 n 10 (3*n+51-k)
    rw [e]
    linarith
  have hmqAux:m*s.J^5 ≤ size n s n := by
    have h1 := htLeRk (2*n+50)
    have h2 := hmono (show 2*n+50+1 ≤ 3*n+51-n by omega)
    have h3:s.J^5 ≤ s.J^45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4:(0:ℝ) ≤ s.logLeRk2 n 10 (2*n+50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have hgood:EvalGtNcard (2*inlEqOne n a s) fun p => dist (A.reduceFil p.1 (ρ • u)) ((𝒮 p).evalEqZero2 (ρ • uo p)) ≤ ρ*rankLeMinpoly n a s ∧
      PderivGt (smSz (insert (c.name n) I)) x (ρ • uo p) j m s.J (4*n*(6*rankLeMinpoly n a s)) ∧
      idealMvP2 (smSz (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lamE • (T.low p).G j E) (2*rankLeMinpoly n a s) :=
    (hst.good.depGt hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, hparA, -, -⟩ := res18 hadm p
      have real56:(n:ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.existsNeZeroInjective
        nlinarith
      obtain ⟨hP, hL⟩ := name8 (T.low p) c hnum hparA hSz4 hq2Aux hst.mem hnI (hst.fix p) hab hpp hmqAux real56 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [AGG.resE, DenseD.isoEqEq, RMA.distE]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨hPrNePoly, hlift⟩ := nameA (k := 2*n+50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans hAlgSz5)
    hsrc hY (hgood.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1:2*inlEqOne n a s+(2*inlEqOne n a s+3*s.tiA 1) ≤ 9*inlEqOne n a s := by linarith
  have ext19:2*inlEqOne n a s+2*s.tiA 1 ≤ 9*inlEqOne n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hgood.depGt hPrNePoly).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV hVbAux => ?_⟩
  · obtain ⟨hnum, hparA, -, -⟩ := res18 hadm p
    have low := name5 hnum hj (hsrc p) (hY p) (LevelLift.eqvSmulGt ((T.low p).good j).ctrEqv _)
      ((((T.low p).good j).succHG hparA).smul _) hlo
    have up := name11 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans ext11⟩
    have e := name6 (T.high p) E' (ExpDep.submHASubm h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans hPowBd4
  · obtain ⟨w, hw, hl⟩ := hlift V hV hVbAux
    exact ⟨w, hw.mono ext21 hNDistinct, hl.mono ext19 hPowEqLeTrans_9⟩
end Arithmetic.E.DnsEstimates
end
end

/- P.M56764 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA)
/-- 分情形得logLeRk3 L 0 j=L.G j -/
private theorem arEq12 {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {D:DigMod W} {η l:ℝ}
    (L:GoodTower D η l) (j:ℕ):logLeRk3 L 0 j = L.G j := by
  cases j <;> rfl
/-- 线性组合得0≤winMass η -/
private theorem valNonneg31 {η:ℝ} (h₀:0 ≤ η) (h₁:η ≤ 3):0 ≤ winMass η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
/-- 选取y满足IsRat -/
theorem admRound (res18:SrSm) (res19:SrBMemH) (admAux:PrNeZero2) :
    SrAr2 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V mulEqCard hV
  have hs:Arithmetic.Reg.toAffPt2 s := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.subIff6 s adm.ok
  obtain ⟨hUnitAdm_4, hUnitAdm, -, unit, hUnitAdm_2, hUnitAdm_3, -, -⟩ := res19 adm
  obtain ⟨y, eqv, opTgt, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hJA := hs.J
  have hGLeLam := hs.lamE
  have hbase:1 ≤ s.algMap n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V mulEqCard fun ω => (hV ω).trans (by
    exact_mod_cast MvPCases.prodLeDeg hbase (by unfold ex; omega))
  have hBMem2:(1:ℝ) ≤ bMem n a s := by exact_mod_cast hUnitAdm_4
  have hΘ:1 ≤ mvP4 a s := by linarith
  have hε0:0 < inlEqOne n a s := hs.valPos4 _
  have hinv:(sumEv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hSubMemPow:inlEqOne n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq:inlEqOne n a s ≤ √(sumEv s*inlEqOne n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hMvPEqLeRight:mvP4 a s^j ≤ mvP4 a s^n := pow_le_pow_right₀ hΘ hj
  have hClBallMem:0 ≤ mvP4 a s^j * √(sumEv s*inlEqOne n a s) := by positivity
  have hLogEqBy_41:mvP4 a s^j * √(sumEv s*inlEqOne n a s)*mvP4 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hMvPEqLeRight (Real.sqrt_nonneg (sumEv s*inlEqOne n a s))
    nlinarith
  have hE0:0 < erA s a := hs.valPos4 a
  have hE1:erA s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hEt:sumEv s^a*erA s a = 1 := by
    rw [Arithmetic.Reg.erA, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId:mvP4 a s*erA s a^2 = sumEv s^2 := by
    calc mvP4 a s*erA s a^2 = sumEv s^2*(sumEv s^a*erA s a)^2 := by rw [mvP4]; ring
      _ = sumEv s^2 := by rw [hEt]; ring
  have hXE:mvP4 a s^j * √(sumEv s*inlEqOne n a s)*10000 ≤ erA s a^2 := by
    have:mvP4 a s^j * √(sumEv s*inlEqOne n a s)*sumEv s^2 ≤ erA s a^2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hMvPEq3:mvP4 a s^j*inlEqOne n a s ≤ mvP4 a s^j * √(sumEv s*inlEqOne n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have halAux:a+1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12*a+12) (show 0 < n+1 by omega)
    omega
  have hNormLeMul:100 ≤ erA s a*s.lam := by
    have := adm.ok.powLeLam halAux
    rw [pow_succ] at this
    nlinarith
  have hMvPEq8:mvP4 a s^j ≤ s.lam := by
    rw [mvP4, ← pow_mul]
    refine adm.ok.powLeLam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2*a+2 ≤ 12*a+12 by omega) (show j ≤ n+1 by omega)
    omega
  have key: ∀ p:sm12 10 s.J, (DistSm (mvP4 a s^j * √(sumEv s*inlEqOne n a s)*s.lam) (fun E => s.lamE • (T.low p).G j E) (y p) ∧
      (DistSm (mvP4 a s^j * √(sumEv s*inlEqOne n a s)*s.lam) (y p) fun E => s.lamE • logLeRk3 (T.high p) (j-j) j E) ∧
      ∀ E, LocU E → radius (polyIff (y p E)) ≤ 2*(mvP4 a s^j*inlEqOne n a s*s.lam)) →
      ∀ E, LocU E → dist (y p E) (s.lamE • (T.low p).G j E) ≤ 3/5*erA s a*s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, arEq12] at up
    have hEtaNeLeftNeZeroOfMul:0 ≤ srMem s := by unfold srMem; positivity
    have hSrEqLeOne:srMem s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hbEq:(2:ℝ)/bMem n a s ≤ 2 := div_le_self (by norm_num) hBMem2
    have hupAux:0 ≤ winMass (srBMem n a s) :=
      valNonneg31 (add_nonneg hEtaNeLeftNeZeroOfMul (by positivity)) (show srMem s+2/bMem n a s ≤ 3 by linarith)
    have hn:(n:ℝ)+1 ≤ sumEv s := (Arithmetic.Reg.addLeSr n).trans adm.ok.1
    have hj':(j:ℝ) ≤ n := by exact_mod_cast hj
    have hSrMem5:(j:ℝ)*srMem s ≤ 1 :=
      calc (j:ℝ)*srMem s ≤ sumEv s*(sumEv s)⁻¹^2 := mul_le_mul_of_nonneg_right (by linarith) hEtaNeLeftNeZeroOfMul
        _ = (sumEv s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have equivPerm := admAux (T.high p) (T.low p) (res18 adm p).2.2.1 (res18 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hupAux).trans hUnitAdm_3)
      ((mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg j)).trans hSrMem5) (eqv p) lo up nu E hE
    have hdiff:(j:ℝ)*(winMass (srBMem n a s)-winMass (srMem s)) ≤ erA s a^2/4 := by
      rcases le_total 0 (winMass (srBMem n a s)-winMass (srMem s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans hUnitAdm_2
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩: ∃ D, D = dist (y p E) (s.lamE • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at equivPerm ⊢
    rw [hGLeLam] at equivPerm
    set X := mvP4 a s^j * √(sumEv s*inlEqOne n a s)
    have hAlgNeZero:0 ≤ s.lam := by linarith [sq_nonneg (sumEv s)]
    have hν:X*s.lam+2*(mvP4 a s^j*inlEqOne n a s*s.lam) ≤ 3*X*s.lam := by
      linarith [mul_le_mul_of_nonneg_right hMvPEq3 hAlgNeZero]
    have hX1:X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hE0.le hE1]
    have h₂:(X*s.lam+2*(mvP4 a s^j*inlEqOne n a s*s.lam)) *
        (4*s.lam+(X*s.lam+2*(mvP4 a s^j*inlEqOne n a s*s.lam))) ≤
        3*X*s.lam*(4*s.lam+3*X*s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃:3*X*s.lam*(4*s.lam+3*X*s.lam) ≤ s.lam^2*(21/10000*erA s a^2) :=
      calc 3*X*s.lam*(4*s.lam+3*X*s.lam) = s.lam^2*(12*X+9*X^2) := by ring
        _ ≤ s.lam^2*(21*X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 hClBallMem]) (sq_nonneg _)
        _ ≤ s.lam^2*(21/10000*erA s a^2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have:D^2 ≤ (3/5*erA s a*s.lam)^2 :=
      calc _ ≤ s.lam^2*(erA s a^2/4)+s.lam^2*(21/10000*erA s a^2) := by linarith
        _ ≤ (3/5*erA s a*s.lam)^2 := by linarith [sq_nonneg (erA s a*s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hAlgNeZero:0 < s.lam := by linarith [mul_pos (by linarith:(0:ℝ) < sumEv s) (by linarith:(0:ℝ) < sumEv s)]
  have hLamIdNonneg:s.lamE ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hGLeLam; linarith
  have leRfl_3:Arithmetic.Reg.RedFun 𝒮 (9*mvP4 a s^j*inlEqOne n a s+9*mvP4 a s^j*inlEqOne n a s)
      (mvP4 a s^j*inlEqOne n a s+3/5*erA s a) (s.lamE⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift opTgt) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (PrP3.poly4 hj hE.1)
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • u)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hLamIdNonneg, one_smul, hGLeLam, ← AGG.resE, T.link p j] at h₃
    show dist _ ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hAlgNeZero
  have hE2Aux:erA s a^2 ≤ erA s a := pow_le_of_le_one hE0.le hE1 two_ne_zero
  have hMulEqAdm:100*erA s a ≤ 1 := hs.mulLeOne2 adm.accuracy
  obtain ⟨G, hG, smExp7⟩ := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.arSubIff3 (n := n) hA (le_refl 10) 1
    (Arithmetic.Reg.mvP3 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2, Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.oneBd15 n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith) (hu.smul hA s.lamE⁻¹) leRfl_3
  have hti:s.tiA 1*(erA s a*s.lam) = erA s a := by
    rw [show s.tiA 1*(erA s a*s.lam) = erA s a*(s.lam*s.tiA 1) by ring, hs.lamEqOne, mul_one]
  have hti' := mul_le_mul_of_nonneg_left hNormLeMul (hs.valPos21 1).le
  refine ⟨G, hG.mono le_rfl ?_, smExp7.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hGLeLam]
  calc s.lam⁻¹*(3*mvP4 a s^j*s.lam^255) ≤ s.lam⁻¹*(3*s.lam*s.lam^255) := by gcongr
    _ = 3*s.lam^255 := by field_simp
    _ ≤ s.lam*s.lam^255 := by gcongr; linarith [hs.facBd]
    _ = s.lam^256 := by ring
end Arithmetic.E.DnsEstimates
end
end

/- P.M30647 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo
open Arithmetic.Reg (srA sumEv srMem)
/-- 多项式估算得WinOK p η s.lam -/
private theorem lam9 {s:Sc} {p:ℕ} {η:ℝ} (h0:0 < η) (h4:η < 1/4) (hl:2 ≤ s.lam)
    (hJA:768*s.lam^2 ≤ s.J) (hp:s.J^10 ≤ p):WinOK p η s.lam := by
  have hJ1:1 ≤ s.J := by nlinarith
  have hPolyJ:s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7:ℝ) ≤ p by nlinarith)
/-- 线性组合证积不超过一 -/
private theorem lamLeOne {s:Sc} (hl:2 ≤ s.lam) (hJA:768*s.lam^2 ≤ s.J) :
    16*(s.lamE:ℝ) * √(Real.binEntropy (2*s.J⁻¹^3)+2*s.J⁻¹^3*s.J) ≤ 1 := by
  have hJ0Aux:0 < s.J := by nlinarith
  have hx0:0 ≤ s.J⁻¹ := inv_nonneg.2 hJ0Aux.le
  have hx:2*s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ0Aux]; nlinarith
  have hH := AbsLeEqCard.binLeMul (q := 2*s.J⁻¹^3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq: √(2*s.J⁻¹^3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ:s.J⁻¹*s.J = 1 := inv_mul_cancel₀ hJ0Aux.ne'
  have hy:Real.binEntropy (2*s.J⁻¹^3)+2*s.J⁻¹^3*s.J ≤ 3*s.J⁻¹ := by
    have:2*s.J⁻¹^3*s.J = 2*s.J⁻¹^2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0:0 ≤ Real.binEntropy (2*s.J⁻¹^3)+2*s.J⁻¹^3*s.J :=
    (add_nonneg) (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have hLamEqDivEqMulInv:768*s.lam^2*s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJ0Aux]; exact hJA
  rw [Sc.lamE, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith
section Bounds
variable [K:srA] {n a:ℕ} {s:Sc}
/-- 线性组合合并和与积的条件 -/
private theorem addLeLam2 [hn:Reg.Bd (n:ℝ)] (h:NatAbsMin n a s) :
    11*(n:ℝ)+4 ≤ sumEv s ∧ sumEv s^2 ≤ s.lam ∧ 768*s.lam^2 ≤ s.J ∧
      (2*s.J^10)^(n+3)*s.J^20 ≤ s.algMap n 10 := by
  have ev {q:Sc → Prop} (hq: ∀ᶠ s' in Reg.subIff2, q s'):q s := Reg.iffIffSr.1 hq s h.ok
  refine ⟨ev (Reg.evalEqDep _ (Reg.xLeSr3 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (Reg.lamBd 768 2 (Reg.xLeSr (by norm_num)) (Reg.mvP3 (by intro _ _; omega))),
    (ev (Reg.mulLePow2 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (Reg.evalE9 1 2 (Reg.xLeSr (by norm_num)) (Reg.mvP3 (by intro _ _; omega)))
/-- 线性组合得0<srBMem n a s<1/4 -/
private theorem valPos88 (h:NatAbsMin n a s) (ht:4 ≤ sumEv s) :
    0 < srBMem n a s ∧ srBMem n a s < 1/4 := by
  have ht1Aux:1 ≤ sumEv s := by linarith
  have hn:(1:ℝ) ≤ n := by exact_mod_cast h.order
  have hpowA:sumEv s^2 ≤ sumEv s^(2*a) := pow_le_pow_right₀ ht1Aux (by linarith [h.accuracy])
  have hbEq:(bMem n a s:ℝ) = 8*n*sumEv s^(2*a) := Real.coe_toNNReal _ (by positivity)
  have ht2Aux:16 ≤ sumEv s^2 := by nlinarith
  have hA:8*sumEv s^2 ≤ (bMem n a s:ℝ) := by rw [hbEq]; nlinarith
  have hq:2/(bMem n a s:ℝ) ≤ 1/64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he:srMem s = (sumEv s^2)⁻¹ := by rw [Reg.srMem, inv_pow]
  have heAux:srMem s ≤ 1/16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [srBMem]; linarith
end Bounds
/-- 验证幂满足NumHt -/
theorem hbaseOrder:SrSm := by
  intro _ n a s _ _ h p
  obtain ⟨ht, htlAux, hJA, hbase⟩ := addLeLam2 h
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast h.order
  have idealMembershipAddBound:4 ≤ sumEv s := by linarith
  have hl:2 ≤ s.lam := by nlinarith
  have hJ1:1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩:s.J^10 ≤ ((p.1:ℕ):ℝ) ∧ ((p.1:ℕ):ℝ) ≤ 2*s.J^10 := p.2
  obtain ⟨hu0, hPow10⟩ := valPos88 h idealMembershipAddBound
  have he:srMem s = (sumEv s^2)⁻¹ := by rw [Reg.srMem, inv_pow]
  have he0:0 < srMem s := by rw [he]; positivity
  have hBijectiveKerEqSpanEq:srMem s < 1/4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := lam9 hu0 hPow10 hl hJA hp1
  have hGLeLam:(s.lamE:ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ:(toNNRealSubm3 (srBMem n a s) s.lam:ℝ) = s.lam*(2-srBMem n a s/2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR:(hiN (srBMem n a s) s.lam:ℝ) = s.lam*(1+srBMem n a s/2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hGLeLam]
  refine ⟨⟨hP.seven_le, ?_, ?_, ⟨?_, idealMembershipAddBound, ?_⟩, lamLeOne hl hJA⟩, lam9 he0 hBijectiveKerEqSpanEq hl hJA hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hGLeLam]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hGLeLam]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0:0 < ((p.1:ℕ):ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have diffExp:Real.log ((p.1:ℕ):ℝ) ≤ 1+10*sumEv s :=
      calc Real.log ((p.1:ℕ):ℝ) ≤ Real.log (2*s.J^10) := Real.log_le_log hp0 hp2
        _ = Real.log 2+10*Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1+10*sumEv s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n:ℝ)*Real.log ((p.1:ℕ):ℝ) ≤ n*(1+10*sumEv s) := by gcongr
      _ ≤ sumEv s^2 := by nlinarith
  · nlinarith
  · have hZMod9:1 ≤ 2*s.J^10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.logLeRk2, pow_one]
    push_cast
    calc ((p.1:ℕ):ℝ)^n ≤ (2*s.J    ^ 10)^n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2*s.J^10)^(n+3)*s.J   ^ 20 :=
        (pow_le_pow_right₀ hZMod9 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.algMap n 10 := hbase
      _ ≤ (s.algMap n 10:ℝ)+2 := by linarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M09101 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA)
section MonotoneIsLat
variable {n:ℕ} {q:ℕ → ℕ}
/-- 推出coordIdx q l≠coordIdx q' l' -/
private theorem arNe {q q' l l':ℕ} (h:2 ≤ q) (h':2 ≤ q') (hNeA:q ≠ q'):coordIdx q l ≠ coordIdx q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [coordIdx] at this
  omega
/-- 由idx和i构造add54 -/
private def add54 (hq: ∀ i, 2 ≤ q i) (hNeA: ∀ i < n, q i ≠ q (i+1)) (idx:ℕ → ℕ):MvPCases n q where
  idx := idx
  box i := Classical.choose (jBd (hq i) (hq (i+1)) (arNe (l := idx i) (l' := idx (i+1)) (hq i) (hq (i+1)) (hNeA i i.2)))
  topE i := Classical.choose_spec (jBd (hq i) (hq (i+1)) (arNe (l := idx i) (l' := idx (i+1)) (hq i) (hq (i+1)) (hNeA i i.2)))
/-- 化简证使c'.idx i与c.idx i相等 -/
private theorem idxNotI (hq: ∀ i, 2 ≤ q i) (hNeA: ∀ i < n, q i ≠ q (i+1)) (c:MvPCases n q) (I:Finset MAI) :
    ∃ c':MvPCases n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := iNotMem (q n) I
  refine ⟨add54 hq hNeA fun i => if i < n then c.idx i else l, fun i hi => by simp [add54, hi], ?_⟩
  simpa [MvPCases.name, add54] using hl
/-- 构造DetBy所需见证 -/
private theorem nameCoordGt {c:MvPCases n q} {I:Finset MAI} (h: ∀ i < n, c.name i ∈ I) :
    DetBy (fun ω (i:Fin n) => c.X i ω) (smSz I) := fun ω ω' e => funext fun i => by
  have:ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [MvPCases.X, coordVar, MvPCases.name] at this ⊢
  rw [this]
end MonotoneIsLat
section name12
variable [srA] {A:AGG} {d:ArakDeg A} {n a:ℕ} {s:Sc} {𝒮:Arithmetic.Reg.FamA A n 10 s} {T:ArName a 𝒮}
  {c c':MvPCases n (size n s)} {I:Finset MAI} {u:A.M.F} {uo: ∀ p, (𝒮 p).W.M.F} {R B ς e δ:ℝ}
/-- 由单调性传递MvPIsLeft条件 -/
private theorem ratMono (h:MvPIsLeft d T c I u uo R B ς e δ) {R' B' ratMono_2 e' δ':ℝ} (hR:R ≤ R') (hB:B ≤ B')
    (renaming10:ς ≤ ratMono_2) (he:e ≤ e') (hδ:δ ≤ δ'):MvPIsLeft d T c I u uo R' B' ratMono_2 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono renaming10 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩
/-- 逐点传递MvPIsLeft条件 -/
private theorem ratMem (h:MvPIsLeft d T c I u uo R B ς e δ) (hc: ∀ i < n, c'.idx i = c.idx i) :
    MvPIsLeft d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [MvPCases.name, hc i hi] using mem i hi
  · have key:(fun ω (i:Fin n) => E ω i+sm2 _ (lieLeNorm (c'.X i)) ω) = fun ω i => E ω i+sm2 _ (lieLeNorm (c.X i)) ω := by
      funext ω i
      simp only [MvPCases.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this
/-- 要求SzLam要求存在见证 -/
private def SzLam (d:ArakDeg A) (T:ArName a 𝒮) (k:ℕ):Prop :=
  ∃ (c:MvPCases n (size n s)) (I:Finset MAI) (u:A.M.F) (uo: ∀ p, (𝒮 p).W.M.F),
    MvPIsLeft d T c I u uo (s.lam*sumEv s^2+4*k) (s.lam^2+k*s.lam^4) (2*k*s.tiA 3) (1+5*k) (2*k) ∧
    c.name n ∉ I ∧ radius u^2+k*(rankLeMinpoly n a s^2/2) ≤ (s.lam*sumEv s/10)^2
end name12
/-- 反证合并积与和的条件 -/
private theorem cardBd18 {t l ε n k:ℝ} (ht:100 ≤ t) (hε:0 < ε) (hSubMemPow:ε ≤ 1) (h6Aux:t^6 ≤ ε^3*l)
    (hn1:1 ≤ n) (hn:n ≤ t) (hk0Aux:0 ≤ k) (hk:50*ε^2*k ≤ t^4) :
    4*k ≤ l*t^2 ∧ l^2+k*l^4 ≤ l^5 ∧ 46*l*t^2 ≤ (ε*l/t)^2 ∧ 10*k+7 ≤ ε*l/t ∧
      n*(2*k*l⁻¹^3+2*l⁻¹^3) ≤ ε ∧ 2*k*l⁻¹^3 ≤ ε ∧ l⁻¹ ≤ t/20 := by
  have ht0Aux:0 < t := by linarith
  have hPowEqLeTrans_17:100^6 ≤ t^6 := by gcongr
  have hl:0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos ht0Aux 6, not_lt.1 h]
  have hε2:ε^3*l ≤ ε^2*l := by nlinarith [pow_pos hε 2]
  have hPresheafE:ε^2*l ≤ ε*l := by nlinarith [pow_pos hε 1]
  have hl1Aux:ε*l ≤ l := by nlinarith
  have hP:t^6 ≤ ε^2*l := h6Aux.trans hε2
  have idealMembershipAddBound:t^4*t^2 = t^6 := by ring
  have hPowEqGcongr:100^2 ≤ t^2 := by gcongr
  have existsDenCast:50*t^2*k ≤ l := by
    have:ε^2*(50*t^2*k) ≤ ε^2*l := by nlinarith [pow_pos ht0Aux 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have hKlEqLog:2*k+2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hltAux:0 < l^4 := by positivity
    have:l^2 ≤ l^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos ht0Aux 4]
  · rw [le_div_iff₀ ht0Aux]
    have h1:ε^2*(10*k*t) ≤ ε^2*(ε*l/5) := by nlinarith [pow_pos ht0Aux 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos ht0Aux 5]
  · have e:n*(2*k*l⁻¹^3+2*l⁻¹^3) = n*(2*k+2)/l^3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have:n*(2*k+2) ≤ t*l := mul_le_mul hn hKlEqLog (by linarith) ht0Aux.le
    have ht1Aux:t ≤ t^6 := le_self_pow₀ (by linarith) (by norm_num)
    have hLogEqLogNonneg_7:1 ≤ l := by nlinarith
    have htlAux:t ≤ ε*l := by linarith
    have hll:l ≤ l^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity:(0:ℝ) ≤ ε*l)]
  · have e:2*k*l⁻¹^3 = 2*k/l^3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith
/-- 用absurd推出G -/
private theorem szBd {P:ℕ → Prop} {G:Prop} (M:ℕ) (h0:P 0) (hb: ∀ k, P k → k ≤ M)
    (hs: ∀ k, P k → G ∨ P (k+1)):G := by
  have key: ∀ m k, P k → M < k+m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k+1) h (by omega)
  exact key (M+1) 0 h0 (by omega)
/-- 验证积满足d.NumMap -/
theorem arLeRfl2 (res18:SrSm) (res19:SrBMemH) (name9:PrNeZero19)
    (name7:SrAr5):SrAr6 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, h6Aux, -, -, -, htLeRk, diffExp⟩ := res19 hadm
  have hT:(10:ℝ)^6 ≤ sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans hadm.ok.1
  have ht0Aux:0 < sumEv s := by linarith
  have hl:sumEv s ≤ s.lam := by simpa using hadm.ok.powLeLam (a := 1) (by have := K.hAddLeAl; omega)
  have hJA:s.lam^5 ≤ s.J := hadm.ok.lamBd13 (by have := K.hBeBound; omega)
  have hJ1:1 ≤ s.J := (one_le_pow₀ (by linarith)).trans hJA
  have hPowEqOneLePow_38:1 ≤ s.J^45 := one_le_pow₀ hJ1
  have hε0:0 < inlEqOne n a s := pow_pos (inv_pos.2 ht0Aux) _
  have hSubMemPow:inlEqOne n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 ht0Aux.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt:(n:ℝ) ≤ sumEv s := (Arithmetic.Reg.xLeSr2 (n:ℝ)).trans hadm.ok.1
  have hti:s.tiA 3 = s.lam⁻¹^3 := rfl
  have hUnfoldE:rankLeMinpoly n a s = inlEqOne n a s*s.lam/sumEv s := rfl
  have hnum := fun k hk => cardBd18 (by linarith) hε0 hSubMemPow h6Aux hn1 hnt (Nat.cast_nonneg k) hk
  have hq2Aux: ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.algMap n 10^_+2; omega
  have: ∀ i, NeZero (size n s i) := fun i => ⟨by have := hq2Aux i; omega⟩
  have hstep2: ∀ i < n, 2*((size n s (i+1):ℕ):ℝ)*s.J^45 ≤ size n s i := fun i hi => by
    have e:3*n+51-i = 3*n+51-(i+1)+1 := by omega
    show 2*(s.logLeRk2 n 10 (3*n+51-(i+1)):ℝ)*s.J^45 ≤ s.logLeRk2 n 10 (3*n+51-i)
    rw [e]
    exact htLeRk _
  have hstepA: ∀ i < n, ((size n s (i+1):ℕ):ℝ)*s.J^45 ≤ size n s i := fun i hi => by
    have := hstep2 i hi
    have:(0:ℝ) ≤ (size n s (i+1):ℕ)*s.J^45 := by positivity
    linarith
  have hNeA: ∀ i < n, size n s i ≠ size n s (i+1) := fun i hi h => by
    have h1 := hstep2 i hi
    rw [h] at h1
    have h2:(2:ℝ) ≤ size n s (i+1) := by exact_mod_cast hq2Aux (i+1)
    nlinarith
  have hmono: ∀ i, size n s i ≤ size n s 0 := by
    have hm:Monotone (s.logLeRk2 n 10) := monotone_nat_of_le_succ fun k => by
      have := htLeRk k
      have:(s.logLeRk2 n 10 k:ℝ) ≤ s.logLeRk2 n 10 (k+1) := by nlinarith [(Nat.cast_nonneg (s.logLeRk2 n 10 k):(0:ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := idxNotI hq2Aux hNeA (add54 hq2Aux hNeA fun _ => 0) ∅
  obtain ⟨c₁, hc₁, hUnivImage_3⟩ := idxNotI hq2Aux hNeA c₀ (Finset.univ.image fun i:Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i:Fin n => c₀.name i
  have mem₁: ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [MvPCases.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i:Fin n) => c₁.X i ω
  have hZImpl:Loc Z := (ExpDep.locSmSz I₁).rootConjecture (nameCoordGt mem₁)
  have hH:H Z ≤ sumEv s^2/400 := by
    refine (Ultralimits.NatLtLtMul.logBd28 hZImpl).trans ?_
    have hQ:(Fintype.card (∀ i:Fin n, ZMod (size n s i)):ℝ) ≤ (size n s 0:ℝ)^n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have: ∏ i:Fin n, size n s i ≤ size n s 0^n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i:Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i:Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0:ℝ)^n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n*Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ sumEv s^2/400 := by linarith
  obtain ⟨C', rfl, htRank⟩ := Arithmetic.Reg.isRatBd2 hd 1 (by have := K.hBeBound; omega)
  obtain ⟨w, hw, withZeroA⟩ := Arithmetic.Reg.iffIffSr.1 htRank s hadm.ok Z hZImpl (by nlinarith)
  set ℓ := toNNRealSubm2 (srMem s) s.lamE
  have hlo:(ℓ:ℝ) ≤ s.lam := by
    have:(0:ℝ) ≤ srMem s := by unfold srMem; positivity
    have hGLeLam:((s.lamE:ℝ≥0):ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (srMem s) s.lamE).toNNReal:ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, hGLeLam]
    exact max_le (by nlinarith) (by linarith)
  have hF:radius (entF A.toGsGeo Z) ≤ sumEv s/20 :=
    (abs_le_of_sq_le_sq' (by rw [radiusentropy hZImpl]; nlinarith) (by positivity)).2
  have start:SzLam d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • entF (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (smMat3 hZImpl).mono (nameCoordGt mem₁) g hg]
    · refine EvalGtNcard.filterH (by simp) fun p => ⟨?_, ?_⟩
      · rw [AGG.resE, DenseD.isoEqEq, DenseD.rangeStepEq _ hZImpl, ← res4 p.1 hZImpl, RMA.distE]
        have h1 := (distBd3 p.1 w _).trans withZeroA
        have h2:s.lam*s.tiA 1 = 1 := by
          rw [Sc.tiA, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.reduceFil p.1 w) (y := A.reduceFil p.1 (entF A.toGsGeo Z))]
      · have := name9 (T.low p) c₁ (res18 hadm p).1 (res18 hadm p).2.1 hstepA hq2Aux mem₁
        convert this using 2
        simp
    · exact hUnivImage_3
    · have hw':radius w ≤ sumEv s/20+s.tiA 1 := by
        have:radius w ≤ radius (entF A.toGsGeo Z)+dist w (entF A.toGsGeo Z) :=
          (dist_triangle w (entF A.toGsGeo Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1:s.tiA 1 ≤ sumEv s/20 := by simpa [Sc.tiA] using hinv
      have h3:radius (ℓ • w) ≤ s.lam*sumEv s/10 := by
        rw [val3]
        nlinarith [ℓ.2, valNN w]
      have h4 := pow_le_pow_left₀ (valNN _) h3 2
      push_cast
      linarith
  have bound: ∀ k, SzLam d T k → 50*inlEqOne n a s^2*k ≤ sumEv s^4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1:(k:ℝ)*(rankLeMinpoly n a s^2/2)*(100*sumEv s^2) ≤ (s.lam*sumEv s/10)^2*(100*sumEv s^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (radius u)]) (by positivity)
    have h2:(k:ℝ)*(rankLeMinpoly n a s^2/2)*(100*sumEv s^2) = 50*inlEqOne n a s^2*k*s.lam^2 := by
      rw [hUnfoldE]; field_simp; ring
    have h3:(s.lam*sumEv s/10)^2*(100*sumEv s^2) = sumEv s^4*s.lam^2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine szBd ⌊sumEv s^4/(50*inlEqOne n a s^2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, eta2, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, renaming10, hBd13, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, eta2, hN⟩)
  rw [← hUnfoldE] at hΨ hτ
  rw [← hti] at renaming10 hBd13
  have hk0Aux:(0:ℝ) ≤ k := Nat.cast_nonneg k
  have sqrtLog_7:radius u ≤ 3/2*s.lam*sumEv s := by
    have h2:radius u^2 ≤ (s.lam*sumEv s/10)^2 := by nlinarith [mul_nonneg hk0Aux (sq_nonneg (rankLeMinpoly n a s))]
    have h3 := mul_pos (by linarith:0 < s.lam) ht0Aux
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' name3 hst hdec hper using name7 T hd hadm hS (by linarith) (by linarith) sqrtLog_7 eta2
  by_cases hbig: ∃ i, rankLeMinpoly n a s^2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨c', hc', hHcInsert⟩ := idxNotI hq2Aux hNeA c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, name3 i,
      ratMem (ratMono (hst i) ?_ ?_ ?_ ?_ ?_) hc', hHcInsert, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [hdec i]
  · left
    have finsuppSingle_53: ∀ i, Ψ i ≤ rankLeMinpoly n a s^2 := fun i => not_lt.1 fun h => hbig ⟨i, h⟩
    have inl57:0 ≤ rankLeMinpoly n a s := by linarith
    refine ⟨c, I, u, uo, ratMono hS (by linarith) (by linarith) hBd13 (by linarith) (by linarith), eta2,
      (EvalGtNcard.mulGt4 hper).mono renaming10 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (finsuppSingle_53 i)).trans_eq (Real.sqrt_sq inl57)
    linarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M82248 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo
open Arithmetic.Reg (srA sumEv srMem erA)
/-- 推出winMass η'-winMass η≤η'-η -/
private theorem subBd39 {η η':ℝ} (h0:0 ≤ η) (hle:η ≤ η') (h1:η' ≤ 1) :
    winMass η'-winMass η ≤ η'-η := by
  have hA:0 < 1+η/2 := by linarith
  have hB:0 < 1-η/4 := by linarith
  have hA':0 < 1+η'/2 := by linarith
  have hB':0 < 1-η'/4 := by linarith
  unfold winMass
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith:(0:ℝ) ≤ 4-η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]
/-- 化简得winMass η≤η -/
private theorem expBd2 {η:ℝ} (h0:0 ≤ η) (h1:η ≤ 1):winMass η ≤ η := by
  have h := subBd39 le_rfl h0 h1
  simpa [winMass] using h
section Bounds
variable [K:srA] {n a:ℕ} {s:Sc}
/-- 用sumEv s控制乘10^6的积 -/
private theorem powBd869 [hn:Reg.Bd (n:ℝ)] (h:NatAbsMin n a s):10^6*((n:ℝ)+1)^3 ≤ sumEv s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold srA.T
  gcongr
/-- 用sumEv s控制乘10^6的积 -/
private theorem powBd888 [Reg.Bd (n:ℝ)] (h:NatAbsMin n a s):10^6*((n:ℝ)+1) ≤ sumEv s := by
  have h1:(1:ℝ) ≤ (n:ℝ)+1 := by linarith [(n.cast_nonneg:(0:ℝ) ≤ n)]
  have:(n:ℝ)+1 ≤ ((n:ℝ)+1)^3 := le_self_pow₀ h1 (by norm_num)
  linarith [powBd869 h]
/-- 线性组合得sumEv s≤s.J -/
private theorem powNonnegLe [Reg.Bd (n:ℝ)] (h:NatAbsMin n a s):sumEv s ≤ s.J := by
  have ht:1 ≤ sumEv s := by linarith [powBd888 h, (n.cast_nonneg:(0:ℝ) ≤ n)]
  have halAux:K.al ≠ 0 := by have := h.exponent; omega
  have hl:sumEv s ≤ s.lam := (le_self_pow₀ ht halAux).trans h.ok.2.1
  have hbe:K.be ≠ 0 := by have := K.hBeBound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)
/-- 将bMem化为积 -/
private theorem bEqPow (h:0 ≤ sumEv s):(bMem n a s:ℝ) = 8*n*sumEv s^(2*a) :=
  Real.coe_toNNReal _ (by positivity)
omit K in
/-- 用s.logLeRk2控制乘2的积 -/
private theorem powLeAdd14 (hJA:6 ≤ s.J) (k:ℕ):2*(s.logLeRk2 n 10 k:ℝ)*s.J^45 ≤ s.logLeRk2 n 10 (k+1) := by
  simp only [Sc.logLeRk2]
  push_cast
  have hJ1:1 ≤ s.J := by linarith
  have hB:s.J^60 ≤ (s.algMap n 10:ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n+4)*10+20 by omega)).trans ?_
    simp only [Sc.algMap]
    exact Nat.le_ceil _
  have hX:1 ≤ (s.algMap n 10:ℝ)^k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY:0 ≤ s.J^45 := by positivity
  have memComplSingletonIff_5:6 ≤ s.J^15 := hJA.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1:6*((s.algMap n 10:ℝ)^k*s.J^45) ≤ (s.algMap n 10:ℝ)^k*s.algMap n 10 := by
    have:s.J^60 = s.J^45*s.J^15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith:(0:ℝ) ≤ (s.algMap n 10:ℝ)^k),
      mul_le_mul_of_nonneg_left memComplSingletonIff_5 (mul_nonneg (by linarith:(0:ℝ) ≤ (s.algMap n 10:ℝ)^k) hY)]
  have h2:s.J^45 ≤ (s.algMap n 10:ℝ)^k*s.J^45 := by nlinarith
  calc 2*((s.algMap n 10:ℝ)^k+2)*s.J^45 = 2*((s.algMap n 10:ℝ)^k*s.J^45)+4*s.J^45 := by ring
    _ ≤ (s.algMap n 10:ℝ)^k*s.algMap n 10 := by linarith
    _ ≤ (s.algMap n 10:ℝ)^(k+1)+2 := by rw [pow_succ]; linarith
omit K in
/-- 用s.J的幂控制大小 -/
private theorem cardLePow (hJA:3 ≤ s.J) :
    (size n s 0:ℝ) ≤ s.J^((10*n+61)*(3*n+51)+1) := by
  have hJ1:1 ≤ s.J := by linarith
  simp only [size, Sc.logLeRk2, Nat.sub_zero]
  push_cast
  have hb:(s.algMap n 10:ℝ) ≤ s.J^(10*n+61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity:(0:ℝ) ≤ s.J^((n+4)*10+20))
    have h2:(1:ℝ) ≤ s.J^((n+4)*10+20) := one_le_pow₀ hJ1
    have h3:s.J^(10*n+61) = s.J^((n+4)*10+20)*s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.algMap] at *
    nlinarith
  have hb0Aux:(0:ℝ) ≤ s.algMap n 10 := Nat.cast_nonneg _
  have hp:(s.algMap n 10:ℝ)^(3*n+51) ≤ (s.J^(10*n+61))^(3*n+51) := pow_le_pow_left₀ hb0Aux hb _
  have hq:(1:ℝ) ≤ (s.J^(10*n+61))^(3*n+51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hJA (by linarith:(0:ℝ) ≤ (s.J^(10*n+61))^(3*n+51))]
end Bounds
set_option maxRecDepth 4096 in
/-- 由inv_pow推得orderBd -/
theorem orderBd:SrBMemH := by
  intro K n a s hn _ h
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast h.order
  have htlAux := powBd888 h
  have ht1Aux:1 ≤ sumEv s := by linarith
  have ht0Aux:0 < sumEv s := by linarith
  have hJA := powNonnegLe h
  have hbEq := bEqPow (n := n) (a := a) (s := s) ht0Aux.le
  have hpa:1 ≤ sumEv s^(2*a) := one_le_pow₀ ht1Aux
  have ht2Aux:sumEv s ≤ sumEv s^2 := le_self_pow₀ ht1Aux (by norm_num)
  have hEtaNeLeftNeZeroOfMul:0 ≤ srMem s := by unfold Arithmetic.Reg.srMem; positivity
  have hinv:(sumEv s)⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ ht0Aux (by norm_num)]; linarith
  have hLe_65:srMem s ≤ 1/4 := by
    unfold Arithmetic.Reg.srMem
    calc (sumEv s)⁻¹^2 ≤ (1/2)^2 := pow_le_pow_left₀ (inv_nonneg.2 ht0Aux.le) hinv 2
      _ = 1/4 := by norm_num
  have hupAux:n*(srBMem n a s-srMem s) = erA s a^2/4 := by
    rw [srBMem, hbEq]; unfold Arithmetic.Reg.erA; simp only [inv_pow]; field_simp; ring
  have hga:0 ≤ srBMem n a s-srMem s := by
    rw [srBMem, hbEq]; simp only [add_sub_cancel_left]; positivity
  have torsionPoints_2:erA s a^2 ≤ 1 := by
    unfold Arithmetic.Reg.erA
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hupd:srBMem n a s-srMem s ≤ 1/4 := by
    have:n*(srBMem n a s-srMem s) ≤ 1/4 := by rw [hupAux]; linarith
    nlinarith
  have hn0Aux:(n:ℝ)*srMem s ≤ 1/2 := by
    unfold Arithmetic.Reg.srMem
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP:(4*a+4)*(n+1)+1 = 2*((2*a+2)*(n+1))+1 := by ring
  have hWittVec2:sumEv s*inlEqOne n a s = ((sumEv s)⁻¹^((2*a+2)*(n+1)))^2 := by
    rw [inlEqOne]; unfold Arithmetic.Reg.erA; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => powLeAdd14 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hbEq]; nlinarith
  · rw [hbEq, mvP4, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616*(n:ℝ) ≤ sumEv s^2 by linarith)
      (show (0:ℝ) ≤ sumEv s^(2*a) by positivity)]
  · have hl:sumEv s^((12*a+12)*(n+1)+9) ≤ s.lam :=
      (pow_le_pow_right₀ ht1Aux h.exponent).trans h.ok.2.1
    have he:sumEv s^6 = inlEqOne n a s^3*sumEv s^((12*a+12)*(n+1)+9) := by
      rw [inlEqOne]; unfold Arithmetic.Reg.erA; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [inlEqOne]; unfold Arithmetic.Reg.erA; positivity)
  · rw [hWittVec2, Real.sqrt_sq (by positivity), mvP4, ← pow_mul, ← mul_pow, mul_inv_cancel₀ ht0Aux.ne', one_pow]
  · rw [← hupAux]
    exact mul_le_mul_of_nonneg_left (subBd39 hEtaNeLeftNeZeroOfMul (by linarith) (by linarith)) (by linarith)
  · have h1 := expBd2 (η := srBMem n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := cardLePow (n := n) (s := s) (by linarith)
    have hpos:(0:ℝ) < size n s 0 := by
      have := Sc.leLeftLamLe s n 10 (3*n+51-0); simp only [size]; positivity
    have diffExp := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM:(((10*n+61)*(3*n+51)+1:ℕ):ℝ)*Real.log s.J ≤
        (((10*n+61)*(3*n+51)+1:ℕ):ℝ)*sumEv s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM diffExp
    have aevalEqEvalEval:400*(n:ℝ)*((10*n+61)*(3*n+51)+1) ≤ sumEv s := by
      have := powBd869 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg:(0:ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg:(0:ℝ) ≤ n) n.cast_nonneg]
    calc 400*(n:ℝ)*Real.log (size n s 0:ℝ)
        ≤ 400*n*(((10*n+61)*(3*n+51)+1)*sumEv s) := by
          gcongr; linarith
      _ = 400*n*((10*n+61)*(3*n+51)+1)*sumEv s := by ring
      _ ≤ sumEv s*sumEv s := by gcongr
      _ = sumEv s^2 := by ring
end Arithmetic.E.DnsEstimates
end
end

/- P.M27142 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal lab dExtIff)
open Arithmetic.Reg (srA sumEv srMem erA val5)
namespace Ar98
/-- 将disjointUnionA化为和 -/
theorem disjointEqSum (t:ℝ):(disjointUnionA t:ℝ) = 2+(sum11 t:ℝ)/2 := by
  simp [disjointUnionA]
/-- 用l控制sum11 -/
theorem rkLeNcard {t l:ℝ} (ht:10^6 ≤ t) (hl:t^20 ≤ l):((sum11 t+2:ℕ):ℝ) ≤ l := by
  have h1:(1:ℝ) ≤ t := by linarith
  have hc:(sum11 t:ℝ) < t^7+1 := Nat.ceil_lt_add_one (by positivity)
  have a:t ≤ t^13 := le_self_pow₀ h1 (by norm_num)
  have b:1 ≤ t^7 := one_le_pow₀ h1
  have e:t^20 = t^7*t^13 := by ring
  push_cast
  nlinarith
/-- 环化简，把有限和化为和 -/
theorem ncardEqAdd (H:ℕ) (c:ℝ) :
    ∑ v:Fin (H+2), (2+(ncardCard v:ℝ)*c) = 2*((H:ℝ)+2)+(2+(H:ℝ)/2)*c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, SrAr7.minEqQ]
  simp
  ring
/-- 线性组合得N*(S-N)≤T*B -/
theorem mulBd15 {N S T a L B:ℝ} (hN:0 ≤ N) (hT:0 ≤ T) (ha:0 ≤ a) (hS:S ≤ T*a) (hL:S-N ≤ L)
    (hB:a*L ≤ B) (hB0:0 ≤ B):N*(S-N) ≤ T*B := by
  rcases le_total (S-N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N*(S-N) ≤ (T*a)*L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T*(a*L) := by ring
      _ ≤ T*B := mul_le_mul_of_nonneg_left hB hT
/-- 以乘(2+H/2)的积约束和 -/
theorem addBd380 {H r ν:ℝ} (hH:0 ≤ H) (hr:r ≤ ν+5) :
    2*(H+2)+(2+H/2)*r ≤ (2+H/2)*(ν+14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2+H/2 by positivity)]
/-- 线性组合得(H+2)*R+2*(H+2)≤l^4 -/
theorem cardLeOne {H R l:ℝ} (hk:H+2 ≤ l) (hR:R ≤ l^2) (hR0Aux:0 ≤ R) (hl:3 ≤ l) :
    (H+2)*R+2*(H+2) ≤ l^4 := by
  have a1:(H+2)*R ≤ l*l^2 := mul_le_mul hk hR hR0Aux (by positivity)
  have a2:l ≤ l^3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l^3 by positivity)
  nlinarith
/-- 推出T*(c*(D₁+D₂+l^5))≤J^4 -/
theorem powBd677 {T c l J D₁ D₂:ℝ} (hT0Aux:0 ≤ T) (hT:T ≤ l) (hc0:0 ≤ c) (hc:c ≤ l)
    (hPowBd73:D₁ ≤ J^2/2) (hPowBd75:D₂ ≤ J^2/2) (hl:2 ≤ l) (hPowLeJ_7:l^7 ≤ J):T*(c*(D₁+D₂+l^5)) ≤ J^4 := by
  have hLamEqLeSelfPow_3:l^2 ≤ l^7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJA:2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans hPowLeJ_7
  calc T*(c*(D₁+D₂+l^5)) ≤ T*(c*(J^2+l^5)) := by gcongr; linarith
    _ ≤ l*(l*(J^2+l^5)) := by gcongr
    _ = l^2*J^2+l^7 := by ring
    _ ≤ J*J^2+J := by gcongr; linarith
    _ ≤ J^4 := by
        have e1 := mul_le_mul_of_nonneg_right hJA (show 0 ≤ J*J^2 by positivity)
        have e2:J ≤ J*J^2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have e3A:J^4 = J*(J*J^2) := by ring
        linarith
/-- 推出D≤T*c*(D₁+D₂+σ*L+l^21) -/
theorem topBd4 {D S L F T c l D₁ D₂ σ:ℝ} (hD:D ≤ S+L*F+l^15)
    (hS:S ≤ T*(c*(D₁+D₂+l^5))) (hF:L*F ≤ L*(T*c*σ)) (isPreconnected12:1 ≤ T*c) (hl:2 ≤ l) :
    D ≤ T*c*(D₁+D₂+σ*L+l^21) := by
  have c1:l^5+l^15 ≤ l^21 := TranscendentalEval.powBd35 hl 5 15
  have c2:l^15 ≤ T*c*l^15 := le_mul_of_one_le_left (by positivity) isPreconnected12
  have c3A := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T*c by linarith)
  nlinarith
end Ar98
open Ar98 in
/-- 用inv_anti₀推出SrAr13 -/
theorem logRed:Ar98 := by
  intro logBd oneInf red lines polyMvP2 testA K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ diffExp he₁ he₂ hPowBd73 hPowBd75
  obtain ⟨hT, halAux, hbe, -⟩ := hW.ok
  have ht:10^6 ≤ sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans hT
  have hl:sumEv s^20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans halAux
  have t1:(1:ℝ) ≤ sumEv s := by linarith
  have hOneBd36:10^6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.arSubIff2 s hW.ok
  have hnPAux := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.valPos13 (C₀ := 10) le_rfl) s hW.ok
  have hPowLeJ_7:s.lam^7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.hBeBound; omega)).trans hbe
  have hLamEqLeSelfPow_3:s.lam ≤ s.lam^7 := le_self_pow₀ (by linarith) (by norm_num)
  have hJA:10^6 ≤ s.J := by linarith
  have hk:((sum11 (sumEv s)+2:ℕ):ℝ) ≤ s.lam := rkLeNcard ht hl
  have hk':(sum11 (sumEv s):ℝ)+2 ≤ s.lam := by exact_mod_cast hk
  have hT0Aux:(disjointUnionA (sumEv s):ℝ) = 2+(sum11 (sumEv s):ℝ)/2 := disjointEqSum _
  have hH0:(0:ℝ) ≤ sum11 (sumEv s) := Nat.cast_nonneg _
  have hlo:s.lam/2 ≤ lo (srMem s) s.lam := hw.mulBd2
  have hSc5:lo (srMem s) s.lam ≤ s.lam := hw.lo_le
  have hDisjointUnion:1 ≤ (disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam := by rw [hT0Aux]; nlinarith
  obtain ⟨y, z, R, r, hR, hvAux, hDz, opTgt⟩ := oneInf U hA hW hj hPowBd73 hPowBd75
  choose hf hz spanUniv_33 hy hzy hcyAux using hvAux
  have comap11: ∑ v, d.D (z v) ≤ s.J^4 := hDz.trans (powBd677 (by rw [hT0Aux]; positivity)
    (by rw [hT0Aux]; linarith) (by linarith) hSc5 hPowBd73 hPowBd75 (by linarith) hPowLeJ_7)
  have hred := red z R Q hf hz hA hW.ok hQ hk hR diffExp comap11
  obtain ⟨house8, logHeightLeNum⟩ := TranscendentalEval.isRatOff hA hf hz hQ spanUniv_33
  obtain ⟨_, rfl, hRkE⟩ := Arithmetic.Reg.logBd40 hA 2
  have hk2Aux:((sum11 (sumEv s)+2:ℕ):ℝ) ≤ s.lam^2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := Arithmetic.Reg.iffIffSr.1 hRkE s hW.ok (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hk2Aux hR
  generalize (dExtIff z R hf hz).rHBd (atTopElim (Q, 1)) = h₀ at house8 logHeightLeNum hhf hred
  change d.D h₀ ≤ ∑ v, d.D (z v)+Real.log Q*(radius h₀.negShift*(∑ v, radius (z v).negShift-radius h₀.negShift))+s.lam^15
    at hhf
  push_cast at house8
  have hε0:0 ≤ ε₁+ε₂ := add_nonneg (TranscendentalEval.powNonneg U.leRfl_3 hnPAux) (TranscendentalEval.powNonneg U.lift₂ hnPAux)
  have torsionPoints_2:erA s 5 ≤ 10⁻¹ := by
    have h1:(sumEv s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti:s.tiA 1 ≤ 10⁻¹ := by
    rw [Sc.tiA, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, valuationAlgebraMap_5, hDepGt_3⟩ := (opTgt.depGt hred).jLeRk (by linarith) hnPAux
  have hAddLeFoldl := logBd hW p
  have hLt11:ε₁+ε₂ ≤ 2*(sumEv s)⁻¹^5 := by
    have e5:erA s 5 = (sumEv s)⁻¹^5 := rfl
    linarith
  obtain ⟨hν, hHprod, hprodA⟩ := testA hAddLeFoldl hj hε0 hLt11
  have hLogBd36 := (lines (𝒮 p) hAddLeFoldl hj (U.valE2 p)).2
  have hdefAux := polyMvP2 (r := r) (r₀ := 2) (fun v => A.reduceFil p.1 (y v)) (fun v => A.reduceFil p.1 (z v).negShift) (Q:ℤ)
    hAddLeFoldl hν hLogBd36 hHprod fun v => ⟨(resE2 p.1 (y v)).2.trans (hy v), (valuationAlgebraMap_5 v).trans (by linarith),
      (resE2 p.1 _).1.trans (L2F.valEqZero13 (subEqOne A) _),
      by rw [← AGG.resE]; exact (distBd3 p.1 _ _).trans (hcyAux v)⟩
  have hr:r ≤ sum16 (srMem s) s.lam j+(lo (srMem s) s.lam*(ε₁+ε₂)+5) := by
    have h1:radius (A.reduceFil p.1 (y 0)) ≤ dist (A.reduceFil p.1 (y 0)) ((𝒮 p).evalEqZero2 (U.x p 0))+radius ((𝒮 p).evalEqZero2 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2:radius ((𝒮 p).evalEqZero2 (U.x p 0)) = sum16 (srMem s) s.lam j := (hLogBd36 _).1
    rw [(resE2 p.1 (y 0)).2, hy 0] at h1
    linarith [valuationAlgebraMap_5 0]
  have hS: ∑ v, radius (z v).negShift ≤ 2*((sum11 (sumEv s):ℝ)+2)+(2+(sum11 (sumEv s):ℝ)/2)*r := by
    rw [← ncardEqAdd]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1:radius (z v).negShift ≤ dist (z v).negShift (ncardCard v • y v)+radius (ncardCard v • y v) := dist_triangle _ _ _
    rw [val3, hy v] at h1
    linarith [hcyAux v]
  have hza: ∑ v, dist (A.reduceFil p.1 (z v)) (A.reduceFil p.1 (z v).negShift) ≤ 2*((sum11 (sumEv s):ℝ)+2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (TranscendentalEval.distBd79 p.1 _ _).trans (by rw [dist_self]; linarith [spanUniv_33 v])
  have hD := (TranscendentalEval.distBd79 p.1 h₀ _).trans (add_le_add house8 ((hDepGt_3 fun v => A.reduceFil p.1 (z v).negShift).trans
    (add_le_add hza le_rfl)))
  have hAddBd20:radius (hZImpl p.1 (exMvIdeal _) (fun v => A.reduceFil p.1 (z v).negShift) (Q:ℤ)) ≤
      radius h₀.negShift+dist (A.reduceFil p.1 h₀.negShift) (hZImpl p.1 (exMvIdeal _) (fun v => A.reduceFil p.1 (z v).negShift) (Q:ℤ)) := by
    have h1 := dist_triangle (hZImpl p.1 (exMvIdeal _) (fun v => A.reduceFil p.1 (z v).negShift) (Q:ℤ)) (A.reduceFil p.1 h₀.negShift) 0
    have h2:dist (A.reduceFil p.1 h₀.negShift) 0 = radius h₀.negShift := (resE2 p.1 _).2
    have h3 := dist_comm (hZImpl p.1 (exMvIdeal _) (fun v => A.reduceFil p.1 (z v).negShift) (Q:ℤ)) (A.reduceFil p.1 h₀.negShift)
    show dist _ 0 ≤ _
    linarith
  have hsa: ∑ v, radius (A.reduceFil p.1 (z v).negShift) = ∑ v, radius (z v).negShift :=
    Finset.sum_congr rfl fun v _ => (resE2 p.1 _).2
  rw [hsa] at hdefAux
  have hNlt:sum36 (sumEv s) (srMem s) s.lam (sum16 (srMem s) s.lam j) (lo (srMem s) s.lam*(ε₁+ε₂)+6) (2*2) +
      5*((sum11 (sumEv s):ℝ)+2) =
      sum36 (sumEv s) (srMem s) s.lam (sum16 (srMem s) s.lam j) (lo (srMem s) s.lam*(ε₁+ε₂)+6) 9 := by
    unfold sum36
    ring
  have hdiff: ∑ v, radius (z v).negShift-radius h₀.negShift ≤
      sum36 (sumEv s) (srMem s) s.lam (sum16 (srMem s) s.lam j) (lo (srMem s) s.lam*(ε₁+ε₂)+6) 9 := by
    linarith
  have hT:(0:ℝ) ≤ disjointUnionA (sumEv s) := by rw [hT0Aux]; positivity
  have hLoNonneg_2:0 ≤ lo (srMem s) s.lam := by linarith
  have hX: ∑ v, radius (z v).negShift ≤ disjointUnionA (sumEv s)*(sum16 (srMem s) s.lam j+lo (srMem s) s.lam*(ε₁+ε₂)+14) := by
    rw [hT0Aux]
    have := addBd380 hH0 (show r ≤ sum16 (srMem s) s.lam j+lo (srMem s) s.lam*(ε₁+ε₂)+5 by linarith)
    linarith
  have hWLeD:0 ≤ winMass (srMem s) := by linarith [hw.hLe_7, hw.pos]
  have equationA:(disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam*val5 s =
      disjointUnionA (sumEv s)*((1+3 / √(sumEv s))*lo (srMem s) s.lam^2*winMass (srMem s)) := by
    rw [Arithmetic.Reg.val5]
    ring
  have hfac:radius h₀.negShift*(∑ v, radius (z v).negShift-radius h₀.negShift) ≤ disjointUnionA (sumEv s)*lo (srMem s) s.lam*val5 s := by
    rw [equationA]
    refine mulBd15 dist_nonneg hT (by have := mul_nonneg hLoNonneg_2 hε0; linarith) hX hdiff hprodA (by positivity)
  have hLogLePow_12 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.negShift, logHeightLeNum.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact cardLeOne hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact topBd4 le_rfl hDz hLogLePow_12 hDisjointUnion (by linarith)
  · refine (opTgt.depGt hred).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp:sum11 (sumEv s)+2 ≤ (q.1:ℕ) := by
      have:s.J ≤ s.J^10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((hLamEqLeSelfPow_3.trans hPowLeJ_7).trans (this.trans q.2.1))
    have hc := TranscendentalEval.injGtOnePt (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [DenseD.appIncGt _ hc]
    have h4: ∑ v, dist (A.reduceFil q.1 (z v)) ((𝒮 q).evalEqZero2 (ncardCard v • U.x q v)) ≤
        2*((sum11 (sumEv s):ℝ)+2)+(2+(sum11 (sumEv s):ℝ)/2)*(lo (srMem s) s.lam*(ε₁+ε₂)+5) := by
      rw [← ncardEqAdd]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [DenseD.isoEqEq]
      have d1 := dist_triangle (A.reduceFil q.1 (z v)) (ncardCard v • A.reduceFil q.1 (y v)) (ncardCard v • (𝒮 q).evalEqZero2 (U.x q v))
      rw [RMA.distE] at d1
      have d2:dist (A.reduceFil q.1 (z v)) (ncardCard v • A.reduceFil q.1 (y v)) ≤ 2 := by
        rw [← AGG.resE]
        exact (distBd3 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (ncardCard v))
      linarith
    have h5 := (TranscendentalEval.distBd79 q.1 h₀ _).trans (add_le_add house8 ((h₂ fun v => (𝒮 q).evalEqZero2 (ncardCard v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [hT0Aux]
    have := addBd380 hH0 (le_refl (lo (srMem s) s.lam*(ε₁+ε₂)+5))
    linarith
end Arithmetic.E.WidthExpThry
end
end

/- P.M75567 -/
section
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo
/-- 反证得10^9≤L*u^30 -/
private theorem powBd526 {u L:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hL:1 ≤ 2*L*u^40) :
    10^9 ≤ L*u^30 := by
  by_contra h
  push Not at h
  have small:u^10 ≤ (1/1000)^10 := pow_le_pow_left₀ hu0.le hu 10
  have split:L*u^40 = L*u^30*u^10 := by ring
  have pos:0 < u^10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]
/-- 线性组合得u^4+4*u^7+4*u^11≤u -/
private theorem powLeU {u:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000):u^4+4*u^7+4*u^11 ≤ u := by
  have u1:u ≤ 1 := hu.trans (by norm_num)
  have h3:u^3 ≤ (1/1000)^3 := pow_le_pow_left₀ hu0.le hu 3
  have h6Aux:u^6 ≤ u^3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have h10Aux:u^10 ≤ u^3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum:u^3+4*u^6+4*u^10 ≤ 1 := by linarith
  have split:u^4+4*u^7+4*u^11 = u*(u^3+4*u^6+4*u^10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]
/-- 线性组合得X*(D/(ν-1))≤(1+u)*M -/
private theorem mulLeAdd31 {u M D X ν:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hM:0 ≤ M) (hD0:0 ≤ D)
    (hD:D ≤ (1+u^4)*M) (hSubPos:0 < ν-1) (ratio:X-(ν-1) ≤ 4*u^7*(ν-1)) :
    X*(D/(ν-1)) ≤ (1+u)*M := by
  have h1:X/(ν-1) ≤ 1+4*u^7 := by rw [div_le_iff₀ hSubPos]; linarith
  have h4 := mul_le_mul_of_nonneg_left (powLeU hu0 hu) hM
  calc X*(D/(ν-1)) = D*(X/(ν-1)) := by ring
    _ ≤ D*(1+4*u^7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1+u^4)*M*(1+4*u^7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M+M*(u^4+4*u^7+4*u^11) := by ring
    _ ≤ (1+u)*M := by linarith
/-- 线性组合得X*(4*e)≤u/2*M -/
private theorem mulBd162 {u L M X e:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hL:0 ≤ L) (hX:X ≤ 3*L*u)
    (he0:0 ≤ e) (he:e ≤ 3*L*u^10) (hM:L^2*u^4/2 ≤ M):X*(4*e) ≤ u/2*M := by
  have hSuppEqLeNsmul:u^6 ≤ (1/1000)^6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left hSuppEqLeNsmul (by positivity:0 ≤ L^2*u^5)
  have h0:0 ≤ L^2*u^5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity:0 ≤ u/2)
  calc X*(4*e) ≤ 3*L*u*(4*(3*L*u^10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36*(L^2*u^5*u^6) := by ring
    _ ≤ u/2*(L^2*u^4/2) := by linarith
    _ ≤ u/2*M := h3
/-- 线性组合得X*(K*e^2/ν)≤u/4*M -/
private theorem powLeMul30 {u L M X ν K e:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hValuePos_28:0 < ν)
    (hX:X ≤ 2*ν) (hK0:0 ≤ K) (hK:K*u^14 ≤ 2) (he0:0 ≤ e) (he:e ≤ 3*L*u^10)
    (hM:L^2*u^4/2 ≤ M):X*(K*e^2/ν) ≤ u/4*M := by
  have h1:X/ν ≤ 2 := by rw [div_le_iff₀ hValuePos_28]; linarith
  have h2:e^2 ≤ (3*L*u^10)^2 := pow_le_pow_left₀ he0 he 2
  have h3:K*e^2 ≤ 18*L^2*u^6 :=
    calc K*e^2 ≤ K*(3*L*u^10)^2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9*L^2*u^6*(K*u^14) := by ring
      _ ≤ 9*L^2*u^6*2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18*L^2*u^6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity:0 ≤ u/4)
  have h6Aux := mul_le_mul_of_nonneg_left hu (by positivity:0 ≤ L^2*u^5)
  have h0:0 ≤ L^2*u^5 := by positivity
  calc X*(K*e^2/ν) = X/ν*(K*e^2) := by ring
    _ ≤ 2*(18*L^2*u^6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36*(L^2*u^5*u) := by ring
    _ ≤ u/4*(L^2*u^4/2) := by linarith
    _ ≤ u/4*M := h5
/-- 线性组合得X*(9*(K+2))≤u/4*M -/
private theorem addLeMul25 {u L M X K:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hL:0 ≤ L)
    (hX:X ≤ 3*L*u) (hK0:0 ≤ K) (hK:K*u^14 ≤ 2) (facBd:864 ≤ L*u^18)
    (hM:L^2*u^4/2 ≤ M):X*(9*(K+2)) ≤ u/4*M := by
  have pos:0 < u^14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have hPowEqPowLeOne_5:u^14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity:0 ≤ u/4*u^14)
  have h4:864*(L*u) ≤ L*u^18*(L*u) := mul_le_mul_of_nonneg_right facBd (by positivity)
  calc X*(9*(K+2))*u^14 = 9*X*(K*u^14+2*u^14) := by ring
    _ ≤ 9*(3*L*u)*4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u/4*u^14*(L^2*u^4/2) := by linarith
    _ ≤ u/4*M*u^14 := by linarith
/-- 由pow_add推得powBd613 -/
private theorem powBd613 {u L w ν e K D:ℝ} (hu0:0 < u) (hu:u ≤ 1/1000) (hL:1 ≤ 2*L*u^40)
    (hw:u^4/2 ≤ w) (hD0:0 ≤ D) (hD:D ≤ (1+u^4)*(L^2*w)) (onePoint_30:L*u^2/2 ≤ ν)
    (onePoint_34:ν ≤ 2*L*u) (he0:0 ≤ e) (he:e ≤ 2*L*u^10+6) (hK0:0 ≤ K) (hK:K*u^14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν/5 ∧
      (ν+e+14)*(D/(ν-1)+4*e+K*e^2/ν+9*(K+2)) ≤ (1+3*u)*(L^2*w) := by
  have u1:u ≤ 1 := hu.trans (by norm_num)
  have facBd := powBd526 hu0 hu hL
  have hLNonneg:0 ≤ L := by
    by_contra h
    have:L*u^30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k:ℕ) (hk:k ≤ 30):10^9 ≤ L*u^k :=
    facBd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) hLNonneg)
  have shift (k m:ℕ):L*u^(k+m) ≤ L*u^k*(1/1000)^m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have hSqrtEqMulNonneg_2 := lower 9 (by norm_num)
  have hLowerE := lower 10 (by norm_num)
  have hLower2 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have hMulLeNonnegRight := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 hMulLeNonnegRight s1
  have e3A:e ≤ 3*L*u^10 := by linarith
  have e1:e+14 ≤ ν := by linarith
  have hν:10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0:L^2*u^4/2 ≤ L^2*w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have hPowEqLeTrans_71:0 ≤ L^2*w := le_trans (by positivity) M0
  have matA133:0 ≤ u*(L^2*w) := mul_nonneg hu0.le hPowEqLeTrans_71
  have finitePlaceLeHeight:ν+e+14 ≤ 3*L*u := by linarith
  have ratio:ν+e+14-(ν-1) ≤ 4*u^7*(ν-1) := by
    have h1 := mul_le_mul_of_nonneg_left onePoint_30 (by positivity:(0:ℝ) ≤ 4*u^7)
    have hAddEqProd:u^7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2:4*u^7*(L*u^2/2) = 2*(L*u^9) := by ring
    linarith
  have termA := mulLeAdd31 hu0 hu hPowEqLeTrans_71 hD0 hD (by linarith) ratio
  have termB := mulBd162 hu0 hu hLNonneg finitePlaceLeHeight he0 e3A M0
  have termC := powLeMul30 (ν := ν) (X := ν+e+14) hu0 hu (by linarith) (by linarith) hK0 hK he0 e3A M0
  have termD := addLeMul25 (X := ν+e+14) hu0 hu hLNonneg finitePlaceLeHeight hK0 hK (by linarith) M0
  have split:(ν+e+14)*(D/(ν-1)+4*e+K*e^2/ν+9*(K+2)) =
      (ν+e+14)*(D/(ν-1))+(ν+e+14)*(4*e)+(ν+e+14)*(K*e^2/ν) +
        (ν+e+14)*(9*(K+2)) := by ring
  rw [split]
  linarith
/-- 由inv_div推得mulLeAdd44 -/
private theorem mulLeAdd44 {η:ℝ} (h0:0 < η) (h1:η < 1/4):3*η/4 ≤ winMass η*(1+η/2) ∧ winMass η ≤ η := by
  have a0:0 < 1+η/2 := by linarith
  have b0A:0 < 1-η/4 := by linarith
  have q0:0 < (1+η/2)/(1-η/4) := div_pos a0 b0A
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split:1-(1-η/4)/(1+η/2) = 3*η/4/(1+η/2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2:(1+η/2)/(1-η/4) ≤ 1+η := by rw [div_le_iff₀ b0A]; nlinarith
    unfold winMass
    linarith
/-- 以乘(1+η)的积约束sum22 η l -/
private theorem degLeDeg {η l:ℝ} (h0:0 < η) (h1:η < 1/4) (hl:0 ≤ l) :
    sum22 η l ≤ (1+η)*(lo η l^2*winMass η) := by
  have b0A:0 < 1-η/4 := by linarith
  have hw := (mulLeAdd44 h0 h1).1
  refine le_of_mul_le_mul_right ?_ b0A
  have hLNonneg:0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3:0 ≤ lo η l^2*winMass η*(η/4-η^2/4) := by
    have finsuppStrictBd:0 ≤ winMass η := by nlinarith
    have:0 ≤ η/4-η^2/4 := by nlinarith
    positivity
  calc sum22 η l*(1-η/4) = lo η l^2*(3*η/4) := by unfold sum22 lo hiEnd; ring
    _ ≤ lo η l^2*(winMass η*(1+η/2)) := h2
    _ ≤ (1+η)*(lo η l^2*winMass η)*(1-η/4) := by nlinarith
/-- 用sq_sqrt推出SumH -/
theorem logLtLtLe:SumH := by
  intro p n j t η l ε logBd hj ε0 hMulLeftCancel
  have t0:0 < t := lt_of_lt_of_le (by norm_num) logBd.facBd
  obtain ⟨s, hs⟩: ∃ s, s = √t := ⟨_, rfl⟩
  have s2:s^2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have hLeSqrt:1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [logBd.facBd]
  have s0:0 < s := by linarith
  obtain ⟨u, hu⟩: ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0:0 < u := by rw [hu]; positivity
  have us:u*s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have hMulLeNonnegLeft30:u ≤ 1/1000 := by nlinarith [mul_le_mul_of_nonneg_left hLeSqrt u0.le]
  have hη:η = u^4 := by rw [logBd.width, ← s2, hu]; ring
  have hValuePos_3 := logBd.par.eta_pos
  have hOneBd26 := logBd.par.eta_lt
  have hl:0 ≤ l := by linarith [logBd.par.two_le_l]
  have hLNonneg:0 ≤ lo η l := by unfold lo; nlinarith
  have L2:l/2 ≤ lo η l := by unfold lo; nlinarith
  have existsSubalgebraIsAlgebraic:t^20*u^40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL:1 ≤ 2*lo η l*u^40 := by
    have := mul_le_mul_of_nonneg_right logBd.pow (by positivity:(0:ℝ) ≤ u^40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity:(0:ℝ) ≤ u^40)]
  obtain ⟨hw1, hw2Aux⟩ := mulLeAdd44 hValuePos_3 hOneBd26
  have hw:u^4/2 ≤ winMass η := by rw [← hη]; nlinarith
  have hD := degLeDeg hValuePos_3 hOneBd26 hl
  have e4:1+η = 1+u^4 := by rw [hη]
  rw [e4] at hD
  have hD0:0 ≤ sum22 η l := by
    have e:sum22 η l = lo η l*(l*(3*η/4)) := by unfold sum22 lo hiEnd; ring
    rw [e]
    positivity
  have finsuppStrictBd:0 ≤ winMass η := le_trans (by positivity) hw
  have elimBd2:(j:ℝ)+1 ≤ t := by
    have:((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [logBd.order]
  have existsElimIdentityMapDiv:u^2/2 ≤ √((2*j+1)*winMass η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have:winMass η ≤ (2*j+1)*winMass η := le_mul_of_one_le_left finsuppStrictBd (by linarith)
    nlinarith
  have aevalEqZero_31: √((2*j+1)*winMass η) ≤ 2*u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2:(2*j+1)*winMass η ≤ (2*t)*η :=
      mul_le_mul (by linarith) hw2Aux (by linarith) (by positivity)
    have h3:2*t*η = 2*u^2 := by
      have e:s^2*u^4 = u^2*(u*s)^2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have onePoint_30:lo η l*u^2/2 ≤ sum16 η l j := by
    unfold sum16; nlinarith [mul_le_mul_of_nonneg_left existsElimIdentityMapDiv hLNonneg]
  have onePoint_34:sum16 η l j ≤ 2*lo η l*u := by
    unfold sum16; nlinarith [mul_le_mul_of_nonneg_left aevalEqZero_31 hLNonneg]
  have hε:ε ≤ 2*u^10 := by rw [← s2] at hMulLeftCancel; rw [hu]; convert hMulLeftCancel using 1; ring
  have he:lo η l*ε+6 ≤ 2*lo η l*u^10+6 := by nlinarith [mul_le_mul_of_nonneg_left hε hLNonneg]
  have hK:(sum11 t:ℝ)*u^14 ≤ 2 := by
    have h1:(sum11 t:ℝ) < t^7+1 := Nat.ceil_lt_add_one (by positivity)
    have h2:t^7*u^14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3:u^14 ≤ 1 := pow_le_one₀ u0.le (hMulLeNonnegLeft30.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity:(0:ℝ) ≤ u^14)]
  have key := powBd613 u0 hMulLeNonnegLeft30 hL hw hD0 hD onePoint_30 onePoint_34 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3:3 / √t = 3*u := by rw [← hs, hu]; ring
  have hNe2:0 < sum16 η l j-1 := by linarith [key.1]
  have inlInr_2:0 ≤ sum22 η l/(sum16 η l j-1)+4*(lo η l*ε+6) +
      (sum11 t:ℝ)*(lo η l*ε+6)^2/sum16 η l j+9*((sum11 t:ℝ)+2) := by
    have h1 := div_nonneg hD0 hNe2.le
    have h2:0 ≤ (sum11 t:ℝ)*(lo η l*ε+6)^2/sum16 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4:0 ≤ lo η l*ε := by positivity
    have h5:0 ≤ (sum11 t:ℝ) := by positivity
    linarith
  unfold sum36
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) inlInr_2) key.2.2
end Arithmetic.E.WidthExpThry
end
end

/- P.M92557 -/
section
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv erA val5)
/-- 用(5*(R*x)-4)*u控制和 -/
private theorem logLeMax {R x u e r:ℝ} (hx:1 ≤ x) (hu:0 ≤ u) (he:e ≤ u) (hr:r ≤ R-1):e+r*((5*x-4)*u+4*u) ≤ (5*(R*x)-4)*u := by
  have h₁:r*(5*x*u) ≤ (R-1)*(5*x*u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]
/-- 用(2*(R*x)-1)*L控制和 -/
private theorem exceptionalLeHt {R x L r:ℝ} (hx:1 ≤ x) (hL:0 ≤ L) (hr:r ≤ R-1) :
    L+r*((2*x-1)*L+L) ≤ (2*(R*x)-1)*L := by
  have h₁:r*(2*x*L) ≤ (R-1)*(2*x*L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]
/-- 用对数控制乘2的积 -/
private theorem mulLeLog7 {J Δ:ℝ} (hJA:1 ≤ J) (hΔ:1 ≤ 30*Δ) :
    2*J ≤ 30*Δ*(5/3) ^ ⌊2*Real.log J+3⌋₊ := by
  have diffExp:0 ≤ Real.log J := Real.log_nonneg hJA
  have hN:2*Real.log J+2 ≤ ⌊2*Real.log J+3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2*Real.log J+3)]
  have mulReal:Real.exp (1/2) ≤ 5/3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hpowA:(1:ℝ) ≤ (5/3) ^ ⌊2*Real.log J+3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2*J ≤ Real.exp 1*J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J+1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2*Real.log J+3⌋₊ * (1/2)) := by gcongr; linarith
    _ ≤ (5/3) ^ ⌊2*Real.log J+3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30*Δ*(5/3) ^ ⌊2*Real.log J+3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ
/-- 由le_trans推得lamBd14 -/
private theorem lamBd14 [K:srA] {n:ℕ} [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd ((10:ℕ):ℝ)]
    {s:Sc} (hs:srA.SrLam s):16 ≤ sumEv s ∧ sumEv s ≤ s.lam ∧ 20 ≤ s.logSubIff n 10 ∧ 0 ≤ val5 s ∧
      val5 s ≤ s.lam ∧ s.lam^219+val5 s*(n*(s.logSubIff n 10+1)) ≤ s.lam^256 ∧ (n:ℝ) ≤ s.lam ∧
      s.lam^530 ≤ s.J := by
  have ht := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.evalEqDep 16 (Arithmetic.Reg.xLeSr (by norm_num))) s hs
  obtain ⟨ht2Aux, htlAux, -⟩ := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.lamBd2 s hs
  obtain ⟨hΔ, hAevalNeDiscr, -⟩ := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.lamNonneg s hs
  change 0 ≤ val5 s at σ₀
  change val5 s ≤ s.lam at σ
  have hn := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.evalE9 _ 1 (Arithmetic.Reg.addLeSr3 n 10)
    (Arithmetic.Reg.mvP3 (by intro _ _; omega))) s hs
  have hT := Arithmetic.Reg.addLeSr n
  have hl:2 ≤ s.lam := by linarith
  have hLamEqBy_20:(n:ℝ)*(s.logSubIff n 10+1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at hAevalNeDiscr ⊢
    rw [pow_one]
    have h₀:(0:ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hAevalNeDiscr h₀]
  have h₂:s.lam^2 ≤ s.lam^219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃:2*s.lam^219 ≤ s.lam^256 := by
    calc 2*s.lam^219 ≤ s.lam*s.lam^219 := by gcongr
      _ = s.lam^220 := by ring
      _ ≤ s.lam^256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, htlAux, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.lamBd13 K.hBeBound⟩
  have := mul_le_mul σ hLamEqBy_20 (by positivity) (by linarith)
  nlinarith [sq s.lam]
/-- 由单调性得σ*i*w+h≤J^2/2 -/
private theorem addLePow30 {J lam σ n i w h:ℝ} (hl:2 ≤ lam) (hJA:lam^530 ≤ J)
    (hσ:σ ≤ lam) (hn:n ≤ lam) (hi₀:0 ≤ i) (hi:i ≤ n) (hw₀:0 ≤ w) (hw:w ≤ 2*J)
    (hh:h ≤ lam^257):σ*i*w+h ≤ J^2/2 := by
  have hlam:4*lam^258 ≤ J := by
    calc 4*lam^258 ≤ lam^272*lam^258 := by
          gcongr
          calc (4:ℝ) = 2^2 := by norm_num
            _ ≤ lam^2 := by gcongr
            _ ≤ lam^272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam^530 := by ring
      _ ≤ J := hJA
  have h₁:σ*i*w ≤ lam*lam*(2*J) := by
    gcongr
    linarith
  have h₂:2*lam^2 ≤ lam^258 := by
    calc 2*lam^2 ≤ lam^256*lam^2 := by
          gcongr
          exact (show (2:ℝ) ≤ lam^1 by simpa using hl).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam^258 := by ring
  have h₃:lam^257 ≤ lam^258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄:0 ≤ lam^258 := by positivity
  have hJ1:1 ≤ J := le_trans (by nlinarith) hlam
  nlinarith [mul_le_mul_of_nonneg_left hlam (show 0 ≤ J by linarith)]
set_option maxRecDepth 4096 in
/-- 用div_nonneg推出SrAr9 -/
theorem leastSymNe:Ar76 := by
  intro least symNe K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, htlAux, hΔ, σ₀, σ, hσ, hnl, hJlAux⟩ := lamBd14 (n := n) hs
  have wide:SrTest n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl:2 ≤ s.lam := by linarith
  have hJA:1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) hJlAux
  set L := s.lam^256 with hL
  have hnGe:0 ≤ L := by positivity
  set R := 2*Real.log s.J+4
  have hR1:1 ≤ R := by linarith [Real.log_nonneg hJA]
  set N := ⌊2*Real.log s.J+3⌋₊
  have real33:(N:ℝ) ≤ R-1 := by
    have := Nat.floor_le (show 0 ≤ 2*Real.log s.J+3 by linarith [Real.log_nonneg hJA])
    linarith
  set u := ar22 (sumEv s) with hu
  set v := √(sumEv s) with hvAux
  have hPowEqMap:4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hvv:v*v = sumEv s := Real.mul_self_sqrt (by linarith)
  have hv0Aux:0 < v := by linarith
  have minimalPeriodA:0 ≤ u := by
    rw [hu, ar22, ← hvAux]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) hv0Aux.le
  have hMul103:erA s 5 = v*u := by
    rw [hu, ar22, erA, ← hvAux]
    field_simp
  have hMulEqBy_49:2*erA s 6 ≤ u := by
    have h6Aux:erA s 6 = erA s 5*(v⁻¹*v⁻¹) := by
      rw [erA, erA, ← hvv]
      ring
    have h5:u = erA s 5*v⁻¹ := by rw [hMul103]; field_simp
    have hb:v⁻¹ ≤ 1/4 := by rw [← one_div]; gcongr
    have hb₀:0 ≤ v⁻¹ := by positivity
    have he₀:0 ≤ erA s 5 := by rw [erA]; positivity
    rw [h6Aux, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1-2*v⁻¹ by linarith)]
  have hLam_9:0 ≤ erA s 6 := by rw [erA]; positivity
  have hpowA: ∀ i ≤ n, 5*R^i*u ≤ erA s 5 := fun i hi => by
    rw [hMul103]
    have h₁:R^i ≤ R^n := pow_le_pow_right₀ hR1 hi
    have h₂:5*R^n ≤ v := hR
    nlinarith only [h₁,h₂,minimalPeriodA]
  have carrier15: ∀ i ≤ n, 2*R^i*L ≤ s.lam^257 := fun i hi => by
    have h₁:R^i ≤ R^n := pow_le_pow_right₀ hR1 hi
    have h₂:5*R^n ≤ v := hR
    have h₃:v ≤ sumEv s := by nlinarith only [hvv,hPowEqMap]
    have:2*R^i ≤ s.lam := by linarith
    calc 2*R^i*L ≤ s.lam*L := by gcongr
      _ = s.lam^257 := by rw [hL]; ring
  have mulReal: ∀ (i w h:ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2*s.J → h ≤ s.lam^257 →
      val5 s*i*w+h ≤ s.J^2/2 := fun i w h hi₀ hi hw₀ hw hh =>
    addLePow30 hl hJlAux σ hnl hi₀ hi hw₀ hw hh
  have main: ∀ j ≤ n, ∀ z:ℝ, 10*s.logSubIff n 10 ≤ z → z ≤ 2*s.J →
      Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z ((5*R^j-4)*u) (val5 s*j*z+(2*R^j-1)*L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.ar30 (n := n) (C₀ := 10) hA 2 6) s hs 𝒮 z hz₁ hz₂
      refine Arithmetic.Reg.ar23 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith:(1:ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx:1 ≤ R^j := one_le_pow₀ hR1
      have hj':(j:ℝ)+1 ≤ n := by exact_mod_cast hj
      let P:ℕ → ℝ → ℝ → Prop := fun r _ w => Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j+1)) w
        (2*erA s 6+r*((5*R^j-4)*u+4*u))
        (val5 s*((j:ℝ)+1)*w+L+r*((2*R^j-1)*L+L))
      have hE: ∀ r:ℕ, r ≤ N → 2*erA s 6+r*((5*R^j-4)*u+4*u) ≤ (5*R^(j+1)-4)*u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact logLeMax hx minimalPeriodA (by linarith) ((Nat.cast_le.2 hr).trans real33)
      have hH: ∀ r:ℕ, r ≤ N → L+r*((2*R^j-1)*L+L) ≤ (2*R^(j+1)-1)*L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact exceptionalLeHt hx hnGe ((Nat.cast_le.2 hr).trans real33)
      have base: ∀ (r:ℕ) (w:ℝ), 10*s.logSubIff n 10 ≤ w → w ≤ 30*s.logSubIff n 10 → P r 1 w := fun r w h₁ h₂ => by
        refine Arithmetic.Reg.ar23 (least 𝒮 hA adm hF (j+1) hj w (by linarith) h₂) ?_ ?_
        · have:0 ≤ (r:ℝ)*((5*R^j-4)*u+4*u) :=
            mul_nonneg r.cast_nonneg (by nlinarith only [hx,minimalPeriodA])
          linarith
        · have:0 ≤ (r:ℝ)*((2*R^j-1)*L+L) := mul_nonneg r.cast_nonneg (by nlinarith only [hx,hnGe])
          have:0 ≤ val5 s*((j:ℝ)+1)*w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step: ∀ r < N, ∀ (α w:ℝ), 30*s.logSubIff n 10 ≤ w → w ≤ 2*s.J → 1-r*0 ≤ α → α ≤ 1 →
          P r α (w/2+s.logSubIff n 10) → P (r+1) (α-0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ w by linarith)
        have hr':(r:ℝ) ≤ R-1 := (Nat.cast_le.2 hr.le).trans real33
        have H₂ := ih (by omega) (w-Real.log (expSubIff w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := hpowA (j+1) hj
        have p₀ := hpowA j (by omega)
        have g₁ := carrier15 (j+1) hj
        have g₀ := carrier15 j (by omega)
        have i₀:(5*R^j-4)*u = 5*R^j*u-4*u := by ring
        have i₁:(5*R^(j+1)-4)*u = 5*R^(j+1)*u-4*u := by ring
        have i₂:(2*R^j-1)*L = 2*R^j*L-L := by ring
        have i₃:(2*R^(j+1)-1)*L = 2*R^(j+1)*L-L := by ring
        have hε₂:(5*R^j-4)*u ≤ erA s 5 := by linarith
        have hPowBd73:val5 s*((j:ℝ)+1)*(w/2+s.logSubIff n 10)+L+r*((2*R^j-1)*L+L) ≤
            s.J^2/2 := by
          have := mulReal ((j:ℝ)+1) (w/2+s.logSubIff n 10) (L+r*((2*R^j-1)*L+L)) (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have hPowBd75 := mulReal j (w-Real.log (expSubIff w)) ((2*R^j-1)*L) j.cast_nonneg (by linarith) (by linarith)
          (by linarith) (by linarith)
        have D := symNe (j := j) 𝒮 w (2*erA s 6+r*((5*R^j-4)*u+4*u)) ((5*R^j-4)*u)
          (val5 s*((j:ℝ)+1)*(w/2+s.logSubIff n 10)+L+r*((2*R^j-1)*L+L))
          (val5 s*j*(w-Real.log (expSubIff w))+(2*R^j-1)*L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ hPowBd73 hPowBd75 H H₂
        refine Arithmetic.Reg.ar23 D (le_of_eq (by push_cast; ring)) ?_
        have hscAux := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination hscAux+hσ
      obtain ⟨α, -, -, HP⟩ := TranscendentalEval.mulBd20 (P := P) (Z := 2*s.J) (h := 0) (N := N) (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (mulLeLog7 hJA (by linarith)))
      refine Arithmetic.Reg.ar23 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main
end Arithmetic.E.WidthExpThry
end
end

/- P.M22820 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
/-- 用外延性证函数为单射 -/
private theorem injGtAdd {p:ℕ} (K:Type*) [Ring K] [CharP K p] {k:ℕ} (hk:k ≤ p) :
    Function.Injective fun v:Fin k => ((((v:ℕ):ℤ)+1:ℤ):K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)
/-- 用α*dist y x控制距离 -/
private theorem distBd160 {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {α:ℝ}
    (hα:α ∈ Set.Icc (0:ℝ) 1) (x y:X):dist (toNNRealAux10 α x y) x ≤ α*dist y x := by
  have one:(1-α).toNNReal+α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (toNNRealAux10 α x y) x
        = dist (APF.RMA.box ((1-α).toNNReal • x) (α.toNNReal • y)) (APF.RMA.box ((1-α).toNNReal • x) (α.toNNReal • x)) := by
        rw [add5, one, one_smul, toNNRealAux10]
    _ ≤ dist ((1-α).toNNReal • x) ((1-α).toNNReal • x)+dist (α.toNNReal • y) (α.toNNReal • x) :=
        distBd _ _ _ _
    _ = α*dist y x := by rw [dist_self, zero_add, RMA.distE, Real.coe_toNNReal _ hα.1]
section Tower
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j:ℕ} {t l η:ℝ} (T:TowerConstsAux W n l η) (hj:j < n)
  {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂))
include hj hE
/-- 环化简合并半径与mom1的条件 -/
private theorem shiftEqvEq (hl:0 ≤ lo η l) (σ:ℤ) :
    radius (evNIdl T j E₁ E₂ σ) = sum16 η l j ∧ (evNIdl T j E₁ E₂ σ).mom1 = 0 := by
  have hL := TranscendentalEval.shiftMod hE σ
  have h₂ := (indepIff.1 hE).2.1
  have sq := SrcSrc.powEqMatE (T.eqvReflMat (j+1) hj) (T.eqvReflMat j hj.le).eqv hE σ
  rw [(T.hPowEqMul (j+1) hj E₁ (indepIff.1 hE).1).1, (T.hPowEqMul j hj.le E₂ h₂).1] at sq
  have hsq:radius (APF.RMA.box (T.G (j+1) (isHomMap E₁ E₂ σ)) (T.G j E₂)) = √((2*j+1)*winMass η) := by
    rw [show (2*j+1)*winMass η = ((j+1:ℕ):ℝ)*winMass η+j*winMass η by push_cast; ring, ← sq,
      Real.sqrt_sq (valNN _)]
  have hlab:evNIdl T j E₁ E₂ σ = toNNRealSubm2 η l • (APF.RMA.box (T.G (j+1) (isHomMap E₁ E₂ σ)) (T.G j E₂)) := by
    rw [evNIdl, TranscendentalEval.lab, TranscendentalEval.add35]
  refine ⟨by rw [hlab, val3, toNNRealSubm2, Real.coe_toNNReal _ hl, hsq, sum16], ?_⟩
  rw [hlab, L2F.mul2, L2F.addE, valEqZero92 ((T.eqvReflMat (j+1) hj).isCentered _ hL),
    valEqZero92 ((T.eqvReflMat j hj.le).isCentered _ h₂), add_zero, mul_zero]
/-- 用norm推出SumDist -/
private theorem finsuppMem (logBd:ParTest p n t η l):SumDist W t η l (sum16 η l j) (evNIdl T j E₁ E₂) := by
  have hw := TranscendentalEval.subA logBd.par.eta_pos logBd.par.eta_lt (by linarith [logBd.par.two_le_l])
  have existsToAlgebraIsIntegral:0 < lo η l := by linarith [hw.mulBd2, logBd.par.two_le_l]
  have t1:1 ≤ t := by linarith [logBd.facBd]
  have expLeNorm:(3:ℝ) ≤ l := by
    have:t ≤ t^20 := le_self_pow₀ t1 (by norm_num)
    linarith [logBd.pow, logBd.facBd]
  have k3:3 ≤ ⌈l⌉₊ := by
    have:(3:ℝ) ≤ ⌈l⌉₊ := expLeNorm.trans (Nat.le_ceil l)
    exact_mod_cast this
  have mvPolynomialIff: ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [logBd.par.lp, logBd.par.two_le_l])
  have mvPA:(0:ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨hPar_10, hPar_9⟩ := shiftEqvEq T hj hE existsToAlgebraIsIntegral.le σ
  refine ⟨hPar_10, hPar_9, fun g hg => ?_⟩
  have hα:2*Real.exp (winMass η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one mvPA]
    have:(3:ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast k3
    linarith [hw.expBd4, hw.small]
  obtain ⟨norm, opTgt⟩ := T.toNNRealDist j hj ⌈l⌉₊ (fun v => ((v:ℕ):ℤ)+1) σ 1 E₁ E₂ k3
    (injGtAdd (ZMod p) mvPolynomialIff) hα le_rfl hE
  have h₁: ∀ v:Fin ⌈l⌉₊, (⌈l⌉₊ * radius (evNIdl T j E₁ E₂ (((v:ℕ):ℤ)+1)))^2-radius g^2 ≤
      2 * ⌈l⌉₊ * lo η l*(hiEnd η l-lo η l) := by
    subst hg
    exact norm
  have h₂:dist (((⌈l⌉₊ : ℝ≥0)*toNNRealSubm2 η l)⁻¹ • g)
      (APF.RMA.box (T.ValMvPH j (1-1 / ⌈l⌉₊) (isHomMap E₁ E₂ σ)) (T.ValMvPH j (1 / ⌈l⌉₊) E₂)) ≤ η * √(2*winMass η) / ⌈l⌉₊ := by
    subst hg
    exact opTgt
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(shiftEqvEq T hj hE existsToAlgebraIsIntegral.le _).1] at this
    rw [sum22]
    linarith
  have hL := TranscendentalEval.shiftMod hE σ
  have monic35 := (indepIff.1 hE).2.1
  have det3:(1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one mvPA).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have hIccEqDet:(1-1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [det3.2], by linarith [det3.1]⟩
  have d₁:dist (T.ValMvPH j (1-1 / ⌈l⌉₊) (isHomMap E₁ E₂ σ)) (T.ValMvPH j 1 (isHomMap E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(winMass η) := by
    rw [TranscendentalEval.add35, TranscendentalEval.distEqMul T hj hIccEqDet hL, sub_sub_cancel]
  have step:dist (T.G (j+1) E₂) (T.G j E₂) = √(winMass η) := by
    have := TranscendentalEval.distEqMul T hj (α := 0) ⟨le_rfl, zero_le_one⟩ monic35
    rwa [show T.ValMvPH j 0 E₂ = T.G j E₂ by simp [TowerConstsAux.ValMvPH, toNNRealAux10], sub_zero, one_mul, dist_comm] at this
  have d₂:dist (T.ValMvPH j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(winMass η) :=
    (distBd160 det3 _ _).trans_eq (by rw [step])
  set c:ℝ≥0 := (⌈l⌉₊ : ℝ≥0)*toNNRealSubm2 η l with hc
  have range9:(c:ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, toNNRealSubm2, Real.coe_toNNReal _ existsToAlgebraIsIntegral.le]; rfl
  have c0:c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [range9, NNReal.coe_zero] at this
    exact (mul_pos mvPA existsToAlgebraIsIntegral).ne' this
  have hq:(⌈l⌉₊ : ℝ≥0) • evNIdl T j E₁ E₂ σ = c • (APF.RMA.box (T.ValMvPH j 1 (isHomMap E₁ E₂ σ)) (T.G j E₂)) := by
    rw [evNIdl, TranscendentalEval.lab, smul_smul]
  have signE:dist (c⁻¹ • g) (APF.RMA.box (T.ValMvPH j 1 (isHomMap E₁ E₂ σ)) (T.G j E₂)) ≤
      η * √(2*winMass η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(winMass η)+1 / ⌈l⌉₊ * √(winMass η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add d₁.le d₂)))
  have equivPerm: √(winMass η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith:(0:ℝ) ≤ t)), ← logBd.width]
    exact Real.sqrt_le_sqrt hw.expBd2
  have hEquiv11:0 ≤ √(winMass η) := Real.sqrt_nonneg _
  have r2: √(2*winMass η) = √2 * √(winMass η) := Real.sqrt_mul (by norm_num) _
  have s2: √2 ≤ 2 := by
    rw [show (2:ℝ) = √(2^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs:η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • evNIdl T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (APF.RMA.box (T.ValMvPH j 1 (isHomMap E₁ E₂ σ)) (T.G j E₂))) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c*dist (c⁻¹ • g) (APF.RMA.box (T.ValMvPH j 1 (isHomMap E₁ E₂ σ)) (T.G j E₂)) := RMA.distE _ _ _
    _ ≤ ⌈l⌉₊ * lo η l*(η * √(2*winMass η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(winMass η)+1 / ⌈l⌉₊ * √(winMass η))) := by
        rw [← range9]
        exact mul_le_mul_of_nonneg_left signE c.coe_nonneg
    _ = lo η l*((η * √2+2) * √(winMass η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l*(3*t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) hEquiv11)
          (by linarith [logBd.par.two_le_l])
        nlinarith
    _ = 3*l/t := by ring
end Tower
/-- 构造ParTest所需见证 -/
theorem eval9:PrNeZero := by
  intro p _ _ sm29 n j t η l S E₁ E₂ logBd hj hE
  have evalEqZero_3 := finsuppMem S.T hj hE logBd
  refine ⟨evalEqZero_3, fun σ => ?_⟩
  obtain ⟨hPar_10, hPar_9, evalEqMap⟩ := evalEqZero_3 σ
  refine ⟨by rw [(S.coneIdMatIdEq _).2, hPar_10], by rw [(S.coneIdMatIdEq _).1, hPar_9], fun g hg => ?_⟩
  have mvPolynomialIff: ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [logBd.par.lp, logBd.par.two_le_l])
  obtain ⟨facBd, opTgt⟩ := evalEqMap _ rfl
  rw [hg, ← S.appIncGt (injGtAdd _ mvPolynomialIff), (S.coneIdMatIdEq _).2, ← S.isoEqEq, S.dist8]
  exact ⟨facBd, opTgt⟩
end Arithmetic.E.WidthExpThry
end
end
