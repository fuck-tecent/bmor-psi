import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBias

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
def trimVecL (M : ℕ) (A : List ℕ) : List ℕ :=
  load ((1 <<< M) - 1) fun maskM => A.map fun x => x &&& maskM
private theorem trimVecL_eq (M : ℕ) (A : List ℕ) : trimVecL M A = Cyclo43.CycloToom.trimVec M A := by
  unfold trimVecL Cyclo43.CycloToom.trimVec; rw [load_eq]
def exactDivOddL (M2 sh dOdd inv2M2 x : ℕ) : ℕ :=
  if dOdd = 1 then x >>> sh
  else
    load (x % dOdd) fun rem =>
    load (if rem = 0 then 0 else dOdd - rem) fun need =>
    load ((need * inv2M2) % dOdd) fun k =>
      ((x + (k <<< M2)) / dOdd) >>> sh
theorem exactDivOddL_eq (M2 sh dOdd inv2M2 x : ℕ) :
    exactDivOddL M2 sh dOdd inv2M2 x = Cyclo43.CycloToom.exactDivOdd M2 sh dOdd inv2M2 x := by
  unfold exactDivOddL Cyclo43.CycloToom.exactDivOdd; split_ifs <;> simp only [load_eq]
def evalSignedF (cs : List ℤ) (vs : List ℕ) : Bool × ℕ :=
  loadPair (Cyclo43.CycloToom.dotPN cs vs 0 0) fun pn =>
    if pn.2 ≤ pn.1 then (false, pn.1 - pn.2) else (true, pn.2 - pn.1)
def interpSignedDivF (M2 pow2 mask2 sh dOdd inv2M2 : ℕ) (mat : List (List ℤ))
    (cs : List (Bool × ℕ)) : List ℕ :=
  mat.map fun row =>
    loadPair (Cyclo43.CycloToom.dotSignedProd row cs 0 0) fun pn =>
    load (pn.1 &&& mask2) fun pm => load (pn.2 &&& mask2) fun nm =>
    load (if nm ≤ pm then pm - nm else pow2 + pm - nm) fun val =>
      exactDivOddL M2 sh dOdd inv2M2 val
def cycloMulSMF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A B : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  load (1 <<< M2) fun pow2 =>
  load (pow2 - 1) fun mask2 =>
  load (if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2) fun inv =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedF r A) fun evA =>
    loadBoolNatList (rows.map fun r => evalSignedF r B) fun evB =>
    loadBoolNatList (List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB) fun cs =>
      interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv S.combMat cs
def cycloSqSMF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  load (1 <<< M2) fun pow2 =>
  load (pow2 - 1) fun mask2 =>
  load (if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2) fun inv =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedF r A) fun evA =>
    loadBoolNatList (evA.map fun a => (false, (Nat.pow a.2 2) &&& mask2)) fun cs =>
      interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv S.combMat cs
def towerA2 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 2) a1) fun t => cycloSqSMF S (tierPrec tk 2) t
def towerA3 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 a2 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 3) a1) fun t1 =>
  loadList (trimVecL (tierPrec tk 3) a2) fun t2 =>
    cycloMulSMF S (tierPrec tk 3) t1 t2
def towerA4 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a2 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 4) a2) fun t => cycloSqSMF S (tierPrec tk 4) t
def towerA5 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a2 a3 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 5) a2) fun t2 =>
  loadList (trimVecL (tierPrec tk 5) a3) fun t3 =>
    cycloMulSMF S (tierPrec tk 5) t2 t3
def towerA6 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a3 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 6) a3) fun t => cycloSqSMF S (tierPrec tk 6) t
def towerA7 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a3 a4 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 7) a3) fun t3 =>
  loadList (trimVecL (tierPrec tk 7) a4) fun t4 =>
    cycloMulSMF S (tierPrec tk 7) t3 t4
def buildTower7SMF2 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (A : List ℕ) : Cyclo43.CycloToom.Tower7 :=
  loadList A fun a1 =>
  loadList (towerA2 S tk a1) fun a2 =>
  loadList (towerA3 S tk a1 a2) fun a3 =>
  loadList (towerA4 S tk a2) fun a4 =>
  loadList (towerA5 S tk a2 a3) fun a5 =>
  loadList (towerA6 S tk a3) fun a6 =>
  loadList (towerA7 S tk a3 a4) fun a7 =>
    ⟨a1, a2, a3, a4, a5, a6, a7⟩
def buildTower7FromA14 (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 a2 a3 a4 : List ℕ) :
    Cyclo43.CycloToom.Tower7 :=
  loadList (towerA5 S tk a2 a3) fun a5 =>
  loadList (towerA6 S tk a3) fun a6 =>
  loadList (towerA7 S tk a3 a4) fun a7 =>
    ⟨a1, a2, a3, a4, a5, a6, a7⟩
private theorem buildTower7SMF2_eq {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    (tk : ℕ) {A : List ℕ} (hA : A.length = S.d) (hAlt : ∀ x ∈ A, x < 2 ^ tierPrec tk 1) :
    buildTower7SMF2 S tk A = Cyclo43.CycloToom.buildTower7 S (tierPrec tk) A := by
  have hev : ∀ cs vs, evalSignedF cs vs = Cyclo43.CycloToom.evalSigned cs vs := fun cs vs => by
    unfold evalSignedF Cyclo43.CycloToom.evalSigned; rw [loadPair_eq]
  have hint : ∀ M2 m2 sh dO inv mat cs, interpSignedDivF M2 (1 <<< M2) m2 sh dO inv mat cs =
      Cyclo43.CycloToom.interpSignedDiv M2 m2 sh dO inv mat cs := fun M2 m2 sh dO inv mat cs => by
    unfold interpSignedDivF Cyclo43.CycloToom.interpSignedDiv
    exact List.map_congr_left fun row _ => by simp only [loadPair_eq, load_eq, exactDivOddL_eq]
  have hm : ∀ M X Y, cycloMulSMF S M X Y = Cyclo43.CycloToom.cycloMulSM S M X Y := fun M X Y => by
    unfold cycloMulSMF Cyclo43.CycloToom.cycloMulSM; simp only [load_eq, loadBoolNatList_eq, hev, hint]
  have hsq2 : ∀ n : ℕ, Nat.pow n 2 = n * n := fun n => Nat.pow_two n
  have hs : ∀ M X, cycloSqSMF S M X = Cyclo43.CycloToom.cycloSqSM S M X := fun M X => by
    unfold cycloSqSMF Cyclo43.CycloToom.cycloSqSM; simp only [load_eq, loadBoolNatList_eq, hev, hint, hsq2]
  have ha1 : Cyclo43.CycloToom.trimVec (tierPrec tk 1) A = A := by
    suffices ∀ L : List ℕ, (∀ x ∈ L, x < 2 ^ tierPrec tk 1) → Cyclo43.CycloToom.trimVec (tierPrec tk 1) L = L from this A hAlt
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hL; unfold Cyclo43.CycloToom.trimVec; simp only [List.map_cons, List.cons.injEq]
      exact ⟨by rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hL x (List.mem_cons_self ..))],
             ih fun y hy => hL y (List.mem_cons_of_mem _ hy)⟩
  have hmul : ∀ M X Y, X.length = S.d → Y.length = S.d →
      cycloMulSMF S M X Y = Cyclo43.CycloToom.cycloMul S M X Y := fun M X Y hX hY => by
    rw [hm, Cyclo43.CycloToom.cycloMulSM_eq_cycloMul hv M hX hY]
  have hsq : ∀ M X, X.length = S.d → cycloSqSMF S M X = Cyclo43.CycloToom.cycloSq S M X := fun M X hX => by
    rw [hs, Cyclo43.CycloToom.cycloSqSM_eq_mulSM, Cyclo43.CycloToom.cycloMulSM_eq_cycloMul hv M hX hX,
      ← Cyclo43.CycloToom.cycloSq_eq_mul]
  have hlm : ∀ M X Y, X.length = S.d → Y.length = S.d → (Cyclo43.CycloToom.cycloMul S M X Y).length = S.d :=
    fun M X Y hX hY => (Cyclo43.CycloToom.cycloMul_coord_modEq hv M hX hY).1
  have hls : ∀ M X, X.length = S.d → (Cyclo43.CycloToom.cycloSq S M X).length = S.d := fun M X hX => by
    rw [Cyclo43.CycloToom.cycloSq_eq_mul]; exact hlm M X X hX hX
  have hlt : ∀ M X, X.length = S.d → (Cyclo43.CycloToom.trimVec M X).length = S.d := fun M X hX =>
    (Cyclo43.CycloToom.trimVec_length M X).trans hX
  unfold buildTower7SMF2 towerA2 towerA3 towerA4 towerA5 towerA6 towerA7 Cyclo43.CycloToom.buildTower7
  simp only [loadList_eq, trimVecL_eq, ha1]
  have h2 : cycloSqSMF S (tierPrec tk 2) (Cyclo43.CycloToom.trimVec (tierPrec tk 2) A) =
      Cyclo43.CycloToom.cycloSq S (tierPrec tk 2) (Cyclo43.CycloToom.trimVec (tierPrec tk 2) A) :=
    hsq _ _ (hlt _ _ hA)
  set a2 := Cyclo43.CycloToom.cycloSq S (tierPrec tk 2) (Cyclo43.CycloToom.trimVec (tierPrec tk 2) A)
  have la2 : a2.length = S.d := hls _ _ (hlt _ _ hA)
  have h3 : cycloMulSMF S (tierPrec tk 3) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) A) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) a2) =
      Cyclo43.CycloToom.cycloMul S (tierPrec tk 3) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) A) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) a2) :=
    hmul _ _ _ (hlt _ _ hA) (hlt _ _ la2)
  set a3 := Cyclo43.CycloToom.cycloMul S (tierPrec tk 3) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) A) (Cyclo43.CycloToom.trimVec (tierPrec tk 3) a2)
  have la3 : a3.length = S.d := hlm _ _ _ (hlt _ _ hA) (hlt _ _ la2)
  have h4 : cycloSqSMF S (tierPrec tk 4) (Cyclo43.CycloToom.trimVec (tierPrec tk 4) a2) =
      Cyclo43.CycloToom.cycloSq S (tierPrec tk 4) (Cyclo43.CycloToom.trimVec (tierPrec tk 4) a2) :=
    hsq _ _ (hlt _ _ la2)
  set a4 := Cyclo43.CycloToom.cycloSq S (tierPrec tk 4) (Cyclo43.CycloToom.trimVec (tierPrec tk 4) a2)
  have la4 : a4.length = S.d := hls _ _ (hlt _ _ la2)
  have h5 : cycloMulSMF S (tierPrec tk 5) (Cyclo43.CycloToom.trimVec (tierPrec tk 5) a2) (Cyclo43.CycloToom.trimVec (tierPrec tk 5) a3) =
      Cyclo43.CycloToom.cycloMul S (tierPrec tk 5) (Cyclo43.CycloToom.trimVec (tierPrec tk 5) a2) (Cyclo43.CycloToom.trimVec (tierPrec tk 5) a3) :=
    hmul _ _ _ (hlt _ _ la2) (hlt _ _ la3)
  have h6 : cycloSqSMF S (tierPrec tk 6) (Cyclo43.CycloToom.trimVec (tierPrec tk 6) a3) =
      Cyclo43.CycloToom.cycloSq S (tierPrec tk 6) (Cyclo43.CycloToom.trimVec (tierPrec tk 6) a3) :=
    hsq _ _ (hlt _ _ la3)
  have h7 : cycloMulSMF S (tierPrec tk 7) (Cyclo43.CycloToom.trimVec (tierPrec tk 7) a3) (Cyclo43.CycloToom.trimVec (tierPrec tk 7) a4) =
      Cyclo43.CycloToom.cycloMul S (tierPrec tk 7) (Cyclo43.CycloToom.trimVec (tierPrec tk 7) a3) (Cyclo43.CycloToom.trimVec (tierPrec tk 7) a4) :=
    hmul _ _ _ (hlt _ _ la3) (hlt _ _ la4)
  rw [h2, h3, h4, h5, h6, h7]
def homCheck (S : Cyclo43.CycloToom.CycloSpec) (f L : ℕ) (ind : ℕ → ℕ) : Bool :=
  let cop := copRes f
  decide (0 < S.d ∧ S.phiCoeffs.length = S.d ∧ 0 < L ∧
    Cyclo43.CycloToom.redCol S.d S.phiCoeffs L = Cyclo43.CycloToom.basisVec S.d) &&
  cop.all (fun c => decide (ind c < L)) &&
  cop.all (fun c1 => cop.all (fun c2 => decide (ind ((c1 * c2) % f) = (ind c1 + ind c2) % L))) &&
  (List.range L).all (fun e => (Cyclo43.CycloToom.redCol S.d S.phiCoeffs e).all (fun v => decide (-1 ≤ v ∧ v ≤ 1)))
def accumPosNegL (r : ℕ) : List (ℕ × List ℤ) → ℕ → ℕ → ℕ × ℕ
  | [], a, b => (a, b)
  | rc :: rest, a, b =>
    let v := rc.2.getD r 0
    if v = 1 then load (a + rc.1) fun a' => accumPosNegL r rest a' b
    else if v = -1 then load (b + rc.1) fun b' => accumPosNegL r rest a b'
    else accumPosNegL r rest a b
def buildOrbitInput (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) : List ℕ :=
  let n1 := tierN1 tk; let w := tierW tk; let rowW := bw * n1
  let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
  let cops := copRes f
  let cols := cops.map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  let biasC := 1 <<< 15
  load Hword fun hw =>
  load ((1 <<< rowW) - 1) fun rowMask =>
  load (1 <<< tierPrec tk 1) fun mod1 =>
  load ((1 <<< (w * n1)) - 1) fun fullMask =>
  load (repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
  load (repeatBits w2 nHalf biasC) fun bHalf =>
  load (repeatBits w n1 biasC) fun biasW =>
  loadPairList (mkSpreadMasksL 17 w2 (2 * w)) fun sm =>
  loadList ((List.range cops.length).map fun j => (hw >>> (rowW * j)) &&& rowMask) fun rws =>
  loadList (rws.map fun rw => rw &&& mEv) fun evs =>
  loadList (rws.map fun rw => (rw >>> bw) &&& mEv) fun ods =>
    (List.range S.d).map fun r =>
      loadPair (accumPosNegL r (evs.zip cols) 0 0) fun accE =>
      loadPair (accumPosNegL r (ods.zip cols) 0 0) fun accO =>
      load (bHalf + accE.1 - accE.2) fun uE =>
      load (bHalf + accO.1 - accO.2) fun uO =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uE) fun sE =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uO) fun sO =>
      load ((sE + (sO <<< w)) &&& fullMask) fun sFull =>
        (sFull + mod1 - biasW) &&& (mod1 - 1)
def fastWithV2 : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, m) :: rest, x =>
    load (fastWithV2 rest x) fun hi =>
    load (((x >>> w) &&& m) <<< w) fun u => 2 * hi + u
theorem fastWithV2_eq : ∀ ms x, fastWithV2 ms x = fastWith ms x
  | [], _ => rfl
  | (_, _) :: rest, x => by
    unfold fastWithV2 fastWith
    simp only [load_eq, fastWithV2_eq rest x]
def combineSWithV2 (st cc o128 : ℕ) (fm : List (ℕ × ℕ)) (low Y C : ℕ) : ℕ :=
  load low fun low => load Y fun Y => load C fun C =>
  load (Y + st * fastWithV2 fm C) fun yc => low * o128 + (prefixWF 128 cc yc <<< 128)
theorem combineSWithV2_eq (st cc o128 : ℕ) (fm : List (ℕ × ℕ)) (low Y C : ℕ) :
    combineSWithV2 st cc o128 fm low Y C = combineSWith st cc o128 fm low Y C := by
  unfold combineSWithV2 combineSWith; simp only [load_eq, fastWithV2_eq]
def momentPipeFastV2With (tk w nc mLow meo o128 mask128cc : ℕ) (sm fm : List (ℕ × ℕ))
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let Q := tierJ0 tk + 1; let o := tierO tk
  load ((1 <<< w) - 1) fun maskW =>
  loadPair (lowSums4With w mLow (Q - 1 - 1 * o) x1) fun ls1 =>
  loadPair (lowSums4With w mLow (Q - 3 - 3 * o) x3) fun ls3 =>
  loadPair (lowSums4With w mLow (Q - 5 - 5 * o) x5) fun ls5 =>
  loadPair (lowSums4With w mLow (Q - 7 - 7 * o) x7) fun ls7 =>
  loadPair (lowSums4With w mLow (Q - 2 - 2 * o) x2) fun ls2 =>
  loadPair (lowSums4With w mLow (Q - 4 - 4 * o) x4) fun ls4 =>
  loadPair (lowSums4With w mLow (Q - 6 - 6 * o) x6) fun ls6 =>
  load (420 * (1 * o * ls1.1 + ls1.2) + 140 * (3 * o * ls3.1 + ls3.2) +
         84 * (5 * o * ls5.1 + ls5.2) +  60 * (7 * o * ls7.1 + ls7.2)) fun lowPL =>
  load (210 * ((2 * o + 2) * ls2.1 + ls2.2 + lowTailGo w maskW (2 * o) (Q - 2 - 2 * o) 2 x2 2 0) +
        105 * ((4 * o + 4) * ls4.1 + ls4.2 + lowTailGo w maskW (4 * o) (Q - 4 - 4 * o) 4 x4 4 0) +
         70 * ((6 * o + 6) * ls6.1 + ls6.2 + lowTailGo w maskW (6 * o) (Q - 6 - 6 * o) 6 x6 6 0)) fun lowNL =>
  load (420 * ((1 * o + 1) * ls1.1 + ls1.2 + lowTailGo w maskW (1 * o) (Q - 1 - 1 * o) 1 x1 1 0) +
        140 * ((3 * o + 3) * ls3.1 + ls3.2 + lowTailGo w maskW (3 * o) (Q - 3 - 3 * o) 3 x3 3 0) +
         84 * ((5 * o + 5) * ls5.1 + ls5.2 + lowTailGo w maskW (5 * o) (Q - 5 - 5 * o) 5 x5 5 0) +
         60 * ((7 * o + 7) * ls7.1 + ls7.2 + lowTailGo w maskW (7 * o) (Q - 7 - 7 * o) 7 x7 7 0)) fun lowPH =>
  load (210 * (2 * o * ls2.1 + ls2.2) + 105 * (4 * o * ls4.1 + ls4.2) +
         70 * (6 * o * ls6.1 + ls6.2)) fun lowNH =>
  if st = 1 then
    let sp1 (k : ℕ) (x : ℕ) : ℕ :=
      load (streamLenF w (cc + k) (Q - k - k * o) 0 x) fun z =>
        spreadTreeL 14 w 128 sm nc nc z
    load (sp1 1 x1) fun cw1 => load (cw1 &&& mask128cc) fun lo1 => load (cw1 >>> 128) fun hi1 =>
    load (sp1 3 x3) fun cw3 => load (cw3 &&& mask128cc) fun lo3 => load (cw3 >>> 384) fun hi3 =>
    load (sp1 5 x5) fun cw5 => load (cw5 &&& mask128cc) fun lo5 => load (cw5 >>> 640) fun hi5 =>
    load (sp1 7 x7) fun cw7 => load (cw7 &&& mask128cc) fun lo7 => load (cw7 >>> 896) fun hi7 =>
    load (420 * lo1 + 140 * lo3 + 84 * lo5 + 60 * lo7) fun cPL =>
    load (combineSWithV2 1 cc o128 fm lowPL ((Q - 7) * cPL + (2520 * lo1 + 560 * lo3 + 168 * lo5)) cPL) fun pL =>
    load (420 * hi1 + 140 * hi3 + 84 * hi5 + 60 * hi7) fun cPH =>
    load (combineSWithV2 1 cc o128 fm lowPH (Q * cPH + 420 * (hi1 + hi3 + hi5 + hi7)) cPH) fun pH =>
    load (sp1 2 x2) fun cw2 => load (cw2 &&& mask128cc) fun lo2 => load (cw2 >>> 256) fun hi2 =>
    load (sp1 4 x4) fun cw4 => load (cw4 &&& mask128cc) fun lo4 => load (cw4 >>> 512) fun hi4 =>
    load (sp1 6 x6) fun cw6 => load (cw6 &&& mask128cc) fun lo6 => load (cw6 >>> 768) fun hi6 =>
    load (210 * hi2 + 105 * hi4 + 70 * hi6) fun cNL =>
    load (combineSWithV2 1 cc o128 fm lowNL (Q * cNL + 420 * (hi2 + hi4 + hi6)) cNL) fun nL =>
    load (210 * lo2 + 105 * lo4 + 70 * lo6) fun cNH =>
    load (combineSWithV2 1 cc o128 fm lowNH ((Q - 6) * cNH + (840 * lo2 + 210 * lo4)) cNH) fun nH =>
      (pL, nL, pH, nH)
  else
    loadPair (pairStream2 w cc meo (Q - 1) (1 * o) x1) fun s1 =>
    loadPair (pairStream2 w cc meo (Q - 3) (3 * o) x3) fun s3 =>
    loadPair (pairStream2 w cc meo (Q - 5) (5 * o) x5) fun s5 =>
    loadPair (pairStream2 w cc meo (Q - 7) (7 * o) x7) fun s7 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1)) fun cPL =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (2520 * s1.1 + 560 * s3.1 + 168 * s5.1 + 420 * s1.2 + 140 * s3.2 + 84 * s5.2 + 60 * s7.2)) fun rPL =>
    load (combineSWithV2 2 cc o128 fm lowPL ((Q - 7) * cPL + rPL) cPL) fun pL =>
    loadPair (pairStream2 w cc meo Q (2 * o) x2) fun t2 =>
    loadPair (pairStream2 w cc meo Q (4 * o) x4) fun t4 =>
    loadPair (pairStream2 w cc meo Q (6 * o) x6) fun t6 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (210 * t2.1 + 105 * t4.1 + 70 * t6.1)) fun cNL =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * (t2.1 + t4.1 + t6.1) + 210 * t2.2 + 105 * t4.2 + 70 * t6.2)) fun rNL =>
    load (combineSWithV2 2 cc o128 fm lowNL (Q * cNL + rNL) cNL) fun nL =>
    loadPair (pairStream2 w cc meo Q (1 * o) x1) fun h1 =>
    loadPair (pairStream2 w cc meo Q (3 * o) x3) fun h3 =>
    loadPair (pairStream2 w cc meo Q (5 * o) x5) fun h5 =>
    loadPair (pairStream2 w cc meo Q (7 * o) x7) fun h7 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * h1.1 + 140 * h3.1 + 84 * h5.1 + 60 * h7.1)) fun cPH =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * (h1.1 + h3.1 + h5.1 + h7.1) + 420 * h1.2 + 140 * h3.2 + 84 * h5.2 + 60 * h7.2)) fun rPH =>
    load (combineSWithV2 2 cc o128 fm lowPH (Q * cPH + rPH) cPH) fun pH =>
    loadPair (pairStream2 w cc meo (Q - 2) (2 * o) x2) fun u2 =>
    loadPair (pairStream2 w cc meo (Q - 4) (4 * o) x4) fun u4 =>
    loadPair (pairStream2 w cc meo (Q - 6) (6 * o) x6) fun u6 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (210 * u2.1 + 105 * u4.1 + 70 * u6.1)) fun cNH =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (840 * u2.1 + 210 * u4.1 + 210 * u2.2 + 105 * u4.2 + 70 * u6.2)) fun rNH =>
    load (combineSWithV2 2 cc o128 fm lowNH ((Q - 6) * cNH + rNH) cNH) fun nH =>
      (pL, nL, pH, nH)
theorem packed_shr_k {w k n : ℕ} (g : ℕ → ℕ) (hfit : Fits w (k + n) g) :
    packed w (k + n) g >>> (w * k) = packed w n (fun b => g (k + b)) := by
  unfold packed
  rw [Cyclo43.Words.split (2 ^ w) k n g, Nat.shiftRight_eq_div_pow, pow_mul,
    Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos w) k)]
  have hlo : word (2 ^ w) k g < (2 ^ w) ^ k :=
    word_bound (2 ^ w) k g (Nat.two_pow_pos w) (fun i hi => hfit i (by omega))
  rw [Nat.div_eq_of_lt hlo, Nat.zero_add]
private theorem alg_pL (Q a1 a3 a5 a7 : ℕ) (hQ : 7 ≤ Q) :
    (Q - 7) * (420 * a1 + 140 * a3 + 84 * a5 + 60 * a7) + (2520 * a1 + 560 * a3 + 168 * a5) =
      420 * ((Q - 1 + 0) * a1) + 140 * ((Q - 3 + 0) * a3) + 84 * ((Q - 5 + 0) * a5) + 60 * ((Q - 7 + 0) * a7) := by
  rw [show Q - 1 + 0 = (Q - 7) + 6 by omega, show Q - 3 + 0 = (Q - 7) + 4 by omega,
    show Q - 5 + 0 = (Q - 7) + 2 by omega, show Q - 7 + 0 = Q - 7 by omega]; ring
private theorem alg_nL (Q a2 a4 a6 : ℕ) :
    Q * (210 * a2 + 105 * a4 + 70 * a6) + 420 * (a2 + a4 + a6) =
      210 * ((Q + 2) * a2) + 105 * ((Q + 4) * a4) + 70 * ((Q + 6) * a6) := by ring
private theorem alg_pH (Q a1 a3 a5 a7 : ℕ) :
    Q * (420 * a1 + 140 * a3 + 84 * a5 + 60 * a7) + 420 * (a1 + a3 + a5 + a7) =
      420 * ((Q + 1) * a1) + 140 * ((Q + 3) * a3) + 84 * ((Q + 5) * a5) + 60 * ((Q + 7) * a7) := by ring
private theorem alg_nH (Q a2 a4 a6 : ℕ) (hQ : 6 ≤ Q) :
    (Q - 6) * (210 * a2 + 105 * a4 + 70 * a6) + (840 * a2 + 210 * a4) =
      210 * ((Q - 2 + 0) * a2) + 105 * ((Q - 4 + 0) * a4) + 70 * ((Q - 6 + 0) * a6) := by
  rw [show Q - 2 + 0 = (Q - 6) + 4 by omega, show Q - 4 + 0 = (Q - 6) + 2 by omega,
    show Q - 6 + 0 = Q - 6 by omega]; ring
theorem momentPipeFastV2With_eq {tk w : ℕ} (htk : tk < 4) (hw : 17 ≤ w) (hw2 : 2 * w < 128)
    (mLow meo o128 : ℕ) (fm : List (ℕ × ℕ)) (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let cc := tierCC tk; let sw := if tierStride tk = 1 then w else 2 * w
    let nc14 := (cc + 16383) / 16384
    momentPipeFastV2With tk w nc14 mLow meo o128 ((1 <<< (128 * cc)) - 1) (mkSpreadMasksL 14 sw 128) fm
      x1 x2 x3 x4 x5 x6 x7 =
    momentPipeFastWith tk w nc14 mLow meo o128 (mkSpreadMasksL 14 sw 128) fm
      x1 x2 x3 x4 x5 x6 x7 := by
  intro cc sw nc14
  unfold momentPipeFastV2With momentPipeFastWith
  dsimp only
  simp only [load_eq, loadPair_eq, combineSWithV2_eq]
  by_cases hst : tierStride tk = 1
  · have htk3 : tk = 3 := by interval_cases tk <;> simp_all [tierStride]
    subst htk3
    have hsw : sw = w := by simp [sw, tierStride]
    rw [ite_eq_left hst, ite_eq_left hst, hsw, mkSpreadMasksL_eq]
    have hnc7 : ∀ k, k ≤ 7 → tierCC 3 + k ≤ 2 ^ 14 * nc14 := fun k hk => by
      have : tierCC 3 + 7 ≤ 2 ^ 14 * nc14 := by decide
      omega
    have hQ : 7 ≤ tierJ0 3 + 1 := by decide
    have hko : ∀ k, 1 ≤ k → k ≤ 7 → k * tierO 3 ≤ tierJ0 3 + 1 - k := fun k hk1 hk7 => by
      have : 7 * tierO 3 ≤ tierJ0 3 + 1 - 7 := by decide
      have := Nat.mul_le_mul_right (tierO 3) hk7; omega
    have hsp_lo : ∀ k x, 1 ≤ k → k ≤ 7 →
        spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (tierCC 3 + k) (tierJ0 3 + 1 - k - k * tierO 3) 0 x) &&&
          ((1 <<< (128 * tierCC 3)) - 1) =
        spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14
          (streamLenF w (tierCC 3) (tierJ0 3 + 1 - k - k * tierO 3) (k * tierO 3 - (tierJ0 3 + 1 - k)) x) := fun k x hk1 hk7 => by
      have hz0 : k * tierO 3 - (tierJ0 3 + 1 - k) = 0 := Nat.sub_eq_zero_of_le (hko k hk1 hk7)
      rw [hz0]
      have hsl : ∀ m, streamLenF w m (tierJ0 3 + 1 - k - k * tierO 3) 0 x =
          packed w m (zl w (tierJ0 3 + 1 - k - k * tierO 3) 0 x) := fun m => by
        unfold streamLenF; rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
        exact streamLen_eq (by omega) m _ _ x
      have hfit128 : ∀ m, Fits 128 m (zl w (tierJ0 3 + 1 - k - k * tierO 3) 0 x) := fun m b _ =>
        (zl_lt w _ _ x b).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [hsl (tierCC 3 + k), hsl (tierCC 3),
        spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC 3 + k) _ le_rfl (hnc7 k hk7) (fun _ _ => zl_lt w _ _ x _),
        spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC 3) _ le_rfl (hnc7 0 (by decide)) (fun _ _ => zl_lt w _ _ x _)]
      exact packed_and_pref (by decide) (Nat.le_add_right _ _) _ (hfit128 (tierCC 3 + k))
    have hsp_hi : ∀ k x, 1 ≤ k → k ≤ 7 →
        spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (tierCC 3 + k) (tierJ0 3 + 1 - k - k * tierO 3) 0 x) >>>
          (128 * k) =
        spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14
          (streamLenF w (tierCC 3) (tierJ0 3 + 1 - k * tierO 3) (k * tierO 3 - (tierJ0 3 + 1)) x) := fun k x hk1 hk7 => by
      have hz0 : k * tierO 3 - (tierJ0 3 + 1) = 0 := Nat.sub_eq_zero_of_le ((hko k hk1 hk7).trans (by omega))
      rw [hz0]
      have hsl : ∀ m off, streamLenF w m off 0 x = packed w m (zl w off 0 x) := fun m off => by
        unfold streamLenF; rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
        exact streamLen_eq (by omega) m _ _ x
      have hfit128 : Fits 128 (k + tierCC 3) (zl w (tierJ0 3 + 1 - k - k * tierO 3) 0 x) := fun b _ =>
        (zl_lt w _ _ x b).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [hsl (tierCC 3 + k), hsl (tierCC 3),
        spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC 3 + k) _ le_rfl (hnc7 k hk7) (fun _ _ => zl_lt w _ _ x _),
        spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC 3) _ le_rfl (hnc7 0 (by decide)) (fun _ _ => zl_lt w _ _ x _),
        Nat.add_comm (tierCC 3) k, packed_shr_k _ hfit128]
      refine pack_congr 128 (tierCC 3) fun b _ => ?_
      unfold zl
      have hko' := hko k hk1 hk7
      have hsub : k + b + (tierJ0 3 + 1 - k - k * tierO 3) = b + (tierJ0 3 + 1 - k * tierO 3) := by omega
      simp [hsub]
    dsimp only [cc]
    simp only [comb4SWith, comb3SWith]
    have h1l := hsp_lo 1 x1 (by decide) (by decide); have h1h := hsp_hi 1 x1 (by decide) (by decide)
    have h3l := hsp_lo 3 x3 (by decide) (by decide); have h3h := hsp_hi 3 x3 (by decide) (by decide)
    have h5l := hsp_lo 5 x5 (by decide) (by decide); have h5h := hsp_hi 5 x5 (by decide) (by decide)
    have h7l := hsp_lo 7 x7 (by decide) (by decide); have h7h := hsp_hi 7 x7 (by decide) (by decide)
    have h2l := hsp_lo 2 x2 (by decide) (by decide); have h2h := hsp_hi 2 x2 (by decide) (by decide)
    have h4l := hsp_lo 4 x4 (by decide) (by decide); have h4h := hsp_hi 4 x4 (by decide) (by decide)
    have h6l := hsp_lo 6 x6 (by decide) (by decide); have h6h := hsp_hi 6 x6 (by decide) (by decide)
    simp only [Nat.reduceMul] at h1h h3h h5h h7h h2h h4h h6h
    rw [h1l, h1h, h3l, h3h, h5l, h5h, h7l, h7h, h2l, h2h, h4l, h4h, h6l, h6h]
    rw [alg_pL _ _ _ _ _ hQ, alg_nL, alg_pH, alg_nH _ _ _ _ (by omega)]
  · rw [ite_eq_right hst, ite_eq_right hst]
def computeQuadsFromTower (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (tw : Cyclo43.CycloToom.Tower7) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  let w := tierW tk; let b := 1 <<< (w - 1); let cc := tierCC tk; let nc := (cc + 16383) / 16384
  let sw := if tierStride tk = 1 then w else 2 * w
  loadTower7 tw fun tw =>
  load ((1 <<< tierPrec tk 1) - 1) fun m1 => load ((1 <<< tierPrec tk 2) - 1) fun m2 =>
  load ((1 <<< tierPrec tk 3) - 1) fun m3 => load ((1 <<< tierPrec tk 4) - 1) fun m4 =>
  load ((1 <<< tierPrec tk 5) - 1) fun m5 => load ((1 <<< tierPrec tk 6) - 1) fun m6 =>
  load ((1 <<< tierPrec tk 7) - 1) fun m7 =>
  load (repeatBits w (tierLenK tk 1) b) fun bs1 =>
  load (bs1 &&& m2) fun bs2 => load (bs1 &&& m3) fun bs3 =>
  load (bs1 &&& m4) fun bs4 => load (bs1 &&& m5) fun bs5 =>
  load (bs1 &&& m6) fun bs6 => load (bs1 &&& m7) fun bs7 =>
  load (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBits (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBits 128 (cc + 1) 1) fun o128 =>
  load ((1 <<< (128 * cc)) - 1) fun mask128cc =>
  loadPairList (mkSpreadMasksL 14 sw 128) fun sm =>
  loadPairList (mkFastMasksL (tierD tk) 128) fun fm =>
    (List.range S.d).map fun r =>
      load ((tw.p1.getD r 0 + bs1) &&& m1) fun x1 =>
      load ((tw.p2.getD r 0 + bs2) &&& m2) fun x2 =>
      load ((tw.p3.getD r 0 + bs3) &&& m3) fun x3 =>
      load ((tw.p4.getD r 0 + bs4) &&& m4) fun x4 =>
      load ((tw.p5.getD r 0 + bs5) &&& m5) fun x5 =>
      load ((tw.p6.getD r 0 + bs6) &&& m6) fun x6 =>
      load ((tw.p7.getD r 0 + bs7) &&& m7) fun x7 =>
        momentPipeFastV2With tk w nc mLow meo o128 mask128cc sm fm x1 x2 x3 x4 x5 x6 x7
def computeOrbitQuads (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  loadList (buildOrbitInput tk f bw Hword S ind) fun A =>
  loadTower7 (buildTower7SMF2 S tk A) fun tw =>
    computeQuadsFromTower tk S tw
private theorem bs_prefix_eq {tk k : ℕ} (htk : tk < 4) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    repeatBits (tierW tk) (tierLenK tk 1) (1 <<< (tierW tk - 1)) &&& ((1 <<< tierPrec tk k) - 1) =
      repeatBitsBin 24 (tierW tk) (tierLenK tk k) (1 <<< (tierW tk - 1)) := by
  have hw : 0 < tierW tk := by interval_cases tk <;> decide
  have hb_lt : 1 <<< (tierW tk - 1) < 2 ^ tierW tk := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by interval_cases tk <;> decide)
  have hle : tierLenK tk k ≤ tierLenK tk 1 := by interval_cases tk <;> interval_cases k <;> decide
  have hL24 : tierLenK tk k < 2 ^ 24 := by interval_cases tk <;> interval_cases k <;> decide
  rw [repeatBits_packed hw, repeatBitsBin_eq 24 (tierW tk) _ _ hw hb_lt hL24]
  exact packed_and_pref_l hw hle _ (fun _ _ => hb_lt)
private theorem copRes_sumZ (f : ℕ) (g : ℕ → ℤ) :
    ((copRes f).map g).sum = ∑ c ∈ (range f).filter (fun c => c.Coprime f), g c := by
  have hnd : (copRes f).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnd]; congr 1; ext c; simp [copRes]
private theorem foldl_pm_eq (r : ℕ) :
    ∀ (ps : List (ℕ × List ℤ)) (a b : ℕ),
      accumPosNegL r ps a b =
      (a + (ps.map fun rc => if rc.2.getD r 0 = 1 then rc.1 else 0).sum,
       b + (ps.map fun rc => if rc.2.getD r 0 = -1 then rc.1 else 0).sum)
  | [], a, b => by simp [accumPosNegL]
  | rc :: rest, a, b => by
    unfold accumPosNegL; simp only [List.map_cons, List.sum_cons]
    by_cases h1 : rc.2.getD r 0 = 1
    · rw [ite_eq_left h1, load_eq, foldl_pm_eq r rest]
      have hne : rc.2.getD r 0 ≠ -1 := by omega
      simp only [h1, hne, show ¬ ((1 : ℤ) = -1) by decide, ite_true, ite_false]; exact Prod.ext (by omega) (by omega)
    · rw [ite_eq_right h1]
      by_cases hm : rc.2.getD r 0 = -1
      · rw [ite_eq_left hm, load_eq, foldl_pm_eq r rest]
        simp only [h1, hm, show ¬ ((-1 : ℤ) = 1) by decide, ite_true, ite_false]; exact Prod.ext (by omega) (by omega)
      · rw [ite_eq_right hm, foldl_pm_eq r rest]; simp only [h1, hm, ite_false]; exact Prod.ext (by omega) (by omega)
private theorem orbitInput_spec {tk f bw : ℕ} (H : CondHist tk f bw) (hbw8 : 8 ≤ bw) (hbw25 : bw ≤ 25)
    (hfw : f ∣ wheel43) (S : Cyclo43.CycloToom.CycloSpec) (L : ℕ) (ind : ℕ → ℕ)
    (hhom : homCheck S f L ind = true) :
    let A := buildOrbitInput tk f bw H.word S ind
    A.length = S.d ∧
    (∀ x ∈ A, x < 2 ^ tierPrec tk 1) ∧
    ∀ r < S.d, (A.getD r 0 : ℤ) ≡
      ∑ i ∈ range (tierN1 tk),
        (∑ c ∈ (range f).filter (fun c => c.Coprime f),
          (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 *
            (count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) : ℤ)) *
        (2 : ℤ) ^ (tierW tk * i) [ZMOD (2 ^ tierPrec tk 1 : ℤ)] := by
  have htk := H.htk
  unfold homCheck at hhom
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhom
  obtain ⟨⟨⟨⟨hd, _, _, _⟩, hind_lt⟩, _⟩, hred_pm⟩ := hhom
  have hw_ge25 : 25 ≤ tierW tk := by interval_cases tk <;> decide
  have hbw_le : bw ≤ tierW tk := hbw25.trans hw_ge25
  have hn1_le : tierN1 tk ≤ tierLenK tk 1 := by interval_cases tk <;> decide
  set n1 := tierN1 tk; set w := tierW tk; set nHalf := (n1 + 1) / 2; set w2 := 2 * bw
  set ncH := (nHalf + 131071) / 131072
  have hn1_le2 : n1 ≤ 2 * nHalf := by dsimp only [nHalf]; omega
  have hncH : nHalf ≤ 2 ^ 17 * ncH := by
    have hdm := Nat.div_add_mod (nHalf + 131071) 131072
    have hlt := Nat.mod_lt (nHalf + 131071) (by decide : 0 < 131072)
    have : (2 : ℕ) ^ 17 = 131072 := by decide
    dsimp only [ncH]; omega
  have hmEv : repeatBits w2 nHalf ((1 <<< bw) - 1) = mask w2 nHalf bw := repeatBits_mask (by omega)
  have hbHalf : repeatBits w2 nHalf (1 <<< 15) = packed w2 nHalf (fun _ => 2 ^ 15) := by
    rw [repeatBits_packed (by omega), Nat.one_shiftLeft]
  have hbiasW : repeatBits w n1 (1 <<< 15) = packed w n1 (fun _ => 2 ^ 15) := by
    rw [repeatBits_packed (by omega), Nat.one_shiftLeft]
  unfold buildOrbitInput; dsimp only
  simp only [load_eq, loadPairList_eq, loadList_eq, mkSpreadMasksL_eq, List.map_map, Function.comp_def]
  refine ⟨by simp, ?_, fun r hr => ?_⟩
  · intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    rw [loadPair_eq, loadPair_eq, Nat.one_shiftLeft (n := tierPrec tk 1), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
  simp only [loadPair_eq, load_eq]
  set cols := (copRes f).map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  set evs := (List.range (copRes f).length).map fun j =>
    ((H.word >>> (bw * n1 * j)) &&& ((1 <<< (bw * n1)) - 1)) &&& repeatBits w2 nHalf ((1 <<< bw) - 1)
  set ods := (List.range (copRes f).length).map fun j =>
    (((H.word >>> (bw * n1 * j)) &&& ((1 <<< (bw * n1)) - 1)) >>> bw) &&& repeatBits w2 nHalf ((1 <<< bw) - 1)
  let cntP (c i : ℕ) : ℕ := if i < n1 then count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) else 0
  have hev_row : ∀ j < (copRes f).length, evs.getD j 0 =
      packed w2 nHalf (fun k => cntP ((copRes f).getD j 0) (2 * k)) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [evs, hj])]
    dsimp only [evs]; rw [List.getElem_map, List.getElem_range, H.hrow j hj, hmEv, packed_pad_zero bw n1 (2 * nHalf) hn1_le2]
    have hfit : Fits bw (2 * nHalf) (cntP ((copRes f).getD j 0)) := fun i _ => by
      dsimp only [cntP]; split_ifs with hi
      · exact H.hfit j hj i hi
      · exact Nat.two_pow_pos bw
    simpa [evens, Cyclo43.Words.slice, w2] using evens_eq (by omega) (cntP ((copRes f).getD j 0)) hfit
  have hod_row : ∀ j < (copRes f).length, ods.getD j 0 =
      packed w2 nHalf (fun k => cntP ((copRes f).getD j 0) (2 * k + 1)) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [ods, hj])]
    dsimp only [ods]; rw [List.getElem_map, List.getElem_range, H.hrow j hj, hmEv, packed_pad_zero bw n1 (2 * nHalf) hn1_le2]
    have hfit : Fits bw (2 * nHalf) (cntP ((copRes f).getD j 0)) := fun i _ => by
      dsimp only [cntP]; split_ifs with hi
      · exact H.hfit j hj i hi
      · exact Nat.two_pow_pos bw
    simpa [odds, Cyclo43.Words.slice, w2] using odds_eq (by omega) (cntP ((copRes f).getD j 0)) hfit
  have hsum_half : ∀ (off : ℕ) (L : List ℕ), L.length = (copRes f).length →
      (∀ j < (copRes f).length, L.getD j 0 = packed w2 nHalf (fun k => cntP ((copRes f).getD j 0) (2 * k + off))) →
      ∀ (P : List ℤ → Bool),
      ((L.zip cols).map fun rc => if P rc.2 then rc.1 else 0).sum =
        packed w2 nHalf (fun k =>
          ∑ c ∈ (range f).filter (fun c => c.Coprime f),
            if P (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))) then cntP c (2 * k + off) else 0) := by
    intro off L hLlen hLrow P
    have hzip : ((L.zip cols).map fun rc => if P rc.2 then rc.1 else 0) =
        (copRes f).map fun c =>
          if P (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))
          then packed w2 nHalf (fun k => cntP c (2 * k + off)) else 0 := by
      apply List.ext_getElem (by simp [hLlen, cols])
      intro j hj1 hj2
      have hj : j < (copRes f).length := by simpa using hj2
      simp only [List.getElem_map, List.getElem_zip]
      rw [← List.getD_eq_getElem L 0 (hLlen.symm ▸ hj), hLrow j hj,
        List.getElem_map, ← List.getD_eq_getElem (copRes f) 0 hj]
    rw [hzip]
    have hls : ∀ cs : List ℕ, (cs.map fun c =>
        if P (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))
        then packed w2 nHalf (fun k => cntP c (2 * k + off)) else 0).sum =
      packed w2 nHalf (fun k => (cs.map fun c =>
        if P (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))) then cntP c (2 * k + off) else 0).sum) := fun cs => by
      induction cs with
      | nil => simp [packed, word]
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs
        · rw [pack_add]
        · rw [Nat.zero_add]; exact pack_congr w2 nHalf fun _ _ => (Nat.zero_add _).symm
    rw [hls]
    refine pack_congr w2 nHalf fun k _ => ?_
    have hnd : (copRes f).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.sum_toFinset _ hnd]; congr 1; ext c; simp [copRes]
  let posFn (i : ℕ) : ℕ := ∑ c ∈ (range f).filter (fun c => c.Coprime f),
    if (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 = 1 then cntP c i else 0
  let negFn (i : ℕ) : ℕ := ∑ c ∈ (range f).filter (fun c => c.Coprime f),
    if (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 = -1 then cntP c i else 0
  have hbd_fn : ∀ (P : ℕ → Prop) [DecidablePred P] (i : ℕ),
      (∑ c ∈ (range f).filter (fun c => c.Coprime f), if P c then cntP c i else 0) < 2 ^ 15 := fun P _ i => by
    by_cases hi : i < n1
    · calc ∑ c ∈ (range f).filter (fun c => c.Coprime f), (if P c then cntP c i else 0)
          ≤ ∑ c ∈ (range f).filter (fun c => c.Coprime f), count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) :=
            Finset.sum_le_sum fun c _ => by dsimp only [cntP]; rw [ite_eq_left hi]; split_ifs <;> omega
        _ = count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) := by
            have hZ := prim_weighted_count_eq (B := Bval) H.hf (by decide) (one_dvd f) hfw (logBin (tierR tk)) 1 (tierO tk + i) (fun _ => 1) (fun _ _ _ => rfl)
            simp only [one_mul, show (range 1).filter (fun c => c.Coprime 1) = {0} by decide, Finset.sum_singleton] at hZ
            exact_mod_cast hZ
        _ < 2 ^ 15 := count_one_lt_2p15 htk hi
    · rw [Finset.sum_eq_zero fun c _ => by dsimp only [cntP]; rw [ite_eq_right hi]; split_ifs <;> rfl]; decide
  have hpos_lt : ∀ i, posFn i < 2 ^ 15 := fun i => hbd_fn _ i
  have hneg_lt : ∀ i, negFn i < 2 ^ 15 := fun i => hbd_fn _ i
  rw [foldl_pm_eq, foldl_pm_eq, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, hbHalf, hbiasW]
  have hev_p := hsum_half 0 evs (by simp [evs]) (fun j hj => by simpa using hev_row j hj) (fun col => decide (col.getD r 0 = 1))
  have hev_n := hsum_half 0 evs (by simp [evs]) (fun j hj => by simpa using hev_row j hj) (fun col => decide (col.getD r 0 = -1))
  have hod_p := hsum_half 1 ods (by simp [ods]) hod_row (fun col => decide (col.getD r 0 = 1))
  have hod_n := hsum_half 1 ods (by simp [ods]) hod_row (fun col => decide (col.getD r 0 = -1))
  simp only [decide_eq_true_eq, Nat.add_zero] at hev_p hev_n hod_p hod_n
  rw [hev_p, hev_n, hod_p, hod_n]
  change (((((spreadTreeL 17 w2 (2 * w) (mkSpreadMasks 17 w2 (2 * w)) ncH ncH
      (packed w2 nHalf (fun _ => 2 ^ 15) + packed w2 nHalf (fun k => posFn (2 * k)) - packed w2 nHalf (fun k => negFn (2 * k))) +
      (spreadTreeL 17 w2 (2 * w) (mkSpreadMasks 17 w2 (2 * w)) ncH ncH
      (packed w2 nHalf (fun _ => 2 ^ 15) + packed w2 nHalf (fun k => posFn (2 * k + 1)) - packed w2 nHalf (fun k => negFn (2 * k + 1))) <<< w)) &&&
      ((1 <<< (w * n1)) - 1)) + (1 <<< tierPrec tk 1) - packed w n1 (fun _ => 2 ^ 15)) &&&
      ((1 <<< tierPrec tk 1) - 1) : ℕ) : ℤ) ≡ _ [ZMOD _]
  have huE : packed w2 nHalf (fun _ => 2 ^ 15) + packed w2 nHalf (fun k => posFn (2 * k)) -
      packed w2 nHalf (fun k => negFn (2 * k)) = packed w2 nHalf (fun k => 2 ^ 15 + posFn (2 * k) - negFn (2 * k)) := by
    rw [pack_add, pack_sub _ _ _ _ (fun k _ => by have := hneg_lt (2 * k); omega)]
  have huO : packed w2 nHalf (fun _ => 2 ^ 15) + packed w2 nHalf (fun k => posFn (2 * k + 1)) -
      packed w2 nHalf (fun k => negFn (2 * k + 1)) = packed w2 nHalf (fun k => 2 ^ 15 + posFn (2 * k + 1) - negFn (2 * k + 1)) := by
    rw [pack_add, pack_sub _ _ _ _ (fun k _ => by have := hneg_lt (2 * k + 1); omega)]
  rw [huE, huO]
  have hfitE : Fits w2 nHalf (fun k => 2 ^ 15 + posFn (2 * k) - negFn (2 * k)) := fun k _ => by
    dsimp only; have h1 := hpos_lt (2 * k); have h2 : 2 ^ 16 ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hfitO : Fits w2 nHalf (fun k => 2 ^ 15 + posFn (2 * k + 1) - negFn (2 * k + 1)) := fun k _ => by
    dsimp only; have h1 := hpos_lt (2 * k + 1); have h2 : 2 ^ 16 ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) (by omega); omega
  rw [spreadTreeL_eq 17 (by omega) (by omega) ncH ncH nHalf _ le_rfl hncH hfitE,
      spreadTreeL_eq 17 (by omega) (by omega) ncH ncH nHalf _ le_rfl hncH hfitO,
      packed_interleave]
  have hcomb : ∀ i, (if i % 2 = 0 then 2 ^ 15 + posFn (2 * (i / 2)) - negFn (2 * (i / 2))
                     else 2 ^ 15 + posFn (2 * (i / 2) + 1) - negFn (2 * (i / 2) + 1)) =
      2 ^ 15 + posFn i - negFn i := fun i => by
    split_ifs with h
    · rw [show 2 * (i / 2) = i by omega]
    · rw [show 2 * (i / 2) + 1 = i by omega]
  rw [pack_congr w (2 * nHalf) fun i _ => hcomb i]
  have hfitFull : Fits w (2 * nHalf) (fun i => 2 ^ 15 + posFn i - negFn i) := fun i _ => by
    dsimp only; have h1 := hpos_lt i; have h2 : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  rw [packed_and_pref_l (by omega) hn1_le2 _ hfitFull]
  set sFull := packed w n1 (fun i => 2 ^ 15 + posFn i - negFn i)
  set bW := packed w n1 (fun _ => 2 ^ 15)
  have hbW_le : bW ≤ 1 <<< tierPrec tk 1 := by
    rw [Nat.one_shiftLeft]
    have hlt := packed_lt w n1 (fun _ => 2 ^ 15) (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega))
    exact hlt.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hn1_le))
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hmod1 : ((((sFull + 2 ^ tierPrec tk 1 - bW) % 2 ^ tierPrec tk 1 : ℕ) : ℤ)) ≡
      (sFull : ℤ) - (bW : ℤ) [ZMOD (2 ^ tierPrec tk 1 : ℤ)] := by
    have h1 : ((((sFull + 2 ^ tierPrec tk 1 - bW) % 2 ^ tierPrec tk 1 : ℕ) : ℤ)) ≡
        ((sFull + 2 ^ tierPrec tk 1 - bW : ℕ) : ℤ) [ZMOD (2 ^ tierPrec tk 1 : ℤ)] := by
      exact_mod_cast Nat.mod_modEq (sFull + 2 ^ tierPrec tk 1 - bW) (2 ^ tierPrec tk 1)
    have h2 : ((sFull + 2 ^ tierPrec tk 1 - bW : ℕ) : ℤ) = (sFull : ℤ) - (bW : ℤ) + (2 ^ tierPrec tk 1 : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
    rw [h2] at h1
    exact h1.trans (by simpa using (Int.ModEq.add_left ((sFull : ℤ) - (bW : ℤ)) (Int.modEq_zero_iff_dvd.mpr (dvd_refl (2 ^ tierPrec tk 1 : ℤ)))))
  refine hmod1.trans ?_
  have heq : (sFull : ℤ) - (bW : ℤ) = ∑ i ∈ range n1,
      (∑ c ∈ (range f).filter (fun c => c.Coprime f),
        (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 *
          (count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) : ℤ)) * (2 : ℤ) ^ (w * i) := by
    dsimp only [sFull, bW]; unfold packed word; push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← sub_mul, ← pow_mul]
    congr 1
    have hneg_le : negFn i ≤ 32768 + posFn i := by have := hneg_lt i; omega
    rw [Nat.cast_sub hneg_le, Nat.cast_add, show ((32768 : ℕ) : ℤ) + (posFn i : ℤ) - (negFn i : ℤ) - 32768 = (posFn i : ℤ) - (negFn i : ℤ) by ring]
    dsimp only [posFn, negFn]; push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcm := Finset.mem_filter.mp hc
    have hcl : c ∈ copRes f := copRes_mem.mpr ⟨(Finset.mem_range.mp hcm.1), hcm.2⟩
    have hcol : (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 = 0 ∨
        (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 = 1 ∨
        (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 = -1 := by
      have hmodc : c % f = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hcm.1)
      have hind : ind (c % f) < L := by rw [hmodc]; exact hind_lt c hcl
      have hall := hred_pm (ind (c % f)) (List.mem_range.mpr hind)
      by_cases hrl : r < (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).length
      · rw [List.getD_eq_getElem _ _ hrl]; have := hall _ (List.getElem_mem hrl); omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrl)]; left; rfl
    dsimp only [cntP]; rw [ite_eq_left hi']
    rcases hcol with h0 | h1 | hm
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [hm]; simp
  rw [heq]
private theorem orbit_pow_mk_gen {B f L w o n1 k M : ℕ} {bin : ℕ → ℕ} {S : Cyclo43.CycloToom.CycloSpec}
    {ind : ℕ → ℕ} (hf : 0 < f) (hfw : f ∣ wheel43) (hd : 0 < S.d) (hLpos : 0 < L)
    (hk1 : 1 ≤ k) (hM : k * n1 ≤ M)
    (hredL : Cyclo43.CycloToom.redCol S.d S.phiCoeffs L = Cyclo43.CycloToom.basisVec S.d)
    (hind_lt : ∀ c ∈ copRes f, ind c < L)
    (hind_mul : ∀ c1 ∈ copRes f, ∀ c2 ∈ copRes f, ind ((c1 * c2) % f) = (ind c1 + ind c2) % L)
    (hbd : ∀ a : Low43.AtomTuples.Atom B, o ≤ bin (Low43.AtomTuples.value a) ∧ bin (Low43.AtomTuples.value a) < o + n1) :
    let I := Ideal.span ({Cyclo43.CycloToom.phiPoly S} : Set ℤ[X])
    let mk := Ideal.Quotient.mk I
    let copF := (range f).filter (fun c => c.Coprime f)
    let red := fun e r => (Cyclo43.CycloToom.redCol S.d S.phiCoeffs e).getD r 0
    let E : ℕ → ℕ → ℕ → ℤ := fun m r b => ∑ c ∈ copF, red (ind (c % f)) r * (count f B bin m c b : ℤ)
    let AZ : ℤ[X] := ∑ r ∈ range S.d, C (∑ i ∈ range n1, E 1 r (o + i) * (2 : ℤ) ^ (w * i)) * X ^ r
    let RZ : ℤ[X] := ∑ r ∈ range S.d, C (∑ t ∈ range M, E k r (k * o + t) * (2 : ℤ) ^ (w * t)) * X ^ r
    mk (AZ ^ k) = mk RZ := by
  intro I mk copF red E AZ RZ
  have hXL : mk (X ^ L) = 1 := by
    dsimp only [mk, I]; rw [Cyclo43.CycloToom.redCol_mod_phi S hd L, hredL]
    have h1 : Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.basisVec S.d) = 1 := by
      unfold Cyclo43.CycloToom.polyVecZ Cyclo43.CycloToom.basisVec
      rw [Finset.sum_eq_single 0]
      · cases hdeq : S.d with
        | zero => omega
        | succ d' => simp [List.getD]
      · intro r _ hne
        cases hdeq : S.d with
        | zero => omega
        | succ d' =>
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          simp only [List.getD, List.getElem?_map, List.getElem?_range]
          by_cases hr : r'.succ < d' + 1 <;> simp [hr]
      · intro h0; exact absurd (mem_range.mpr hd) h0
    rw [h1, map_one]
  have hXmod : ∀ e, mk (X ^ (e % L)) = mk (X ^ e) := fun e => by
    conv_rhs => rw [show e = L * (e / L) + e % L from (Nat.div_add_mod e L).symm, pow_add, pow_mul, map_mul, map_pow, hXL, one_pow, one_mul]
  have hind1 : ind (1 % f) = 0 := by
    have h1m : 1 % f ∈ copRes f := copRes_mem.mpr ⟨Nat.mod_lt 1 hf, by rw [Nat.Coprime, ← Nat.gcd_rec]; simp⟩
    have hm := hind_mul (1 % f) h1m (1 % f) h1m
    have hlt := hind_lt (1 % f) h1m
    rw [show (1 % f * (1 % f)) % f = 1 % f by rw [← Nat.mul_mod, Nat.one_mul]] at hm
    by_cases h0 : ind (1 % f) = 0
    · exact h0
    · have : (ind (1 % f) + ind (1 % f)) % L ≠ ind (1 % f) := by
        by_cases h2 : ind (1 % f) + ind (1 % f) < L
        · rw [Nat.mod_eq_of_lt h2]; omega
        · have : (ind (1 % f) + ind (1 % f)) % L = ind (1 % f) + ind (1 % f) - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      exact absurd hm.symm this
  have hprod_ind : ∀ m (t : Low43.AtomTuples.Tuple B m),
      mk (∏ j : Fin m, X ^ ind (Low43.AtomTuples.value (t j) % f)) =
      mk (X ^ ind (Low43.AtomTuples.product t % f)) := fun m t => by
    suffices ∀ (s : Finset (Fin m)),
        mk (∏ j ∈ s, X ^ ind (Low43.AtomTuples.value (t j) % f)) =
        mk (X ^ ind ((∏ j ∈ s, Low43.AtomTuples.value (t j)) % f)) by
      simpa [Low43.AtomTuples.product] using this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp [hind1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, map_mul, ih, ← map_mul, ← pow_add, ← hXmod, Finset.prod_insert ha]
      have hcopA : (Low43.AtomTuples.value (t a) % f) ∈ copRes f := copRes_mem.mpr ⟨Nat.mod_lt _ hf, by
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact (t a).prop.2.coprime_dvd_right hfw⟩
      have hcopS : ((∏ j ∈ s, Low43.AtomTuples.value (t j)) % f) ∈ copRes f := copRes_mem.mpr ⟨Nat.mod_lt _ hf, by
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
        exact (Nat.coprime_prod_left_iff.mpr fun j _ => (t j).prop.2.coprime_dvd_right hfw)⟩
      have hm := hind_mul _ hcopA _ hcopS
      rw [show (Low43.AtomTuples.value (t a) % f * ((∏ j ∈ s, Low43.AtomTuples.value (t j)) % f)) % f =
          (Low43.AtomTuples.value (t a) * ∏ j ∈ s, Low43.AtomTuples.value (t j)) % f by rw [← Nat.mul_mod]] at hm
      rw [← hm]
  have hAZ_mk : mk AZ = mk (∑ a : Low43.AtomTuples.Atom B,
      C ((2 : ℤ) ^ (w * (bin (Low43.AtomTuples.value a) - o))) *
        X ^ ind (Low43.AtomTuples.value a % f)) := by
    have hrearr : AZ = ∑ c ∈ copF, ∑ i ∈ range n1,
        C ((count f B bin 1 c (o + i) : ℤ) * (2 : ℤ) ^ (w * i)) *
          Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))) := by
      dsimp only [AZ, E]; unfold Cyclo43.CycloToom.polyVecZ
      simp only [Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := range S.d)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    dsimp only [mk, I]; rw [hrearr]
    have hred1 : ∀ c i, Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
        (C ((count f B bin 1 c (o + i) : ℤ) * 2 ^ (w * i)) *
          Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))) =
        Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
          (C ((count f B bin 1 c (o + i) : ℤ) * 2 ^ (w * i)) * X ^ ind (c % f)) := fun c i => by
      rw [map_mul, ← Cyclo43.CycloToom.redCol_mod_phi S hd, ← map_mul]
    have hmk1 : Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
        (∑ c ∈ copF, ∑ i ∈ range n1, C ((count f B bin 1 c (o + i) : ℤ) * 2 ^ (w * i)) *
          Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))) =
        Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
          (∑ c ∈ copF, ∑ i ∈ range n1, C ((count f B bin 1 c (o + i) : ℤ) * 2 ^ (w * i)) * X ^ ind (c % f)) := by
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => hred1 c i
    rw [hmk1]
    congr 1
    have hstep : ∀ c ∈ copF, ∀ i ∈ range n1,
        C ((count f B bin 1 c (o + i) : ℤ) * (2 : ℤ) ^ (w * i)) * X ^ ind (c % f) =
        ∑ a : Low43.AtomTuples.Atom B,
          if bin (Low43.AtomTuples.value a) = o + i ∧ Low43.AtomTuples.value a % f = c % f
          then C ((2 : ℤ) ^ (w * i)) * X ^ ind (c % f) else 0 := fun c _ i _ => by
      rw [count_tuples]
      have hbi : (∑ t : Low43.AtomTuples.Tuple B 1, if Low43.AtomTuples.index bin t = o + i ∧
            Nat.mod (Low43.AtomTuples.product t) f = Nat.mod c f then (1 : ℕ) else 0) =
          ∑ a : Low43.AtomTuples.Atom B, if bin (Low43.AtomTuples.value a) = o + i ∧
            Low43.AtomTuples.value a % f = c % f then 1 else 0 :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Low43.AtomTuples.Atom B)) _ _ fun t => by
          simp [Low43.AtomTuples.index, Low43.AtomTuples.product]; rfl
      rw [hbi]; push_cast; rw [Finset.sum_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun i hi => hstep c hc i hi]
    simp_rw [Finset.sum_comm (s := range n1)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb := hbd a
    have hca : Low43.AtomTuples.value a % f ∈ copF := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hf), by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact a.prop.2.coprime_dvd_right hfw⟩
    rw [Finset.sum_eq_single (Low43.AtomTuples.value a % f)]
    · rw [Finset.sum_eq_single (bin (Low43.AtomTuples.value a) - o)]
      · simp [Nat.add_sub_cancel' hb.1, Nat.mod_mod]
      · intro i _ hne; simp [show bin (Low43.AtomTuples.value a) ≠ o + i by omega]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · intro c hc hne; refine Finset.sum_eq_zero fun i _ => ?_
      rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hc).1)]; simp [Ne.symm hne]
    · intro hnot; exact absurd hca hnot
  rw [map_pow, hAZ_mk, ← map_pow, Fintype.sum_pow, map_sum]
  have hterm : ∀ t : Low43.AtomTuples.Tuple B k,
      mk (∏ j : Fin k, (C ((2 : ℤ) ^ (w * (bin (Low43.AtomTuples.value (t j)) - o))) *
        X ^ ind (Low43.AtomTuples.value (t j) % f))) =
      mk (C ((2 : ℤ) ^ (w * (Low43.AtomTuples.index bin t - k * o))) *
        X ^ ind (Low43.AtomTuples.product t % f)) := fun t => by
    rw [Finset.prod_mul_distrib, map_mul, hprod_ind k t, ← map_mul]
    congr 2; rw [← map_prod, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    congr 2; congr 1
    have hsum : (∑ j : Fin k, (bin (Low43.AtomTuples.value (t j)) - o)) + k * o = Low43.AtomTuples.index bin t := by
      unfold Low43.AtomTuples.index
      calc _ = ∑ j : Fin k, ((bin (Low43.AtomTuples.value (t j)) - o) + o) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = _ := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hbd (t j)).1
    omega
  simp_rw [hterm, ← map_sum]
  have hRZ_rearr : RZ = ∑ c ∈ copF, ∑ t ∈ range M,
      C ((count f B bin k c (k * o + t) : ℤ) * (2 : ℤ) ^ (w * t)) *
        Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))) := by
    dsimp only [RZ, E]; unfold Cyclo43.CycloToom.polyVecZ
    simp only [Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := range S.d)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r' _ => by ring
  dsimp only [mk, I]; rw [hRZ_rearr]
  have hredK : ∀ c t, Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
      (C ((count f B bin k c (k * o + t) : ℤ) * 2 ^ (w * t)) *
        Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))) =
      Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
        (C ((count f B bin k c (k * o + t) : ℤ) * 2 ^ (w * t)) * X ^ ind (c % f)) := fun c t => by
    rw [map_mul, ← Cyclo43.CycloToom.redCol_mod_phi S hd, ← map_mul]
  have hmkK : Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
      (∑ c ∈ copF, ∑ t ∈ range M, C ((count f B bin k c (k * o + t) : ℤ) * 2 ^ (w * t)) *
        Cyclo43.CycloToom.polyVecZ S.d (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))) =
      Ideal.Quotient.mk (Ideal.span {Cyclo43.CycloToom.phiPoly S})
        (∑ c ∈ copF, ∑ t ∈ range M, C ((count f B bin k c (k * o + t) : ℤ) * 2 ^ (w * t)) * X ^ ind (c % f)) := by
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun t _ => hredK c t
  rw [hmkK]
  congr 1; symm
  have hst : ∀ c ∈ copF, ∀ t ∈ range M,
      C ((count f B bin k c (k * o + t) : ℤ) * (2 : ℤ) ^ (w * t)) * X ^ ind (c % f) =
      ∑ tup : Low43.AtomTuples.Tuple B k,
        if Low43.AtomTuples.index bin tup = k * o + t ∧ Low43.AtomTuples.product tup % f = c % f
        then C ((2 : ℤ) ^ (w * t)) * X ^ ind (c % f) else 0 := fun c _ t _ => by
    rw [count_tuples]; push_cast; rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    have hmod_eq : ∀ a b, Nat.mod a b = a % b := fun _ _ => rfl
    exact Finset.sum_congr rfl fun tup _ => by simp only [hmod_eq]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun t ht => hst c hc t ht]
  simp_rw [Finset.sum_comm (s := range M)]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tup _ => ?_
  have hge : k * o ≤ Low43.AtomTuples.index bin tup := by
    calc k * o = ∑ _j : Fin k, o := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => (hbd (tup j)).1
  have hlt : Low43.AtomTuples.index bin tup < k * o + k * n1 := by
    have hlt1 : Low43.AtomTuples.index bin tup < ∑ _j : Fin k, (o + n1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => (hbd (tup j)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add] at hlt1; exact hlt1
  have hct : Low43.AtomTuples.product tup % f ∈ copF := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hf), by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.coprime_prod_left_iff.mpr fun j _ => (tup j).prop.2.coprime_dvd_right hfw⟩
  rw [Finset.sum_eq_single (Low43.AtomTuples.product tup % f)]
  · rw [Finset.sum_eq_single (Low43.AtomTuples.index bin tup - k * o)]
    · simp [Nat.add_sub_cancel' hge, Nat.mod_mod]
    · intro t _ hne; simp [show Low43.AtomTuples.index bin tup ≠ k * o + t by omega]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · intro c hc hne; refine Finset.sum_eq_zero fun t _ => ?_
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hc).1)]; simp [Ne.symm hne]
  · intro hnot; exact absurd hct hnot
def HalfWBound (tk : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk,
    Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) k 0 b < 2 ^ (tierW tk - 1)
set_option maxHeartbeats 1200000 in
theorem orbitQuads_spec {tk f bw : ℕ} (H : CondHist tk f bw) (hbw8 : 8 ≤ bw) (hbw25 : bw ≤ 25)
    (hfw : f ∣ wheel43) (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true) (hHW : HalfWBound tk) :
    let qs := computeOrbitQuads tk f bw H.word S ind
    qs.length = S.d ∧
    ∃ pLf nLf pHf nHf : ℕ → ℕ → ℕ,
      (∀ r < S.d,
        (qs.getD r (0, 0, 0, 0)).1 = packed 128 (tierNC tk) (pLf r) ∧
        (qs.getD r (0, 0, 0, 0)).2.1 = packed 128 (tierNC tk) (nLf r) ∧
        (qs.getD r (0, 0, 0, 0)).2.2.1 = packed 128 (tierNC tk) (pHf r) ∧
        (qs.getD r (0, 0, 0, 0)).2.2.2 = packed 128 (tierNC tk) (nHf r)) ∧
      (∀ r < S.d, ∀ i < tierNC tk,
        pLf r i ≤ orbitCap tk ∧ nLf r i ≤ orbitCap tk ∧ pHf r i ≤ orbitCap tk ∧ nHf r i ≤ orbitCap tk) ∧
      let J := fun i => tierJ0 tk + tierStride tk * i
      let loB := fun k i => ∑ b ∈ range (J i + 1 - k), b * biasFn tk k b
      let hiB := fun k i => ∑ b ∈ range (J i + 1), (b + k) * biasFn tk k b
      let bpLF := fun i => 420 * loB 1 i + 140 * loB 3 i + 84 * loB 5 i + 60 * loB 7 i
      let bnLF := fun i => 210 * hiB 2 i + 105 * hiB 4 i + 70 * hiB 6 i
      let bpHF := fun i => 420 * hiB 1 i + 140 * hiB 3 i + 84 * hiB 5 i + 60 * hiB 7 i
      let bnHF := fun i => 210 * loB 2 i + 105 * loB 4 i + 70 * loB 6 i
      ∀ r < S.d, ∀ i < tierNC tk,
        ((pLf r i : ℤ) - (nLf r i : ℤ) - ((bpLF i : ℤ) - (bnLF i : ℤ)) =
          ∑ c ∈ (range f).filter (fun c => c.Coprime f),
            (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 * shortLo420 f Bval (logBin (tierR tk)) c (J i)) ∧
        ((pHf r i : ℤ) - (nHf r i : ℤ) - ((bpHF i : ℤ) - (bnHF i : ℤ)) =
          ∑ c ∈ (range f).filter (fun c => c.Coprime f),
            (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 * shortHi420 f Bval (logBin (tierR tk)) c (J i)) := by
  have htk := H.htk
  have hhom' := hhom; unfold homCheck at hhom'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhom'
  obtain ⟨⟨⟨⟨hd, _, hLpos, hredL⟩, hind_lt⟩, hind_mul⟩, hred_pm⟩ := hhom'
  have hw17 : 17 ≤ tierW tk := by interval_cases tk <;> decide
  have hw2 : 2 * tierW tk < 128 := by interval_cases tk <;> decide
  have htop : tierJ0 tk + tierStride tk * tierCC tk = tierTopBin tk := by interval_cases tk <;> decide
  have hL24 : ∀ k, 1 ≤ k → k ≤ 7 → tierLenK tk k < 2 ^ 24 := fun k hk1 hk7 => by interval_cases tk <;> interval_cases k <;> decide
  have hb_lt : 1 <<< (tierW tk - 1) < 2 ^ tierW tk := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  let w := tierW tk; let o := tierO tk; let n1 := tierN1 tk
  let copF := (range f).filter (fun c => c.Coprime f)
  let red := fun e r => (Cyclo43.CycloToom.redCol S.d S.phiCoeffs e).getD r 0
  let E : ℕ → ℕ → ℕ → ℤ := fun k r b =>
    ∑ c ∈ copF, red (ind (c % f)) r * (count f Bval (logBin (tierR tk)) k c b : ℤ)
  have hE_abs : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < S.d, ∀ b ≤ tierTopBin tk,
      -(2 : ℤ) ^ (w - 1) ≤ E k r b ∧ E k r b < 2 ^ (w - 1) := fun k hk1 hk7 r hr b hb => by
    have hle : |E k r b| ≤ (count 1 Bval (logBin (tierR tk)) k 0 b : ℤ) := by
      have h1 : |E k r b| ≤ ∑ c ∈ copF, |red (ind (c % f)) r * (count f Bval (logBin (tierR tk)) k c b : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ c ∈ copF, |red (ind (c % f)) r * (count f Bval (logBin (tierR tk)) k c b : ℤ)| ≤
          ∑ c ∈ copF, (count f Bval (logBin (tierR tk)) k c b : ℤ) := Finset.sum_le_sum fun c hc => by
        have hc_mem : c ∈ copRes f := copRes_mem.mpr ⟨mem_range.mp (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
        have hind : ind (c % f) < L := by rw [Nat.mod_eq_of_lt (copRes_mem.mp hc_mem).1]; exact hind_lt c hc_mem
        have hpm : |red (ind (c % f)) r| ≤ 1 := by
          have hall := hred_pm (ind (c % f)) (List.mem_range.mpr hind)
          dsimp only [red]
          by_cases hrl : r < (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).length
          · rw [List.getD_eq_getElem _ _ hrl]; have := hall _ (List.getElem_mem hrl); exact abs_le.mpr this
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrl)]; simp
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact (mul_le_mul_of_nonneg_right hpm (Int.natCast_nonneg _)).trans_eq (one_mul _)
      have h3 := prim_weighted_count_eq (B := Bval) H.hf (by decide) (one_dvd f) hfw (logBin (tierR tk)) k b (fun _ => 1) (fun _ _ _ => rfl)
      simp only [one_mul, show (range 1).filter (fun c => c.Coprime 1) = {0} by decide, Finset.sum_singleton] at h3
      exact (h1.trans h2).trans_eq h3
    have hlt : (count 1 Bval (logBin (tierR tk)) k 0 b : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hHW k hk1 hk7 b hb
    have hlt' : |E k r b| < 2 ^ (w - 1) := hle.trans_lt hlt
    exact ⟨(abs_lt.mp hlt').1.le, (abs_lt.mp hlt').2⟩
  let AZ : ℤ[X] := ∑ r ∈ range S.d, C (∑ i ∈ range n1, E 1 r (o + i) * (2 : ℤ) ^ (w * i)) * X ^ r
  obtain ⟨hAlen, hAlt, hAmod⟩ := orbitInput_spec H hbw8 hbw25 hfw S L ind hhom
  set A := buildOrbitInput tk f bw H.word S ind
  set tw := Cyclo43.CycloToom.buildTower7 S (tierPrec tk) A
  have htw_mod : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < S.d,
      ((tw.level k).getD r 0 : ℤ) ≡
        ∑ t ∈ range (tierLenK tk k), E k r (k * o + t) * (2 : ℤ) ^ (w * t) [ZMOD (2 ^ tierPrec tk k : ℤ)] := by
    intro k hk1 hk7 r hr
    let M := max (k * n1) (tierLenK tk k)
    let RZ : ℤ[X] := ∑ r' ∈ range S.d, C (∑ t ∈ range M, E k r' (k * o + t) * (2 : ℤ) ^ (w * t)) * X ^ r'
    have hRZ_mk : Ideal.Quotient.mk (Ideal.span ({Cyclo43.CycloToom.phiPoly S} : Set ℤ[X])) (AZ ^ k) =
        Ideal.Quotient.mk (Ideal.span ({Cyclo43.CycloToom.phiPoly S} : Set ℤ[X])) RZ :=
      orbit_pow_mk_gen H.hf hfw hd hLpos hk1 (le_max_left _ _) hredL hind_lt hind_mul (atom_bin_bounds_a htk)
    have hcoeff_poly : ∀ (g : ℕ → ℤ) (i : ℕ), (∑ r' ∈ range S.d, C (g r') * X ^ r').coeff i = if i < S.d then g i else 0 := fun g i => by
      rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]; simp [mem_range]
    have hmod := Cyclo43.CycloToom.tower7_coord_modEq hv (tierDec7 htk) hAlen AZ
      (fun i hi => by rw [hcoeff_poly]; simp [show ¬ i < S.d by omega])
      (fun r' hr' => by rw [hcoeff_poly, if_pos hr']; exact hAmod r' hr')
      k hk1 hk7 RZ (fun i hi => by rw [hcoeff_poly]; simp [show ¬ i < S.d by omega]) hRZ_mk r hr
    rw [hcoeff_poly, if_pos hr] at hmod
    refine hmod.trans ?_
    have hMsplit : M = tierLenK tk k + (M - tierLenK tk k) := by omega
    rw [hMsplit, Finset.sum_range_add]
    have htail : (∑ x ∈ range (M - tierLenK tk k), E k r (k * o + (tierLenK tk k + x)) * (2 : ℤ) ^ (w * (tierLenK tk k + x))) ≡
        0 [ZMOD (2 ^ tierPrec tk k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right (by
        rw [Nat.mul_add, pow_add]; exact dvd_mul_right _ _) _)
    simpa only [add_zero] using Int.ModEq.add_left _ htail
  let F_orb : ℕ → ℕ → ℕ → ℕ := fun r k b =>
    if k * o ≤ b ∧ b ≤ tierTopBin tk then (E k r b + 2 ^ (w - 1)).toNat else 0
  have hForb_eq : ∀ r < S.d, ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk,
      (F_orb r k b : ℤ) = E k r b + (biasFn tk k b : ℤ) := fun r hr k hk1 hk7 b hb => by
    unfold F_orb biasFn
    by_cases hge : k * o ≤ b
    · rw [ite_eq_left ⟨hge, hb⟩, ite_eq_left hge, Int.toNat_of_nonneg (by linarith [(hE_abs k hk1 hk7 r hr b hb).1])]; push_cast; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hge]
      have hz : E k r b = 0 := Finset.sum_eq_zero fun c _ => by
        rw [count_zero_of_lt_mul_o (logBin_good (tierR tk) Bval) (fun m h47 hB => (atom_bin_bounds htk h47 hB).1) k c b (by dsimp only [o] at hge; omega)]
        simp
      simp [hz]
  have hForb_lt : ∀ r < S.d, ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, F_orb r k b < 2 ^ w := fun r hr k hk1 hk7 b hb => by
    have h1 := hForb_eq r hr k hk1 hk7 b hb
    have h2 := (hE_abs k hk1 hk7 r hr b hb).2
    have hw2p : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      conv_lhs => rw [show w = (w - 1) + 1 by dsimp only [w]; omega, pow_succ]
      ring
    have hbias_le : (biasFn tk k b : ℤ) ≤ 2 ^ (w - 1) := by
      unfold biasFn; split_ifs <;> simp [w]
    have : (F_orb r k b : ℤ) < 2 ^ w := by linarith
    exact_mod_cast this
  have hForb_zero : ∀ r < S.d, ∀ k, 1 ≤ k → k ≤ 7 → ∀ b < k * o, F_orb r k b = 0 := fun r _ k _ _ b hb => by
    unfold F_orb; simp [show ¬ (k * o ≤ b ∧ b ≤ tierTopBin tk) by omega]
  have hlane_dec : ∀ r < S.d, ∀ k, 1 ≤ k → k ≤ 7 → ∀ t < tierLenK tk k,
      lane w t (((tw.level k).getD r 0 + repeatBitsBin 24 w (tierLenK tk k) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk k) - 1)) =
        F_orb r k (k * o + t) := fun r hr k hk1 hk7 t ht => by
    have hrep : repeatBitsBin 24 w (tierLenK tk k) (1 <<< (w - 1)) = 2 ^ (w - 1) * ones w (tierLenK tk k) := by
      rw [repeatBitsBin_eq 24 w (tierLenK tk k) _ (by dsimp only [w]; omega) hb_lt (hL24 k hk1 hk7), Nat.one_shiftLeft,
        Nat.mul_comm, constant_eq w _ _ (by dsimp only [w]; omega)]
    rw [hrep, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    have hprec : tierPrec tk k = w * tierLenK tk k := rfl
    rw [hprec]
    have hbd := Cyclo43.MomentLaw.biasDecode w (tierLenK tk k) (by dsimp only [w]; omega) (fun t' => E k r (k * o + t'))
      (fun t' ht' => hE_abs k hk1 hk7 r hr (k * o + t') (by unfold tierLenK at ht'; dsimp only [o]; omega))
      ((tw.level k).getD r 0) (htw_mod k hk1 hk7 r hr) t ht
    have hfe := hForb_eq r hr k hk1 hk7 (k * o + t) (by unfold tierLenK at ht; dsimp only [o]; omega)
    simp only [biasFn, show k * tierO tk ≤ k * o + t from Nat.le_add_right _ _, ite_true] at hfe
    exact Int.ofNat.inj (hbd.trans (by push_cast at hfe; exact hfe.symm))
  have hbs1 : repeatBits (tierW tk) (tierLenK tk 1) (1 <<< (tierW tk - 1)) =
      repeatBitsBin 24 (tierW tk) (tierLenK tk 1) (1 <<< (tierW tk - 1)) := by
    rw [repeatBits_packed (by omega), repeatBitsBin_eq 24 (tierW tk) _ _ (by omega) hb_lt (hL24 1 (by decide) (by decide))]
  have htw_eq : buildTower7SMF2 S tk (buildOrbitInput tk f bw H.word S ind) = tw :=
    buildTower7SMF2_eq hv tk hAlen hAlt
  unfold computeOrbitQuads computeQuadsFromTower; dsimp only
  simp only [load_eq, loadList_eq, loadTower7_eq, loadPairList_eq, htw_eq,
    bs_prefix_eq htk (k := 2) (by decide) (by decide),
    bs_prefix_eq htk (k := 3) (by decide) (by decide),
    bs_prefix_eq htk (k := 4) (by decide) (by decide),
    bs_prefix_eq htk (k := 5) (by decide) (by decide),
    bs_prefix_eq htk (k := 6) (by decide) (by decide),
    bs_prefix_eq htk (k := 7) (by decide) (by decide),
    momentPipeFastV2With_eq htk hw17 hw2,
    momentPipeFastWith_eq_old htk hw17 hw2]
  simp only [hbs1]
  refine ⟨by simp, ?_⟩
  let J := fun i => tierJ0 tk + tierStride tk * i
  let loF := fun r k i => ∑ b ∈ range (J i + 1 - k), b * F_orb r k b
  let hiF := fun r k i => ∑ b ∈ range (J i + 1), (b + k) * F_orb r k b
  let pLf := fun r i => 420 * loF r 1 i + 140 * loF r 3 i + 84 * loF r 5 i + 60 * loF r 7 i
  let nLf := fun r i => 210 * hiF r 2 i + 105 * hiF r 4 i + 70 * hiF r 6 i
  let pHf := fun r i => 420 * hiF r 1 i + 140 * hiF r 3 i + 84 * hiF r 5 i + 60 * hiF r 7 i
  let nHf := fun r i => 210 * loF r 2 i + 105 * loF r 4 i + 70 * loF r 6 i
  have hmpR : ∀ r < S.d,
      momentPipeWith tk w ((tierCC tk + 131071) / 131072)
        (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1))
        (repeatBitsBin 20 (2 * w) (tierCC tk) ((1 <<< w) - 1))
        (repeatBitsBin 20 128 (tierCC tk + 1) 1)
        (mkSpreadMasks 17 (if tierStride tk = 1 then w else 2 * w) 128)
        (mkFastMasks (tierD tk) 128)
        ((tw.p1.getD r 0 + repeatBitsBin 24 w (tierLenK tk 1) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 1) - 1))
        ((tw.p2.getD r 0 + repeatBitsBin 24 w (tierLenK tk 2) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 2) - 1))
        ((tw.p3.getD r 0 + repeatBitsBin 24 w (tierLenK tk 3) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 3) - 1))
        ((tw.p4.getD r 0 + repeatBitsBin 24 w (tierLenK tk 4) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 4) - 1))
        ((tw.p5.getD r 0 + repeatBitsBin 24 w (tierLenK tk 5) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 5) - 1))
        ((tw.p6.getD r 0 + repeatBitsBin 24 w (tierLenK tk 6) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 6) - 1))
        ((tw.p7.getD r 0 + repeatBitsBin 24 w (tierLenK tk 7) (1 <<< (w - 1))) &&& ((1 <<< tierPrec tk 7) - 1)) =
      (packed 128 (tierNC tk) (pLf r), packed 128 (tierNC tk) (nLf r),
       packed 128 (tierNC tk) (pHf r), packed 128 (tierNC tk) (nHf r)) ∧
      (∀ i < tierNC tk, pLf r i ≤ orbitCap tk ∧ nLf r i ≤ orbitCap tk ∧ pHf r i ≤ orbitCap tk ∧ nHf r i ≤ orbitCap tk) :=
    fun r hr => momentPipeWith_eq htk hw17 hw2 _ _ _ _ _ _ _ (F_orb r) (hForb_lt r hr) (hForb_zero r hr)
      (fun k hk1 hk7 t ht => by interval_cases k <;> exact hlane_dec r hr _ (by decide) (by decide) t ht)
  refine ⟨pLf, nLf, pHf, nHf, ?_, fun r hr => (hmpR r hr).2, ?_⟩
  · intro r hr
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
    have hq := (hmpR r hr).1; rw [hq]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro r hr i hi
    have hJi : J i ≤ tierTopBin tk := by
      have := Nat.mul_le_mul_left (tierStride tk) (show i ≤ tierCC tk by unfold tierNC at hi; omega); dsimp only [J]; omega
    have hbm : ∀ k, 1 ≤ k → k ≤ 7 → ∀ M ≤ tierTopBin tk + 1, ∀ e0,
        ((∑ b ∈ range M, (b + e0) * F_orb r k b : ℕ) : ℤ) -
        ((∑ b ∈ range M, (b + e0) * biasFn tk k b : ℕ) : ℤ) =
        ∑ c ∈ copF, red (ind (c % f)) r * ((∑ b ∈ range M, (b + e0) * count f Bval (logBin (tierR tk)) k c b : ℕ) : ℤ) := by
      intro k hk1 hk7 M hM e0
      have h1 := Cyclo43.MomentLaw.biasMoment M e0 (k * o) (2 ^ (w - 1)) (F_orb r k) (E k r)
        (fun b hb => by
          have hfe := hForb_eq r hr k hk1 hk7 b (by omega)
          unfold biasFn at hfe; split_ifs at hfe ⊢ <;> simpa [w] using hfe)
      have h2 : ((∑ b ∈ range M, (b + e0) * biasFn tk k b : ℕ) : ℤ) =
          ((2 ^ (w - 1) : ℕ) : ℤ) * ∑ b ∈ range M, if k * o ≤ b then ((b + e0 : ℕ) : ℤ) else 0 := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        unfold biasFn; split_ifs <;> simp [w, mul_comm]
      rw [h1, h2, add_sub_cancel_right]
      simp_rw [E, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have hloB : ∀ k, 1 ≤ k → k ≤ 7 → ((loF r k i : ℕ) : ℤ) - ((∑ b ∈ range (J i + 1 - k), b * biasFn tk k b : ℕ) : ℤ) =
        ∑ c ∈ copF, red (ind (c % f)) r * (loSum f Bval (logBin (tierR tk)) k c (J i) : ℤ) := fun k hk1 hk7 => by
      simpa only [loF, loSum, Nat.add_zero] using hbm k hk1 hk7 (J i + 1 - k) (by omega) 0
    have hhiB : ∀ k, 1 ≤ k → k ≤ 7 → ((hiF r k i : ℕ) : ℤ) - ((∑ b ∈ range (J i + 1), (b + k) * biasFn tk k b : ℕ) : ℤ) =
        ∑ c ∈ copF, red (ind (c % f)) r * (hiSum f Bval (logBin (tierR tk)) k c (J i) : ℤ) := fun k hk1 hk7 =>
      hbm k hk1 hk7 (J i + 1) (by omega) k
    have hpull : ∀ (s : Finset ℕ) (u : ℕ → ℤ) (a : ℤ) (g : ℕ → ℤ), ∑ c ∈ s, u c * (a * g c) =
        a * ∑ c ∈ s, u c * g c := fun s u a g => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    dsimp only [red, copF, J] at hloB hhiB
    constructor
    · simp only [pLf, nLf, shortLo420]
      have h1 := hloB 1 (by decide) (by decide); have h3 := hloB 3 (by decide) (by decide)
      have h5 := hloB 5 (by decide) (by decide); have h7 := hloB 7 (by decide) (by decide)
      have h2 := hhiB 2 (by decide) (by decide); have h4 := hhiB 4 (by decide) (by decide)
      have h6 := hhiB 6 (by decide) (by decide)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [hpull]
      rw [← h1, ← h3, ← h5, ← h7, ← h2, ← h4, ← h6]; ring
    · simp only [pHf, nHf, shortHi420]
      have h1 := hhiB 1 (by decide) (by decide); have h3 := hhiB 3 (by decide) (by decide)
      have h5 := hhiB 5 (by decide) (by decide); have h7 := hhiB 7 (by decide) (by decide)
      have h2 := hloB 2 (by decide) (by decide); have h4 := hloB 4 (by decide) (by decide)
      have h6 := hloB 6 (by decide) (by decide)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [hpull]
      rw [← h1, ← h3, ← h5, ← h7, ← h2, ← h4, ← h6]; ring
noncomputable def mkOrbitDataFromQuads {tk f bw : ℕ} (H : CondHist tk f bw) (hbw8 : 8 ≤ bw) (hbw25 : bw ≤ 25)
    (hfw : f ∣ wheel43) (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true) (hHW : HalfWBound tk)
    (qs : List (ℕ × ℕ × ℕ × ℕ)) (hqs : qs = computeOrbitQuads tk f bw H.word S ind) :
    OrbitData (tierOf tk) where
  f := f; hf_pos := H.hf; S := S; ind := ind
  pL := qs.map (·.1); nL := qs.map (·.2.1); pH := qs.map (·.2.2.1); nH := qs.map (·.2.2.2)
  bpL := (biasValOf tk).1; bnL := (biasValOf tk).2.1; bpH := (biasValOf tk).2.2.1; bnH := (biasValOf tk).2.2.2
  pL_fn := Classical.choose (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2
  nL_fn := Classical.choose (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)
  pH_fn := Classical.choose (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2))
  nH_fn := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))
  bpL_fn := fun i => 420 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 1), b * biasFn tk 1 b) +
    140 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 3), b * biasFn tk 3 b) +
     84 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 5), b * biasFn tk 5 b) +
     60 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 7), b * biasFn tk 7 b)
  bnL_fn := fun i => 210 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 2) * biasFn tk 2 b) +
    105 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 4) * biasFn tk 4 b) +
     70 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 6) * biasFn tk 6 b)
  bpH_fn := fun i => 420 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 1) * biasFn tk 1 b) +
    140 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 3) * biasFn tk 3 b) +
     84 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 5) * biasFn tk 5 b) +
     60 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 7) * biasFn tk 7 b)
  bnH_fn := fun i => 210 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 2), b * biasFn tk 2 b) +
    105 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 4), b * biasFn tk 4 b) +
     70 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 6), b * biasFn tk 6 b)
  len_pL := by simp [hqs, (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1]
  len_nL := by simp [hqs, (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1]
  len_pH := by simp [hqs, (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1]
  len_nH := by simp [hqs, (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1]
  pL_eq := fun r hr => by
    have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : qs.length = S.d := hqs ▸ (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))
    rw [hnw, hnc, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map, ← List.getD_eq_getElem qs (0, 0, 0, 0) (hlen.symm ▸ hr), hqs]
    exact (hsp.1 r hr).1
  nL_eq := fun r hr => by
    have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : qs.length = S.d := hqs ▸ (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))
    rw [hnw, hnc, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map, ← List.getD_eq_getElem qs (0, 0, 0, 0) (hlen.symm ▸ hr), hqs]
    exact (hsp.1 r hr).2.1
  pH_eq := fun r hr => by
    have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : qs.length = S.d := hqs ▸ (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))
    rw [hnw, hnc, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map, ← List.getD_eq_getElem qs (0, 0, 0, 0) (hlen.symm ▸ hr), hqs]
    exact (hsp.1 r hr).2.2.1
  nH_eq := fun r hr => by
    have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : qs.length = S.d := hqs ▸ (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).1
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))
    rw [hnw, hnc, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map, ← List.getD_eq_getElem qs (0, 0, 0, 0) (hlen.symm ▸ hr), hqs]
    exact (hsp.1 r hr).2.2.2
  bpL_eq := by have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
               have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
               rw [hnw, hnc, (biasWords_spec htk).1]
  bnL_eq := by have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
               have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
               rw [hnw, hnc, (biasWords_spec htk).1]
  bpH_eq := by have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
               have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
               rw [hnw, hnc, (biasWords_spec htk).1]
  bnH_eq := by have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
               have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
               rw [hnw, hnc, (biasWords_spec htk).1]
  cap := orbitCap tk
  hcap_lt := by have htk := H.htk; have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
                rw [hnw]; interval_cases tk <;> decide
  pL_le := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.1 r hr i (hnc ▸ hi)).1
  nL_le := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.1 r hr i (hnc ▸ hi)).2.1
  pH_le := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.1 r hr i (hnc ▸ hi)).2.2.1
  nH_le := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.1 r hr i (hnc ▸ hi)).2.2.2
  bpL_le := fun i hi => by have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                           exact ((biasWords_spec htk).2 i (hnc ▸ hi)).1
  bnL_le := fun i hi => by have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                           exact ((biasWords_spec htk).2 i (hnc ▸ hi)).2.1
  bpH_le := fun i hi => by have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                           exact ((biasWords_spec htk).2 i (hnc ▸ hi)).2.2.1
  bnH_le := fun i hi => by have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                           exact ((biasWords_spec htk).2 i (hnc ▸ hi)).2.2.2
  specLo := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hB : (tierOf tk).B = Bval := by interval_cases tk <;> rfl
    have hbin : (tierOf tk).bin = logBin (tierR tk) := by interval_cases tk <;> rfl
    have hJ : (tierOf tk).J i = tierJ0 tk + tierStride tk * i := by interval_cases tk <;> rfl
    rw [hB, hbin, hJ]
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.2 r hr i (hnc ▸ hi)).1
  specHi := fun r hr i hi => by
    have htk := H.htk; have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hB : (tierOf tk).B = Bval := by interval_cases tk <;> rfl
    have hbin : (tierOf tk).bin = logBin (tierR tk) := by interval_cases tk <;> rfl
    have hJ : (tierOf tk).J i = tierJ0 tk + tierStride tk * i := by interval_cases tk <;> rfl
    rw [hB, hbin, hJ]
    exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbitQuads_spec H hbw8 hbw25 hfw S hv L ind hhom hHW).2)))).2.2 r hr i (hnc ▸ hi)).2
def allLeWithO (w o a b : ℕ) : Bool :=
  (((o * (1 <<< (w - 1)) + b - a) >>> (w - 1)) &&& o) == o
theorem allLeWithO_rep_eq {w n : ℕ} (hw : 2 ≤ w) (a b : ℕ) :
    allLeWithO w (repeatBits w n 1) a b = allLe w n a b := by
  unfold allLeWithO allLe Cyclo43.Words.slice
  rw [repeatBits_packed (by omega), ← ones_eq w n (by omega),
    mask_eq w n 1 (by omega), show 2 ^ 1 - 1 = 1 by decide, ← ones_eq w n (by omega), Nat.one_shiftLeft]
private theorem allLeWithO_eq {w n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ 20) (a b : ℕ) :
    allLeWithO w (repeatBitsBin 20 w n 1) a b = allLe w n a b := by
  have h1lt : 1 < 2 ^ w := by have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  unfold allLeWithO allLe Cyclo43.Words.slice
  rw [repeatBitsBin_eq 20 w n 1 (by omega) h1lt hn,
    ← ones_eq w n (by omega), mask_eq w n 1 (by omega), show 2 ^ 1 - 1 = 1 by decide,
    ← ones_eq w n (by omega), Nat.one_shiftLeft]
def rowCombGoF : List ℤ → List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, accP, accN => (accP, accN)
  | _, [], _, accP, accN => (accP, accN)
  | _, _, [], accP, accN => (accP, accN)
  | c :: cs, p :: ps, n :: ns, accP, accN =>
    load accP fun accP => load accN fun accN =>
      if c = 0 then rowCombGoF cs ps ns accP accN
      else if 0 < c then rowCombGoF cs ps ns (accP + c.toNat * p) (accN + c.toNat * n)
      else rowCombGoF cs ps ns (accP + (-c).toNat * n) (accN + (-c).toNat * p)
private theorem rowCombGoF_eq : ∀ cs ps ns a b, rowCombGoF cs ps ns a b = rowCombGo cs ps ns a b
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => rfl
  | c :: cs, p :: ps, n :: ns, a, b => by
    unfold rowCombGoF rowCombGo; rw [load_eq, load_eq]; split_ifs <;> exact rowCombGoF_eq ..
def rowCombWF (pList nList : List ℕ) (bp bn : ℕ) (row : List ℤ) : ℕ × ℕ :=
  loadPair (rowCombGoF row pList nList 0 0) fun raw =>
    let net := row.sum
    if 0 ≤ net then (raw.1 + net.toNat * bn, raw.2 + net.toNat * bp)
    else (raw.1 + (-net).toNat * bp, raw.2 + (-net).toNat * bn)
theorem rowCombWF_eq (pList nList : List ℕ) (bp bn : ℕ) (row : List ℤ) :
    rowCombWF pList nList bp bn row = rowCombW pList nList bp bn row := by
  unfold rowCombWF rowCombW; rw [loadPair_eq, rowCombGoF_eq]
def stitchBandsF (nodeW : ℕ) : List ℕ → List ℕ → List ℕ → ℕ
  | [], _, _ => 0 | _, [], _ => 0 | _, _, [] => 0
  | len :: lens, wb :: wbs, th :: ths =>
    load (stitchBandsF nodeW lens wbs ths) fun rest => th * wb + (rest <<< (nodeW * len))
theorem stitchBandsF_eq (nodeW : ℕ) : ∀ lens wbs ths,
    stitchBandsF nodeW lens wbs ths = stitchBands nodeW lens wbs ths
  | [], _, _ => rfl | _ :: _, [], _ => rfl | _ :: _, _ :: _, [] => rfl
  | len :: lens, wb :: wbs, th :: ths => by
    unfold stitchBandsF stitchBands; rw [load_eq, stitchBandsF_eq]
def orbitRowRawOKF (o cap maxTh thrW : ℕ) (pL nL pH nH : List ℕ) (bpL bnL bpH bnH : ℕ) (row : List ℤ) : Bool :=
  let factor := listL1 row + row.sum.natAbs
  if decide (factor * cap + maxTh * 3350000 < 1 <<< 127) then
    loadPair (rowCombWF pL nL bpL bnL row) fun cL =>
    loadPair (rowCombWF pH nH bpH bnH row) fun cH =>
      allLeWithO 128 o cL.1 (cL.2 + thrW) && allLeWithO 128 o cL.2 (cL.1 + thrW) &&
      allLeWithO 128 o cH.1 (cH.2 + thrW) && allLeWithO 128 o cH.2 (cH.1 + thrW)
  else false
theorem orbitRowRawOKF_eq {tk : ℕ} (htk : tk < 4) (maxTh thrW : ℕ)
    (pL nL pH nH : List ℕ) (bpL bnL bpH bnH : ℕ) (row : List ℤ) :
    orbitRowRawOKF (repeatBits 128 (tierNC tk) 1) (orbitCap tk) maxTh thrW pL nL pH nH bpL bnL bpH bnH row =
      orbitRowOK 128 (tierNC tk) 1 (orbitCap tk) 3350000 maxTh thrW pL nL pH nH bpL bnL bpH bnH row := by
  have hnc20 : tierNC tk < 2 ^ 20 := by interval_cases tk <;> decide
  unfold orbitRowRawOKF orbitRowOK
  simp only [Nat.one_mul, loadPair_eq, rowCombWF_eq, allLeWithO_rep_eq (w := 128) (by decide)]

def tierModS (tk : ℕ) : ℕ := if tk = 3 then 4 else 2
def tierModW (tk : ℕ) : ℕ := 4 * tierW tk
def tierModM (tk : ℕ) : ℕ := (tierCC tk + tierModS tk - 1) / tierModS tk
def tierModM1 (tk : ℕ) : ℕ := tierCC tk / tierModS tk
def tierModD (tk : ℕ) : ℕ := if tk = 3 then 16 else tierD tk - 1
def tierModCnt (tk r : ℕ) : ℕ := (tierNC tk + tierModS tk - 1 - r) / tierModS tk

def slice4 (w m4 z : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load z fun z =>
  load (z &&& m4) fun s0 =>
  load ((z >>> w) &&& m4) fun s1 =>
  load ((z >>> (2 * w)) &&& m4) fun s2 =>
  load ((z >>> (3 * w)) &&& m4) fun s3 => (s0, s1, s2, s3)

def shiftQuad (W k : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match k with
  | 0 => s
  | 1 => (s.2.1, s.2.2.1, s.2.2.2, s.1 >>> W)
  | 2 => (s.2.2.1, s.2.2.2, s.1 >>> W, s.2.1 >>> W)
  | 3 => (s.2.2.2, s.1 >>> W, s.2.1 >>> W, s.2.2.1 >>> W)
  | 4 => (s.1 >>> W, s.2.1 >>> W, s.2.2.1 >>> W, s.2.2.2 >>> W)
  | 5 => (s.2.1 >>> W, s.2.2.1 >>> W, s.2.2.2 >>> W, s.1 >>> (2 * W))
  | 6 => (s.2.2.1 >>> W, s.2.2.2 >>> W, s.1 >>> (2 * W), s.2.1 >>> (2 * W))
  | _ => (s.2.2.2 >>> W, s.1 >>> (2 * W), s.2.1 >>> (2 * W), s.2.2.1 >>> (2 * W))

def linQuad4 (m0 m1 a1 a2 a3 a4 : ℕ) (s1 s2 s3 s4 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load ((a1 * s1.1 + a2 * s2.1 + a3 * s3.1 + a4 * s4.1) &&& m0) fun c0 =>
  load ((a1 * s1.2.1 + a2 * s2.2.1 + a3 * s3.2.1 + a4 * s4.2.1) &&& m1) fun c1 =>
  load ((a1 * s1.2.2.1 + a2 * s2.2.2.1 + a3 * s3.2.2.1 + a4 * s4.2.2.1) &&& m1) fun c2 =>
  load ((a1 * s1.2.2.2 + a2 * s2.2.2.2 + a3 * s3.2.2.2 + a4 * s4.2.2.2) &&& m1) fun c3 =>
    (c0, c1, c2, c3)

def linQuad3 (m0 m1 a1 a2 a3 : ℕ) (s1 s2 s3 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load ((a1 * s1.1 + a2 * s2.1 + a3 * s3.1) &&& m0) fun c0 =>
  load ((a1 * s1.2.1 + a2 * s2.2.1 + a3 * s3.2.1) &&& m1) fun c1 =>
  load ((a1 * s1.2.2.1 + a2 * s2.2.2.1 + a3 * s3.2.2.1) &&& m1) fun c2 =>
  load ((a1 * s1.2.2.2 + a2 * s2.2.2.2 + a3 * s3.2.2.2) &&& m1) fun c3 =>
    (c0, c1, c2, c3)

def linQuad2 (m0 m1 a1 a2 : ℕ) (s1 s2 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load ((a1 * s1.1 + a2 * s2.1) &&& m0) fun c0 =>
  load ((a1 * s1.2.1 + a2 * s2.2.1) &&& m1) fun c1 =>
  load ((a1 * s1.2.2.1 + a2 * s2.2.2.1) &&& m1) fun c2 =>
  load ((a1 * s1.2.2.2 + a2 * s2.2.2.2) &&& m1) fun c3 =>
    (c0, c1, c2, c3)

def linQuad4Sum (m0 m1 a : ℕ) (s1 s2 s3 s4 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load ((a * (s1.1 + s2.1 + s3.1 + s4.1)) &&& m0) fun c0 =>
  load ((a * (s1.2.1 + s2.2.1 + s3.2.1 + s4.2.1)) &&& m1) fun c1 =>
  load ((a * (s1.2.2.1 + s2.2.2.1 + s3.2.2.1 + s4.2.2.1)) &&& m1) fun c2 =>
  load ((a * (s1.2.2.2 + s2.2.2.2 + s3.2.2.2 + s4.2.2.2)) &&& m1) fun c3 =>
    (c0, c1, c2, c3)

def linQuad3Sum (m0 m1 a : ℕ) (s1 s2 s3 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load ((a * (s1.1 + s2.1 + s3.1)) &&& m0) fun c0 =>
  load ((a * (s1.2.1 + s2.2.1 + s3.2.1)) &&& m1) fun c1 =>
  load ((a * (s1.2.2.1 + s2.2.2.1 + s3.2.2.1)) &&& m1) fun c2 =>
  load ((a * (s1.2.2.2 + s2.2.2.2 + s3.2.2.2)) &&& m1) fun c3 =>
    (c0, c1, c2, c3)

def pairQuad4 (m0 m1 a1 a3 a5 a7 b1 b3 b5 b7 : ℕ) (s1 s3 s5 s7 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load (s1.1 + s1.2.1) fun c10 => load (s3.1 + s3.2.1) fun c30 => load (s5.1 + s5.2.1) fun c50 => load (s7.1 + s7.2.1) fun c70 =>
  load (s1.2.2.1 + s1.2.2.2) fun c11 => load (s3.2.2.1 + s3.2.2.2) fun c31 => load (s5.2.2.1 + s5.2.2.2) fun c51 => load (s7.2.2.1 + s7.2.2.2) fun c71 =>
  load ((a1 * c10 + a3 * c30 + a5 * c50 + a7 * c70) &&& m0) fun c0 =>
  load ((a1 * c11 + a3 * c31 + a5 * c51 + a7 * c71) &&& m1) fun c1 =>
  load ((b1 * c10 + b3 * c30 + b5 * c50 + b7 * c70 + a1 * s1.2.1 + a3 * s3.2.1 + a5 * s5.2.1 + a7 * s7.2.1) &&& m0) fun r0 =>
  load ((b1 * c11 + b3 * c31 + b5 * c51 + b7 * c71 + a1 * s1.2.2.2 + a3 * s3.2.2.2 + a5 * s5.2.2.2 + a7 * s7.2.2.2) &&& m1) fun r1 =>
    (c0, c1, r0, r1)

def pairQuad3 (m0 m1 a2 a4 a6 b2 b4 b6 : ℕ) (s2 s4 s6 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load (s2.1 + s2.2.1) fun c20 => load (s4.1 + s4.2.1) fun c40 => load (s6.1 + s6.2.1) fun c60 =>
  load (s2.2.2.1 + s2.2.2.2) fun c21 => load (s4.2.2.1 + s4.2.2.2) fun c41 => load (s6.2.2.1 + s6.2.2.2) fun c61 =>
  load ((a2 * c20 + a4 * c40 + a6 * c60) &&& m0) fun c0 =>
  load ((a2 * c21 + a4 * c41 + a6 * c61) &&& m1) fun c1 =>
  load ((b2 * c20 + b4 * c40 + b6 * c60 + a2 * s2.2.1 + a4 * s4.2.1 + a6 * s6.2.1) &&& m0) fun r0 =>
  load ((b2 * c21 + b4 * c41 + b6 * c61 + a2 * s2.2.2.2 + a4 * s4.2.2.2 + a6 * s6.2.2.2) &&& m1) fun r1 =>
    (c0, c1, r0, r1)

def combMod4 (W qm m maskM0 maskM1 oW : ℕ) (fm : List (ℕ × ℕ))
    (low : ℕ) (cq rq : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  load (qm * cq.1 + rq.1 + 4 * fastWithV2 fm cq.1) fun y0 =>
  load (qm * cq.2.1 + rq.2.1 + cq.2.1 + 4 * fastWithV2 fm cq.2.1) fun y1 =>
  load (qm * cq.2.2.1 + rq.2.2.1 + 2 * cq.2.2.1 + 4 * fastWithV2 fm cq.2.2.1) fun y2 =>
  load (qm * cq.2.2.2 + rq.2.2.2 + 3 * cq.2.2.2 + 4 * fastWithV2 fm cq.2.2.2) fun y3 =>
  load (y0 + y1 + y2 + y3) fun ySum =>
  load (prefixWF W m ySum <<< W) fun p0Sh =>
  load ((low * oW + p0Sh) &&& maskM0) fun n0 =>
  load ((n0 + y0) &&& maskM0) fun n1 =>
  load ((n1 + y1) &&& maskM1) fun n2 =>
  load ((n2 + y2) &&& maskM1) fun n3 => [n0, n1, n2, n3]

def combMod2 (W qm m maskC0 maskC1 oW : ℕ) (fm : List (ℕ × ℕ))
    (low : ℕ) (cr : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  load (qm * cr.1 + cr.2.2.1 + 4 * fastWithV2 fm cr.1) fun y0 =>
  load (qm * cr.2.1 + cr.2.2.2 + 2 * cr.2.1 + 4 * fastWithV2 fm cr.2.1) fun y1 =>
  load (y0 + y1) fun ySum =>
  load (prefixWF W m ySum <<< W) fun p0Sh =>
  load ((low * oW + p0Sh) &&& maskC0) fun n0 =>
  load ((n0 + y0) &&& maskC1) fun n1 => [n0, n1]

def momentPipeModWith (tk w W m maskM0 maskM1 maskC0 maskC1 mLow m4 oW : ℕ)
    (fm : List (ℕ × ℕ)) (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let Q := tierJ0 tk + 1; let o := tierO tk
  load ((1 <<< w) - 1) fun maskW =>
  loadPair (lowSums4With w mLow (Q - 1 - 1 * o) x1) fun ls1 =>
  loadPair (lowSums4With w mLow (Q - 3 - 3 * o) x3) fun ls3 =>
  loadPair (lowSums4With w mLow (Q - 5 - 5 * o) x5) fun ls5 =>
  loadPair (lowSums4With w mLow (Q - 7 - 7 * o) x7) fun ls7 =>
  loadPair (lowSums4With w mLow (Q - 2 - 2 * o) x2) fun ls2 =>
  loadPair (lowSums4With w mLow (Q - 4 - 4 * o) x4) fun ls4 =>
  loadPair (lowSums4With w mLow (Q - 6 - 6 * o) x6) fun ls6 =>
  load (420 * (1 * o * ls1.1 + ls1.2) + 140 * (3 * o * ls3.1 + ls3.2) +
         84 * (5 * o * ls5.1 + ls5.2) +  60 * (7 * o * ls7.1 + ls7.2)) fun lowPL =>
  load (210 * ((2 * o + 2) * ls2.1 + ls2.2 + lowTailGo w maskW (2 * o) (Q - 2 - 2 * o) 2 x2 2 0) +
        105 * ((4 * o + 4) * ls4.1 + ls4.2 + lowTailGo w maskW (4 * o) (Q - 4 - 4 * o) 4 x4 4 0) +
         70 * ((6 * o + 6) * ls6.1 + ls6.2 + lowTailGo w maskW (6 * o) (Q - 6 - 6 * o) 6 x6 6 0)) fun lowNL =>
  load (420 * ((1 * o + 1) * ls1.1 + ls1.2 + lowTailGo w maskW (1 * o) (Q - 1 - 1 * o) 1 x1 1 0) +
        140 * ((3 * o + 3) * ls3.1 + ls3.2 + lowTailGo w maskW (3 * o) (Q - 3 - 3 * o) 3 x3 3 0) +
         84 * ((5 * o + 5) * ls5.1 + ls5.2 + lowTailGo w maskW (5 * o) (Q - 5 - 5 * o) 5 x5 5 0) +
         60 * ((7 * o + 7) * ls7.1 + ls7.2 + lowTailGo w maskW (7 * o) (Q - 7 - 7 * o) 7 x7 7 0)) fun lowPH =>
  load (210 * (2 * o * ls2.1 + ls2.2) + 105 * (4 * o * ls4.1 + ls4.2) +
         70 * (6 * o * ls6.1 + ls6.2)) fun lowNH =>
  if st = 1 then
    loadQuad (slice4 w m4 (streamLenF w (cc + 1) (Q - 1 - 1 * o) 0 x1)) fun s1 =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 3) (Q - 3 - 3 * o) 0 x3)) fun s3 =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 5) (Q - 5 - 5 * o) 0 x5)) fun s5 =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 7) (Q - 7 - 7 * o) 0 x7)) fun s7 =>
    loadQuad (linQuad4 maskM0 maskM1 420 140 84 60 s1 s3 s5 s7) fun cPL =>
    loadQuad (linQuad3 maskM0 maskM1 2520 560 168 s1 s3 s5) fun rPL =>
    loadList (combMod4 W (Q - 7) m maskM0 maskM1 oW fm lowPL cPL rPL) fun pL =>
    let h1 := shiftQuad W 1 s1; let h3 := shiftQuad W 3 s3; let h5 := shiftQuad W 5 s5; let h7 := shiftQuad W 7 s7
    loadQuad (linQuad4 maskM0 maskM1 420 140 84 60 h1 h3 h5 h7) fun cPH =>
    loadQuad (linQuad4Sum maskM0 maskM1 420 h1 h3 h5 h7) fun rPH =>
    loadList (combMod4 W Q m maskM0 maskM1 oW fm lowPH cPH rPH) fun pH =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 2) (Q - 2 - 2 * o) 0 x2)) fun s2 =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 4) (Q - 4 - 4 * o) 0 x4)) fun s4 =>
    loadQuad (slice4 w m4 (streamLenF w (cc + 6) (Q - 6 - 6 * o) 0 x6)) fun s6 =>
    let t2 := shiftQuad W 2 s2; let t4 := shiftQuad W 4 s4; let t6 := shiftQuad W 6 s6
    loadQuad (linQuad3 maskM0 maskM1 210 105 70 t2 t4 t6) fun cNL =>
    loadQuad (linQuad3Sum maskM0 maskM1 420 t2 t4 t6) fun rNL =>
    loadList (combMod4 W Q m maskM0 maskM1 oW fm lowNL cNL rNL) fun nL =>
    loadQuad (linQuad3 maskM0 maskM1 210 105 70 s2 s4 s6) fun cNH =>
    loadQuad (linQuad2 maskM0 maskM1 840 210 s2 s4) fun rNH =>
    loadList (combMod4 W (Q - 6) m maskM0 maskM1 oW fm lowNH cNH rNH) fun nH =>
      (pL, nL, pH, nH)
  else
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 1) (Q - 1 - 1 * o) 0 x1)) fun s1 =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 3) (Q - 3 - 3 * o) 0 x3)) fun s3 =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 5) (Q - 5 - 5 * o) 0 x5)) fun s5 =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 7) (Q - 7 - 7 * o) 0 x7)) fun s7 =>
    loadQuad (pairQuad4 maskM0 maskM1 420 140 84 60 2520 560 168 0 s1 s3 s5 s7) fun crPL =>
    loadList (combMod2 W (Q - 7) m maskC0 maskC1 oW fm lowPL crPL) fun pL =>
    let h1 := shiftQuad W 1 s1; let h3 := shiftQuad W 3 s3; let h5 := shiftQuad W 5 s5; let h7 := shiftQuad W 7 s7
    loadQuad (pairQuad4 maskM0 maskM1 420 140 84 60 420 420 420 420 h1 h3 h5 h7) fun crPH =>
    loadList (combMod2 W Q m maskC0 maskC1 oW fm lowPH crPH) fun pH =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 2) (Q - 2 - 2 * o) 0 x2)) fun s2 =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 4) (Q - 4 - 4 * o) 0 x4)) fun s4 =>
    loadQuad (slice4 w m4 (streamLenF w (2 * cc + 6) (Q - 6 - 6 * o) 0 x6)) fun s6 =>
    let t2 := shiftQuad W 2 s2; let t4 := shiftQuad W 4 s4; let t6 := shiftQuad W 6 s6
    loadQuad (pairQuad3 maskM0 maskM1 210 105 70 420 420 420 t2 t4 t6) fun crNL =>
    loadList (combMod2 W Q m maskC0 maskC1 oW fm lowNL crNL) fun nL =>
    loadQuad (pairQuad3 maskM0 maskM1 210 105 70 840 210 0 s2 s4 s6) fun crNH =>
    loadList (combMod2 W (Q - 6) m maskC0 maskC1 oW fm lowNH crNH) fun nH =>
      (pL, nL, pH, nH)

def biasCombMod (tk W m maskM0 maskM1 maskC0 maskC1 oW o_m o_m1 fw0 fw1 : ℕ) (low cY cC : ℕ) : List ℕ :=
  if tk = 3 then
    load (cY * o_m + (4 * cC) * fw0) fun y0 =>
    load ((cY + cC) * o_m1 + (4 * cC) * fw1) fun y1 =>
    load ((cY + 2 * cC) * o_m1 + (4 * cC) * fw1) fun y2 =>
    load ((cY + 3 * cC) * o_m1 + (4 * cC) * fw1) fun y3 =>
    load (y0 + y1 + y2 + y3) fun ySum =>
    load (prefixWF W m ySum <<< W) fun p0Sh =>
    load ((low * oW + p0Sh) &&& maskM0) fun n0 =>
    load ((n0 + y0) &&& maskM0) fun n1 =>
    load ((n1 + y1) &&& maskM1) fun n2 =>
    load ((n2 + y2) &&& maskM1) fun n3 => [n0, n1, n2, n3]
  else
    load (cY * o_m + (4 * cC) * fw0) fun y0 =>
    load ((cY + 2 * cC) * o_m1 + (4 * cC) * fw1) fun y1 =>
    load (y0 + y1) fun ySum =>
    load (prefixWF W m ySum <<< W) fun p0Sh =>
    load ((low * oW + p0Sh) &&& maskC0) fun n0 =>
    load ((n0 + y0) &&& maskC1) fun n1 => [n0, n1]

def computeBiasModWith (tk W m maskM0 maskM1 maskC0 maskC1 oW o_m o_m1 : ℕ) (fm : List (ℕ × ℕ)) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  let st := tierStride tk; let Q := tierJ0 tk + 1; let o := tierO tk; let B := 1 <<< (tierW tk - 1)
  load (fastWithV2 fm o_m) fun fw0 =>
  load (fw0 &&& maskM1) fun fw1 =>
  let bc4 (Q1 Q3 Q5 Q7 e1 e3 e5 e7 : ℕ) :=
    let s1 := biasStep st Q1 (1 * o) e1 B; let s3 := biasStep st Q3 (3 * o) e3 B
    let s5 := biasStep st Q5 (5 * o) e5 B; let s7 := biasStep st Q7 (7 * o) e7 B
    biasCombMod tk W m maskM0 maskM1 maskC0 maskC1 oW o_m o_m1 fw0 fw1
      (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1)
      (420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1)
      (420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2)
  let bc3 (Q2 Q4 Q6 e2 e4 e6 : ℕ) :=
    let s2 := biasStep st Q2 (2 * o) e2 B; let s4 := biasStep st Q4 (4 * o) e4 B
    let s6 := biasStep st Q6 (6 * o) e6 B
    biasCombMod tk W m maskM0 maskM1 maskC0 maskC1 oW o_m o_m1 fw0 fw1
      (210 * s2.1 + 105 * s4.1 + 70 * s6.1)
      (210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1)
      (210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2)
  loadList (bc4 (Q - 1) (Q - 3) (Q - 5) (Q - 7) 0 0 0 0) fun bpL =>
  loadList (bc3 Q Q Q 2 4 6) fun bnL =>
  loadList (bc4 Q Q Q Q 1 3 5 7) fun bpH =>
  loadList (bc3 (Q - 2) (Q - 4) (Q - 6) 0 0 0) fun bnH =>
    (bpL, bnL, bpH, bnH)


theorem mkFastMasksL_eq_m : ∀ d w, mkFastMasksL d w = mkFastMasks d w
  | 0, _ => rfl
  | d + 1, w => by unfold mkFastMasksL mkFastMasks; rw [load_eq, load_eq, patMaskL_eq, mkFastMasksL_eq_m]

private theorem packed_group4 {w L : ℕ} (g : ℕ → ℕ) :
    packed w (4 * L) g =
      packed (4 * w) L (fun j => g (4 * j) + g (4 * j + 1) * 2 ^ w + g (4 * j + 2) * 2 ^ (2 * w) + g (4 * j + 3) * 2 ^ (3 * w)) := by
  induction L with
  | zero => simp [packed, word]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by ring
    unfold packed word at ih ⊢
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hp : (2 ^ (4 * w)) ^ k = (2 ^ w) ^ (4 * k) := by rw [← pow_mul, ← pow_mul]; ring_nf
    have h1 : (2 ^ w) ^ (4 * k + 1) = (2 ^ w) ^ (4 * k) * 2 ^ w := by rw [pow_succ]
    have h2 : (2 ^ w) ^ (4 * k + 2) = (2 ^ w) ^ (4 * k) * 2 ^ (2 * w) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have h3 : (2 ^ w) ^ (4 * k + 3) = (2 ^ w) ^ (4 * k) * 2 ^ (3 * w) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hp, show 4 * k + 1 + 1 = 4 * k + 2 by ring, show 4 * k + 2 + 1 = 4 * k + 3 by ring, h1, h2, h3]
    ring

private theorem group4_lt {w a b c d : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w) (hd : d < 2 ^ w) :
    a + b * 2 ^ w + c * 2 ^ (2 * w) + d * 2 ^ (3 * w) < 2 ^ (4 * w) := by
  have p2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add, Nat.two_mul]
  have p3 : 2 ^ (3 * w) = 2 ^ w * 2 ^ (2 * w) := by rw [← pow_add]; congr 1; omega
  have p4 : 2 ^ (4 * w) = 2 ^ w * 2 ^ (3 * w) := by rw [← pow_add]; congr 1; omega
  have h1 : a + b * 2 ^ w < 2 ^ (2 * w) := by rw [p2]; have := Nat.mul_le_mul_right (2 ^ w) hb; rw [Nat.succ_mul] at this; omega
  have h2 : a + b * 2 ^ w + c * 2 ^ (2 * w) < 2 ^ (3 * w) := by rw [p3]; have := Nat.mul_le_mul_right (2 ^ (2 * w)) hc; rw [Nat.succ_mul] at this; omega
  rw [p4]; have := Nat.mul_le_mul_right (2 ^ (3 * w)) hd; rw [Nat.succ_mul] at this; omega

private theorem group4_digit {w a b c d : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w) (hd : d < 2 ^ w) :
    let v := a + b * 2 ^ w + c * 2 ^ (2 * w) + d * 2 ^ (3 * w)
    v % 2 ^ w = a ∧ (v >>> w) % 2 ^ w = b ∧ (v >>> (2 * w)) % 2 ^ w = c ∧ (v >>> (3 * w)) % 2 ^ w = d := by
  intro v
  have p1 : 0 < 2 ^ w := Nat.two_pow_pos w
  have p2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add, Nat.two_mul]
  have p3 : 2 ^ (3 * w) = 2 ^ w * 2 ^ (2 * w) := by rw [← pow_add]; congr 1; omega
  have h0 : v = a + (b + c * 2 ^ w + d * 2 ^ (2 * w)) * 2 ^ w := by dsimp only [v]; rw [p2, p3]; ring
  have h1 : v >>> w = b + (c + d * 2 ^ w) * 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow, h0, Nat.add_mul_div_right _ _ p1, Nat.div_eq_of_lt ha, Nat.zero_add, p2]; ring
  have h2 : v >>> (2 * w) = c + d * 2 ^ w := by
    rw [show 2 * w = w + w by omega, Nat.shiftRight_add, h1, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ p1, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h3 : v >>> (3 * w) = d := by
    rw [show 3 * w = 2 * w + w by omega, Nat.shiftRight_add, h2, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ p1, Nat.div_eq_of_lt hc, Nat.zero_add]
  exact ⟨by rw [h0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha],
         by rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb],
         by rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
         by rw [h3, Nat.mod_eq_of_lt hd]⟩

theorem slice4_packed {w N L : ℕ} (hw : 0 < w) (hNL : N ≤ 4 * L) (g : ℕ → ℕ) (hfit : Fits w N g) :
    let g0 := fun t => if t < N then g t else 0
    slice4 w (repeatBits (4 * w) L ((1 <<< w) - 1)) (packed w N g) =
      (packed (4 * w) L (fun j => g0 (4 * j)),
       packed (4 * w) L (fun j => g0 (4 * j + 1)),
       packed (4 * w) L (fun j => g0 (4 * j + 2)),
       packed (4 * w) L (fun j => g0 (4 * j + 3))) := by
  intro g0
  have hg0 : ∀ t, g0 t < 2 ^ w := fun t => by dsimp only [g0]; split_ifs with ht; exact hfit t ht; exact Nat.two_pow_pos w
  have hpk : packed w N g = packed (4 * w) L (fun j =>
      g0 (4 * j) + g0 (4 * j + 1) * 2 ^ w + g0 (4 * j + 2) * 2 ^ (2 * w) + g0 (4 * j + 3) * 2 ^ (3 * w)) := by
    rw [packed_pad_zero w N (4 * L) hNL g, packed_group4]
  have hfit4 : Fits (4 * w) L (fun j =>
      g0 (4 * j) + g0 (4 * j + 1) * 2 ^ w + g0 (4 * j + 2) * 2 ^ (2 * w) + g0 (4 * j + 3) * 2 ^ (3 * w)) :=
    fun j _ => group4_lt (hg0 _) (hg0 _) (hg0 _) (hg0 _)
  unfold slice4; simp only [load_eq]
  rw [repeatBits_mask (show 0 < 4 * w by omega), hpk]
  have hsl : ∀ s, s + w ≤ 4 * w →
      ((packed (4 * w) L (fun j => g0 (4 * j) + g0 (4 * j + 1) * 2 ^ w + g0 (4 * j + 2) * 2 ^ (2 * w) + g0 (4 * j + 3) * 2 ^ (3 * w)) >>> s) &&& mask (4 * w) L w) =
      packed (4 * w) L (fun j => ((g0 (4 * j) + g0 (4 * j + 1) * 2 ^ w + g0 (4 * j + 2) * 2 ^ (2 * w) + g0 (4 * j + 3) * 2 ^ (3 * w)) >>> s) % 2 ^ w) :=
    fun s hs => slice_eq (show 0 < 4 * w by omega) s w _ hfit4 (by omega)
  have hs0 := hsl 0 (by omega); simp only [Nat.shiftRight_zero] at hs0
  rw [hs0, hsl w (by omega), hsl (2 * w) (by omega), hsl (3 * w) (by omega)]
  refine Prod.ext (pack_congr _ _ fun j _ => (group4_digit (hg0 (4 * j)) (hg0 (4 * j + 1)) (hg0 (4 * j + 2)) (hg0 (4 * j + 3))).1)
    (Prod.ext (pack_congr _ _ fun j _ => (group4_digit (hg0 (4 * j)) (hg0 (4 * j + 1)) (hg0 (4 * j + 2)) (hg0 (4 * j + 3))).2.1)
      (Prod.ext (pack_congr _ _ fun j _ => (group4_digit (hg0 (4 * j)) (hg0 (4 * j + 1)) (hg0 (4 * j + 2)) (hg0 (4 * j + 3))).2.2.1)
        (pack_congr _ _ fun j _ => (group4_digit (hg0 (4 * j)) (hg0 (4 * j + 1)) (hg0 (4 * j + 2)) (hg0 (4 * j + 3))).2.2.2)))

theorem shiftQuad_pad {W L k : ℕ} (hL : 2 ≤ L) (hk : k ≤ 7) (g : ℕ → ℕ)
    (hfit : ∀ t < 4 * L, g t < 2 ^ W) :
    ∃ g0 g1 g2 g3 : ℕ → ℕ,
      (∀ j < L, g0 j ≤ g (4 * j + k) ∧ g1 j ≤ g (4 * j + k + 1) ∧ g2 j ≤ g (4 * j + k + 2) ∧ g3 j ≤ g (4 * j + k + 3)) ∧
      (∀ j < L - 2, g0 j = g (4 * j + k) ∧ g1 j = g (4 * j + k + 1) ∧ g2 j = g (4 * j + k + 2) ∧ g3 j = g (4 * j + k + 3)) ∧
      shiftQuad W k (packed W L (fun j => g (4 * j)), packed W L (fun j => g (4 * j + 1)),
                     packed W L (fun j => g (4 * j + 2)), packed W L (fun j => g (4 * j + 3))) =
        (packed W L g0, packed W L g1, packed W L g2, packed W L g3) := by
  have hsh : ∀ q (hq : q ≤ 2) (a : ℕ) (ha : a < 4),
      packed W L (fun j => g (4 * j + a)) >>> (q * W) =
        packed W L (fun j => if j < L - q then g (4 * j + (4 * q + a)) else 0) := fun q hq a ha => by
    have h1 := packed_shr_k (w := W) (k := q) (n := L - q) (fun j => g (4 * j + a)) (fun j hj => hfit _ (by omega))
    rw [show q + (L - q) = L by omega, Nat.mul_comm W q] at h1
    rw [h1, packed_pad_zero W (L - q) L (by omega)]
    exact pack_congr W L fun j _ => by split_ifs; congr 1; omega; rfl
  have hsh0 : ∀ a < 4, packed W L (fun j => g (4 * j + a)) = packed W L (fun j => if j < L - 0 then g (4 * j + a) else 0) :=
    fun a ha => by simpa only [Nat.zero_mul, Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using hsh 0 (by decide) a ha
  have hsh1 : ∀ a < 4, packed W L (fun j => g (4 * j + a)) >>> W = packed W L (fun j => if j < L - 1 then g (4 * j + (4 + a)) else 0) :=
    fun a ha => by simpa only [Nat.one_mul, Nat.mul_one] using hsh 1 (by decide) a ha
  have hsh2 : ∀ a < 4, packed W L (fun j => g (4 * j + a)) >>> (2 * W) = packed W L (fun j => if j < L - 2 then g (4 * j + (8 + a)) else 0) :=
    fun a ha => hsh 2 (by decide) a ha
  have mk4 : ∀ q0 q1 q2 q3 (hq0 : q0 ≤ 2) (hq1 : q1 ≤ 2) (hq2 : q2 ≤ 2) (hq3 : q3 ≤ 2) (e0 e1 e2 e3 : ℕ),
      e0 = k → e1 = k + 1 → e2 = k + 2 → e3 = k + 3 →
      shiftQuad W k (packed W L (fun j => g (4 * j)), packed W L (fun j => g (4 * j + 1)),
                     packed W L (fun j => g (4 * j + 2)), packed W L (fun j => g (4 * j + 3))) =
        (packed W L (fun j => if j < L - q0 then g (4 * j + e0) else 0),
         packed W L (fun j => if j < L - q1 then g (4 * j + e1) else 0),
         packed W L (fun j => if j < L - q2 then g (4 * j + e2) else 0),
         packed W L (fun j => if j < L - q3 then g (4 * j + e3) else 0)) →
      ∃ g0 g1 g2 g3 : ℕ → ℕ,
        (∀ j < L, g0 j ≤ g (4 * j + k) ∧ g1 j ≤ g (4 * j + k + 1) ∧ g2 j ≤ g (4 * j + k + 2) ∧ g3 j ≤ g (4 * j + k + 3)) ∧
        (∀ j < L - 2, g0 j = g (4 * j + k) ∧ g1 j = g (4 * j + k + 1) ∧ g2 j = g (4 * j + k + 2) ∧ g3 j = g (4 * j + k + 3)) ∧
        shiftQuad W k (packed W L (fun j => g (4 * j)), packed W L (fun j => g (4 * j + 1)),
                       packed W L (fun j => g (4 * j + 2)), packed W L (fun j => g (4 * j + 3))) =
          (packed W L g0, packed W L g1, packed W L g2, packed W L g3) := by
    intro q0 q1 q2 q3 hq0 hq1 hq2 hq3 e0 e1 e2 e3 he0 he1 he2 he3 hEq
    subst e0; subst e1; subst e2; subst e3
    refine ⟨_, _, _, _, fun j _ => ⟨by split_ifs <;> omega,
      by rw [show 4 * j + (k + 1) = 4 * j + k + 1 by omega]; split_ifs <;> omega,
      by rw [show 4 * j + (k + 2) = 4 * j + k + 2 by omega]; split_ifs <;> omega,
      by rw [show 4 * j + (k + 3) = 4 * j + k + 3 by omega]; split_ifs <;> omega⟩,
      fun j hj => ⟨by simp only [show j < L - q0 by omega, ite_true],
        by simp only [show j < L - q1 by omega, ite_true, show 4 * j + (k + 1) = 4 * j + k + 1 by omega],
        by simp only [show j < L - q2 by omega, ite_true, show 4 * j + (k + 2) = 4 * j + k + 2 by omega],
        by simp only [show j < L - q3 by omega, ite_true, show 4 * j + (k + 3) = 4 * j + k + 3 by omega]⟩, hEq⟩
  have a0 := hsh0 0 (by decide); have a1 := hsh0 1 (by decide); have a2 := hsh0 2 (by decide); have a3 := hsh0 3 (by decide)
  have b0 := hsh1 0 (by decide); have b1 := hsh1 1 (by decide); have b2 := hsh1 2 (by decide); have b3 := hsh1 3 (by decide)
  have c0 := hsh2 0 (by decide); have c1 := hsh2 1 (by decide); have c2 := hsh2 2 (by decide)
  interval_cases k
  · exact mk4 0 0 0 0 (by decide) (by decide) (by decide) (by decide) 0 1 2 3 rfl rfl rfl rfl (Prod.ext a0 (Prod.ext a1 (Prod.ext a2 a3)))
  · exact mk4 0 0 0 1 (by decide) (by decide) (by decide) (by decide) 1 2 3 4 rfl rfl rfl rfl (Prod.ext a1 (Prod.ext a2 (Prod.ext a3 b0)))
  · exact mk4 0 0 1 1 (by decide) (by decide) (by decide) (by decide) 2 3 4 5 rfl rfl rfl rfl (Prod.ext a2 (Prod.ext a3 (Prod.ext b0 b1)))
  · exact mk4 0 1 1 1 (by decide) (by decide) (by decide) (by decide) 3 4 5 6 rfl rfl rfl rfl (Prod.ext a3 (Prod.ext b0 (Prod.ext b1 b2)))
  · exact mk4 1 1 1 1 (by decide) (by decide) (by decide) (by decide) 4 5 6 7 rfl rfl rfl rfl (Prod.ext b0 (Prod.ext b1 (Prod.ext b2 b3)))
  · exact mk4 1 1 1 2 (by decide) (by decide) (by decide) (by decide) 5 6 7 8 rfl rfl rfl rfl (Prod.ext b1 (Prod.ext b2 (Prod.ext b3 c0)))
  · exact mk4 1 1 2 2 (by decide) (by decide) (by decide) (by decide) 6 7 8 9 rfl rfl rfl rfl (Prod.ext b2 (Prod.ext b3 (Prod.ext c0 c1)))
  · exact mk4 1 2 2 2 (by decide) (by decide) (by decide) (by decide) 7 8 9 10 rfl rfl rfl rfl (Prod.ext b3 (Prod.ext c0 (Prod.ext c1 c2)))

private theorem total_group4 (y : ℕ → ℕ) : ∀ j,
    total (fun t => y (4 * t) + y (4 * t + 1) + y (4 * t + 2) + y (4 * t + 3)) j = total y (4 * j)
  | 0 => rfl
  | j + 1 => by
    have ih := total_group4 y j; unfold total at ih ⊢
    rw [Finset.sum_range_succ, ih, show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 4 * j + 1 + 1 = 4 * j + 2 by ring, show 4 * j + 2 + 1 = 4 * j + 3 by ring]; ring

private theorem total_group2 (y : ℕ → ℕ) : ∀ j,
    total (fun t => y (2 * t) + y (2 * t + 1)) j = total y (2 * j)
  | 0 => rfl
  | j + 1 => by
    have ih := total_group2 y j; unfold total at ih ⊢
    rw [Finset.sum_range_succ, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

theorem total_mono (y : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : total y a ≤ total y b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem combMod4_core {W m m1 cc : ℕ} (hW : 0 < W) (hcc : cc = 4 * m1 + 1) (hm : m = m1 + 1)
    (low : ℕ) (y : ℕ → ℕ)
    (hsmall : total y cc < 2 ^ W - 1) (hlow_lt : low + total y cc < 2 ^ W) :
    let y0 := packed W m (fun j => y (4 * j))
    let y1 := packed W m1 (fun j => y (4 * j + 1))
    let y2 := packed W m1 (fun j => y (4 * j + 2))
    let y3 := packed W m1 (fun j => y (4 * j + 3))
    let p0Sh := prefixWF W m (y0 + y1 + y2 + y3) <<< W
    let lo := low * repeatBits W (m + 1) 1
    let maskM0 := (1 <<< (W * m)) - 1
    let maskM1 := (1 <<< (W * m1)) - 1
    let n0 := (lo + p0Sh) &&& maskM0
    let n1 := (n0 + y0) &&& maskM0
    let n2 := (n1 + y1) &&& maskM1
    let n3 := (n2 + y2) &&& maskM1
    n0 = packed W m (fun j => low + total y (4 * j)) ∧
    n1 = packed W m (fun j => low + total y (4 * j + 1)) ∧
    n2 = packed W m1 (fun j => low + total y (4 * j + 2)) ∧
    n3 = packed W m1 (fun j => low + total y (4 * j + 3)) := by
  intro y0 y1 y2 y3 p0Sh lo maskM0 maskM1 n0 n1 n2 n3
  let z := fun j => y (4 * j) + (if j < m1 then y (4 * j + 1) else 0) +
    (if j < m1 then y (4 * j + 2) else 0) + (if j < m1 then y (4 * j + 3) else 0)
  have hsum_y : y0 + y1 + y2 + y3 = packed W m z := by
    dsimp only [y0, y1, y2, y3]
    rw [packed_pad_zero W m1 m (by omega) (fun j => y (4 * j + 1)),
        packed_pad_zero W m1 m (by omega) (fun j => y (4 * j + 2)),
        packed_pad_zero W m1 m (by omega) (fun j => y (4 * j + 3)),
        pack_add, pack_add, pack_add]
  have htz : ∀ j ≤ m1, total z j = total y (4 * j) := fun j hj => by
    rw [← total_group4]; refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < m1 := (Finset.mem_range.mp ht).trans_le hj; simp [z, ht']
  have htz_m : total z m = total y cc := by
    rw [hm]; unfold total; rw [Finset.sum_range_succ]
    have h1 := htz m1 le_rfl; unfold total at h1; rw [h1, hcc, Finset.sum_range_succ]; simp [z]
  have hlo_eq : lo = packed W (m + 1) (fun _ => low) := by
    dsimp only [lo]; rw [repeatBits_packed hW, scale_pack]; exact pack_congr _ _ fun _ _ => Nat.mul_one _
  have hp0_eq : lo + p0Sh = packed W (m + 1) (fun j => low + total z j) := by
    dsimp only [p0Sh]
    rw [hsum_y, prefixWF_eq, prefix_eq hW z m (htz_m.symm ▸ hsmall), shl_one_packed, hlo_eq, pack_add]
    refine pack_congr W (m + 1) fun j _ => ?_; cases j with | zero => simp [total] | succ k => simp [cumulative]
  have hfit_lo : Fits W (m + 1) (fun j => low + total z j) := fun j hj => by
    dsimp only; have := total_mono z (show j ≤ m by omega); rw [htz_m] at this; omega
  have hn0 : n0 = packed W m (fun j => low + total y (4 * j)) := by
    dsimp only [n0, maskM0]; rw [hp0_eq, packed_and_pref_l hW (Nat.le_succ m) _ hfit_lo]
    exact pack_congr W m fun j hj => by rw [htz j (by omega)]
  have hn1 : n1 = packed W m (fun j => low + total y (4 * j + 1)) := by
    dsimp only [n1, maskM0, y0]; rw [hn0, pack_add]
    have heq : packed W m (fun j => low + total y (4 * j) + y (4 * j)) =
        packed W m (fun j => low + total y (4 * j + 1)) :=
      pack_congr W m fun j _ => by unfold total; rw [Finset.sum_range_succ]; omega
    rw [heq]; exact packed_and_pref_l hW le_rfl _ fun j hj => by
      have := total_mono y (show 4 * j + 1 ≤ cc by omega); omega
  have hn2 : n2 = packed W m1 (fun j => low + total y (4 * j + 2)) := by
    dsimp only [n2, maskM1, y1]
    rw [hn1, packed_pad_zero W m1 m (by omega) (fun j => y (4 * j + 1)), pack_add]
    have hfit2 : Fits W m (fun j => low + total y (4 * j + 1) + if j < m1 then y (4 * j + 1) else 0) := fun j hj => by
      dsimp only; split_ifs with hjm
      · have hstep : total y (4 * j + 1) + y (4 * j + 1) = total y (4 * j + 2) := by
          unfold total; conv_rhs => rw [show 4 * j + 2 = (4 * j + 1) + 1 by omega, Finset.sum_range_succ]
        have := total_mono y (show 4 * j + 2 ≤ cc by omega); omega
      · have := total_mono y (show 4 * j + 1 ≤ cc by omega); omega
    rw [packed_and_pref_l hW (by omega) _ hfit2]
    refine pack_congr W m1 fun j hj => ?_
    simp only [hj, ite_true]; unfold total; conv_rhs => rw [show 4 * j + 2 = (4 * j + 1) + 1 by omega, Finset.sum_range_succ]
    exact Nat.add_assoc ..
  have hn3 : n3 = packed W m1 (fun j => low + total y (4 * j + 3)) := by
    dsimp only [n3, maskM1, y2]; rw [hn2, pack_add]
    have heq : packed W m1 (fun j => low + total y (4 * j + 2) + y (4 * j + 2)) =
        packed W m1 (fun j => low + total y (4 * j + 3)) :=
      pack_congr W m1 fun j _ => by
        unfold total
        conv_rhs => rw [show 4 * j + 3 = (4 * j + 2) + 1 by omega, Finset.sum_range_succ]
        exact Nat.add_assoc ..
    rw [heq]; exact packed_and_pref_l hW le_rfl _ fun j hj => by
      have := total_mono y (show 4 * j + 3 ≤ cc by omega); omega
  exact ⟨hn0, hn1, hn2, hn3⟩

theorem combMod2_core {W m m1 cc cnt0 cnt1 : ℕ} (hW : 0 < W)
    (hm : m = (cc + 1) / 2) (hm1 : m1 = cc / 2)
    (hc0 : cnt0 = (cc + 2) / 2) (hc1 : cnt1 = (cc + 1) / 2)
    (low : ℕ) (y : ℕ → ℕ)
    (hsmall : total y cc < 2 ^ W - 1) (hlow_lt : low + total y cc < 2 ^ W) :
    let y0 := packed W m (fun j => y (2 * j))
    let y1 := packed W m1 (fun j => y (2 * j + 1))
    let p0Sh := prefixWF W m (y0 + y1) <<< W
    let lo := low * repeatBits W (m + 1) 1
    let maskC0 := (1 <<< (W * cnt0)) - 1
    let maskC1 := (1 <<< (W * cnt1)) - 1
    let n0 := (lo + p0Sh) &&& maskC0
    let n1 := (n0 + y0) &&& maskC1
    n0 = packed W cnt0 (fun j => low + total y (2 * j)) ∧
    n1 = packed W cnt1 (fun j => low + total y (2 * j + 1)) := by
  intro y0 y1 p0Sh lo maskC0 maskC1 n0 n1
  let z := fun j => y (2 * j) + if j < m1 then y (2 * j + 1) else 0
  have hsum_y : y0 + y1 = packed W m z := by
    dsimp only [y0, y1]; rw [packed_pad_zero W m1 m (by omega) (fun j => y (2 * j + 1)), pack_add]
  have htz : ∀ j ≤ m1, total z j = total y (2 * j) := fun j hj => by
    rw [← total_group2]; refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < m1 := (Finset.mem_range.mp ht).trans_le hj; simp [z, ht']
  have htz_m : total z m = total y cc := by
    by_cases hev : cc % 2 = 0
    · rw [show m = m1 by omega, htz m1 le_rfl, show 2 * m1 = cc by omega]
    · rw [show m = m1 + 1 by omega]; unfold total; rw [Finset.sum_range_succ]
      have h1 := htz m1 le_rfl; unfold total at h1; rw [h1, show cc = 2 * m1 + 1 by omega, Finset.sum_range_succ]; simp [z]
  have hlo_eq : lo = packed W (m + 1) (fun _ => low) := by
    dsimp only [lo]; rw [repeatBits_packed hW, scale_pack]; exact pack_congr _ _ fun _ _ => Nat.mul_one _
  have hp0_eq : lo + p0Sh = packed W (m + 1) (fun j => low + total z j) := by
    dsimp only [p0Sh]
    rw [hsum_y, prefixWF_eq, prefix_eq hW z m (htz_m.symm ▸ hsmall), shl_one_packed, hlo_eq, pack_add]
    refine pack_congr W (m + 1) fun j _ => ?_; cases j with | zero => simp [total] | succ k => simp [cumulative]
  have hfit_lo : Fits W (m + 1) (fun j => low + total z j) := fun j hj => by
    dsimp only; have := total_mono z (show j ≤ m by omega); rw [htz_m] at this; omega
  have hn0 : n0 = packed W cnt0 (fun j => low + total y (2 * j)) := by
    dsimp only [n0, maskC0]; rw [hp0_eq, packed_and_pref_l hW (by omega) _ hfit_lo]
    exact pack_congr W cnt0 fun j hj => by rw [htz j (by omega)]
  have hn1 : n1 = packed W cnt1 (fun j => low + total y (2 * j + 1)) := by
    dsimp only [n1, maskC1, y0]
    rw [hn0, packed_pad_zero W m cnt0 (by omega) (fun j => y (2 * j)), pack_add]
    have hfit1 : Fits W cnt0 (fun j => low + total y (2 * j) + if j < m then y (2 * j) else 0) := fun j hj => by
      dsimp only; split_ifs with hjm
      · have hstep : total y (2 * j) + y (2 * j) = total y (2 * j + 1) := by unfold total; rw [Finset.sum_range_succ]
        have := total_mono y (show 2 * j + 1 ≤ cc by omega); omega
      · have := total_mono y (show 2 * j ≤ cc by omega); omega
    rw [packed_and_pref_l hW (by omega) _ hfit1]
    refine pack_congr W cnt1 fun j hj => ?_
    simp only [show j < m by omega, ite_true]; unfold total; rw [Finset.sum_range_succ]; omega
  exact ⟨hn0, hn1⟩

end Task4791Tiers
