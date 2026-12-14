import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots5

noncomputable section
namespace AP3361.Q5Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 5) : Family 5 (res 5 c) :=
  family
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 1 (by decide) (by decide)) Q5Powers.layer1)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 2 (by decide) (by decide)) Q5Powers.layer2)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 3 (by decide) (by decide)) Q5Powers.layer3)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 4 (by decide) (by decide)) Q5Powers.layer4)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 5 (by decide) (by decide)) Q5Powers.layer5)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 6 (by decide) (by decide)) Q5Powers.layer6)
    (fromLayer Q5Powers.allowed hc (by decide)
      (Q5Scalar.small 7 (by decide) (by decide)) Q5Powers.layer7)



private def serial (f : Fin 7 → Bool → ℕ) (i : ℕ) : ℕ :=
  f ⟨i / 2 % 7, Nat.mod_lt _ (by decide)⟩ (decide (i % 2 = 1))

private def restoreHeads {a s : ℕ} (z : Cursor 5 a s)
    (v : PrimeCache.Batch (serial z.data) 0 14) : Cursor 5 a s := by
  let t := PrimeCache.table v
  refine z.cache (fun m u => PrimePowerAP.ClassProduct.read t.vals
    (2*m.val + if u then 1 else 0)) ?_
  intro m u
  have h : 2*m.val + (if u then 1 else 0) < 14 := by
    have hm := m.isLt
    split <;> omega
  exact (PrimeCache.table_eq t _ h).trans (by fin_cases m <;> cases u <;> rfl)

private def firstHeads (c : ℕ) (hc : c < size 5) : Cursor 5 (res 5 c) 0 :=
  (inputs c hc).start (s := 0) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 5 0 262144 Knots5.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 5 0 262144 Knots5.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo1 : Threshold 5 4096 262144 Knots5.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi1 : Threshold 5 4096 262144 Knots5.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo2 : Threshold 5 8192 104307 Knots5.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi2 : Threshold 5 8192 104307 Knots5.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x0 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 0 2 :=
  ⟨[750182708721072,750182744994476], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x2 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 2 2 :=
  ⟨[2168979724100578304,2168983848376572298], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x4 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 4 2 :=
  ⟨[3312374742844662108,3312386047057834407], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x6 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 6 2 :=
  ⟨[1544054111500444748,1544061733919627164], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x8 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 8 2 :=
  ⟨[270994474318024320,270996357611087220], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x10 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 10 2 :=
  ⟨[9041233504017114,9041296254454578], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x12 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 12 2 :=
  ⟨[840919656318,840919860893], by decide +kernel⟩

private def z0 : Cursor 5 (res 5 0) 0 :=
  restoreHeads (firstHeads 0 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h0x0 h0x2) h0x4) h0x6) h0x8) h0x10) h0x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x0lo : PLift (GroupedGate.side (inputs 0 (by decide)) (GroupedGate.ofCursor z0) 262144 18 lo0.val false = (true,3106741862402096199120,3517478447840999554080)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x0hi : PLift (GroupedGate.side (inputs 0 (by decide)) (GroupedGate.ofCursor z0) 262144 18 hi0.val true = (true,3106752969850405249080,3517468353982236103800)) :=
  ⟨by decide +kernel⟩

private def p0x0 : GroupedGate.Step 5 (res 5 0) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 0 (by decide)) (GroupedGate.ofCursor z0)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    3106741862402096199120 3517478447840999554080 3106752969850405249080 3517468353982236103800 p0x0lo.down p0x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x1lo : PLift (GroupedGate.side (inputs 0 (by decide)) p0x0.next 262144 18 lo1.val false = (true,9748396497891122847720,10126663972196897376720)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x1hi : PLift (GroupedGate.side (inputs 0 (by decide)) p0x0.next 262144 18 hi1.val true = (true,9748430992692226759680,10126633382259849095760)) :=
  ⟨by decide +kernel⟩

private def p0x1 : GroupedGate.Step 5 (res 5 0) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 0 (by decide)) p0x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    9748396497891122847720 10126663972196897376720 9748430992692226759680 10126633382259849095760 p0x1lo.down p0x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x2lo : PLift ((GroupedGate.side (inputs 0 (by decide)) p0x1.next 104307 17 lo2.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x2hi : PLift ((GroupedGate.side (inputs 0 (by decide)) p0x1.next 104307 17 hi2.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p0x2 : PLift (Interval 5 (res 5 0) (64*8192) 104307) :=
  ⟨GroupedGate.finishPage (b := 8192) (n := 104307) (d := 17) Q5Powers.allowed Knots5.valid (inputs 0 (by decide)) p0x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    p0x2lo.down p0x2hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 5 (res 5 0) 0 (cellCount 5)) :=
  ⟨(PrimeTerminal.append p0x0.checked
    (PrimeTerminal.append p0x1.checked
    p0x2.down))⟩


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x0 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 0 2 :=
  ⟨[750182893709552,750182929982966], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x2 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 2 2 :=
  ⟨[2168979695375518254,2168983832341782998], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x4 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 4 2 :=
  ⟨[3312374946645860958,3312386188016121234], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x6 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 6 2 :=
  ⟨[1544052085552581040,1544059534943364392], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x8 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 8 2 :=
  ⟨[270993502799101990,270995315542188500], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x10 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 10 2 :=
  ⟨[9040824216867432,9040916519915268], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x12 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 12 2 :=
  ⟨[918304409232,918304632532], by decide +kernel⟩

private def z1 : Cursor 5 (res 5 1) 0 :=
  restoreHeads (firstHeads 1 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h1x0 h1x2) h1x4) h1x6) h1x8) h1x10) h1x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x0lo : PLift (GroupedGate.side (inputs 1 (by decide)) (GroupedGate.ofCursor z1) 262144 18 lo0.val false = (true,3106741186696112102760,3517477709645448680880)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x0hi : PLift (GroupedGate.side (inputs 1 (by decide)) (GroupedGate.ofCursor z1) 262144 18 hi0.val true = (true,3106752326423773800360,3517467592409436375360)) :=
  ⟨by decide +kernel⟩

private def p1x0 : GroupedGate.Step 5 (res 5 1) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 1 (by decide)) (GroupedGate.ofCursor z1)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    3106741186696112102760 3517477709645448680880 3106752326423773800360 3517467592409436375360 p1x0lo.down p1x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x1lo : PLift (GroupedGate.side (inputs 1 (by decide)) p1x0.next 262144 18 lo1.val false = (true,9748395485974329341640,10126661878613548805880)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x1hi : PLift (GroupedGate.side (inputs 1 (by decide)) p1x0.next 262144 18 hi1.val true = (true,9748430026970751167520,10126631165293219032120)) :=
  ⟨by decide +kernel⟩

private def p1x1 : GroupedGate.Step 5 (res 5 1) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 1 (by decide)) p1x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    9748395485974329341640 10126661878613548805880 9748430026970751167520 10126631165293219032120 p1x1lo.down p1x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x2lo : PLift ((GroupedGate.side (inputs 1 (by decide)) p1x1.next 104307 17 lo2.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x2hi : PLift ((GroupedGate.side (inputs 1 (by decide)) p1x1.next 104307 17 hi2.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p1x2 : PLift (Interval 5 (res 5 1) (64*8192) 104307) :=
  ⟨GroupedGate.finishPage (b := 8192) (n := 104307) (d := 17) Q5Powers.allowed Knots5.valid (inputs 1 (by decide)) p1x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    p1x2lo.down p1x2hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 5 (res 5 1) 0 (cellCount 5)) :=
  ⟨(PrimeTerminal.append p1x0.checked
    (PrimeTerminal.append p1x1.checked
    p1x2.down))⟩


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x0 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 0 2 :=
  ⟨[750182984442517,750183020715935], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x2 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 2 2 :=
  ⟨[2168979777193356902,2168983909581857760], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x4 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 4 2 :=
  ⟨[3312375021043293513,3312386273365443840], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x6 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 6 2 :=
  ⟨[1544050233856656748,1544057800994381812], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x8 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 8 2 :=
  ⟨[270989469995675110,270991397182312360], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x10 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 10 2 :=
  ⟨[9039208386094938,9039338933465370], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h2x12 : PrimeCache.Batch (serial (firstHeads 2 (by decide)).data) 12 2 :=
  ⟨[945743500947,945743730855], by decide +kernel⟩

private def z2 : Cursor 5 (res 5 2) 0 :=
  restoreHeads (firstHeads 2 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h2x0 h2x2) h2x4) h2x6) h2x8) h2x10) h2x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x0lo : PLift (GroupedGate.side (inputs 2 (by decide)) (GroupedGate.ofCursor z2) 262144 18 lo0.val false = (true,3106741516092885877080,3517478374046324405760)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x0hi : PLift (GroupedGate.side (inputs 2 (by decide)) (GroupedGate.ofCursor z2) 262144 18 hi0.val true = (true,3106752634233698184000,3517468241981859996600)) :=
  ⟨by decide +kernel⟩

private def p2x0 : GroupedGate.Step 5 (res 5 2) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 2 (by decide)) (GroupedGate.ofCursor z2)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    3106741516092885877080 3517478374046324405760 3106752634233698184000 3517468241981859996600 p2x0lo.down p2x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x1lo : PLift (GroupedGate.side (inputs 2 (by decide)) p2x0.next 262144 18 lo1.val false = (true,9748397076883092255600,10126664831345696576880)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x1hi : PLift (GroupedGate.side (inputs 2 (by decide)) p2x0.next 262144 18 hi1.val true = (true,9748431702075496295880,10126634056639829960280)) :=
  ⟨by decide +kernel⟩

private def p2x1 : GroupedGate.Step 5 (res 5 2) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 2 (by decide)) p2x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    9748397076883092255600 10126664831345696576880 9748431702075496295880 10126634056639829960280 p2x1lo.down p2x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x2lo : PLift ((GroupedGate.side (inputs 2 (by decide)) p2x1.next 104307 17 lo2.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p2x2hi : PLift ((GroupedGate.side (inputs 2 (by decide)) p2x1.next 104307 17 hi2.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p2x2 : PLift (Interval 5 (res 5 2) (64*8192) 104307) :=
  ⟨GroupedGate.finishPage (b := 8192) (n := 104307) (d := 17) Q5Powers.allowed Knots5.valid (inputs 2 (by decide)) p2x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    p2x2lo.down p2x2hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 5 (res 5 2) 0 (cellCount 5)) :=
  ⟨(PrimeTerminal.append p2x0.checked
    (PrimeTerminal.append p2x1.checked
    p2x2.down))⟩


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x0 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 0 2 :=
  ⟨[750182919834488,750182956107903], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x2 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 2 2 :=
  ⟨[2168979611753394698,2168983749704743878], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x4 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 4 2 :=
  ⟨[3312374296581880821,3312385566722490132], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x6 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 6 2 :=
  ⟨[1544053819073909392,1544061325368353988], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x8 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 8 2 :=
  ⟨[270993943178893755,270995693919343535], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x10 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 10 2 :=
  ⟨[9040682331933408,9040736390288988], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h3x12 : PrimeCache.Batch (serial (firstHeads 3 (by decide)).data) 12 2 :=
  ⟨[926838292142,926838517500], by decide +kernel⟩

private def z3 : Cursor 5 (res 5 3) 0 :=
  restoreHeads (firstHeads 3 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h3x0 h3x2) h3x4) h3x6) h3x8) h3x10) h3x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x0lo : PLift (GroupedGate.side (inputs 3 (by decide)) (GroupedGate.ofCursor z3) 262144 18 lo0.val false = (true,3106741742472722497080,3517477711738421350920)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x0hi : PLift (GroupedGate.side (inputs 3 (by decide)) (GroupedGate.ofCursor z3) 262144 18 hi0.val true = (true,3106752741457047831960,3517467736279731285240)) :=
  ⟨by decide +kernel⟩

private def p3x0 : GroupedGate.Step 5 (res 5 3) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 3 (by decide)) (GroupedGate.ofCursor z3)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    3106741742472722497080 3517477711738421350920 3106752741457047831960 3517467736279731285240 p3x0lo.down p3x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x1lo : PLift (GroupedGate.side (inputs 3 (by decide)) p3x0.next 262144 18 lo1.val false = (true,9748394501752972665600,10126662066276472914960)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x1hi : PLift (GroupedGate.side (inputs 3 (by decide)) p3x0.next 262144 18 hi1.val true = (true,9748428902701333451040,10126631532544181873400)) :=
  ⟨by decide +kernel⟩

private def p3x1 : GroupedGate.Step 5 (res 5 3) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q5Powers.allowed Knots5.valid (inputs 3 (by decide)) p3x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    9748394501752972665600 10126662066276472914960 9748428902701333451040 10126631532544181873400 p3x1lo.down p3x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x2lo : PLift ((GroupedGate.side (inputs 3 (by decide)) p3x1.next 104307 17 lo2.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p3x2hi : PLift ((GroupedGate.side (inputs 3 (by decide)) p3x1.next 104307 17 hi2.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p3x2 : PLift (Interval 5 (res 5 3) (64*8192) 104307) :=
  ⟨GroupedGate.finishPage (b := 8192) (n := 104307) (d := 17) Q5Powers.allowed Knots5.valid (inputs 3 (by decide)) p3x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    p3x2lo.down p3x2hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 5 (res 5 3) 0 (cellCount 5)) :=
  ⟨(PrimeTerminal.append p3x0.checked
    (PrimeTerminal.append p3x1.checked
    p3x2.down))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 5 := by
  intro c hc
  change c < 4 at hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down

end AP3361.Q5Terminal
end
