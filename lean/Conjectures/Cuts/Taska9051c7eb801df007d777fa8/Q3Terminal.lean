import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q7Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots3

noncomputable section
namespace AP3361.Q3Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 3) : Family 3 (res 3 c) :=
  family
    (fromLayer Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 1 (by decide) (by decide)) Q3Powers.layer1)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 2 (by decide) (by decide)) Q3Powers.layer2)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 3 (by decide) (by decide)) Q3Powers.layer3)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 4 (by decide) (by decide)) Q3Powers.layer4)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 5 (by decide) (by decide)) Q3Powers.layer5)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 6 (by decide) (by decide)) Q3Powers.layer6)
    (fromPaged Q3Powers.allowed hc (by decide)
      (Q3Scalar.small 7 (by decide) (by decide)) Q3Powers.layer7)



private def serial (f : Fin 7 → Bool → ℕ) (i : ℕ) : ℕ :=
  f ⟨i / 2 % 7, Nat.mod_lt _ (by decide)⟩ (decide (i % 2 = 1))

private def restoreHeads {a s : ℕ} (z : Cursor 3 a s)
    (v : PrimeCache.Batch (serial z.data) 0 14) : Cursor 3 a s := by
  let t := PrimeCache.table v
  refine z.cache (fun m u => PrimePowerAP.ClassProduct.read t.vals
    (2*m.val + if u then 1 else 0)) ?_
  intro m u
  have h : 2*m.val + (if u then 1 else 0) < 14 := by
    have hm := m.isLt
    split <;> omega
  exact (PrimeCache.table_eq t _ h).trans (by fin_cases m <;> cases u <;> rfl)

private def firstHeads (c : ℕ) (hc : c < size 3) : Cursor 3 (res 3 c) 0 :=
  (inputs c hc).start (s := 0) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 3 0 262144 Knots3.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 3 0 262144 Knots3.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo1 : Threshold 3 4096 262144 Knots3.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi1 : Threshold 3 4096 262144 Knots3.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo2 : Threshold 3 8192 262144 Knots3.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi2 : Threshold 3 8192 262144 Knots3.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo3 : Threshold 3 12288 262144 Knots3.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi3 : Threshold 3 12288 262144 Knots3.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo4 : Threshold 3 16384 208612 Knots3.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi4 : Threshold 3 16384 208612 Knots3.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x0 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 0 2 :=
  ⟨[3000731708443029,3000731780989858], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x2 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 2 2 :=
  ⟨[8675924835185032130,8675933101468765226], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x4 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 4 2 :=
  ⟨[13249514618697051840,13249537192182096657], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x6 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 6 2 :=
  ⟨[6176221453178710916,6176236371199024612], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x8 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 8 2 :=
  ⟨[1083974485799205900,1083977983803092940], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x10 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 10 2 :=
  ⟨[36162982806800334,36163195227151974], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h0x12 : PrimeCache.Batch (serial (firstHeads 0 (by decide)).data) 12 2 :=
  ⟨[3698490507950,3698490957581], by decide +kernel⟩

private def z0 : Cursor 3 (res 3 0) 0 :=
  restoreHeads (firstHeads 0 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h0x0 h0x2) h0x4) h0x6) h0x8) h0x10) h0x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x0lo : PLift (GroupedGate.side (inputs 0 (by decide)) (GroupedGate.ofCursor z0) 262144 18 lo0.val false = (true,6963659957356962176520,8324530386066018363960)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x0hi : PLift (GroupedGate.side (inputs 0 (by decide)) (GroupedGate.ofCursor z0) 262144 18 hi0.val true = (true,6963672405335680607160,8324518805823637352040)) :=
  ⟨by decide +kernel⟩

private def p0x0 : GroupedGate.Step 3 (res 3 0) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 0 (by decide)) (GroupedGate.ofCursor z0)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    6963659957356962176520 8324530386066018363960 6963672405335680607160 8324518805823637352040 p0x0lo.down p0x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x1lo : PLift (GroupedGate.side (inputs 0 (by decide)) p0x0.next 262144 18 lo1.val false = (true,12426981684581108161440,14069906695632886350000)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x1hi : PLift (GroupedGate.side (inputs 0 (by decide)) p0x0.next 262144 18 hi1.val true = (true,12427003904370418573560,14069886496768605779640)) :=
  ⟨by decide +kernel⟩

private def p0x1 : GroupedGate.Step 3 (res 3 0) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 0 (by decide)) p0x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    12426981684581108161440 14069906695632886350000 12427003904370418573560 14069886496768605779640 p0x1lo.down p0x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x2lo : PLift (GroupedGate.side (inputs 0 (by decide)) p0x1.next 262144 18 lo2.val false = (true,22077024460295180926200,23849103520434401521200)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x2hi : PLift (GroupedGate.side (inputs 0 (by decide)) p0x1.next 262144 18 hi2.val true = (true,22077063938347650955800,23849068165743389378040)) :=
  ⟨by decide +kernel⟩

private def p0x2 : GroupedGate.Step 3 (res 3 0) (64*8192) 262144 :=
  GroupedGate.step (b := 8192) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 0 (by decide)) p0x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    22077024460295180926200 23849103520434401521200 22077063938347650955800 23849068165743389378040 p0x2lo.down p0x2hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x3lo : PLift (GroupedGate.side (inputs 0 (by decide)) p0x2.next 262144 18 lo3.val false = (true,38993625486681633704160,40506629709884046943080)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x3hi : PLift (GroupedGate.side (inputs 0 (by decide)) p0x2.next 262144 18 hi3.val true = (true,38993694788951949989880,40506568019484637974120)) :=
  ⟨by decide +kernel⟩

private def p0x3 : GroupedGate.Step 3 (res 3 0) (64*12288) 262144 :=
  GroupedGate.step (b := 12288) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 0 (by decide)) p0x2.next
    (by decide) (by decide) (by decide) (by decide) lo3 hi3
    38993625486681633704160 40506629709884046943080 38993694788951949989880 40506568019484637974120 p0x3lo.down p0x3hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x4lo : PLift ((GroupedGate.side (inputs 0 (by decide)) p0x3.next 208612 18 lo4.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p0x4hi : PLift ((GroupedGate.side (inputs 0 (by decide)) p0x3.next 208612 18 hi4.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p0x4 : PLift (Interval 3 (res 3 0) (64*16384) 208612) :=
  ⟨GroupedGate.finishPage (b := 16384) (n := 208612) (d := 18) Q3Powers.allowed Knots3.valid (inputs 0 (by decide)) p0x3.next
    (by decide) (by decide) (by decide) (by decide) lo4 hi4
    p0x4lo.down p0x4hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 3 (res 3 0) 0 (cellCount 3)) :=
  ⟨(PrimeTerminal.append (PrimeTerminal.append p0x0.checked
    p0x1.checked)
    (PrimeTerminal.append p0x2.checked
    (PrimeTerminal.append p0x3.checked
    p0x4.down)))⟩


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x0 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 0 2 :=
  ⟨[3000731377518244,3000731450065066], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x2 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 2 2 :=
  ⟨[8675924991746060558,8675933266953553024], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x4 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 4 2 :=
  ⟨[13249513592823085488,13249536068610356367], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x6 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 6 2 :=
  ⟨[6176218348997675804,6176233334699230184], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x8 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 8 2 :=
  ⟨[1083972950674635770,1083976610348996305], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x10 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 10 2 :=
  ⟨[36161140364116284,36161241527082096], by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def h1x12 : PrimeCache.Batch (serial (firstHeads 1 (by decide)).data) 12 2 :=
  ⟨[3565121527954,3565121961464], by decide +kernel⟩

private def z1 : Cursor 3 (res 3 1) 0 :=
  restoreHeads (firstHeads 1 (by decide)) (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append h1x0 h1x2) h1x4) h1x6) h1x8) h1x10) h1x12)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x0lo : PLift (GroupedGate.side (inputs 1 (by decide)) (GroupedGate.ofCursor z1) 262144 18 lo0.val false = (true,6963662082050494089360,8324532726202233345840)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x0hi : PLift (GroupedGate.side (inputs 1 (by decide)) (GroupedGate.ofCursor z1) 262144 18 hi0.val true = (true,6963674554658641453200,8324521119100421555880)) :=
  ⟨by decide +kernel⟩

private def p1x0 : GroupedGate.Step 3 (res 3 1) (64*0) 262144 :=
  GroupedGate.step (b := 0) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 1 (by decide)) (GroupedGate.ofCursor z1)
    (by decide) (by decide) (by decide) (by decide) lo0 hi0
    6963662082050494089360 8324532726202233345840 6963674554658641453200 8324521119100421555880 p1x0lo.down p1x0hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x1lo : PLift (GroupedGate.side (inputs 1 (by decide)) p1x0.next 262144 18 lo1.val false = (true,12426980236984127436720,14069904900319974546120)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x1hi : PLift (GroupedGate.side (inputs 1 (by decide)) p1x0.next 262144 18 hi1.val true = (true,12427002400132991700960,14069884780691749743720)) :=
  ⟨by decide +kernel⟩

private def p1x1 : GroupedGate.Step 3 (res 3 1) (64*4096) 262144 :=
  GroupedGate.step (b := 4096) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 1 (by decide)) p1x0.next
    (by decide) (by decide) (by decide) (by decide) lo1 hi1
    12426980236984127436720 14069904900319974546120 12427002400132991700960 14069884780691749743720 p1x1lo.down p1x1hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x2lo : PLift (GroupedGate.side (inputs 1 (by decide)) p1x1.next 262144 18 lo2.val false = (true,22077024707117624574960,23849101954673012145240)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x2hi : PLift (GroupedGate.side (inputs 1 (by decide)) p1x1.next 262144 18 hi2.val true = (true,22077063947878267001520,23849066818799660648280)) :=
  ⟨by decide +kernel⟩

private def p1x2 : GroupedGate.Step 3 (res 3 1) (64*8192) 262144 :=
  GroupedGate.step (b := 8192) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 1 (by decide)) p1x1.next
    (by decide) (by decide) (by decide) (by decide) lo2 hi2
    22077024707117624574960 23849101954673012145240 22077063947878267001520 23849066818799660648280 p1x2lo.down p1x2hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x3lo : PLift (GroupedGate.side (inputs 1 (by decide)) p1x2.next 262144 18 lo3.val false = (true,38993632593929907810000,40506635648853801827400)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x3hi : PLift (GroupedGate.side (inputs 1 (by decide)) p1x2.next 262144 18 hi3.val true = (true,38993701491142425155520,40506574396344895875120)) :=
  ⟨by decide +kernel⟩

private def p1x3 : GroupedGate.Step 3 (res 3 1) (64*12288) 262144 :=
  GroupedGate.step (b := 12288) (n := 262144) (d := 18) Q3Powers.allowed Knots3.valid (inputs 1 (by decide)) p1x2.next
    (by decide) (by decide) (by decide) (by decide) lo3 hi3
    38993632593929907810000 40506635648853801827400 38993701491142425155520 40506574396344895875120 p1x3lo.down p1x3hi.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x4lo : PLift ((GroupedGate.side (inputs 1 (by decide)) p1x3.next 208612 18 lo4.val false).1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def p1x4hi : PLift ((GroupedGate.side (inputs 1 (by decide)) p1x3.next 208612 18 hi4.val true).1 = true) :=
  ⟨by decide +kernel⟩

private def p1x4 : PLift (Interval 3 (res 3 1) (64*16384) 208612) :=
  ⟨GroupedGate.finishPage (b := 16384) (n := 208612) (d := 18) Q3Powers.allowed Knots3.valid (inputs 1 (by decide)) p1x3.next
    (by decide) (by decide) (by decide) (by decide) lo4 hi4
    p1x4lo.down p1x4hi.down⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 3 (res 3 1) 0 (cellCount 3)) :=
  ⟨(PrimeTerminal.append (PrimeTerminal.append p1x0.checked
    p1x1.checked)
    (PrimeTerminal.append p1x2.checked
    (PrimeTerminal.append p1x3.checked
    p1x4.down)))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 3 := by
  intro c hc
  change c < 2 at hc
  interval_cases c
  · exact done0.down
  · exact done1.down

end AP3361.Q3Terminal
end
