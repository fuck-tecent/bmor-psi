import Conjectures.MolsTen.UuTargetKleinFour.Screen
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen.Speed
open KTen.Top

abbrev Pair := Nat × Nat
abbrev Choices := List (Packed × Nat)
def rev (x : Pair) : Pair := (x.2,x.1)

def push (ban : Nat) (x y z : Pair) (acc : Choices) : Choices :=
  let u := triple x y z
  let m := mask u
  bif Nat.beq (Nat.land ban m) 0 then (u,m)::acc else acc

def variants (ban : Nat) (x y z : Pair) : Choices :=
  let a := rev x
  let b := rev y
  let c := rev z
  push ban x y z (push ban x y c (push ban x b z (push ban x b c
    (push ban a y z (push ban a y c (push ban a b z (push ban a b c [])))))))

def selectors (f : Packed) (ban h : Nat) : Choices :=
  variants ban ((choices f.1 h).headD (0,0)) ((choices f.2.1 h).headD (0,0))
    ((choices f.2.2 h).headD (0,0))

def trace (xs : Choices) (p : Nat) (a b c : Packed) (acc : List Packed) : List Packed :=
  xs.foldr (fun d ws => bif Nat.beq (Nat.land p d.2) 0 then assemble a b c d.1 :: ws else ws) acc

def paths (s t u v : Choices) : List Packed :=
  s.foldr (fun a acc =>
    t.foldr (fun b acc =>
      bif Nat.beq (Nat.land a.2 b.2) 0 then
        let p := Nat.lor a.2 b.2
        u.foldr (fun c acc =>
          bif Nat.beq (Nat.land p c.2) 0 then
            trace v (Nat.lor p c.2) a.1 b.1 c.1 acc
          else acc) acc
      else acc) acc) []

def upper (f : Packed) : List Packed :=
  let sel := selectors f (banned f)
  paths (sel 0) (sel 1) (sel 2) (sel 3)


def start (w h : Nat) := (choices w h).headD (0,0)

theorem choices_eq (w h : Nat) : choices w h = [start w h, rev (start w h)] := by
  rfl

def keep (ban : Nat) (x y z : Pair) : Choices :=
  let u := triple x y z
  let m := mask u
  if Nat.land ban m == 0 then [(u,m)] else []

theorem push_eq (ban : Nat) (x y z : Pair) (acc : Choices) :
    push ban x y z acc = keep ban x y z ++ acc := by
  unfold push keep
  dsimp only
  change (bif Nat.land ban (mask (triple x y z)) == 0 then _ else _) = _
  cases (Nat.land ban (mask (triple x y z)) == 0) <;> rfl

theorem selectors_eq (f : Packed) (ban h : Nat) :
    selectors f ban h = picks f ban h := by
  unfold picks
  rw [choices_eq, choices_eq, choices_eq]
  unfold selectors variants
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, push_eq,
    List.append_assoc]
  rfl

theorem concat {α β : Type} (xs : List α) (f : α → List β → List β) (g : α → List β)
    (hf : ∀ x acc, f x acc = g x ++ acc) (acc : List β) :
    xs.foldr f acc = xs.flatMap g ++ acc := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, hf, ih, List.flatMap_cons, List.append_assoc]

theorem paths_eq (s t u v : Choices) : paths s t u v = lists s t u v := by
  unfold paths lists
  conv => rhs; rw [← List.append_nil (s.flatMap _)]
  apply concat
  intro a ds
  apply concat
  intro b es
  change (bif Nat.land a.2 b.2 == 0 then _ else _) = _
  cases (Nat.land a.2 b.2 == 0)
  · rfl
  simp only [Bool.cond_true, ite_true]
  apply concat
  intro c fs
  change (bif Nat.land (Nat.lor a.2 b.2) c.2 == 0 then _ else _) = _
  cases (Nat.land (Nat.lor a.2 b.2) c.2 == 0)
  · rfl
  simp only [Bool.cond_true, ite_true]
  unfold trace
  apply concat
  intro d gs
  change (bif Nat.land (Nat.lor (Nat.lor a.2 b.2) c.2) d.2 == 0 then _ else _) = _
  cases (Nat.land (Nat.lor (Nat.lor a.2 b.2) c.2) d.2 == 0) <;> rfl

theorem upper_eq (f : Packed) : upper f = tops f := by
  unfold upper tops
  simp only [paths_eq, selectors_eq]

end KTen.Speed

namespace KTen.Reject
open KTen.Top Speed

def first (i : Nat) := Far.read
  0x84801084210084801084210084801084120048801024210018801024240018801024140014801048120014801028240014801028140084801084210084801084210084801084420048801024210018801024440018801024240014801048420014801028440014801028240404801082210404801082210404801082120018801082420018801082120104801082210104801082210104801082420408801082210108801082210018801082140014801082120014801082420014801082120014801082420014801082120014801082140404801042210404801042120018801042420018801042120104801042210104801042420084801042210084801042210084801042120408801042210108801042210018801042180014801042120014801042420014801042120014801042420014801042180404801048120404801028240404801028140048801204420048801204120440801204440140801204140104801048420104801028440104801028240084801084120084801084420084801084120084801084420084801084120084801084140408801024240408801024140440801024440140801024140108801024440108801024240048801024180084201084810084201084810084201084120048201024810018201024840018201024140014201048120014201028840014201028140084201084810084201084810084201084420048201024810018201024840018201024440014201048420014201028840014201028440018201082420018201082120404201082810404201082810404201082120104201082810104201082810104201082420408201082810108201082810018201082440014201082420014201082120014201082120014201082420014201082420014201082440018201042420018201042120404201042810404201042120104201042810104201042420084201042810084201042810084201042420408201042810108201042810018201042480014201042420014201042120014201042120014201042420014201042480048201804420048201804120440201804440140201804140404201048120404201028840404201028140104201048420104201028840104201028440084201084420084201084120084201084120084201084420084201084420084201084440440201024440140201024140408201024840408201024140108201024840108201024440048201024480081402804210081402804210081402804120081402204810081402204810081402204120081402028810081402028210081402024210081402024810081402024810081402024210081402024210081402024240081402808120081402208120081402028240081102804210081102804210081102804420081102028810081102028210081102204810081102204810081102204420081102024210081102024810081102024210081102024810081102024810081102024840081102808420081102208420081102028840081804042210081804042210081804042120081404042210081404042810081404042210081204042810081204042810081204042420081104042210081104042810081104042810081408042210081108042810081900042900081808042120081208042420081900042900081804804120081804804420081804804120081804804420081804804120081804804140081404808120081404208120081404028240081204204420081204204120081204204120081204204420081204204420081204204440081104808420081104208420081104028840081808024140081408024240081208024440081108024840081900024900041402804210041402804120041402204810041402204120041402028810041402028210041402084210041402084810041402084210041402024210041402024810041402024810041402024210041402024280041402808120041402208120041402028280041102804210041102804420041102028810041102028210041102204810041102204420041102084210041102084810041102084810041102024210041102024810041102024210041102024810041102024880041102808420041102208420041102028880041804082210041804082210041804082120041404082210041404082810041404082210041204082810041204082810041204082420041104082210041104082810041104082810041408082210041108082810041900082900041808082120041208082420041900082900041804804120041804804420041804804120041804804420041804804180041404808120041404208120041404028280041204204420041204204120041204204120041204204420041204204480041104808420041104208420041104028880041808084120041208084420041900084900041808024180041408024280041208024480041108024880048402804210018402804240018402804140048402204810018402204840018402204140104402048810104402048210104402840840104402240240084402084210084402084810084402084810084402084210084402084210084402084240014402808240014402808140014402208840014402208140014402840840014402240240014402048280048102804210018102804440018102804240404102048810404102048210404102840840404102240240048102204810018102204840018102204440084102084210084102084810084102084210084102084810084102084810084102084840014102808440014102808240014102840840014102240240014102208840014102208440014102048880408804082210108804082210018804082140404404082210404404082810404404082810404404082210404404082210404404082240408204082810108204082810018204082440104104082210104104082810104104082210104104082810104104082810104104082840014808082140014408082240014208082440014108082840014900082900408804042210108804042210018804042180404404042210404404042810404404042810404404042210404404042280408204042810108204042810018204042480104104042210104104042810104104042210104104042810104104042880084408042210084108042810084900042900014808042180014408042280014208042480014108042880408804804240408804804140440804804440140804804140108804804440108804804240048804804180404404808240404404808140404404208840404404208140404404840840404404240240404404048280440204204440140204204140408204204840408204204140108204204840108204204440048204204480104104808440104104808240104104840840104104240240104104208840104104208440104104048880084808084140084408084240084208084440084108084840084900084900
  48 i
def second (i : Nat) := Far.read
  0x48402048120140402028140018402240240180402048180180402240180140402280280048402280280180402240180140402280280048102048420440102028440018102240240480102048480440102280280480102240480048102280280440102280280480102240480048404048120140404028140018404240240140204204140440204204440048104048420440104028440018104240240140408024140440108024440140600024600408408240240140208208140440208208440108108240240048600048600140600028600180404028180018404280280180204204180480204204480480104028480018104280280408408084120108108084420018600084600180408024180480108024480180600024600408408280280180208208180480208208480108108280280180600028600048404280280180404240180140404280280180204048180480204048480180204028180480204028480048104280280440104280280480104240480408408240240140208208140440208208440108108240240048600048600140600028600180408240180140408280280180208208180480208208480440108280280480108240480180600048600048402048120140402028140018402840840180402048180180402840180140402880880048402880880180402840180140402880880048102048420440102028440018102840840480102048480480102840480440102880880048102880880480102840480440102880880140804804140440804804440048404048120140404028140018404840840048104048420440104028440018104840840140408024140440108024440440900024900140808808140440808808440408408840840108108840840048900048900440900028900180804804180480804804480180404028180018404880880480104028480018104880880408408084120108108084420018900084900180408024180480108024480480900024900180808808180480808808480408408880880108108880880480900028900180804048180480804048480180804028180480804028480048404880880180404840180140404880880048104880880480104840480440104880880140808808140440808808440408408840840108108840840048900048900440900028900180808808180480808808480180408840180140408880880480108840480440108880880480900048900048804048120140804028140018804240240048204048120140204028140018204840840104104240240104104840840140808808140140208208140108108240240108108840840048900048900018900240900014808240240014208840840014900240900048804048420440804028440018804240240404404240240404404840840048204048420440204028440018204840840440808808440408408240240408408840840440208208440048600048600018600840600014808240240014208840840014600840600408408804120108108804420018600804600404808808120404208208120404900028900408408204120108108204420018900204900104808808420104208208420104600028600408900024900108600024600018600024600014600808600014900208900014600028600408408240240140208208140440208208440108108240240048600048600140600028600404808240240404208840840404900240900140808808140440808808440408408840840108108840840048900048900440900028900104808240240104208840840104600840600140600808600408900240900440900208900108600840600048600048600180804028180018804280280180204028180018204880880104104280280104104880880084808808120084208208120084900028900180808808180180208208180108108280280108108880880018900280900014808280280014208880880014900280900480804028480018804280280404404280280404404880880480204028480018204880880084808808420084208208420084600028600480808808480408408280280408408880880480208208480018600880600014808280280014208880880014600880600408408804120108108804420018600804600404808808120404208208120404900028900408408204120108108204420018900204900104808808420104208208420104600028600408900024900108600024600018600024600014600808600014900208900014600028600408408280280180208208180480208208480108108280280180600028600404808280280404208880880404900280900180808808180480808808480408408880880108108880880480900028900104808280280104208880880104600880600084600808600084900208900084600028600180600808600408900280900480900208900108600880600180804048180180804240180140804280280180204048180180204840180140204880880048104280280048104880880018104280280018104880880140808808140140208208140108108240240108108840840048900048900018900240900180808240180140808280280180208840180140208880880108108280280108108880880048900280900480804048480440804280280480804240480048404280280048404880880018404280280018404880880480204048480480204840480440204880880440808808440408408240240408408840840440208208440048600048600018600840600440808280280480808240480408408280280408408880880480208840480440208880880048600880600140408804140440108804440140600804600140808808140140208208140108108240240108108840840048900048900018900240900140408204140440108204440440900204900440808808440408408240240408408840840440208208440048600048600018600840600140600808600408900240900440900208900108600840600048600048600180408804180480108804480180600804600180808808180180208208180108108280280108108880880018900280900180408204180480108204480480900204900480808808480408408280280408408880880480208208480018600880600408900084900108600084600018600084600180600808600408900280900480900208900108600880600180408240180140408280280180208208180480208208480440108280280480108240480180600048600180808240180140808280280180208840180140208880880108108280280108108880880048900280900180808808180480808808480180408840180140408880880480108840480440108880880480900048900440808280280480808240480408408280280408408880880480208840480440208880880048600880600140600808600408900240900440900208900108600840600048600048600
  48 i
def labels (i : Nat) := Far.read
  0x6886aca886ac688aacac86acac88ac8c8aac688aeca888ec888aec6886aca886ac688aacac86ac8c8aacac88ac688aec888aeca888ec69066ca9066c690a6cad046cad046c69066ca9066c690a6cad846cad846c8e846c698a6ca9866ca9866c698a6c6a866c8a866ca9066c690a6cad046cad046ca9066c690a6c69846c69846c6a846cad846cad846c8e846c698a6ca9866ca9866c698a6c8a866c690aeca908ec890aecad06acad06acb106acb106ac690aec890aeca908ec698aaca986aca986ac698aac6a86ac8a86acad88ac8d8aacb186acb186ac8d8aacad88ac8e86ac6886aca886ac688aacac86acac88ac8c8aac688aeca888ec888aec6886aca886ac688aacac86acac88ac8c8aac688aeca888ec888aecad046cad046c69066ca9066c690a6c69066ca9066c690a6cad846cad846c8e846ca9866ca9866c698a6c698a6c6a866c8a866cad046cad046ca9066c690a6ca9066c690a6c69846c69846c6a846cad846cad846c8e846ca9866ca9866c698a6c698a6c8a866cad06acad06acb106acb106ac690aeca908ec890aec690aeca908ec890aeca986aca986ac698aac698aac6a86ac8a86acb186acb186acad88ac8d8aacad88ac8d8aac8e86ac6116aca116ac611aac6116aca116ac611aac411aec411aeca196aca196ac619aac619aac6296ac6298ac419aec419aec4298ec6116aca116ac611aac411aec411aec6116aca116ac611aaca196ac619aac619aaca196ac6296ac6298ac419aec419aec4298ec61a46c61a46c62a46c41a66c41a66c42a66c61a46c61a46c62a46c41a66c41a66c42a66c62b46c62b46c62c46c42b66c42b66c42c66c61aaaca1a6aca1a6ac61aaac62a6ac82a6ac41aaec41aaec42a8eca1a6aca1a6ac61aaac61aaac62a6ac82a6ac41aaec41aaec42a8ec82b6ac62b8ac82b6ac62b8ac62c6aca116ac611aaca116ac611aac411aec411aec4196ac4196ac4296aca196aca196ac619aac619aac6298ac419aec419aec4298eca116ac611aac411aec411aeca116ac611aac4196ac4196ac4296aca196ac619aac619aaca196ac6298ac419aec419aec4298ec61a46c61a46c62a46c41a66c41a66c42a66c61a46c61a46c62a46c41a66c41a66c42a66c62b46c62b46c62c46c42b66c42b66c42c66c61aaaca1a6aca1a6ac61aaac82a6ac41aaec41aaec42a8eca1a6aca1a6ac61aaac61aaac82a6ac41aaec41aaec42a8ec42b6ac42b6ac42c6ac82b6ac62b8ac82b6ac62b8acad16acad18ac8d1aacad16acad18ac8d1aac691aec691aec691b2c691b2ca996aca996ac699aac699aac6a96ac6a98aca998ec899aeca998ec899aec699b2c699b2c6a98ecad16ac8d1aacad18ac691aec691aec691b2c691b2cad16acad18ac8d1aaca996ac699aac699aaca996ac6a96ac6a98ac899aeca998ec699b2c699b2ca998ec899aec6a98ecada46cada46c8ea46ca9a66ca9a66c69aa6c69aa6c6aa66c6aa86cada46cada46c8ea46ca9a66c69aa6c69aa6ca9a66c6aa66c6aa86c8ab66c6ab86c8ab66c6ab86c6ac66cada46cada46c8ea46ca9a66ca9a66c69aa6c69aa6c6aa86cada46cada46c8ea46ca9a66c69aa6c69aa6ca9a66c6aa86c6ab46c6ab46c6ac46c8ab66c6ab86c8ab66c6ab86cada8ac8daaacb1a6acb1a6ac8daaacada8ac8ea6aca9a8ec89aaeca9a8ec89aaec69ab2c69ab2c6aa8ecb1a6acb1a6acada8ac8daaacada8ac8daaac8ea6ac89aaeca9a8ec69ab2c69ab2ca9a8ec89aaec6aa8ec8ab6ac6ab8ac8ab6ac6ab8ac6ac6ac
  24 i

def orient (i h : Nat) : Pair :=
  let u := Nat.shiftRight (labels i) (Nat.mul 6 h)
  (Nat.land u 7,Nat.land (Nat.shiftRight u 3) 7)

def fans (i : Nat) : Pair :=
  (Nat.mul (first i) (Gate.rep 48 8), Nat.mul (second i) (Gate.rep 48 8))

def tagged (u v : Nat) (z : Pair) :=
  Nat.lor (Nat.land z.1 u) (Nat.land z.2 v)

def xTag (z : Pair) := tagged 0xffffffffffffffffffffffffffffffffffffffffffffffff 0xffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000 z
def yTag (z : Pair) := tagged 0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffff 0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffff000000000000000000000000 z
def zTag (z : Pair) := tagged 0xffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffff 0xffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000 z

def banAll (i j k : Nat) : Nat :=
  let x := fans i
  let y := fans j
  let z := fans k
  Nat.lor (Nat.land (xTag x) (yTag (rev y)))
    (Nat.lor (Nat.land (yTag y) (zTag (rev z))) (Nat.land (zTag z) (xTag (rev x))))

def select (v o : Nat) (x y z : Pair) (acc : Choices) : Choices :=
  let u := triple x y z
  bif Nat.beq (Nat.land v (Nat.shiftLeft 4095 (Nat.mul 48 o))) 0 then (u,mask u)::acc else acc

def variants (v : Nat) (x y z : Pair) : Choices :=
  let a := rev x
  let b := rev y
  let c := rev z
  select v 0 x y z (select v 1 x y c (select v 2 x b z (select v 3 x b c
    (select v 4 a y z (select v 5 a y c (select v 6 a b z (select v 7 a b c [])))))))

def selections (i j k ban h : Nat) :=
  variants (Nat.shiftRight ban (Nat.mul 12 h)) (orient i h) (orient j h) (orient k h)

def upper (i j k : Nat) : List Packed :=
  bif Nat.ble i 424 && Nat.ble j 424 && Nat.ble k 424 then
    let sel := selections i j k (banAll i j k)
    paths (sel 0) (sel 1) (sel 2) (sel 3)
  else Speed.upper (farAxis i,farAxis j,farAxis k)

end KTen.Reject
namespace KTen.Reject
open KTen.Top Speed

def ok (x : Pair) := x.1 < 6 ∧ x.2 < 6

def clash (f : Packed) (x y z : Pair) (p : Nat) : Prop :=
  (plain f.1 p = x.1 ∧ plain f.2.1 p = y.2) ∨
  (plain f.2.1 p = y.1 ∧ plain f.2.2 p = z.2) ∨
  (plain f.2.2 p = z.1 ∧ plain f.1 p = x.2)

theorem lane_zero (v h o : Nat) :
    Nat.land (Nat.shiftRight v (Nat.mul 12 h)) (Nat.shiftLeft 4095 (Nat.mul 48 o)) = 0 ↔
    ∀ p : Nat, p < 12 → v.testBit (o*48+(h*12+p)) = false := by
  change ((v >>> (12*h)) &&& ((2^12-1) <<< (48*o))) = 0 ↔ _
  constructor
  · intro he p hp
    have g := congrArg (fun x : Nat => x.testBit (48*o+p)) he
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Nat.zero_testBit] at g
    rw [show 12*h+(48*o+p)=o*48+(h*12+p) by omega,
       decide_eq_true (show 48*o+p ≥ 48*o by omega),
       decide_eq_true (show 48*o+p-48*o < 12 by omega)] at g
    simpa using g
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro q
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
    by_cases hq : q ≥ 48*o
    · by_cases hq' : q-48*o < 12
      · rw [show 12*h+q=o*48+(h*12+(q-48*o)) by omega, hh _ hq']
        rfl
      · simp [hq']
    · simp [hq]

theorem plain_lt (v i : Nat) : plain v i < 6 := Nat.mod_lt _ (by decide)

theorem clash_mask (f : Packed) (x y z : Pair) (p : Nat) (hx : ok x) (hy : ok y) (hz : ok z) :
    blocked f p &&& mask (triple x y z) = 0 ↔ ¬ clash f x y z p := by
  have h0 := plain_lt f.1 p
  have h1 := plain_lt f.2.1 p
  have h2 := plain_lt f.2.2 p
  unfold ok at hx hy hz
  constructor
  · intro he hc
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ht := congrArg (fun u : Nat => u.testBit (72+(6*x.1+y.2))) he
      simp [blocked,mask,triple,bit,Nat.shiftLeft_eq,ha,hb,Nat.lor_eq] at ht
    · have ht := congrArg (fun u : Nat => u.testBit (6*y.1+z.2)) he
      simp [blocked,mask,triple,bit,Nat.shiftLeft_eq,ha,hb,Nat.lor_eq] at ht
    · have ht := congrArg (fun u : Nat => u.testBit (36+(6*z.1+x.2))) he
      simp [blocked,mask,triple,bit,Nat.shiftLeft_eq,ha,hb,Nat.lor_eq] at ht
  · intro hc
    unfold clash at hc
    apply Nat.eq_of_testBit_eq
    intro q
    simp only [blocked,mask,triple,bit,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.one_mul,
      Nat.lor_eq,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at h
    omega

theorem clash_all (f : Packed) (x y z : Pair) (hx : ok x) (hy : ok y) (hz : ok z) :
    Nat.land (banned f) (mask (triple x y z)) = 0 ↔ ∀ p : Nat, p < 12 → ¬ clash f x y z p := by
  have aux (l : List Nat) : (l.foldr (fun i acc => Nat.lor (blocked f i) acc) 0)
      &&& mask (triple x y z) = 0 ↔ ∀ p ∈ l, ¬ clash f x y z p := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons,Nat.lor_eq,Nat.and_or_distrib_right,Nat.or_eq_zero_iff,
        clash_mask f x y z i hx hy hz,ih]
      simp
  simpa only [Nat.land_eq,banned,List.mem_range] using aux (List.range 12)

end KTen.Reject

namespace KTen.Reject
open KTen.Top Speed

def flipBy (x : Pair) (b : Bool) := bif b then rev x else x

def known (i : Nat) : Prop :=
  first i < 2^48 ∧ second i < 2^48 ∧ ∀ h : Mark,
  orient i h.val = Speed.start (farAxis i) h.val ∧
  (orient i h.val).1 < 6 ∧ (orient i h.val).2 < 6 ∧ ∀ p : Place,
  (first i).testBit (12*h.val+p.val) = (plain (farAxis i) p.val == (orient i h.val).1) ∧
  (second i).testBit (12*h.val+p.val) = (plain (farAxis i) p.val == (orient i h.val).2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem known0 : ∀ t : Fin 85,
  first (0+t.val) < 2^48 ∧ second (0+t.val) < 2^48 ∧ ∀ h : Mark,
  orient (0+t.val) h.val = Speed.start (farAxis (0+t.val)) h.val ∧
  (orient (0+t.val) h.val).1 < 6 ∧ (orient (0+t.val) h.val).2 < 6 ∧ ∀ p : Place,
  (first (0+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (0+t.val)) p.val == (orient (0+t.val) h.val).1) ∧
  (second (0+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (0+t.val)) p.val == (orient (0+t.val) h.val).2) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem known1 : ∀ t : Fin 85,
  first (85+t.val) < 2^48 ∧ second (85+t.val) < 2^48 ∧ ∀ h : Mark,
  orient (85+t.val) h.val = Speed.start (farAxis (85+t.val)) h.val ∧
  (orient (85+t.val) h.val).1 < 6 ∧ (orient (85+t.val) h.val).2 < 6 ∧ ∀ p : Place,
  (first (85+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (85+t.val)) p.val == (orient (85+t.val) h.val).1) ∧
  (second (85+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (85+t.val)) p.val == (orient (85+t.val) h.val).2) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem known2 : ∀ t : Fin 85,
  first (170+t.val) < 2^48 ∧ second (170+t.val) < 2^48 ∧ ∀ h : Mark,
  orient (170+t.val) h.val = Speed.start (farAxis (170+t.val)) h.val ∧
  (orient (170+t.val) h.val).1 < 6 ∧ (orient (170+t.val) h.val).2 < 6 ∧ ∀ p : Place,
  (first (170+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (170+t.val)) p.val == (orient (170+t.val) h.val).1) ∧
  (second (170+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (170+t.val)) p.val == (orient (170+t.val) h.val).2) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem known3 : ∀ t : Fin 85,
  first (255+t.val) < 2^48 ∧ second (255+t.val) < 2^48 ∧ ∀ h : Mark,
  orient (255+t.val) h.val = Speed.start (farAxis (255+t.val)) h.val ∧
  (orient (255+t.val) h.val).1 < 6 ∧ (orient (255+t.val) h.val).2 < 6 ∧ ∀ p : Place,
  (first (255+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (255+t.val)) p.val == (orient (255+t.val) h.val).1) ∧
  (second (255+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (255+t.val)) p.val == (orient (255+t.val) h.val).2) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem known4 : ∀ t : Fin 85,
  first (340+t.val) < 2^48 ∧ second (340+t.val) < 2^48 ∧ ∀ h : Mark,
  orient (340+t.val) h.val = Speed.start (farAxis (340+t.val)) h.val ∧
  (orient (340+t.val) h.val).1 < 6 ∧ (orient (340+t.val) h.val).2 < 6 ∧ ∀ p : Place,
  (first (340+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (340+t.val)) p.val == (orient (340+t.val) h.val).1) ∧
  (second (340+t.val)).testBit (12*h.val+p.val) = (plain (farAxis (340+t.val)) p.val == (orient (340+t.val) h.val).2) := by decide +kernel

theorem known_row (i : Nat) (hi : i < 425) : known i := by
  by_cases hn0 : i < 85
  · have ht : i-0 < 85 := by omega
    have he : 0+(i-0) = i := by omega
    simpa only [known,he] using known0 ⟨i-0,ht⟩
  by_cases hn1 : i < 170
  · have ht : i-85 < 85 := by omega
    have he : 85+(i-85) = i := by omega
    simpa only [known,he] using known1 ⟨i-85,ht⟩
  by_cases hn2 : i < 255
  · have ht : i-170 < 85 := by omega
    have he : 170+(i-170) = i := by omega
    simpa only [known,he] using known2 ⟨i-170,ht⟩
  by_cases hn3 : i < 340
  · have ht : i-255 < 85 := by omega
    have he : 255+(i-255) = i := by omega
    simpa only [known,he] using known3 ⟨i-255,ht⟩
  have ht : i-340 < 85 := by omega
  have he : 340+(i-340) = i := by omega
  simpa only [known,he] using known4 ⟨i-340,ht⟩

private theorem fan_bit (i h p o : Nat) (hi : i < 425) (hh : h < 4) (hp : p < 12)
    (ho : o < 8) (b : Bool) :
    ((flipBy (fans i) b).1.testBit (o*48+(h*12+p)) =
      (plain (farAxis i) p == (flipBy (orient i h) b).1)) ∧
    ((flipBy (fans i) b).2.testBit (o*48+(h*12+p)) =
      (plain (farAxis i) p == (flipBy (orient i h) b).2)) := by
  obtain ⟨hf,hs,hr⟩ := known_row i hi
  obtain ⟨h₁,h₂⟩ := (hr ⟨h,hh⟩).2.2.2 ⟨p,hp⟩
  have h₃ := Gate.bit_mulrep 48 8 (first i) hf o (h*12+p) ho (by omega)
  have h₄ := Gate.bit_mulrep 48 8 (second i) hs o (h*12+p) ho (by omega)
  change (first i).testBit (12*h+p) = (plain (farAxis i) p == (orient i h).1) at h₁
  change (second i).testBit (12*h+p) = (plain (farAxis i) p == (orient i h).2) at h₂
  rw [← Nat.mul_comm h 12] at h₁ h₂
  rw [h₁] at h₃
  rw [h₂] at h₄
  cases b
  · exact ⟨h₃,h₄⟩
  · exact ⟨h₄,h₃⟩


private theorem x_bits : ∀ o : Fin 8, ∀ r : Fin 48,
    (0xffffffffffffffffffffffffffffffffffffffffffffffff : Nat).testBit (o.val*48+r.val) = !(o.val.testBit 2) ∧
    (0xffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000 : Nat).testBit (o.val*48+r.val) = o.val.testBit 2 := by
  decide +kernel

private theorem x_bit (x : Pair) (o r : Nat) (ho : o < 8) (hr : r < 48) :
    (xTag x).testBit (o*48+r) = (flipBy x (o.testBit 2)).1.testBit (o*48+r) := by
  have h := x_bits ⟨o,ho⟩ ⟨r,hr⟩
  dsimp only at h
  unfold xTag tagged
  rw [Nat.lor_eq,Nat.testBit_or,Nat.land_eq,Nat.land_eq,Nat.testBit_and,
    Nat.testBit_and,h.1,h.2]
  cases e : o.testBit 2 <;> simp [flipBy,rev]


private theorem y_bits : ∀ o : Fin 8, ∀ r : Fin 48,
    (0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffff : Nat).testBit (o.val*48+r.val) = !(o.val.testBit 1) ∧
    (0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffff000000000000000000000000 : Nat).testBit (o.val*48+r.val) = o.val.testBit 1 := by
  decide +kernel

private theorem y_bit (x : Pair) (o r : Nat) (ho : o < 8) (hr : r < 48) :
    (yTag x).testBit (o*48+r) = (flipBy x (o.testBit 1)).1.testBit (o*48+r) := by
  have h := y_bits ⟨o,ho⟩ ⟨r,hr⟩
  dsimp only at h
  unfold yTag tagged
  rw [Nat.lor_eq,Nat.testBit_or,Nat.land_eq,Nat.land_eq,Nat.testBit_and,
    Nat.testBit_and,h.1,h.2]
  cases e : o.testBit 1 <;> simp [flipBy,rev]


private theorem z_bits : ∀ o : Fin 8, ∀ r : Fin 48,
    (0xffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffff : Nat).testBit (o.val*48+r.val) = !(o.val.testBit 0) ∧
    (0xffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000 : Nat).testBit (o.val*48+r.val) = o.val.testBit 0 := by
  decide +kernel

private theorem z_bit (x : Pair) (o r : Nat) (ho : o < 8) (hr : r < 48) :
    (zTag x).testBit (o*48+r) = (flipBy x (o.testBit 0)).1.testBit (o*48+r) := by
  have h := z_bits ⟨o,ho⟩ ⟨r,hr⟩
  dsimp only at h
  unfold zTag tagged
  rw [Nat.lor_eq,Nat.testBit_or,Nat.land_eq,Nat.land_eq,Nat.testBit_and,
    Nat.testBit_and,h.1,h.2]
  cases e : o.testBit 0 <;> simp [flipBy,rev]


private theorem flip_rev (b : Bool) (x : Pair) : (flipBy (rev x) b).1 = (flipBy x b).2 := by
  cases b <;> rfl

theorem paint_bit (i j k h p o : Nat) (hi : i < 425) (hj : j < 425) (hk : k < 425)
    (hh : h < 4) (hp : p < 12) (ho : o < 8) :
    (banAll i j k).testBit (o*48+(h*12+p)) = false ↔
      ¬ clash (farAxis i,farAxis j,farAxis k)
        (flipBy (orient i h) (o.testBit 2))
        (flipBy (orient j h) (o.testBit 1))
        (flipBy (orient k h) (o.testBit 0)) p := by
  have x := fan_bit i h p o hi hh hp ho (o.testBit 2)
  have y := fan_bit j h p o hj hh hp ho (o.testBit 1)
  have z := fan_bit k h p o hk hh hp ho (o.testBit 0)
  have hr : h*12+p < 48 := by omega
  simp only [banAll,Nat.lor_eq,Nat.testBit_or,Nat.land_eq,Nat.testBit_and,
    x_bit _ o _ ho hr,y_bit _ o _ ho hr,z_bit _ o _ ho hr,flip_rev,
    x.1,x.2,y.1,y.2,z.1,z.2,clash]
  rw [Bool.eq_false_iff]
  unfold Ne
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]

private theorem orientation_ok (i h : Nat) (hi : i < 425) (hh : h < 4) (b : Bool) :
    ok (flipBy (orient i h) b) := by
  have t := (known_row i hi).2.2 ⟨h,hh⟩
  cases b
  · exact ⟨t.2.1,t.2.2.1⟩
  · exact ⟨t.2.2.1,t.2.1⟩

theorem select_eq (i j k h o : Nat) (hi : i < 425) (hj : j < 425) (hk : k < 425)
    (hh : h < 4) (ho : o < 8) (ds : Choices) :
    let x := flipBy (orient i h) (o.testBit 2)
    let y := flipBy (orient j h) (o.testBit 1)
    let z := flipBy (orient k h) (o.testBit 0)
    select (Nat.shiftRight (banAll i j k) (Nat.mul 12 h)) o x y z ds =
      push (banned (farAxis i,farAxis j,farAxis k)) x y z ds := by
  let x := flipBy (orient i h) (o.testBit 2)
  let y := flipBy (orient j h) (o.testBit 1)
  let z := flipBy (orient k h) (o.testBit 0)
  let u := Nat.land (Nat.shiftRight (banAll i j k) (Nat.mul 12 h))
    (Nat.shiftLeft 4095 (Nat.mul 48 o))
  let v := Nat.land (banned (farAxis i,farAxis j,farAxis k)) (mask (triple x y z))
  have he : u = 0 ↔ v = 0 := by
    unfold u v
    rw [lane_zero,clash_all _ x y z (orientation_ok _ _ hi hh _)
      (orientation_ok _ _ hj hh _) (orientation_ok _ _ hk hh _)]
    exact forall_congr' fun p => forall_congr' fun hp => paint_bit i j k h p o hi hj hk hh hp ho
  have hb : Nat.beq u 0 = Nat.beq v 0 := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Nat.beq_eq] using he
  change (bif Nat.beq u 0 then (triple x y z,mask (triple x y z)) :: ds else ds) =
    (bif Nat.beq v 0 then (triple x y z,mask (triple x y z)) :: ds else ds)
  rw [hb]


theorem selections_eq (i j k h : Nat) (hi : i < 425) (hj : j < 425) (hk : k < 425)
    (hh : h < 4) :
    selections i j k (banAll i j k) h = Speed.selectors (farAxis i,farAxis j,farAxis k)
      (banned (farAxis i,farAxis j,farAxis k)) h := by
  have r0 := select_eq i j k h 0 hi hj hk hh (by decide)
  simp only [show (0:Nat).testBit 0 = false by decide,show (0:Nat).testBit 1 = false by decide,show (0:Nat).testBit 2 = false by decide,flipBy,Bool.cond_false] at r0
  have r1 := select_eq i j k h 1 hi hj hk hh (by decide)
  simp only [show (1:Nat).testBit 0 = true by decide,show (1:Nat).testBit 1 = false by decide,show (1:Nat).testBit 2 = false by decide,flipBy,Bool.cond_true,Bool.cond_false] at r1
  have r2 := select_eq i j k h 2 hi hj hk hh (by decide)
  simp only [show (2:Nat).testBit 0 = false by decide,show (2:Nat).testBit 1 = true by decide,show (2:Nat).testBit 2 = false by decide,flipBy,Bool.cond_true,Bool.cond_false] at r2
  have r3 := select_eq i j k h 3 hi hj hk hh (by decide)
  simp only [show (3:Nat).testBit 0 = true by decide,show (3:Nat).testBit 1 = true by decide,show (3:Nat).testBit 2 = false by decide,flipBy,Bool.cond_true,Bool.cond_false] at r3
  have r4 := select_eq i j k h 4 hi hj hk hh (by decide)
  simp only [show (4:Nat).testBit 0 = false by decide,show (4:Nat).testBit 1 = false by decide,show (4:Nat).testBit 2 = true by decide,flipBy,Bool.cond_true,Bool.cond_false] at r4
  have r5 := select_eq i j k h 5 hi hj hk hh (by decide)
  simp only [show (5:Nat).testBit 0 = true by decide,show (5:Nat).testBit 1 = false by decide,show (5:Nat).testBit 2 = true by decide,flipBy,Bool.cond_true,Bool.cond_false] at r5
  have r6 := select_eq i j k h 6 hi hj hk hh (by decide)
  simp only [show (6:Nat).testBit 0 = false by decide,show (6:Nat).testBit 1 = true by decide,show (6:Nat).testBit 2 = true by decide,flipBy,Bool.cond_true,Bool.cond_false] at r6
  have r7 := select_eq i j k h 7 hi hj hk hh (by decide)
  simp only [show (7:Nat).testBit 0 = true by decide,show (7:Nat).testBit 1 = true by decide,show (7:Nat).testBit 2 = true by decide,flipBy,Bool.cond_true] at r7

  have hx : orient i h = Speed.start (farAxis i) h := ((known_row i hi).2.2 ⟨h,hh⟩).1
  have hy : orient j h = Speed.start (farAxis j) h := ((known_row j hj).2.2 ⟨h,hh⟩).1
  have hz : orient k h = Speed.start (farAxis k) h := ((known_row k hk).2.2 ⟨h,hh⟩).1
  unfold selections variants
  dsimp only
  rw [r0,r1,r2,r3,r4,r5,r6,r7,hx,hy,hz]
  rfl

theorem upper_eq (i j k : Nat) :
    upper i j k = Speed.upper (farAxis i,farAxis j,farAxis k) := by
  unfold upper
  cases h : (Nat.ble i 424 && Nat.ble j 424 && Nat.ble k 424)
  · rfl
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  have hh := selections_eq i j k
  have hi : i < 425 := by omega
  have hj : j < 425 := by omega
  have hk : k < 425 := by omega
  simp only [Bool.cond_true,hh 0 hi hj hk (by decide),hh 1 hi hj hk (by decide),
    hh 2 hi hj hk (by decide),hh 3 hi hj hk (by decide)]
  rfl

end KTen.Reject
