namespace Conjectures.Erdos.P1045.FastCore

def unit : Nat := 10000000000
def sq : Nat := unit * unit
def guardUnit : Nat := 1000000000000
def piG : Nat := 3141592653589
def half : Nat := 15707963267
def lam : Nat := 9999000000
def up (num den : Nat) : Nat := (num + den - 1) / den
def field (data off width : Nat) : Nat := (data >>> off) % (1 <<< width)

def horner (prodSq : Nat) : Nat -> Nat
  | 0 => 2 * unit / 19
  | count+1 => 2 * unit / (17-2*count) + horner prodSq count * prodSq / sq

def core (small large : Nat) : Nat :=
  let ratio := unit * (large-small) / (large+small)
  horner (ratio*ratio) 9 * ratio / unit

def reduceLog (num den : Nat) : Nat -> Nat
  | 0 => 0
  | fuel+1 => if num >= 2*den then 6931471804 + reduceLog num (2*den) fuel else core den num

def phi (point : Nat) : Nat := reduceLog unit point 40 - (unit-point)

def chord (left right first last : Nat) : Bool :=
  let width := right-left
  let diff := first-last
  let den := lam*width
  let num := den+unit*diff
  if left*num >= unit*den then decide (lam*phi left/unit > first)
  else if right*num <= unit*den then decide (lam*phi right/unit > last)
  else decide (lam*reduceLog num den 40/unit > first + up (diff*left) width)

def series (prodSq term degree : Nat) : Nat -> Nat
  | 0 => term
  | count+1 =>
    let next := term*prodSq/(guardUnit*guardUnit*(degree+1)*(degree+2))
    term - series prodSq next (degree+2) count

def raw (num den : Nat) : Nat :=
  let arg := num*piG/den
  let prodSq := arg*arg
  let sine := series prodSq arg 1 7
  let cosine := guardUnit - series prodSq (guardUnit*prodSq/(guardUnit*guardUnit*2)) 2 7
  sine + (cosine <<< 40)

def table (den : Nat) : Nat -> Nat
  | 0 => 0
  | index+1 => table den index + (raw index den <<< (80*index))

def coarse : Nat := table 256 128
def fine : Nat := table 32768 128

structure Trial where
  hi : Nat
  sn : Nat
  sx : Nat
  cn : Nat
  cx : Nat

def snapped (code : Nat) : Trial :=
  if code == 16384 then .mk (half+1) unit unit 0 0 else
  let pos := 80*(code/128)
  let idx := 80*(code % 128)
  let sin1 := field coarse pos 40
  let cos1 := field coarse (pos+40) 40
  let sin2 := field fine idx 40
  let cos2 := field fine (idx+40) 40
  let sine := (sin1*cos2 + cos1*sin2)/(100*guardUnit)
  let cosine := (cos1*cos2 - sin1*sin2)/(100*guardUnit)
  .mk (code*piG/3276800+2) (sine-1) (min unit (sine+2)) (cosine-1) (min unit (cosine+2))

structure Ang where
  lo : Nat
  sn : Nat
  sx : Nat
  cn : Nat
  cx : Nat
  mn : Nat
  mx : Nat

def atIndex (order data index : Nat) : Ang :=
  let pos := 80*index
  let sine := field data pos 40 / 100
  let cosine := field data (pos+40) 40 / 100
  let sn := sine-1
  let sx := min unit (sine+2)
  let cn := cosine-1
  let cx := min unit (cosine+2)
  .mk (index*piG/(100*order)) sn sx cn cx (10*sn*sn/(9*cx)) (up (10*sx*sx) (9*cn))

def tangentWith (tight : Bool) (order base point code : Nat) (angle other : Ang) : Nat :=
  let trial := snapped code
  let dist := trial.hi-angle.lo
  let active := (16384-code)*order < 32768*base
  let under := (trial.sn-other.cx)*unit/other.mx
  let over := up ((trial.sx-other.cn)*unit) other.mn
  let low := if active then angle.sn*trial.cn*sq/(other.sx*(unit-under)) else angle.sn*unit
  let high := if active then up (angle.sx*trial.cx*sq) (other.sn*(unit-over)) else angle.sx*unit
  let before := if tight ∧ code > 1 ∧ point*trial.sx > low then
      let prev := snapped (code-1)
      let lower := (prev.sn-other.cx)*unit/other.mx
      let bound := if (16385-code)*order < 32768*base then angle.sn*prev.cn*sq/(other.sx*(unit-lower)) else angle.sn*unit
      if bound ≥ point*prev.sx then min dist (trial.hi-prev.hi+2) else dist
    else dist
  let after := if tight ∧ code < 16384 ∧ high > point*trial.sn then
      let next := snapped (code+1)
      let upper := up ((next.sx-other.cn)*unit) other.mn
      let bound := if (16383-code)*order < 32768*base then
          if upper > unit/2 then sq+1 else up (angle.sx*next.cx*sq) (other.sn*(unit-upper))
        else angle.sx*unit
      if bound ≤ point*next.sn then min (half+3-trial.hi) (next.hi-trial.hi+2) else half+3-trial.hi
    else half+3-trial.hi
  let loss := max ((point*trial.sx-low)*before) ((high-point*trial.sn)*after)
  let extra := if active then angle.sx*(half+1-other.lo-angle.lo) +
    up (angle.sx*other.mx*(core (unit-over) unit+6)) other.sn else angle.sx*dist
  if active /\ (other.mn = 0 \/ over > unit/2) then sq else
  up (((point*trial.cx+extra)*unit+loss) - point*angle.cn*unit) sq

def tangent (order base point code : Nat) (angle other : Ang) : Nat :=
  tangentWith false order base point code angle other

structure Flow where
  mass : Nat
  heads : Nat
  items : Nat
  count : Nat
  valid : Bool

def insert (order data base lag weight : Nat) (state : Flow) : Flow :=
  let incoming := up (weight*(atIndex order data lag).cx) unit
  let coeff := up (weight*(atIndex order data base).sx) unit
  let pos := 16*base
  let head := field state.heads pos 16
  let item := head + (lag <<< 16) + (coeff <<< 24)
  let total := field state.mass (48*base) 48 + incoming
  .mk (state.mass+(incoming <<< (48*base))) (state.heads+((state.count+1-head) <<< pos))
    (state.items+(item <<< (72*state.count))) (state.count+1)
    (state.valid && decide (total < 281474976710656 /\ coeff < 281474976710656 /\ state.count < 65535))

def split (order data parent amount packed remaining : Nat) (state : Flow) : Nat -> Flow
  | 0 => { state with valid := false }
  | fuel+1 =>
    if packed == 0 then { state with valid := state.valid && remaining == 0 } else
    let child := packed % 256
    let lag := parent-child
    let prob := field packed 8 17
    let weight := up (amount*prob*(if child == lag then 2 else 1)) 100000
    let left := insert order data child lag weight state
    let both := if child == lag then left else insert order data lag child weight left
    if child > 0 /\ child <= lag /\ child + lag = parent /\ prob > 0 /\ prob <= remaining then
      split order data parent amount (packed >>> 25) (remaining-prob) both fuel
    else { state with valid := false }

def descend (order data parent : Nat) (state : Flow) : List Nat -> Flow
  | [] => { state with valid := state.valid && parent == 1 }
  | packed::tail =>
    let amount := up sq (atIndex order data parent).sn + field state.mass (48*parent) 48
    let next := split order data parent amount packed 100000 state 130
    descend order data (parent-1) next tail

def edge (items head : Nat) : Nat := field items (72*(head-1)) 72

def terms (order data items base point head ids : Nat) : Nat -> Nat
  | 0 => sq*sq
  | fuel+1 =>
    if head == 0 then (if ids == 0 then 0 else sq*sq) else
    let item := edge items head
    let angle := atIndex order data (field item 16 8)
    let other := atIndex order data base
    let cost := tangent order base point (ids % 16384+1) angle other
    (item >>> 24)*cost + terms order data items base point (item % 65536) (ids >>> 14) fuel

def rays (order data items first last head maxCost leftCost : Nat) : Nat -> Bool
  | 0 => false
  | fuel+1 =>
    if head == 0 then decide (up maxCost unit < lam /\ up leftCost unit < lam*phi first/unit) else
    let item := edge items head
    let angle := atIndex order data (field item 16 8)
    let weight := item >>> 24
    let left := up (angle.sx*(half+1-angle.lo)) unit
    decide (100*last*last + 19*angle.cn*angle.cn > 100*sq) &&
      rays order data items first last (item % 65536) (maxCost+weight*angle.mx) (leftCost+weight*left) fuel

def points (order data items base head first prev cost : Nat) : List Nat -> Bool
  | [] => decide (prev > first) && rays order data items first prev head 0 0 256
  | packed::tail =>
    let point := packed % 17179869184
    let value := up (terms order data items base point head (packed >>> 34) 256) unit
    decide (prev < point /\ point < unit) && (prev == 0 || chord prev point cost value) &&
      points order data items base head (if prev == 0 then point else first) point value tail

def rows (order data items heads base : Nat) : List (List Nat) -> Bool
  | [] => base == order/2
  | plan::tail =>
    let head := field heads (16*base) 16
    (if head == 0 then plan.isEmpty else points order data items base head 0 0 0 plan) &&
      rows order data items heads (base+1) tail

def checkSmall (order : Nat) (law : List Nat) (plans : List (List Nat)) : Bool :=
  let data := table order (order/2+1)
  let state := descend order data (order/2) (.mk 0 0 0 0 true) law
  decide (order >= 5) && order % 2 == 1 && law.length == order/2-1 &&
    plans.length == order/2-1 && state.valid && rows order data state.items state.heads 1 plans

structure ProfileSpec where
  order : Nat
  alpha : Nat
  gamma : Nat
  den : Nat
  records : List Nat
  tags : List Nat
  bounds : List Nat

def highG : Nat := up 31415926536 324
def limit : Nat := 9980000000
def profileData : Nat := table 324 164

def profileAngle (index : Nat) : Ang :=
  if index == 0 then .mk 0 0 0 unit unit 0 0 else atIndex 324 profileData index

def ray (spec : ProfileSpec) (cell degree : Nat) : Nat :=
  let coeff := if cell == 0 then (if degree == 0 then 6 else if degree == 1 then 4 else if degree == 2 then 2 else 1)
    else if cell == 1 && degree == 0 then 1 else 0
  up (2*spec.alpha*(spec.gamma*unit*coeff + 2002*highG*(6-3*cell-degree))) 60000000

structure Balance where
  diagonal : Nat
  incoming : Nat
  rowOne : Nat
  count : Nat
  valid : Bool

def addMass (base lag weight : Nat) (state : Balance) : Balance :=
  let inc := 2*weight*(profileAngle (lag-2)).cx
  .mk (state.diagonal+(weight <<< (96*(base+lag)))) (state.incoming+(inc <<< (96*base)))
    (state.rowOne + if base == 1 then weight else 0) (state.count+1) state.valid

def balance (prev : Nat) (state : Balance) : List Nat -> Balance
  | [] => state
  | word::tail =>
    let base := word % 256
    let lag := field word 8 8
    let weight := word >>> 16
    let key := 256*base+lag
    let left := addMass base lag weight state
    let both := if base == lag then left else addMass lag base weight left
    if prev < key ∧ 1 ≤ base ∧ base ≤ lag ∧ base+lag ≤ 163 ∧ 0 < weight ∧
       weight < 281474976710656 ∧ (lag+2)*highG < 13000000000 then
      balance key both tail
    else { state with valid := false }

def massTests (state : Balance) (den : Nat) : Nat -> Bool
  | 0 => true
  | count+1 =>
    let parent := count+2
    let row := field state.diagonal (96*parent) 96
    let arrivals := field state.incoming (96*parent) 96
    decide (row*unit > arrivals + den*up sq (profileAngle parent).sn) && massTests state den count

def bridge (left right first last : Nat) : Bool :=
  let upper := max first last
  let gap := right-left
  decide (left < right ∧ 0 < phi right ∧ upper + up (upper*gap*gap*unit) (8*left*left*phi right) < limit)

def bridges (prev bound : Nat) : List Nat -> List Nat -> Bool
  | [point], [value] => prev == 9950000000 && point == unit && decide (value < limit)
  | point::tail, value::rest =>
    decide (point < unit ∧ value < limit) && bridge prev point bound value && bridges point value tail rest
  | _, _ => false

def allBridges : List Nat -> List Nat -> Bool
  | left::first::tail, low::bound::rest =>
    left == 0 && first == 7000000 && decide (low < limit ∧ bound < limit) && bridges first bound tail rest
  | _, _ => false

def checkProfileHeader (spec : ProfileSpec) : Bool :=
  let state := balance 0 (.mk 0 0 0 0 true) spec.records
  let cap := up (highG*highG*(up sq (profileAngle 1).sn + up (2*state.rowOne*unit) spec.den)) sq
  let denom := 2*spec.alpha*highG
  let tail := spec.alpha*reduceLog (denom+10000*(profileAngle 2).cn) denom 40/10000
  let cosine := (raw 414 1000 >>> 40)/100-1
  spec.order == 324 && spec.alpha == 3061 && spec.gamma == 1605 && spec.den == 100000000 &&
    spec.records.length == 603 && spec.tags.length == 59 && spec.bounds.length == 59 &&
    state.valid && state.count == 1173 && massTests state spec.den 162 &&
    decide (1000*cap < spec.gamma*unit ∧ 90*highG < unit ∧ half+1 < tail ∧
      10*45*2*10000 < 9*spec.alpha*(2*45*45-1) ∧ 1001*(6*45*45-1) > 1000*6*45*45 ∧
      414*31415926535 > 1300*unit ∧ 100*9950000000*9950000000+19*cosine*cosine > 100*sq ∧
      ray spec 0 0 < limit) && allBridges spec.tags spec.bounds

def unpackTrials : List Nat -> Nat
  | [] => 0
  | word::tail => word + (unpackTrials tail <<< 1344)

structure Prices where
  point : Nat
  divisor : Nat
  codes : Nat
  freeCodes : Nat

def profilePrice (point index other code : Nat) : Nat :=
  let angle := profileAngle index
  if index == 0 then 0 else
  if point == unit then angle.mx else
  if point == 0 then up (angle.sx*(half+1-angle.lo)) unit else
    tangentWith true 324 other point code angle (profileAngle other)

def freePrice (prices : Prices) (index : Nat) : Nat :=
  profilePrice prices.point index 0 (field prices.freeCodes (14*index) 14+1)

structure Line where
  start : Nat
  stop : Nat
  shift : Nat
  width : Nat
  diff : Nat

def makeLine (prices : Prices) (base lag idx : Nat) : Line :=
  let cut := lag-2
  let top := lag+2
  let other := min (base-2) (162-top)
  let start := profilePrice prices.point cut other (field prices.codes (28*idx) 14+1)
  let stop := profilePrice prices.point top other (field prices.codes (28*idx+14) 14+1)
  let dist := up (top*(piG+1)) 32400 - (profileAngle cut).lo
  let shift := up (45*dist*dist) (100*unit)
  let error := if prices.point == unit then 0 else if prices.point ≥ (profileAngle top).sx then
    min shift (max (freePrice prices cut-start) (freePrice prices top-stop)) else shift
  .mk start stop error (top-cut) (lag-cut)

def contribution (line : Line) (weight den offset : Nat) : Nat :=
  let rise := line.stop-line.start
  let fall := line.start-line.stop
  let factor := 16*line.diff+16-8*offset
  let value := 16*(line.start+line.shift)*line.width+factor*rise+rise+fall-factor*fall
  up (value*weight*unit) (16*line.width*den)

structure Sums where
  cells : Nat
  count : Nat
  valid : Bool

def addLine (prices : Prices) (base lag weight : Nat) (state : Sums) : Sums :=
  let line := makeLine prices base lag state.count
  let first := contribution line weight prices.divisor 0
  let second := contribution line weight prices.divisor 1
  let third := contribution line weight prices.divisor 2
  let fourth := contribution line weight prices.divisor 3
  let fifth := contribution line weight prices.divisor 4
  let packed := first+(second <<< 64)+(third <<< 128)+(fourth <<< 192)+(fifth <<< 256)
  .mk (state.cells+(packed <<< (320*(base+1)))) (state.count+1)
    (state.valid && decide (max (max first second) (max third (max fourth fifth)) < 4503599627370496))

def sums (prices : Prices) (state : Sums) : List Nat -> Sums
  | [] => state
  | word::tail =>
    let base := word % 256
    let lag := field word 8 8
    let weight := word >>> 16
    let left := addLine prices base lag weight state
    let both := if base == lag then left else addLine prices lag base weight left
    sums prices both tail

def hat (cells row offset : Nat) : Nat :=
  let pos := 320*(row+1)+64*offset
  let center := field cells pos 64
  max center (up (field cells (pos-256) 64+4*center+field cells (pos+256) 64) 6)

def cellTest (spec : ProfileSpec) (cells bound cell : Nat) : Bool :=
  let sine := (profileAngle cell).sx
  let raised := sine+up (highG*(profileAngle cell).cx) unit
  let first := hat cells cell 2
  let middle := up (hat cells cell 3 + hat cells (cell+1) 1) 2
  let last := hat cells (cell+1) 2
  let zero := if cell == 0 then limit-1 else bound
  decide (up (6*sine*first) (3*unit)+ray spec cell 0 ≤ zero ∧
    up (2*(2*sine*middle+raised*first)) (3*unit)+ray spec cell 1 ≤ bound ∧
    up (2*(sine*last+2*raised*middle)) (3*unit)+ray spec cell 2 ≤ bound ∧
    up (6*raised*last) (3*unit)+ray spec cell 3 ≤ bound)

def cellTests (spec : ProfileSpec) (cells bound : Nat) : Nat -> Bool
  | 0 => true
  | cell+1 => cellTest spec cells bound cell && cellTests spec cells bound cell

def checkProfileTag (spec : ProfileSpec) (tagIdx : Nat) (words : List Nat) : Bool :=
  let point := spec.tags[tagIdx]?.getD (unit+1)
  let bound := spec.bounds[tagIdx]?.getD unit
  let divisor := if point == unit then unit else phi (max 7000000 point)
  let prices : Prices := .mk point (divisor*spec.den) (unpackTrials words.tail) (words.headD 0)
  let state := sums prices (.mk 0 0 true) spec.records
  decide (tagIdx < 59 ∧ point ≤ unit ∧ bound < limit ∧ 0 < divisor) &&
    state.valid && state.count == 1173 && cellTests spec state.cells bound 162

end Conjectures.Erdos.P1045.FastCore
