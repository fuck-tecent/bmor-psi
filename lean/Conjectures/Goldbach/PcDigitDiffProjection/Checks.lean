import Conjectures.Goldbach.PcDigitDiffProjection.Chain

namespace DigitCover.Ribbon

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def coeff (i : ℕ) :=
  part 40 i 0x129c07890013602d37001438439b001527ac9b0016329f9400175e70c00018b1f7a5001a3625d3001bf6eaf8001e04998a0020762a6000236d16d200271c4817002bd56efa0032257716003b15548c0048fc3b440061504f0500aa4c8a4902540be400

def weight (t : ℕ) :=
  if t=0 then 20000000000
  else if t=1 then 1250000000
  else if t=3 then 1000000000
  else if t % 2 = 0 then coeff (t/2) else 0

def D := 10000000
def T := 1000000000

def checkField (four : Bool) (x i : ℕ) :=
  if i = 3 ∧ four = false then 1024 else part 11 i x

def invertField (s i x : ℕ) := if part 1 i s = 0 then x else 2048-x

def testEntry (r : Rig) (x t : ℕ) := part r.width t (part (r.width*r.p.n) x r.p.data)

def Rig.testSigns (r : Rig) :=
  every (fun x =>
    every (fun t =>
      let x' := (r.p.m-1+r.p.b+r.p.b-x-t) % r.p.b
      let y := testEntry r x t
      let z := testEntry r x' t
      let s := part 4 t r.p.signs
      every (fun i => checkField r.four z i == invertField s i (checkField r.four y i)) 4)
      r.p.n) r.p.b

def Tier.chop (w : Tier) (m l u k : ℕ) :=
  let n := (m+1-u)/2
  let h := n+l-2-k
  let cnt := min (min (k+1) (h+1)) (min n l)
  let a := part 80 k (w.chord u)
  decide (a ≤ unit ∧ a = part 80 h (w.chord u) ∧
    unit ≤ a + cnt * (part 32 k w.rates + part 32 h w.rates))

def Tier.ratesOk (w : Tier) (m l : ℕ) :=
  every (fun k => decide (part 32 k w.rates * l * D^(2*k+1) ≤
    unit*(w.a*w.ρ^(2*k) + w.g*w.σ^(2*k)))) (m+1) &&
  every (w.chop m l 0) ((m+1)/2+l-1) &&
  every (w.chop m l 1) (m/2+l-1)

def rayMass (u l k : ℕ) :=
  u^k*D^(k+2)*((D^(2*(l-k)) - u^(2*(l-k))) / (D^2-u^2))

def runMass (u l : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if i=0 then 1 else 2)*rayMass u l i ^2 + runMass u l i

def Tier.billOk (w : Tier) (l : ℕ) :=
  let a := runMass w.ρ l l
  let g := runMass w.σ l l
  let N := D^(4*l+1)*l^3*w.v
  decide (0<w.ρ ∧ w.ρ < D ∧ 0<w.σ ∧ w.σ < D ∧
    0<w.a ∧ 0<w.g ∧ 0<w.v ∧ 0<w.d ∧ w.cost ≤ 21*w.d ∧
    w.d*N + 2*T*(w.a*a*w.v + w.g*g*1000) ≤ w.cost*N) &&
  every (fun k => decide (583*rayMass w.ρ l k ^2 ≤
    1000*(l-k)^2*w.ρ^(2*(l-1))*D^(2*(l+1)))) l

def Tier.ticket (w : Tier) (pos : Bool) (k : ℕ) :=
  w.cost*(w.a*1000*(if pos then 1417 else 583)*w.ρ^k +
    w.g*w.v*(if pos then 2000 else 0)*w.σ^k)

def Mesh.exactPrice (p : Mesh) (pos : Bool) (k : ℕ) :=
  unit*(p.lo.ticket pos k+p.hi.ticket pos k) / (T*D^(k+1)*1000000*(2*p.m))

def Mesh.priceOk (p : Mesh) :=
  every (fun k => (part 32 k p.up == p.exactPrice true k) &&
      (part 32 k p.dn == p.exactPrice false k)) (2*p.m-1)

def Mesh.gainsOk (p : Mesh) :=
  every (fun t => part 32 t p.gains == unit*p.C*weight t / (100000000*20000000000)) p.n &&
  decide (0 < p.C ∧ (p.C*p.b^2)^40000*p.b^5153 ≤ (100000000*p.m^2)^40000)

def Rig.layout (r : Rig) :=
  let p := r.p
  (r.fees == spool p.b (fun t => part 32 (min t (p.b-t)) p.gains)) &&
  every (fun k =>
    (part 192 k r.left == ray (part 32 k p.dn) k) &&
    (part 192 k r.right == ray (part 32 (2*p.m-2-k) p.dn) k)) (2*p.m-1)

def Rig.tests (r : Rig) :=
  let p := r.p
  let l := (p.m+1)/2
  let k := p.m/2
  decide (101 ≤ p.b ∧ p.b ≤ 163 ∧ 99 ≤ p.m ∧ p.m ≤ p.b ∧ p.b+1 = 2*p.n ∧ p.m % 2=1) &&
  r.layout && p.gainsOk && p.priceOk && p.lo.ratesOk p.m l && p.hi.ratesOk p.m k &&
  p.lo.billOk l && p.hi.billOk k

end DigitCover.Ribbon

