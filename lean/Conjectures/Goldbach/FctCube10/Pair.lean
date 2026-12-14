

section
-- C10PCheck
namespace FctCube10.PCheck
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def b : Nat := 5192296858534827628530496329220096
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def M : Nat := 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444734
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def H : Nat := 69992023193056381579920071267763897171274755363902695299132202914936428941381508227252927464707457024
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def h : Nat := 2596148429267413814265248164610048
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def t (plus : Bool) : Nat := if plus then 2*b*b-b-2 else b*b-b
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def bias : Nat := M-512*(1+b+b*b)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def j (Y : Nat) : Nat :=
  (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.mod Y 1024) (Nat.mul (Nat.mod (Nat.div Y 1024) 1024) b)) (Nat.mul (Nat.mod (Nat.div Y 1048576) 1024) (Nat.mul b b))) bias) M)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def ret (t A B C D E : Nat) : Nat :=
  let u := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow A 5) (Nat.mul (Nat.mul (Nat.mul 5 t) (Nat.add (Nat.mul E B) (Nat.mul D C))) (Nat.pow A 3))) (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 2)) (Nat.add (Nat.mul (Nat.pow E 2) C) (Nat.mul E (Nat.pow D 2)))) (Nat.pow A 2))) (Nat.mul (Nat.mul 5 (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul t C) (Nat.pow B 3)) (Nat.mul (Nat.mul (Nat.pow t 2) (Nat.pow E 2)) (Nat.pow B 2))) (Nat.mul (Nat.mul (Nat.pow t 2) (Nat.pow D 2)) (Nat.pow C 2))) (Nat.mul (Nat.mul (Nat.pow t 3) (Nat.pow E 3)) D))) A)) (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 2)) (Nat.add (Nat.mul E (Nat.pow C 2)) (Nat.mul (Nat.pow D 2) C))) (Nat.pow B 2))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 3)) (Nat.pow E 3)) C) B)) (Nat.mul (Nat.pow t 2) (Nat.pow C 5))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 3)) E) (Nat.pow D 3)) C)) (Nat.mul (Nat.pow t 4) (Nat.pow E 5)))
  let v := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 5 t) (Nat.add (Nat.mul D (Nat.pow B 2)) (Nat.mul (Nat.pow C 2) B))) (Nat.pow A 2)) (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 2)) (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul E D) C) B) (Nat.mul (Nat.pow D 3) B)) (Nat.mul E (Nat.pow C 3)))) A)) (Nat.mul t (Nat.pow B 5))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 2)) E) D) (Nat.pow B 3))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 2)) D) (Nat.pow C 3)) B)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 3)) (Nat.pow E 2)) (Nat.pow D 2)) B)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 5 (Nat.pow t 3)) (Nat.pow E 2)) D) (Nat.pow C 2))) (Nat.mul (Nat.pow t 3) (Nat.pow D 5)))
  (Nat.mod (Nat.add (Nat.add u H) (Nat.sub M (Nat.mod v M))) M)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def cn (a b c : Nat) : Nat :=
  let u := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow a 3) (Nat.mul 2 (Nat.pow b 3))) (Nat.mul 4 (Nat.pow c 3))) (Nat.mul (Nat.mul 3 (Nat.pow h 2)) (Nat.add (Nat.add a (Nat.mul 2 b)) (Nat.mul 4 c)))) (Nat.mul (Nat.mul 6 h) (Nat.add (Nat.add (Nat.mul a b) (Nat.mul b c)) (Nat.mul c a)))) (Nat.mul 6 (Nat.pow h 3)))
  let v := (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 3 h) (Nat.add (Nat.add (Nat.pow a 2) (Nat.mul 2 (Nat.pow b 2))) (Nat.mul 4 (Nat.pow c 2)))) (Nat.mul 7 (Nat.pow h 3))) (Nat.mul (Nat.mul (Nat.mul 6 a) b) c)) (Nat.mul (Nat.mul 6 (Nat.pow h 2)) (Nat.add (Nat.add a b) c)))
  Nat.add (Nat.sub u v) (Nat.sub v u)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def nm (plus : Bool) (r : Nat) :=
  let x := ret (t plus) (j r) (j (r / 2^30)) (j (r/2^60)) (j (r/2^90)) (j (r/2^120))
  cn (x % b) (x/b % b) (x/(b*b))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def Q := 2097152
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def stride := 2^171
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def valA (a Y : Nat) :=
  Nat.add (Nat.add (Nat.mod Y 1024) (Nat.mul (Nat.mod (Nat.div Y 1024) 1024) a)) (Nat.mul (Nat.mod (Nat.div Y 1048576) 1024) (Nat.mul a a))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def atRoot (a k Y : Nat) :=
  let f := valA a
  Nat.add (f Y) (Nat.mul k (Nat.add (f (Nat.div Y (2^30))) (Nat.mul k (Nat.add (f (Nat.div Y (2^60))) (Nat.mul k (Nat.add (f (Nat.div Y (2^90))) (Nat.mul k (f (Nat.div Y (2^120))))))))))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def subtr (a k : Nat) :=
  Nat.mul (Nat.mul 512 (Nat.add 1 (Nat.add a (Nat.mul a a)))) (Nat.add 1 (Nat.add k (Nat.add (Nat.mul k k) (Nat.add (Nat.pow k 3) (Nat.pow k 4)))))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def certK (plus : Bool) (p a t V : Nat) : Bool :=
  let k:=Nat.mod V Q
  let Y:=Nat.div V Q
  k < p && Nat.mod (Nat.pow k 5) p == t &&
  Nat.mod (atRoot a k Y) p == Nat.mod (subtr a k) p && nm plus Y == p
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def pm (p x : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | m+1,n => if n=0 then 1 else
    let y := pm p x m (Nat.div n 2)
    let w := Nat.mod (Nat.mul y y) p
    if Nat.mod n 2 == 0 then w else Nat.mod (Nat.mul x w) p
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def noRoot (p t i : Nat) : Bool :=
  Nat.mod p i == 1 && pm p t 21 (Nat.div (Nat.sub p 1) i) != 1
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def allK (plus : Bool) (p a t V : Nat) : Bool :=
  if V = 0 then noRoot p t 5
  else if Nat.mod p 5 != 1 then certK plus p a t V
  else
    let v₁:=Nat.div V stride
    let v₂:=Nat.div v₁ stride
    let v₃:=Nat.div v₂ stride
    let v₄:=Nat.div v₃ stride
    Nat.mod V Q < Nat.mod v₁ Q && Nat.mod v₁ Q < Nat.mod v₂ Q && Nat.mod v₂ Q < Nat.mod v₃ Q && Nat.mod v₃ Q < Nat.mod v₄ Q &&
    certK plus p a t (Nat.mod V stride) && certK plus p a t (Nat.mod v₁ stride) && certK plus p a t (Nat.mod v₂ stride) && certK plus p a t (Nat.mod v₃ stride) && certK plus p a t v₄
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def arg (plus : Bool) (p a : Nat) : Nat :=
  if plus then Nat.mod (Nat.sub (Nat.add (Nat.add p a) 2) (Nat.mod (Nat.mul 2 (Nat.mul a a)) p)) p
  else Nat.mod (Nat.sub (Nat.add p a) (Nat.mod (Nat.mul a a) p)) p
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def certA (plus : Bool) (p r : Nat) : Bool :=
  let a := Nat.mod r Q
  let t := arg plus p a
  a<p && Nat.mod (Nat.pow a 3) p == 2 && allK plus p a t (Nat.div r Q)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def cert (plus : Bool) (p : Nat) : List Nat → Bool
  | [0] => noRoot p 2 3
  | [d] => 1 < d && d < p && Nat.mod p d == 0
  | [0,r] => Nat.mod p 3 == 2 && certA plus p r
  | [0,r,s,t] => Nat.mod r Q < Nat.mod s Q && Nat.mod s Q < Nat.mod t Q && certA plus p r && certA plus p s && certA plus p t
  | _ => false
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def index (n : Nat) : Nat :=
 let k := Nat.mod n 8
 let r := if k=0 then 1 else if k=1 then 7 else if k=2 then 11 else if k=3 then 13 else if k=4 then 17 else if k=5 then 19 else if k=6 then 23 else 29
 Nat.add (Nat.mul 30 (Nat.div n 8)) r
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def records (plus : Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, l::ls => cert plus (index i) l && records plus (Nat.add i 1) ls
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def Span (plus : Bool) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → ∃ row, cert plus (index n) row = true
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem Span.append {plus : Bool} {i j k : Nat} (h₁ : Span plus i j)
    (h₂ : Span plus j k) : Span plus i k := by
  intro n h l
  by_cases q : n < j
  · exact h₁ n h q
  · exact h₂ n (Nat.le_of_not_lt q) l
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem of_records {plus : Bool} (lo hi : Nat) (rows : List (List Nat))
    (hv : records plus lo rows = true) (hl : lo + rows.length = hi) : Span plus lo hi := by
  subst hi
  intro n h l
  induction rows generalizing lo with
  | nil => simp at l; omega
  | cons row rows ih =>
    simp only [records,Bool.and_eq_true] at hv
    by_cases q : lo=n
    · subst n;exact ⟨row,hv.1⟩
    · simp only [List.length_cons] at l
      exact ih (lo+1) hv.2 (by omega) (by omega)
end FctCube10.PCheck
end
section
-- C10PPairDecode
namespace FctCube10.PCheck.Compact
def take (n bits : Nat) : Nat × Nat :=
  let base := 2 ^ bits
  (n % base, n / base)
def coeff (w n : Nat) : Nat × Nat :=
  let (z, rest) := take n w
  (if z % 2 = 0 then 512 + z / 2 else 511 - z / 2, rest)
def coeffs (width : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | k + 1, n =>
    let (x, n) := coeff width n
    let (xs, n) := coeffs width k n
    (x + 1024 * xs, n)
def point (n : Nat) : Nat × Nat :=
  let (k, n) := take n 21
  let (w, n) := take n 4
  let (Y, n) := coeffs (w + 1) 15 n
  (k + Q * Y, n)
def points : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | k + 1, n =>
    let (x, n) := point n
    let (xs, n) := points k n
    (x + stride * xs, n)
def aRoot (many : Bool) (n : Nat) : Nat × Nat :=
  let (a, n) := take n 21
  let (hasPoint, n) := take n 1
  if hasPoint = 0 then (a, n) else
    let (ps, n) := points (if many then 5 else 1) n
    (a + Q * ps, n)
def aRoots (many : Bool) : Nat → Nat → List Nat × Nat
  | 0, n => ([], n)
  | k + 1, n =>
    let (a, n) := aRoot many n
    let (as, n) := aRoots many k n
    (a :: as, n)
def row (many : Bool) (bits : Nat) : List Nat × Nat :=
  let (tag, bits) := take bits 2
  if tag = 0 then ([0], bits) else
  if tag = 1 then
    let (q, bits) := take bits 11
    ([q], bits)
  else
    let (as, bits) := aRoots many (if tag = 2 then 1 else 3) bits
    (0 :: as, bits)
def pairs : Nat → Nat → Nat → List (List Nat) × List (List Nat)
  | 0, _, _ => ([], [])
  | fuel + 1, i, bits =>
    let many := index i % 5 == 1
    let (common, bits) := take bits 1
    let (a, bits) := row many bits
    let (b, bits) := if common = 1 then (a, bits) else row many bits
    let (as, bs) := pairs fuel (i + 1) bits
    (a :: as, b :: bs)
def PairSpan (lo hi : Nat) : Prop := Span false lo hi ∧ Span true lo hi
theorem PairSpan.append {i j k : Nat} (h : PairSpan i j) (q : PairSpan j k) :
    PairSpan i k :=
  ⟨Span.append h.1 q.1, Span.append h.2 q.2⟩
theorem from_pairs (lo len bits : Nat)
    (h0 : records false lo (pairs len lo bits).1 = true)
    (h1 : records true lo (pairs len lo bits).2 = true)
    (l0 : lo + (pairs len lo bits).1.length = lo + len)
    (l1 : lo + (pairs len lo bits).2.length = lo + len) :
    PairSpan lo (lo + len) :=
  ⟨of_records lo (lo + len) (pairs len lo bits).1 h0 l0,
   of_records lo (lo + len) (pairs len lo bits).2 h1 l1⟩
end FctCube10.PCheck.Compact
end
