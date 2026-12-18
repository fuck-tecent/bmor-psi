import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.LowCore

namespace Ref939.Low

/-- The algorithm proposing a slot does not enter the proof.
    A slot is consumed only after verifying its predicate. -/
def pick (t : Table) (nextSlot : Nat → Nat) (f : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (fun mask => verify 1 f t.depth 0 mask)
    (fun _ next mask =>
      mask.beq 0 ||
        let i := nextSlot mask
        f i && next (mask ^^^ (1 <<< i)))

theorem pick_hit {t : Table} {nextSlot : Nat → Nat} {f : Nat → Bool}
    {d mask i : Nat} (ok : pick t nextSlot f d mask)
    (hi : i < 2^t.depth) (hit : mask.testBit i) : f i := by
  induction d generalizing mask with
  | zero =>
    have r := verify_hit (w:=1) (i:=i) (j:=0) (d:=t.depth) (start:=0) (mask:=mask)
      (f:=f) ok hi (by decide) (by simpa using hit)
    simpa using r
  | succ d ih =>
    change (mask.beq 0 || (f (nextSlot mask) &&
      pick t nextSlot f d (mask ^^^ (1 <<< nextSlot mask)))) = true at ok
    rw [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at ok
    rcases ok with rfl|⟨here,next⟩
    · simp at hit
    by_cases h : i = nextSlot mask
    · rwa [h]
    apply ih next
    simp [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,h,Ne.symm h,hit]

def Table.cleared (t : Table) (slot : Nat → Nat) (e : Nat) :=
  pick t slot (t.clear e) 64 (hits t.m e t.masks)

theorem Table.safe_pick {t : Table} {slot : Nat → Nat} {y z e : Nat}
    (hv : t.valid) (hy : t.has y) (hz : t.has z) (he : t.cleared slot e)
    (cp : Nat.gcd e (raw t.base y) = 1) : e+y≠z := by
  intro eq
  simp only [has,Bool.and_eq_true] at hy hz
  have hit := hits_ok hv.1 hv.2.2 hy.1 hz.1 eq
  have hi := Nat.lt_of_lt_of_le (Nat.mod_lt y hv.1) hv.2.1
  have h := pick_hit he hi hit
  rw [clear] at h
  have h' := all_of_some hy.2 h
  simp only [cp,Nat.add_mod_mod,eq] at h'
  have hj : allAt (t.entry (z % t.m)) (fun a => !(z.beq a)) (t.size (z % t.m)) := h'
  have hx := all_of_some hz.2 hj
  simp at hx

namespace High

def logP : Nat := 0x11645c9d460fb278b4464243f1ff27dc32d482468a80942a3f43b8005b280e0711d72d87420e0746d862a499098950ad4a3f9090f06a804091712b284523842f714db761e42dddd1d5a0210f5821ee471a861d4e2aa0e269fc09dd4258670b19d52c643fd5e429020f48d1ae27809e9029611758e4b00f2895814d0d388ca0c16d7182037105765d07941c2e134778401d8d168446214bc3d890824c57bd664761d6a46e621f453dbc2ad3883e2a26cb27f4800a0597560525d481a1290b5e2679ec531fa194624022557c0d42d6b40c1a0f844239641b1ba8a07e80d277a86002c185887c1787a63d914b5750419328c4d5652f151224397738cd532c120c4ee5b99571d13084a5375834184f769a57455b79955075312e61a4d45677e22105241dc4a3491068a1711d792197c2f4e53dc37244d782889318cd7c14459c144797f878336a9ae1bcf0624c07d5705413f6f5972b0e84e5c9841b28ad15270fa2cc237f9c2204a70a43a168df758738198526094525081a4084a8510b8da78ddc67cf47b5a75360d7edd31999c18d5d4048c899e85818d03957430c95b01f411cf06d330fcd0114bb23cc45961c1b5f36ed378a4b11fc58811474a1e17adf9186240316a0644358db91f52617c171ec79641746484c4b9215d8d4044ed6511229182139a4569544c2191562148c4943e165e17b39036358883314304d7e0c9ad3bcbf5bd3e658e7721b1450f9089c129839378726109341c07140d976cf369a0c7499b5708b79d8c558c8079ce4c8cf2e8c386df24d8b015d46781f888d69109b8494161e17312d2034cec4458168d5386220122155e83521d425f5ac2f93d399b03e1c00e07124806360f282d9a2298b31dcd338c27c4af515f75a1b70557247ceb6015287e140d1416ad3c6bdbf1c0053c599629cc304ae7d9b65c4ea546135013b6f804661cb2b5b53a6124e803729b4844026cc0100000
def logQ : Nat := 0x125498b949df22e8354a04d7cd782ec0c0d9864a54b13a0e7d2135e4462f0750362b0dc8b61c3d4a90c5310213dee83dea7d6208502b5e91a11dd52f58f1d8df039f98b2450e1a223235621c20f9a74acd9436015362440ce6141db7bc09840887ad177d9bf88485856180b01f5ed3f46d661221b758912f938640a01dc2f380a803c967e8668b422919820e5d168d132357e8d85b625cb70db40fd426a23a4b209368804391e808ae538c3895604116939c5f14558771237c04b02949844732250a7b21e4618d7dda0700d7889d9219bd8593d865360b494081cf5f1c950207470c159d56124718719e75d3b249c72fc6f4e46d64593284151e1950c1e5384a32a5b80401725cb37ec7a19cf88b99708d6f91c3260c430e9e774a42690e34501c238a55fc588dcab17146629ba73153710126d4f51001950cf26a4998edac4b4b5828fe36dfd2049c43c7c47cd380c692be3e53cfa310c889a30585af415995a8ed3a0251813014971564cc77649490b87c4341317702d8552a0d848451d22a2283c42d017b5e987c2a465d4638de7e24468634705a63620088ce57680821d166f88485c1e4f965868904dc9f0b8a72546508581741125f45a729b3506398207f474ad3095f5a05e55d22129481c9098758c67cd6761bc4f13524dce72206301551c19d4e9c61b86c64814651e4289b7058b21e4f76596e0c44279a413881b290572a9456e552044f4060f1261ab2d0fd7f09b1ecd21a23d3e4c78bdae660ec0912f5c0cb920b70cd766120c112290ed007a02974cdd90e33695ff39007454830756423c9e2986460111165b28e07e2b15e1752151d0862cd56ed34736055519c7146b04de36d8b13d96d1064006856511513ccf06a8fc268d18f0c66b4eb4b8ca2d97582e283fc28372327f8062096327463441b11f55d48107351338119b1a9e22c16c8fc55540ef3ecd0314ea3257489c278c405588626c15c41932669e15ac543b8cf3a573098041855b4c5e014cce5c803569df334027780100000

def guess (mask : Nat) :=
  let x := mask ^^^ (mask &&& (mask-1))
  let a := (logP >>> ((x % 557)*10)) &&& 1023
  let b := (logQ >>> ((x % 587)*10)) &&& 1023
  a+556*(((586+b-a)/2*39) % 293)


def J (u : Nat) :=
  if u % 9=0 then 3 else if u % 25=0 then 5 else if u % 49=0 then 7
  else if u % 121=0 then 11 else if u % 169=0 then 13 else 1

def oddPart (q : Nat) :=
  if q % 2=1 then q else if (q/2) % 2=1 then q/2 else 1

def K (u v w z : Nat) :=
  oddPart ((u/(J u)^2).gcd (v*w*z))

def penalty (n : Nat) :=
  if n % 256=0 then 164 else if n % 128=0 then 125 else if n % 64=0 then 138
  else if n % 32=0 then 103 else if n % 2=0 then 124 else 0

def key (u v w z : Nat) :=
  v^16*w^29*z^41*(J u)^53*(K u v w z)^42

def ceiling (n : Nat) :=
  let lb := 128^2*(2^64-n)
  let b := Nat.rec 0 (fun i k =>
    let t := k+(1 <<< (6-i))
    bif lb.ble (t^2 * 2^64) then k else t) 7
  b+1

def keep (u v w z n : Nat) : Bool :=
  let h := key u v w z
  let d := penalty n
  let a := ceiling n
  !(Nat.ble (2^57) n) ||
  !(Nat.ble (2^523) (2^d*h*n^7)) ||
  !(Nat.ble (128^2*(2^64-n)) (a^2*2^64)) ||
  !(Nat.ble (2^440*(2^64)^83*(128+a)^151) (2^(7*64+d)*h*n^83*128^151))

def fine (t : Table) (n : Nat) :=
  bif (n % 2).beq 0 then t.cleared guess n else t.has (signed t.base n)

def kept64 (n : Nat) :=
  kept n && avoids n 59 && avoids n 61 && avoids n 67 && avoids n 71 &&
    avoids n 73 && avoids n 79 && avoids n 83

def U (t : Table) (z w v d i : Nat) : Bool :=
  let a := z^7*w^6*v^5
  !kept64 (v*w*z) || scan t.base 4 a (fun u => !keep u v w z (a*u^4) || fine t (a*u^4)) d i

def V (t : Table) (z w : Nat) := scan t.base 5 (z^7*w^6) (fun v => U t z w v 16 1)

def W (t : Table) (z : Nat) := scan t.base 6 (z^7) (fun w => V t z w 13 1)

def Z (t : Table) := scan t.base 7 1 (fun z => W t z 11 1)

private theorem join {B k a d i : Nat} {f : Nat → Bool}
    (l : scan B k a f d i) (r : scan B k a f d (i+(1 <<< d))) :
    scan B k a f (d+1) i := by
  change (B.ble (a*i^k) || (scan B k a f d i &&
    scan B k a f d (i+(1 <<< d)))) = true
  simp only [l,r,Bool.and_true,Bool.or_true]

private theorem down {B k a i : Nat} {f : Nat → Bool} (ok : f i) :
    scan B k a f 0 i := by
  change (B.ble (a*i^k) || f i) = true
  simp only [ok,Bool.or_true]

variable {t : Table} {z w v d i : Nat}

theorem sU (l : U t z w v d i) (r : U t z w v d (i+(1 <<< d))) :
    U t z w v (d+1) i := by
  simp only [U,Bool.or_eq_true] at l r ⊢
  rcases l with h|l
  · exact Or.inl h
  rcases r with h|r
  · exact Or.inl h
  exact Or.inr (join l r)

theorem sV (l : V t z w d i) (r : V t z w d (i+(1 <<< d))) :
    V t z w (d+1) i := join l r

theorem sW (l : W t z d i) (r : W t z d (i+(1 <<< d))) :
    W t z (d+1) i := join l r

theorem sZ (l : Z t d i) (r : Z t d (i+(1 <<< d))) :
    Z t (d+1) i := join l r

theorem dV (h : U t z w i 16 1) : V t z w 0 i :=
  down (f := fun v => U t z w v 16 1) h

theorem dW (h : V t z i 13 1) : W t z 0 i :=
  down (f := fun w => V t z w 13 1) h

theorem dZ (h : W t i 11 1) : Z t 0 i :=
  down (f := fun z => W t z 11 1) h

end High
end Ref939.Low

namespace Ref939.Role
open Low

/-- Union of the lowest bits with the entire upper part. -/
def shift (width u : Nat) : Nat :=
  (u &&& ((1 <<< width) - 1)) ||| (u >>> width)

/-- At each level both halves are as close in length as possible. -/
def merge (m : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ u => u) (fun _ prev p u =>
    let q := p/2
    prev (p-q) (shift (m*q) u))

theorem shift_hit {n i u : Nat}
    (hu : (u.testBit i = true ∧ i < n) ∨ u.testBit (n+i) = true) :
    (shift n u).testBit i = true := by
  rw [shift, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq]
  exact hu

theorem merge_hit {m i : Nat} (hi : i < m) (k : Nat)
    {p u j : Nat} (hk : p ≤ 2^k) (hj : j < p) (hu : u.testBit (i+m*j) = true) :
    (merge m k p u).testBit i = true := by
  induction k generalizing p j u with
  | zero =>
    have e : j = 0 := by simp at hk; omega
    change u.testBit i = true
    simpa [e] using hu
  | succ k ih =>
    rw [Nat.pow_succ] at hk
    have next : p - p/2 ≤ 2^k := by omega
    change (merge m k (p-p/2) (shift (m*(p/2)) u)).testBit i = true
    by_cases h : j < p/2
    · have hh := Nat.mul_le_mul_left m h
      rw [Nat.mul_succ] at hh
      exact ih next (j:=j) (by omega) (shift_hit (Or.inl ⟨hu,by omega⟩))
    · refine ih next (j:=j-p/2) (by omega) (shift_hit (Or.inr ?_))
      have e : m*(p/2) + (i + m*(j-p/2)) = i + m*j := by
        have a : p/2 + (j-p/2) = j := by omega
        have t := congrArg (m * ·) a
        rw [Nat.mul_add] at t
        omega
      rwa [e]

theorem merge_mod {m p k u i : Nat} (hm : 0 < m) (hp : 0 < p) (hk : p ≤ 2^k)
    (hu : u.testBit (i % (m*p)) = true) :
    (merge m k p u).testBit (i % m) = true := by
  have lt := Nat.mod_lt i (Nat.mul_pos hm hp)
  have hj : (i % (m*p)) / m < p := by
    rw [Nat.div_lt_iff_lt_mul hm,Nat.mul_comm p]
    exact lt
  refine merge_hit (Nat.mod_lt i hm) k hk hj ?_
  have t := Nat.mod_add_div (i % (m*p)) m
  rw [Nat.mod_mod_of_dvd i (Nat.dvd_mul_right _ _)] at t
  rwa [t]

structure Layer where
  p : Nat
  d : Nat
  l : Nat
  r : Nat

def Layer.accept (m y : Nat) (left : Bool) (g : Layer) : Bool :=
  let w := bif left then g.l else g.r
  ((w >>> (y % (m*g.p))) &&& 1).beq 1

def Layer.active (m e : Nat) (g : Layer) : Nat :=
  let n := m*g.p
  merge m g.d g.p (g.l &&& (tile n g.r >>> (e % n)))

def Layer.valid (g : Layer) : Prop := 0 < g.p ∧ g.p ≤ 2^g.d

def filterAll (m y : Nat) (left : Bool) : List Layer → Bool
  | [] => true
  | w::ws => w.accept m y left && filterAll m y left ws

def activeAll (m e : Nat) : List Layer → Nat
  | [] => (1 <<< m)-1
  | w::ws => w.active m e &&& activeAll m e ws

theorem active_hit {ws : List Layer} {m e y z : Nat} (hm : 0 < m)
    (hw : ∀ w ∈ ws, w.valid) (hy : filterAll m y true ws) (hz : filterAll m z false ws)
    (eq : e+y=z) : (activeAll m e ws).testBit (y % m) := by
  induction ws with
  | nil =>
    rw [activeAll,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ hm)
  | cons w ws ih =>
    simp only [filterAll,Bool.and_eq_true] at hy hz
    rw [activeAll,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨?_,ih (fun a h => hw a (by simp [h])) hy.2 hz.2⟩
    obtain ⟨hp,hd⟩ := hw w (by simp)
    apply merge_mod hm hp hd
    rw [Nat.testBit_and,Bool.and_eq_true]
    have hl : (Mask.mk w.p w.d w.l).has m y := hy.1
    have hr : (Mask.mk w.p w.d w.r).has m z := hz.1
    rw [← eq] at hr
    exact ⟨Mask.has_bit hl,tile_hit (Mask.has_bit hr)⟩

structure Dual where
  table : Table
  layers : List Layer
  prefixSize : Nat → Nat
  direct : Nat → Nat
  direct_ok : ∀ e, direct e = activeAll table.m e layers

namespace Dual
def valid (g : Dual) : Prop :=
  0 < g.table.m ∧ g.table.m ≤ 2^g.table.depth ∧ ∀ w ∈ g.layers, w.valid

def side (g : Dual) (left : Bool) (y : Nat) : Bool :=
  let t := g.table
  let r := y % t.m
  filterAll t.m y left g.layers && someAt (t.entry r) (Nat.beq y) (bif left then g.prefixSize r else t.size r)

def slot (g : Dual) (e r : Nat) : Bool :=
  let t := g.table
  let s := (e+r) % t.m
  allAt (t.entry r) (fun y =>
    !((e.gcd (raw t.base y)).beq 1) ||
    allAt (t.entry s) (fun z => !((e+y).beq z)) (t.size s)) (g.prefixSize r)

def clear (g : Dual) (e : Nat) : Bool :=
  let t := g.table
  pick t High.guess (g.slot e) 64 (g.direct e)

theorem safe {g : Dual} {y z e : Nat}
    (hv : g.valid) (hy : g.side true y) (hz : g.side false z) (he : g.clear e)
    (cp : Nat.gcd e (raw g.table.base y) = 1) : e+y≠z := by
  intro eq
  simp only [side,Bool.and_eq_true,Bool.cond_true,Bool.cond_false] at hy hz
  have hit := active_hit hv.1 hv.2.2 hy.1 hz.1 eq
  have hi := Nat.lt_of_lt_of_le (Nat.mod_lt y hv.1) hv.2.1
  change pick g.table High.guess (g.slot e) 64 (g.direct e) = true at he
  rw [g.direct_ok] at he
  have h := pick_hit he hi hit
  rw [slot] at h
  have h' := all_of_some hy.2 h
  simp only [cp,Nat.add_mod_mod,eq] at h'
  have hj : allAt (g.table.entry (z % g.table.m)) (fun a => !(z.beq a))
      (g.table.size (z % g.table.m)) := h'
  have hx := all_of_some hz.2 hj
  simp at hx
end Dual
end Ref939.Role

namespace Ref939.Role
open Low

def ceil (m : Nat) := (0x8016c37880120274550b618032c6a8de1ce3c07c1002104408b91f24c4b49993a28051ca69532b257cb296b2e05d8bd98030c62cc819533467cd21a935c6ccdb9bc380714e51ce3a475ced9df3c87a0f61f03e87e0fe200408821062104288610e22044689d15a2e4648d91ca3d4809112424b49e9492aa594b898131a664d49b5382744ee9e93ea80508a1d4528d520a4d4ba9a53aa8151aa6552ab157ab256aae15dabe580b0d632c9598b3d692d55aeb696eae05c6b95742eb5dcbc179af65f0bed7f300606c198430b61cc4189b16630c6d8eb20644c959432a65acbd9933466ece59e33e680d0da2b48694d35a7b526a8d59acb5b6bcd81b13656ceda5b636e6e0dcdbab776f4df1bf380706e15c3b8a718e39c839372ae5dccb9c73ce81d13a474eea5d5bad75eec5da3b6770ee9de3be780f0de2bc7792f2de6bcf7a2f51eb3d87b4f71ef3e07c4f91f33e87d4fb1f73f07e4fd1fb3f87f4ff1ff400 >>> (11*m)) &&& 2047

set_option maxRecDepth 65536 in
theorem ceil_ok : ∀ i : Fin 256, 1024^2*(256-i.val) ≤ (ceil i.val)^2*256 := by decide +kernel

def extra (v w z : Nat) : Nat :=
  (if 3 ∣ w then 36 else 0) + (if 5 ∣ v then 65 else 0) + (if 7 ∣ z then 53 else 0)

def key (v w z : Nat) : Nat := v^16*w^29*z^41

def height (u v w z n : Nat) : Bool :=
  (2^58 : Nat).ble n && Nat.blt (High.key u v w z * n^7) (2^523) &&
    Nat.blt (2^(extra v w z) * key v w z * n^7) (2^523)

def upper (u v w z n m : Nat) : Bool :=
  Nat.blt (2^(7*64+High.penalty n) * High.key u v w z * m^83 * 1024^151)
    (2^440 * 256^83 * (1024+ceil m)^151)

def lower (v w z n m : Nat) : Bool :=
  Nat.blt (2^(7*58+High.penalty n+extra v w z) * key v w z * m^83 * 1024^151)
    (2^440 * 256^83 * (1024+ceil m)^151)

def guard (u v w z n k : Nat) : Bool :=
  let m := n >>> 56
  upper u v w z n m && lower v w z n (max m k)

def even (u v w z n : Nat) : Bool :=
  (2^50 : Nat).ble n && (8*n).ble (7*2^64) && guard u v w z n 1

def odd (u v w z n : Nat) : Bool :=
  (2^55 : Nat).ble n && guard u v w z n 32

def special (v z n : Nat) : Bool := (n % 8).beq 1 && Nat.blt 1 (v*z)

def first (g : Dual) (v z n : Nat) : Bool :=
  bif special v z n then g.side true (2^64+n) else g.side false (2^64-n)

def last (g : Dual) (v z n : Nat) : Bool :=
  (!(Nat.blt 1 (v*z)) || g.side true (2^64-n)) &&
  (!((n % 8).beq 1) || g.side false (2^64+n))

def check (g : Dual) (u v w z n : Nat) : Bool :=
  bif (n % 2).beq 0 then !even u v w z n || g.clear n
  else (!odd u v w z n || first g v z n) &&
    (!height u v w z n || last g v z n)

def U (t : Dual) (z w v d i : Nat) : Bool :=
  let a := z^7*w^6*v^5
  !High.kept64 (v*w*z) || scan (2^64) 4 a (fun u => check t u v w z (a*u^4)) d i

def V (t : Dual) (z w : Nat) := scan (2^64) 5 (z^7*w^6) (fun v => U t z w v 16 1)
def W (t : Dual) (z : Nat) := scan (2^64) 6 (z^7) (fun w => V t z w 13 1)
def Z (t : Dual) := scan (2^64) 7 1 (fun z => W t z 11 1)

private theorem join {B k a d i : Nat} {f : Nat → Bool}
    (l : scan B k a f d i) (r : scan B k a f d (i+(1 <<< d))) :
    scan B k a f (d+1) i := by
  change (B.ble (a*i^k) || (scan B k a f d i &&
    scan B k a f d (i+(1 <<< d)))) = true
  simp only [l,r,Bool.and_true,Bool.or_true]

private theorem down {B k a i : Nat} {f : Nat → Bool} (ok : f i) :
    scan B k a f 0 i := by
  change (B.ble (a*i^k) || f i) = true
  simp only [ok,Bool.or_true]

variable {t : Dual} {z w v d i : Nat}

theorem sU (l : U t z w v d i) (r : U t z w v d (i+(1 <<< d))) :
    U t z w v (d+1) i := by
  simp only [U,Bool.or_eq_true] at l r ⊢
  rcases l with h|l
  · exact Or.inl h
  rcases r with h|r
  · exact Or.inl h
  exact Or.inr (join l r)

theorem sV (l : V t z w d i) (r : V t z w d (i+(1 <<< d))) :
    V t z w (d+1) i := join l r

theorem sW (l : W t z d i) (r : W t z d (i+(1 <<< d))) :
    W t z (d+1) i := join l r

theorem sZ (l : Z t d i) (r : Z t d (i+(1 <<< d))) :
    Z t (d+1) i := join l r

theorem dV (h : U t z w i 16 1) : V t z w 0 i :=
  down (f := fun v => U t z w v 16 1) h

theorem dW (h : V t z i 13 1) : W t z 0 i :=
  down (f := fun w => V t z w 13 1) h

theorem dZ (h : W t i 11 1) : Z t 0 i :=
  down (f := fun z => W t z 11 1) h

end Ref939.Role
