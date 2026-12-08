import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate

namespace PrimePowerAP.CertificateNumbers

abbrev x4e7a37e88d4e : Nat := 0x929fffffd66a2aa4a7fffff598dbe929fffffd660eb64a7fffff5968cf929fffffd657aee4a7fffff5943e5929fffffd64e7364a7fffff591f01927fffffd64545e49ffffff58fa41927fffffd63c15e49ffffff58d57b927fffffd632e5249ffffff58b0bc927fffffd629b6249ffffff588c0a927fffffd62088a49ffffff586757927fffffd6175b249ffffff58429c927fffffd60e2b649ffffff581ded927fffffd604ff249ffffff57f94c925fffffd5fbdee497fffff57d4cb925fffffd5f2be6497fffff57b03b925fffffd5e9a02497fffff578bda925fffffd5e0872497fffff576772925fffffd5d76c6497fffff574308925fffffd5ce50e497fffff571e92925fffffd5c531e497fffff56fa16925fffffd5bc136497fffff56d5a7925fffffd5b2f6a497fffff56b13c925fffffd5a9dae497fffff568cd5923fffffd5a0cde48ffffff566895923fffffd597bde48ffffff564453923fffffd58eae248ffffff56201b923fffffd5859f248ffffff55fbf8921fffffd57c9fe487fffff55d7f7921fffffd5739d2487fffff55b3e4921fffffd56a99a487fffff558fdc921fffffd561986487fffff556bd1921fffffd558986487fffff5547de91ffffffd54fa3e47ffffff55241e

end PrimePowerAP.CertificateNumbers

namespace PrimePowerAP.CellCheck
open Mesh NodeCertificate BinTransfer FiniteBand

def test (h D r j l u lo hi : ℤ) : Bool :=
  decide ((u*D-h*lo)*(3361*(j+1)) ≤ D*h*l*r ∧
    (h*hi-l*D)*(3361*(j+1)) ≤ D*h*l*r)

private theorem compare_bounds {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D*v) (wu : D*w ≤ hi)
    (t₁ : (u*D-h*lo)*C ≤ D*h*l*r) (t₂ : (h*hi-l*D)*C ≤ D*h*l*r) :
    u/h-(l*r)/C ≤ v ∧ w ≤ l/h+(l*r)/C := by
  have pos : 0 < h*C*D := by positivity
  have l₁ := mul_le_mul_of_nonneg_left vl (show 0 ≤ h*C by positivity)
  have l₂ := mul_le_mul_of_nonneg_left wu (show 0 ≤ h*C by positivity)
  have eq₁ : (u/h-(l*r)/C)*(h*C*D) = (u*C-l*r*h)*D := by field_simp <;> ring
  have eq₂ : (l/h+(l*r)/C)*(h*C*D) = (l*C+l*r*h)*D := by field_simp <;> ring
  constructor
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₁]
    linarith only [l₁,t₁]
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₂]
    linarith only [l₂,t₂]

noncomputable def checked (q a i : ℕ) : Prop :=
  let l := node q i
  let u := node q (i+1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 9500000000000 ∧
    test q.totient (den q) (rate q : ℕ) (logBin (rate q) u) l u
      (box q a l).lo (box q a u).hi = true

theorem cell {q a i : ℕ} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49)
    (ha : a < q) (hc : a.Coprime q)
    (err : Density.ErrorBound q LogShort.wheel (Rank.rho q) (uniform q))
    (ok : checked q a i) : CellBound q a i := by
  let l := node q i
  let u := node q (i+1)
  let j := logBin (rate q) u
  obtain ⟨hl, hgap, hu, chk⟩ := ok
  change 3 ≤ l at hl
  change l ≤ u at hgap
  change u ≤ 9500000000000 at hu
  have lp := (sound hm ha hc hl (hgap.trans hu) err).1
  have up := (sound hm ha hc (hl.trans hgap) hu err).2
  have hiD : 0 < den q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have dp : (0 : ℝ) < den q := by exact_mod_cast hiD
  have rp : (0 : ℝ) < (rate q : ℕ) := by exact_mod_cast (rate q).2
  have cp : 0 < 3361*((j : ℝ)+1) := by positivity
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have logu := (logBin_bounds (rate q) (n:=u) (by omega)).2
  have lg : ((rate q : ℕ) : ℝ)*Real.log u ≤ (j : ℝ)+1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ rp).1 logu).le
  have budget : (l : ℝ)*(rate q : ℕ)/(3361*((j : ℝ)+1)) ≤ (l : ℝ)/(3361*Real.log u) := by
    apply (div_le_div_iff₀ cp (by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg l)]
  change test q.totient (den q) (rate q : ℕ) j l u (box q a l).lo (box q a u).hi = true at chk
  have tt := of_decide_eq_true chk
  have lh : ((u : ℝ)*den q-(q.totient : ℝ)*(box q a l).lo)*(3361*((j : ℝ)+1)) ≤
      (den q : ℝ)*q.totient*l*(rate q : ℕ) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ)*(box q a u).hi-(l : ℝ)*den q)*(3361*((j : ℝ)+1)) ≤
      (den q : ℝ)*q.totient*l*(rate q : ℕ) := by exact_mod_cast tt.2
  obtain ⟨h₁,h₂⟩ := compare_bounds hp dp cp lp up lh uh
  exact ⟨by omega, h₁.trans' (sub_le_sub_left budget _), h₂.trans (add_le_add_right budget _)⟩

theorem of_checks
    (uniform_bounds : ∀ q : ℕ, (q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49) →
      Density.ErrorBound q LogShort.wheel (Rank.rho q) (uniform q))
    (finite_checks : ∀ q a : ℕ, (q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49) → a < q →
      a.Coprime q → ∀ i < cellCount q, checked q a i)
    (q a n : ℕ) (h₃ : 3 ≤ q) (h₅₁ : q ≤ 51) (ho : Odd q) (hnp : ¬q.Prime)
    (hw : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p^e) (ha : a < q) (hc : a.Coprime q)
    (hn : 10^12 ≤ n) :
    |(∑ k ∈ (Finset.range (n+1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ)/q.totient| ≤
      (n : ℝ)/(3360*Real.log n)-Real.log n := by
  have hm := modulus_cases h₃ h₅₁ ho hnp hw
  by_cases ht : threshold q ≤ n
  · exact high hm hc ht
  · exact low_of_cells hm hn (by omega) (fun i hi =>
      cell hm ha hc (uniform_bounds q hm) (finite_checks q a hm ha hc i hi))

end PrimePowerAP.CellCheck

namespace PrimePowerAP.Thresholds
open Registers Boxes BinTransfer NodeCertificate CellCheck Mesh Edges TileEdges

abbrev bias : ℕ := 1237940039285380274899124224

def endAt (q j : ℕ) := up (quick (seed q) j).1

def posNode (q i : ℕ) := endAt q (nodeBin q i)

theorem posNode_eq (q i : ℕ) : posNode q i = node q i := by
  rw [posNode,endAt,quick_eq]; rfl

def staticPart {q : ℕ} (t : Table q) (x j : ℕ) :=
  let s := t.data (x/cap)
  enclosure q j s.nz ⟨0,0⟩ (centerUse (rate q) cap x j (capBin q) s)

private theorem splitBox {q a x j : ℕ} (hm : q=9 ∨ q=25 ∨ q=27 ∨ q=49)
    (t : Table q) (hx : x≤9500000000000) (hj : logBin (rate q) x=j) :
    (box q a x).lo=(fac q:ℤ)*(ShortInt.shortBox (rate q) q cap a j).lo+(staticPart t x j).lo ∧
    (box q a x).hi=(fac q:ℤ)*(ShortInt.shortBox (rate q) q cap a j).hi+(staticPart t x j).hi := by
  have hb : x/cap≤9500 := Nat.div_le_div_right hx
  have bc := (pin_constants hm).2.1
  let s := record (rate q) (x/cap)
  have cen : centerUse (rate q) cap x j (capBin q) s = Center.center (rate q) cap x := by
    rw [← hj,← bc]; exact center_use (rate q) cap x
  have nz : s.nz=(Long.nonzeroDivs cap x).card := nz_use (rate q) cap x
  simp only [box,hj,staticPart,t.correct _ hb]
  change _ = _ + (enclosure q j s.nz ⟨0,0⟩ (centerUse (rate q) cap x j (capBin q) s)).lo ∧
    _ = _ + (enclosure q j s.nz ⟨0,0⟩ (centerUse (rate q) cap x j (capBin q) s)).hi
  rw [cen,nz]
  simp only [enclosure,mul_zero,zero_add]
  constructor <;> ring

def levels (q j l u : ℕ) (left right : ℤ) : ℕ × ℕ :=
  let h : ℤ := q.totient
  let d : ℤ := den q
  let r : ℤ := (rate q : ℕ)
  let k : ℤ := 3361*((j:ℤ)+1)
  let b : ℤ := h*(fac q)*k
  let z : ℤ := d*h*l*r
  let lo := ((u:ℤ)*d-h*left)*k-z
  let hi := ((l:ℤ)*d-h*right)*k+z
  ((bias-((-lo)/b)).toNat,((bias:ℤ)+hi/b).toNat)

structure Certificate (q i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low:ℤ)-bias ≤ (ShortInt.shortBox (rate q) q cap a (nodeBin q i)).lo) →
    ((ShortInt.shortBox (rate q) q cap a (nodeBin q (i+1))).hi ≤ (high:ℤ)-bias) →
    checked q a i

def verify {q : ℕ} (t : Table q) (l u jl ju low high : ℕ) :=
  let cl := (staticPart t l jl).lo
  let cu := (staticPart t u ju).hi
  pin q l jl && pin q u ju && Nat.ble 3 l && Nat.ble l u && Nat.ble u 9500000000000 &&
  test q.totient (den q) (rate q : ℕ) ju l u
    ((fac q:ℤ)*((low:ℤ)-bias)+cl) ((fac q:ℤ)*((high:ℤ)-bias)+cu)

private theorem test_mono {h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ 3361*(j+1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : test h d r j l u (f*a+cl) (f*b+cu)=true) :
    test h d r j l u (f*sl+cl) (f*su+cu)=true := by
  rw [test,decide_eq_true_eq] at ok ⊢
  have a₁ := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left lo hf) cl) hh
  have b₁ := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hi hf) cu) hh
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left a₁ (u*d)) hj).trans ok.1,
    (mul_le_mul_of_nonneg_right (sub_le_sub_right b₁ (l*d)) hj).trans ok.2⟩

theorem of_verify {q i low high : ℕ} (hm : q=9 ∨ q=25 ∨ q=27 ∨ q=49) (t : Table q)
    (ok : verify t (posNode q i) (posNode q (i+1)) (nodeBin q i) (nodeBin q (i+1)) low high=true) :
    Certificate q i low high := by
  rw [posNode_eq,posNode_eq] at ok
  simp only [verify,Bool.and_eq_true_iff,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨lb,ub⟩,lp⟩,ord⟩,up⟩,tests⟩ := ok
  have pl := pin_sound hm (by omega) lb
  have pu := pin_sound hm (by omega) ub
  refine ⟨?_⟩
  intro a ll uu
  refine ⟨lp,ord,up,?_⟩
  rw [pu]
  rw [(splitBox (a:=a) hm t (ord.trans up) pl).1,(splitBox (a:=a) hm t up pu).2]
  have f : (0:ℤ) ≤ fac q := Int.natCast_nonneg _
  have h : (0:ℤ) ≤ q.totient := Int.natCast_nonneg _
  have xc : (0:ℤ) ≤ 3361*((nodeBin q (i+1):ℤ)+1) := by positivity
  exact test_mono f h xc ll uu tests

end PrimePowerAP.Thresholds

namespace PrimePowerAP.CellPages
open HistBank PackedPower WordOps LaneTools Mesh Thresholds SignedRows Cyclic CellCheck

abbrev limit : ℕ := 2475880078570760549798248448

structure Entry (q i : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_lt : lo < limit
  hi_lt : hi < limit
  correct : Certificate q i lo hi

structure Grid (q s n : ℕ) where
  lo : ℕ
  hi : ℕ
  entry : (i : ℕ) → i < n → Entry q (s+i)
  lowfun : ℕ → ℕ
  highfun : ℕ → ℕ
  low_ok : ∀ i (h : i<n), lowfun i=(entry i h).lo
  high_ok : ∀ i (h : i<n), highfun i=(entry i h).hi
  lo_eq : lo=packed (4*width q) n lowfun
  hi_eq : hi=packed (4*width q) n highfun

def pageTest (w n a b : ℕ) :=
  let tag := ones w n * (1 <<< (w-1))
  ((tag + b-a) &&& tag) == tag

def check {q : ℕ} (G : Grid q 0 (cellCount q)) (F : Family q) (c : ℕ) :=
  let w := 4*width q
  let n := cellCount q
  let b := ones w n * bias
  pageTest w n (G.lo+cut w n 0 (aggregate F c false true))
    (b+cut w n 0 (aggregate F c false false)) &&
  pageTest w n (b+cut w n 1 (aggregate F c true false))
    (G.hi+cut w n 1 (aggregate F c true true))

theorem sound {q c : ℕ} (hm : Good q) (hc : c < size q) (G : Grid q 0 (cellCount q)) (F : Family q)
    (ok : check G F c=true) (i : ℕ) (hi : i<cellCount q) : checked q (res q c) i := by
  let w := 4*width q
  let n := cellCount q
  let a := res q c
  have wp : 96≤w := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have pos : 0<w := by omega
  have maxv : limit+1408*NodeMoments.rowCap < 2^(w-1) :=
    lt_of_lt_of_le (by decide : limit+1408*NodeMoments.rowCap < 2^95)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have bsmall : bias ≤ limit := by decide
  have cap (j : ℕ) (hj : j ≤ n) (u m : Bool) := atNode_le hm hc hj F u m
  have ww : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have fit (u m : Bool) : Fits w (n+1) (fun j => atNode q a j u m) :=
    fun j hj => lt_of_le_of_lt (cap j (by omega) u m) (by omega)
  have clip (s : ℕ) (hs : s≤1) (u m : Bool) :
      cut w n s (aggregate F c u m)=packed w n (fun j => atNode q a (s+j) u m) := by
    rw [aggregate_eq hm hc,cut_eq _ (fit u m) (by omega)]
  have boundsA (j : ℕ) (hj : j<n) : G.lowfun j < limit := (G.low_ok j hj) ▸ (G.entry j hj).lo_lt
  have boundsB (j : ℕ) (hj : j<n) : G.highfun j < limit := (G.high_ok j hj) ▸ (G.entry j hj).hi_lt
  change (pageTest w n _ _ && pageTest w n _ _)=true at ok
  rw [Bool.and_eq_true_iff] at ok
  obtain ⟨left,right⟩ := ok
  simp only [pageTest,beq_iff_eq,Nat.one_shiftLeft] at left right
  change ((ones w n*2^(w-1)+(ones w n*bias+cut w n 0 (aggregate F c false false))-
    (G.lo+cut w n 0 (aggregate F c false true))) &&& _) = _ at left
  change ((ones w n*2^(w-1)+(G.hi+cut w n 1 (aggregate F c true true))-
    (ones w n*bias+cut w n 1 (aggregate F c true false))) &&& _) = _ at right
  rw [G.lo_eq,clip 0 (by decide),clip 0 (by decide),constant_eq w n bias pos,pack_add,pack_add] at left
  rw [G.hi_eq,clip 1 (by decide),clip 1 (by decide),constant_eq w n bias pos,pack_add,pack_add] at right
  have l := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add (boundsA j hj).le (cap (0+j) (by omega) false true)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add bsmall (cap (0+j) (by omega) false false)).trans_lt maxv) left hi
  have u := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add bsmall (cap (1+j) (by omega) true false)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add (boundsB j hj).le (cap (1+j) (by omega) true true)).trans_lt maxv) right hi
  simp only [G.low_ok i hi,G.high_ok i hi,Nat.zero_add,Nat.add_comm 1] at l u
  have transport {j k lo up : ℕ} (h : j=k) (c : Certificate q j lo up) : Certificate q k lo up := h ▸ c
  have cert := transport (Nat.zero_add i) (G.entry i hi).correct
  apply cert.valid a
  · have S := signed hm a i false
    simp only [Bool.false_eq_true,ite_false] at S
    rw [← S]
    dsimp only [a]
    omega
  · have S := signed hm a (i+1) true
    simp only [ite_true] at S
    rw [← S]
    dsimp only [a]
    omega

end PrimePowerAP.CellPages

namespace PrimePowerAP.GridTree
open HistBank Edges Mesh TileEdges Thresholds Registers CellPages NodeCertificate

abbrev Pair := ℕ × ℕ
def sq (p : Pair) := mul p p
def oddChild (s : ℕ) (p : Pair) := mul (sq p) (unit s)

theorem branches (s a : ℕ) :
    atIndex s (2*a)=sq (atIndex s a) ∧ atIndex s (2*a+1)=oddChild s (atIndex s a) := by
  have even := atIndex.eq_def s (2*a)
  have odd := atIndex.eq_def s (2*a+1)
  constructor
  · by_cases z : a=0
    · subst a
      have zero : atIndex s 0=one := by rw [atIndex]; simp
      simp only [Nat.mul_zero,zero]
      decide
    · have rem : Nat.mod (2*a) 2=0 := Nat.mul_mod_right 2 a
      simpa only [ite_eq_right (by omega : 2*a≠0),show 2*a/2=a by omega,rem,ite_true,sq] using even
  · have rem : Nat.mod (2*a+1) 2=1 := Nat.mul_add_mod 2 a 1
    simpa only [ite_eq_right (by omega : 2*a+1≠0),show (2*a+1)/2=a by omega,
      rem,ite_eq_right (by decide : (1:ℕ)≠0),oddChild,sq] using odd

def pairAt (s r : ℕ) (p : Pair) : Pair × Pair :=
  let even := sq p
  let odd := mul even (unit s)
  bif Nat.beq r 0 then (sq even,oddChild s even) else
    bif Nat.beq r 1 then (oddChild s even,sq odd) else (sq odd,oddChild s odd)

theorem pairAt_eq (s a : ℕ) {r : ℕ} (hr : r≤2) :
    pairAt s r (atIndex s a) = (atIndex s (4*a+r),atIndex s (4*a+r+1)) := by
  have h := branches s a
  have e := branches s (2*a)
  have o := branches s (2*a+1)
  have v₀ : 4*a=2*(2*a) := by omega
  have v₁ : 4*a+1=2*(2*a)+1 := by omega
  have v₂ : 4*a+2=2*(2*a+1) := by omega
  have v₃ : 4*a+2+1=2*(2*a+1)+1 := by omega
  interval_cases r
  · rw [Nat.add_zero,v₀,e.1,e.2,h.1]; rfl
  ·
    rw [show 4*a+1+1=4*a+2 by omega,v₁,v₂,e.2,o.1,h.1,h.2]; rfl
  · rw [v₃,v₂,o.1,o.2,h.2]; rfl

structure Side where
  x : ℕ
  j : ℕ
  lower : ℤ
  upper : ℤ
  ok : Bool

def side {q : ℕ} (t : Table q) (a r : ℕ) (p : Pair) : Side :=
  let j := 4*a+r
  let z := pairAt (seed q) r p
  let x := up z.1.1
  let box := staticPart t x j
  ⟨x,j,box.lo,box.hi,exactEdge z.1 && exactEdge z.2 && Nat.blt x (up z.2.1)⟩

def semantic {q : ℕ} (t : Table q) (j : ℕ) : Side :=
  let x := endAt q j
  let b := staticPart t x j
  ⟨x,j,b.lo,b.hi,pin q x j⟩

theorem side_eq {q r : ℕ} (t : Table q) (a : ℕ) (hr : r≤2) :
    side t a r (atIndex (seed q) a) = semantic t (4*a+r) := by
  simp only [side,pairAt_eq _ _ hr,semantic,endAt,pin,quick_eq,Nat.ble_self_eq_true,Bool.and_true]

def check (q lo hi : ℕ) (l u : Side) :=
  let h : ℤ := fac q
  l.ok && u.ok && Nat.ble 3 l.x && Nat.ble l.x u.x && Nat.ble u.x 9500000000000 &&
  Nat.blt lo limit && Nat.blt hi limit &&
  CellCheck.test q.totient (den q) (rate q : ℕ) u.j l.x u.x
    (h*((lo:ℤ)-bias)+l.lower) (h*((hi:ℤ)-bias)+u.upper)

theorem check_ok {q i lo hi : ℕ} (hm : Good q) (t : Table q)
    (ok : check q lo hi (semantic t (nodeBin q i)) (semantic t (nodeBin q (i+1)))=true) :
    lo<limit ∧ hi<limit ∧ Certificate q i lo hi := by
  simp only [check,Bool.and_eq_true_iff,Nat.blt_eq,semantic] at ok
  obtain ⟨⟨⟨h,l⟩,u⟩,v⟩ := ok
  refine ⟨l,u,of_verify hm t ?_⟩
  simpa only [verify,posNode,Bool.and_eq_true_iff] using And.intro h v

def tree {q : ℕ} (t : Table q) (r : ℕ) (low high : ℕ→ℕ) : ℕ → ℕ → Pair → Pair → Bool
  | 0,a,l,u => check q (low a) (high a) (side t a r l) (side t (a+1) r u)
  | k+1,a,l,u =>
    let m := oddChild (seed q) l
    tree t r low high k (2*a) (sq l) m && tree t r low high k (2*a+1) m (sq u)

def root {q : ℕ} (t : Table q) (r : ℕ) (low high : ℕ→ℕ) (k a : ℕ) :=
  tree t r low high k a (quick (seed q) a) (quick (seed q) (a+1))

theorem tree_ok {q r : ℕ} (t : Table q) (hr : r≤2) (lo hi : ℕ→ℕ) (k a : ℕ)
    (ok : tree t r lo hi k a (atIndex (seed q) a) (atIndex (seed q) (a+1))=true) :
    ∀ v, (a*2^k ≤ v) → (v < (a+1)*2^k) →
      check q (lo v) (hi v) (semantic t (4*v+r)) (semantic t (4*(v+1)+r))=true := by
  induction k generalizing a with
  | zero =>
    intro v l u
    simp only [pow_zero,Nat.mul_one] at l u
    have e : v=a := by omega
    simpa only [e,tree,side_eq _ _ hr] using ok
  | succ k ih =>
    obtain ⟨ev,od⟩ := branches (seed q) a
    have next := (branches (seed q) (a+1)).1
    have fix : 2*a+1+1=2*(a+1) := by omega
    simp only [tree,← ev,← od,← next,Bool.and_eq_true_iff] at ok
    intro v l u
    have lhs : (2*a)*2^k=a*2^(k+1) := by ring
    have rhs : (2*a+1+1)*2^k=(a+1)*2^(k+1) := by ring
    by_cases cut : v<(2*a+1)*2^k
    · exact ih (2*a) ok.1 v (lhs ▸ l) cut
    · have good := ok.2
      rw [← fix] at good
      exact ih (2*a+1) good v (by omega) (rhs ▸ u)

def gate (s r : ℕ) (p : Pair) :=
  let z := pairAt s r p
  let x := up z.1.1
  exactEdge z.1 && exactEdge z.2 && Nat.blt 0 x && Nat.blt x (up z.2.1)

def pinsTree (s r : ℕ) : ℕ → Pair → Bool
  | 0,p => gate s r p
  | k+1,p =>
    let l := sq p
    pinsTree s r k l && pinsTree s r k (mul l (unit s))

def checkPins (q r k a : ℕ) := pinsTree (seed q) r k (quick (seed q) a)

structure EdgeFacts (q j : ℕ) : Prop where
  edge : endAt q j=ideal (rate q) j
  bin : BinTransfer.logBin (rate q) (endAt q j)=j
  pin_ok : pin q (endAt q j) j=true

theorem pinsTree_ok {q r : ℕ} (hm : Good q) (hr : r≤2) (k a : ℕ)
    (ok : pinsTree (seed q) r k (atIndex (seed q) a)=true) :
    ∀ v, (a*2^k ≤ v) → (v < (a+1)*2^k) → EdgeFacts q (4*v+r) := by
  induction k generalizing a with
  | zero =>
    intro v l u
    simp only [pow_zero,Nat.mul_one] at l u
    have eqn : v=a := by omega
    subst v
    let j := 4*a+r
    simp only [pinsTree,gate,pairAt_eq _ _ hr,Bool.and_eq_true_iff,Nat.blt_eq] at ok
    obtain ⟨⟨⟨p,n⟩,xp⟩,gap⟩ := ok
    have ck : pin q (endAt q (4*a+r)) (4*a+r)=true := by
      simpa only [pin,endAt,quick_eq,Bool.and_eq_true_iff,Nat.ble_eq,Nat.blt_eq,le_refl,and_true]
        using And.intro (And.intro p n) gap
    constructor
    · rw [endAt,quick_eq]; exact terminal hm p
    · apply pin_sound hm _ ck
      simpa only [endAt,quick_eq] using xp
    · exact ck
  | succ k ih =>
    obtain ⟨ev,od⟩ := branches (seed q) a
    change (pinsTree _ _ k (sq _) && pinsTree _ _ k (oddChild _ _))=true at ok
    rw [← ev,← od,Bool.and_eq_true_iff] at ok
    intro v l u
    have lhs : (2*a)*2^k=a*2^(k+1) := by ring
    have rhs : (2*a+1+1)*2^k=(a+1)*2^(k+1) := by ring
    by_cases cut : v<(2*a+1)*2^k
    · exact ih (2*a) ok.1 v (lhs ▸ l) cut
    · exact ih (2*a+1) ok.2 v (by omega) (rhs ▸ u)

end PrimePowerAP.GridTree

namespace PrimePowerAP.KnotGrid
open Finset Packing WordOps LaneTools HistBank PackedPower Registers Mesh Thresholds CellPages GridTree

abbrev unitSize : ℕ := 8796093022208
def field (v s k : ℕ) := (v >>> s) &&& ((1 <<< k)-1)
def base (v : ℕ) (upper : Bool) := 65536+field v (if upper then 58 else 0) 47
def delta (v : ℕ) (upper : Bool) := field v (if upper then 105 else 47) 11
def line (v i : ℕ) (u : Bool) := unitSize*(base v u+delta v u*i-1024*i)
def level (K : ℕ→ℕ) (u : Bool) (i : ℕ) := line (K (i/64)) (Nat.mod i 64) u

private theorem field_lt (v s k : ℕ) : field v s k < 2^k := by
  rw [field,mask_mod,Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bounded (K : ℕ→ℕ) (u : Bool) (i : ℕ) : level K u i < limit := by
  let v := K (i/64)
  have b := field_lt v (if u then 58 else 0) 47
  have d := field_lt v (if u then 105 else 47) 11
  have j : Nat.mod i 64<64 := Nat.mod_lt i (by decide)
  have prod := Nat.mul_le_mul d.le j.le
  change unitSize*(65536+field v (if u then 58 else 0) 47+field v (if u then 105 else 47) 11*Nat.mod i 64-1024*Nat.mod i 64)<limit
  dsimp only [limit,unitSize]
  omega

def ramp (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let n := 1 <<< k
    let z := ramp w k
    z + ((z + ones w n*n) <<< (w*n))

theorem ramp_eq (w k : ℕ) (hp : 0<w) : ramp w k=packed w (2^k) id := by
  induction k with
  | zero => simp [ramp,packed,word]
  | succ k ih =>
    let n := 2^k
    have two : 2^(k+1)=n+n := by dsimp [n]; rw [pow_succ,Nat.mul_two]
    rw [ramp,Nat.one_shiftLeft,ih,constant_eq _ _ _ hp,pack_add,Nat.shiftLeft_eq,pow_mul,two]
    rw [Nat.mul_comm _ ((2^w)^(2^k))]
    simpa only [id_eq,n,Nat.add_comm (2^k)] using (Packing.split (2^w) n n id).symm

def lineWord (w v : ℕ) (u : Bool) :=
  unitSize*(ones w 64*base v u + ramp w 6*delta v u - ramp w 6*1024)

theorem lineWord_eq {w : ℕ} (hw : 0<w) (v : ℕ) (u : Bool) :
    lineWord w v u=packed w 64 (fun i => line v i u) := by
  have h (i : ℕ) (hi : i<64) : i*1024 ≤ base v u+i*delta v u := by unfold base; omega
  rw [lineWord,constant_eq _ _ _ hw,ramp_eq _ _ hw]
  change unitSize * (packed w 64 (fun _ => base v u)+packed w 64 id*delta v u-packed w 64 id*1024)=_
  rw [pack_scale,pack_scale,pack_add]
  simp only [id_eq]
  rw [pack_sub _ _ _ _ h,scale_pack]
  simp only [line,Nat.mul_comm,id_eq]

def words (w : ℕ) (K : ℕ→ℕ) (u : Bool) : ℕ → ℕ → ℕ
  | 0,p => lineWord w (K p) u
  | k+1,p =>
    let n := 1 <<< k
    words w K u k p+(words w K u k (p+n) <<< (w*(64*n)))

theorem words_eq {w : ℕ} (hw : 0<w) (K : ℕ→ℕ) (u : Bool) (k p : ℕ) :
    words w K u k p=packed w (64*2^k) (fun i => level K u (64*p+i)) := by
  induction k generalizing p with
  | zero =>
    simp only [words,lineWord_eq hw,pow_zero,Nat.mul_one]
    apply pack_congr
    intro i hi
    have div : (64*p+i)/64=p := by omega
    have md : Nat.mod (64*p+i) 64=i := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hi)
    simp only [level,div,md]
  | succ k ih =>
    let n := 64*2^k
    have du : 64*2^(k+1)=n+n := by dsimp [n]; ring
    have ix (i : ℕ) : 64*(p+2^k)+i=64*p+(n+i) := by dsimp [n]; ring
    rw [words,Nat.one_shiftLeft,ih,ih,du,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^(64*2^k))]
    simp only [ix]
    exact (Packing.split (2^w) n n _).symm

def prefixWords (w : ℕ) (K : ℕ→ℕ) (u : Bool) : ℕ→ℕ→ℕ→ℕ
  | 0,p,c => if c=0 then 0 else lineWord w (K p) u
  | k+1,p,c =>
    let n:=1 <<< k
    if c≤n then prefixWords w K u k p c
    else words w K u k p+((prefixWords w K u k (p+n) (c-n)) <<< (w*(64*n)))

theorem prefixWords_eq {w : ℕ} (hw : 0<w) (K : ℕ→ℕ) (u : Bool) (k p c : ℕ) (cap : c≤2^k) :
    prefixWords w K u k p c=packed w (64*c) (fun i=>level K u (64*p+i)) := by
  induction k generalizing p c with
  | zero =>
    simp only [pow_zero] at cap
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · simp [prefixWords,packed,word]
    · simpa only [prefixWords,words,show ¬1=0 by decide,ite_false,pow_zero,Nat.mul_one] using words_eq hw K u 0 p
  | succ k ih =>
    rw [prefixWords,Nat.one_shiftLeft]
    split_ifs with h
    · exact ih p c h
    · let n:=2^k
      let l:=64*n
      let r:=64*(c-n)
      have bound : c-n≤n := by dsimp [n]; rw [pow_succ] at cap; omega
      have count : l+r=64*c := by dsimp [l,r,n]; omega
      have offset (i : ℕ) : 64*(p+n)+i=64*p+(l+i) := by dsimp [l]; ring
      rw [words_eq hw,ih (p+n) (c-n) bound,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^(64*2^k))]
      have join:=Packing.split (2^w) l r (fun i=>level K u (64*p+i))
      rw [count] at join
      simpa only [offset] using join.symm

def origin (q : ℕ) := startBin q/4
def phase (q : ℕ) := Nat.mod (startBin q) 4
def global (q : ℕ) (K : ℕ→ℕ) (u : Bool) (a : ℕ) := level K u (a-origin q)

def GoodAt (q : ℕ) (K : ℕ→ℕ) (t : Table q) (a : ℕ) :=
  check q (global q K false a) (global q K true a)
    (semantic t (4*a+phase q)) (semantic t (4*(a+1)+phase q)) = true

abbrev Span (q : ℕ) (K : ℕ→ℕ) (t : Table q) (a n : ℕ) :=
  ∀ (v : ℕ), (a ≤ v) → (v < a+n) → GoodAt q K t v

theorem spanNode {q a k : ℕ} (hm : Good q) (K : ℕ→ℕ) (t : Table q)
    (ok : root t (phase q) (global q K false) (global q K true) k a=true) :
    Span q K t (a*2^k) (2^k) := by
  have hr : phase q≤2 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  simp only [root,TileEdges.quick_eq] at ok
  intro v l u
  exact tree_ok t hr _ _ k a ok v l (by simpa only [Nat.add_mul,Nat.one_mul] using u)

theorem append {q a n m : ℕ} {K : ℕ→ℕ} {t : Table q} (l : Span q K t a n)
    (r : Span q K t (a+n) m) : Span q K t a (n+m) := by
  intro v lo hi
  by_cases small : v<a+n
  · exact l v lo small
  · exact r v (by omega) (by omega)

noncomputable def grid {q : ℕ} (hm : Good q) (K : ℕ→ℕ) (t : Table q)
    (all : Span q K t (origin q) (cellCount q)) : Grid q 0 (cellCount q) := by
  let w := 4*width q
  let n := cellCount q
  have wp : 96≤w := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have length : n≤64*2^13 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  let count := (n+63)/64
  have pages : count≤2^13 := by dsimp [count]; omega
  have cells : n≤64*count := by dsimp [count]; omega
  let value := fun u => cut w n 0 (prefixWords w K u 13 0 count)
  have word (u : Bool) : value u=packed w n (level K u) := by
    dsimp only [value]
    rw [prefixWords_eq (by omega : 0<w) K u 13 0 count pages,cut_eq]
    · simp
    · intro i _
      exact (bounded K u _).trans_le (le_trans (by decide : limit≤2^96) (Nat.pow_le_pow_right (by decide) wp))
    · omega
  have ok (i : ℕ) (hi : i<n) : Certificate q i (level K false i) (level K true i) := by
    have h := all (origin q+i) (by omega) (by omega)
    have eqn (k : ℕ) : 4*(origin q+k)+phase q=nodeBin q k := by
      have d : 4*(startBin q/4)+Nat.mod (startBin q) 4=startBin q := Nat.div_add_mod _ _
      dsimp only [origin,phase,nodeBin]
      rw [Nat.mul_add]; omega
    unfold GoodAt global at h
    simp only [Nat.add_sub_cancel_left,eqn,Nat.add_assoc] at h
    exact (check_ok hm t h).2.2
  let e : (i : ℕ) → i<n → Entry q (0+i) := fun i h =>
    ⟨level K false i,level K true i,bounded _ _ _,bounded _ _ _,by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨value false,value true,e,level K false,level K true,
    fun _ _ => rfl,fun _ _ => rfl,word false,word true⟩

end PrimePowerAP.KnotGrid

namespace PrimePowerAP.AffineEdges
open HistBank Edges TileEdges Mesh Thresholds GridTree

def downStep (q x : ℕ) := ((x-1)*((quick (seed q) 4).1-scale))/scale
def upStep (q x : ℕ) := (x*((quick (seed q) 4).2-scale))/scale+1
noncomputable def y (q s i : ℕ) := Real.exp (((nodeBin q (s+i):ℕ):ℝ)/((rate q:ℕ):ℝ))

private theorem step_y (q s k : ℕ) :
    y q s (k+1)=y q s k*Real.exp (4/((rate q:ℕ):ℝ)) := by
  have idx : nodeBin q (s+(k+1)) = nodeBin q (s+k)+4 := by unfold nodeBin; ring
  rw [y,idx,Nat.cast_add,Nat.cast_ofNat,add_div,Real.exp_add]; rfl

private theorem mono_y (q s : ℕ) : Monotone (y q s) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show nodeBin q (s+a)≤nodeBin q (s+b) by unfold nodeBin; omega)

private theorem near {q s i : ℕ} (h : EdgeFacts q (nodeBin q (s+i))) :
    y q s i ≤ (node q (s+i):ℝ) ∧ (node q (s+i):ℝ) ≤ y q s i+1 := by
  have eqn : node q (s+i)=⌈y q s i⌉₊ := by
    rw [← posNode_eq]; exact h.edge
  rw [eqn]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (Real.exp_pos _).le).le⟩

private theorem upper_cast (a d : ℕ) (hd : 0<d) :
    (a:ℝ)/d ≤ ((a/d+1 : ℕ):ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/d))).le

private theorem rate_steps {q : ℕ} (hm : Good q) (l u : ℕ) :
    (downStep q l:ℝ) ≤ ((l-1:ℕ):ℝ)*(Real.exp (4/((rate q:ℕ):ℝ))-1) ∧
    (u:ℝ)*(Real.exp (4/((rate q:ℕ):ℝ))-1) ≤ (upStep q u:ℝ) := by
  let p := atIndex (seed q) 4
  have cv := atIndex_covers (seed_ok hm) 4
  have pl : scale≤p.1 := by rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  have ph : scale≤p.2 := by
    have h : (p.1:ℝ)≤p.2 := cv.1.trans cv.2
    exact pl.trans (by exact_mod_cast h)
  have sp : (0:ℝ)<scale := by norm_num
  have lo : (((p.1-scale:ℕ):ℝ)/scale) ≤ Real.exp (4/((rate q:ℕ):ℝ))-1 := by
    rw [Nat.cast_sub pl,div_le_iff₀ sp]
    linarith only [cv.1]
  have hi : Real.exp (4/((rate q:ℕ):ℝ))-1 ≤ (((p.2-scale:ℕ):ℝ)/scale) := by
    rw [Nat.cast_sub ph,le_div_iff₀ sp]
    linarith only [cv.2]
  rw [downStep,upStep,quick_eq]
  constructor
  · calc
      _ ≤ ((((l-1)*(p.1-scale):ℕ):ℝ)/scale) := Nat.cast_div_le
      _ = ((l-1:ℕ):ℝ)*(((p.1-scale:ℕ):ℝ)/scale) := by rw [Nat.cast_mul,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  · calc
      _ ≤ (u:ℝ)*(((p.2-scale:ℕ):ℝ)/scale) := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = (((u*(p.2-scale):ℕ):ℝ)/scale) := by rw [Nat.cast_mul,mul_div_assoc]
      _ ≤ _ := upper_cast _ _ (by decide)

theorem bounds {q s n : ℕ} (hm : Good q)
    (facts : ∀ k≤n, EdgeFacts q (nodeBin q (s+k))) (k : ℕ) (hk : k≤n) :
    posNode q s-1 + k*downStep q (posNode q s) ≤ node q (s+k) ∧
    node q (s+k) ≤ posNode q s+1+k*upStep q (posNode q (s+n)) := by
  let x := node q s
  let z := node q (s+n)
  let d := downStep q x
  let e := upStep q z
  have start := near (s:=s) (i:=0) (facts _ (Nat.zero_le _))
  simp only [Nat.add_zero] at start
  have finish := near (s:=s) (i:=n) (facts _ le_rfl)
  have xp : 0<x := by
    by_contra! bad
    have z : x=0 := by omega
    have val := start.1
    change y q s 0 ≤ (x:ℝ) at val
    rw [z,Nat.cast_zero] at val
    exact (Real.exp_pos _).not_ge val
  have beg : ((x-1:ℕ):ℝ) ≤ y q s 0 := by
    rw [Nat.cast_sub (by omega : 1≤x),Nat.cast_one]
    have h : (x:ℝ) ≤ y q s 0+1 := start.2
    linarith only [h]
  have steps := rate_steps hm x z
  have monot := mono_y q s
  have nonneg : 0 ≤ Real.exp (4/((rate q:ℕ):ℝ))-1 := by
    apply sub_nonneg.mpr; apply Real.one_le_exp; positivity
  have walk (i : ℕ) (hi : i≤n) :
      ((x-1:ℕ):ℝ)+(i:ℝ)*d ≤ y q s i ∧ y q s i ≤ (x:ℝ)+(i:ℝ)*e := by
    induction i with
    | zero => simpa using And.intro beg start.1
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have small := beg.trans (monot (Nat.zero_le i))
      have large : y q s i≤(z:ℝ) := (monot (by omega : i≤n)).trans finish.1
      have dl := steps.1.trans (mul_le_mul_of_nonneg_right small nonneg)
      have du := (mul_le_mul_of_nonneg_right large nonneg).trans steps.2
      rw [step_y]
      push_cast
      change (d:ℝ) ≤ _ at dl
      change _ ≤ (e:ℝ) at du
      constructor <;> linarith only [a,b,dl,du]
  have w := walk k hk
  have good := near (s:=s) (i:=k) (facts k hk)
  rw [posNode_eq,posNode_eq]
  constructor
  · exact_mod_cast w.1.trans good.1
  · have b := good.2.trans (add_le_add_left w.2 1)
    have h : (node q (s+k):ℝ) ≤ (x:ℝ)+1+k*(e:ℝ) := by linarith only [b]
    exact_mod_cast h

end PrimePowerAP.AffineEdges

namespace PrimePowerAP.CubicEnvelope
open Boxes Registers Mesh NodeCertificate Thresholds HistBank

structure Line where
  first : ℤ
  step : ℤ

def val (f : Line) (i : ℤ) := f.first+f.step*i

def baseline (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  let r : ℤ := (rate q : ℕ)
  let j : ℤ := capBin q
  let b := sub ⟨j,j+1⟩ (point r)
  let offsets := times ((cap:ℤ)*Center.F) (add (times s.mass b) ⟨s.ll,s.lu⟩)
  if upper then offsets.lo else offsets.hi

def model (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (rate q : ℕ)
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := allowance q
  if upper then f*sh+840*h*(x*(s.iu*(j+1-r))-baseline q s true)+840*f*(s.nz*d+13)*(j+1)
    else f*sh+840*h*(x*(s.il*(j-r))-baseline q s false)-840*f*s.nz*d*(j+1)

theorem model_eq {q x j : ℕ} (t : Table q) (s : Reg) (which : Bool) (sh : ℤ)
    (eqn : t.data (x/cap)=s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model q s which x j sh = (fac q:ℤ)*sh+
    (if which then (staticPart t x j).hi else (staticPart t x j).lo) := by
  have pos : (0:ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0:ℤ) ≤ (cap:ℤ)*Center.F := by decide
  cases which <;>
    simp only [model,staticPart,eqn,enclosure,centerUse,baseline,sub,add,neg,point,posProd,times,
      il,iu,cp,pos,ite_true,ite_false,Bool.false_eq_true,mul_zero,zero_add] <;> ring

theorem model_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((rate q : ℕ):ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model q s upper x j sh ≤ model q s upper y j sh := by
  have h : (0:ℤ) ≤ 840*Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j+1-((rate q:ℕ):ℤ) by omega))
  cases upper <;> simp only [model,Bool.false_eq_true,ite_false,ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline q s true)) h]

def margin (q : ℕ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := den q
  let h : ℤ := q.totient
  let r : ℤ := (rate q : ℕ)
  let j := start+4*i
  let cost := 3361*(j+5)
  let budget := d*h*val l i*r
  if upper then budget-(h*model q s true (val u i) (j+4) (val short i)-val l i*d)*cost
    else budget-(val u i*d-h*model q s false (val l i) j (val short i))*cost

structure Coeff where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ

def coefficients (g : ℤ→ℤ) : Coeff :=
  let a := g 0
  let b := g 1
  let c := g 2
  let d := g 3
  let v := c-2*b+a
  let w := d-3*c+3*b-a
  ⟨6*a,6*(b-a)-3*v+2*w,3*v-3*w,w⟩
def polynomial (c : Coeff) (i : ℤ) := c.c0+i*(c.c1+i*(c.c2+i*c.c3))
def lower (c : Coeff) (n : ℤ) :=
  let v := c.c2+min 0 (n*c.c3)
  let b := c.c1+min 0 (n*v)
  c.c0+min 0 (n*b)

private theorem lower_mul {n i l x : ℤ} (hi : 0 ≤ i) (hn : i ≤ n) (hl : l ≤ x) :
    min 0 (n*l) ≤ i*x := by
  by_cases sign : 0 ≤ l
  · exact (min_le_left _ _).trans (mul_nonneg hi (sign.trans hl))
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right hn (by omega)).trans
      (mul_le_mul_of_nonneg_left hl hi))

theorem lower_le (c : Coeff) {i n : ℤ} (hi : 0 ≤ i) (hn : i ≤ n) :
    lower c n ≤ polynomial c i := by
  unfold lower polynomial
  apply add_le_add_right
  apply lower_mul hi hn
  apply add_le_add_right
  apply lower_mul hi hn
  apply add_le_add_right
  exact lower_mul hi hn le_rfl

theorem margin_poly (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    polynomial (coefficients (margin q s upper l u sh start)) i=6*margin q s upper l u sh start i := by
  cases upper <;> simp only [polynomial,coefficients,margin,model,val,Bool.false_eq_true,ite_false,ite_true] <;> ring

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def nodeTerms (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := fac q
  let H : ℤ := 840*Rank.numerator
  let R : ℤ := (rate q:ℕ)
  let offset : ℤ := if upper then start+5 else start+1
  let j := if upper then start+5-R else start-R
  let w := H*(if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840*f*(s.nz*(allowance q:ℤ)+13) else -(840*f*s.nz*(allowance q))
  ⟨f*sh.first+w*x.first*j-H*baseline q s upper+correction*offset,
   f*sh.step+w*(4*x.first+x.step*j)+4*correction,
   4*w*x.step⟩

def coefficientsAt (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := den q
  let h : ℤ := q.totient
  let budget := d*h*((rate q:ℕ):ℤ)
  let j := start+5
  let v := nodeTerms q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h*v.a-l.first*d,h*v.b-l.step*d,h*v.c⟩ : Quad)
    else ⟨u.first*d-h*v.a,u.step*d-h*v.b,-(h*v.c)⟩
  ⟨6*(budget*l.first-3361*j*r.a),
   6*(budget*l.step-3361*(j*r.b+4*r.a)),
   -(6*3361*(j*r.c+4*r.b)),
   -(6*3361*4*r.c)⟩

theorem coefficientsAt_eq (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (j : ℤ) :
    coefficientsAt q s upper l u sh j=coefficients (margin q s upper l u sh j) := by
  cases upper <;>
    simp only [coefficientsAt,nodeTerms,coefficients,margin,model,val,ite_true,ite_false,Bool.false_eq_true] <;>
    congr 1 <;> ring

def test (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt q s upper l u sh start) n)

theorem test_ok {q n i : ℕ} (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : test q s u l h sh j n=true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin q s u l h sh j i := by
  obtain ⟨small,big,v⟩ := of_decide_eq_true ok
  rw [coefficientsAt_eq] at v
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [margin_poly] at z
  exact ⟨small,big,by omega⟩

end PrimePowerAP.CubicEnvelope

namespace PrimePowerAP.RangeEnvelope
open Mesh Registers NodeCertificate HistBank Thresholds KnotGrid CubicEnvelope GridTree CellPages AffineEdges

def shortLine (K : ℕ→ℕ) (s : ℕ) (u : Bool) : Line :=
  ⟨(level K u s:ℤ)-bias,(unitSize:ℤ)*((delta (K (s/64)) u:ℤ)-1024)⟩

private theorem line_cast (v i : ℕ) (u : Bool) (hi : i<64) :
    (line v i u:ℤ)=(unitSize:ℤ)*((base v u:ℤ)+((delta v u:ℤ)-1024)*i) := by
  have ge : 1024*i ≤ base v u+delta v u*i := by unfold base; omega
  rw [line,Nat.cast_mul,Nat.cast_sub ge]
  push_cast; ring

theorem shortLine_eq {s i n : ℕ} (K : ℕ→ℕ) (u : Bool)
    (inside : Nat.mod s 64+n ≤ 64) (hi : i<n) :
    val (shortLine K s u) i = (level K u (s+i):ℤ)-bias := by
  let off := Nat.mod s 64
  have small : off<64 := Nat.mod_lt _ (by decide)
  have split : 64*(s/64)+off=s := Nat.div_add_mod _ _
  have sm : off+i<64 := by change off+n ≤ 64 at inside; omega
  have e : s+i=64*(s/64)+(off+i) := by omega
  have dv : (s+i)/64=s/64 := by omega
  have rem : Nat.mod (s+i) 64 = off+i := e ▸ ((Nat.mul_add_mod 64 (s/64) (off+i)).trans (Nat.mod_eq_of_lt sm))
  simp only [shortLine,val,level,dv,rem,line_cast (K (s/64)) (Nat.mod s 64) u (Nat.mod_lt s (by decide)),line_cast _ _ _ sm]
  push_cast; dsimp only [off]; ring

def first (q s : ℕ) := posNode q s-1
def last (q s n : ℕ) := posNode q s+1+n*upStep q (posNode q (s+n))
def lowerLine (q s : ℕ) : Line := ⟨first q s,downStep q (posNode q s)⟩
def upperLine (q s n : ℕ) : Line :=
  let e := upStep q (posNode q (s+n))
  ⟨(posNode q s:ℤ)+1+e,e⟩

def tests {q : ℕ} (K : ℕ→ℕ) (t : Table q) (s n : ℕ) :=
  let lo := first q s
  let up := last q s n
  let start := lo/cap
  let stop := up/cap
  decide (Nat.mod s 64+n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 9500000000000 ∧ (rate q:ℕ) ≤ nodeBin q s) &&
    (List.range (stop+1-start)).all (fun i =>
      let v := t.data (start+i)
      CubicEnvelope.test q v false (lowerLine q s) (upperLine q s n) (shortLine K s false) (nodeBin q s) (n-1) &&
      CubicEnvelope.test q v true (lowerLine q s) (upperLine q s n) (shortLine K s true) (nodeBin q s) (n-1))

private theorem extremal {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d*h*l*r-(u*d-h*lo)*k) (b : 0 ≤ d*h*l*r-(h*hi-l*d)*k) :
    (y*d-h*actL)*k ≤ d*h*x*r ∧ (h*actU-x*d)*k ≤ d*h*x*r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost),riskU.trans ((sub_nonneg.mp b).trans cost)⟩

theorem sound {q s n i : ℕ} (hm : Good q) (K : ℕ→ℕ) (t : Table q)
    (facts : ∀ k ≤ n, EdgeFacts q (nodeBin q (s+k))) (ok : tests K t s n=true) (hi : i<n) :
    GridTree.check q (level K false (s+i)) (level K true (s+i))
      (semantic t (nodeBin q (s+i))) (semantic t (nodeBin q (s+(i+1))))=true := by
  simp only [tests,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨inside,ge,top,jb⟩,table⟩ := ok
  let x := node q (s+i)
  let y := node q (s+(i+1))
  let jl := nodeBin q (s+i)
  let ju := nodeBin q (s+(i+1))
  have point (k : ℕ) (hk : k ≤ n) := bounds hm facts k hk
  have left := point i hi.le
  have right := point (i+1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : first q s ≤ node q (s+k) ∧ node q (s+k) ≤ last q s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1,edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i+1) hi
  have select (z : ℕ) (hz : first q s ≤ z ∧ z ≤ last q s n) :=
    List.all_eq_true.mp table (z/cap-first q s/cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c:=cap) hz.1
      have high := Nat.div_le_div_right (c:=cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : first q s/cap ≤ x/cap := Nat.div_le_div_right A.1
  have qU : first q s/cap ≤ y/cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL,Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU,Bool.and_eq_true_iff] at testU
  obtain ⟨la,lb,lo⟩ := test_ok _ _ _ _ _ _ (by omega : i ≤ n-1) testL.1
  obtain ⟨ua,ub,up⟩ := test_ok _ _ _ _ _ _ (by omega : i ≤ n-1) testU.2
  have ix : (nodeBin q s:ℤ)+4*i=(jl:ℤ) := by dsimp [jl,nodeBin]; push_cast; ring
  have ux : (jl:ℤ)+4=(ju:ℤ) := by dsimp [jl,ju,nodeBin]; push_cast; ring
  have cost : (jl:ℤ)+5=(ju:ℤ)+1 := by omega
  simp only [margin,ite_true,Bool.false_eq_true,ite_false,ix,ux,cost,shortLine_eq _ _ inside hi] at lo up
  have lower : val (lowerLine q s) i ≤ (x:ℤ) := by
    simpa only [lowerLine,first,val,Nat.cast_add,Nat.cast_mul,mul_comm (i:ℤ)] using (Int.ofNat_le.mpr left.1)
  have upper : (y:ℤ) ≤ val (upperLine q s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [upperLine,val,y]; linarith only [z]
  have rl : ((rate q:ℕ):ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show nodeBin q s ≤ jl by dsimp [jl,nodeBin]; omega)
  have ru : ((rate q:ℕ):ℤ) ≤ ju := by omega
  have l := model_mono (t.data (x/cap)) false _ _ _ ((level K false (s+i):ℤ)-bias) lower rl la lb
  have u := model_mono (t.data (y/cap)) true _ _ _ ((level K true (s+i):ℤ)-bias) upper ru ua ub
  rw [model_eq t _ false _ rfl la lb] at l
  rw [model_eq t _ true _ rfl ua ub] at u
  have finals := extremal (h:=(q.totient:ℤ)) (d:=(den q:ℤ)) (r:=((rate q:ℕ):ℤ)) (k:=3361*((ju:ℤ)+1))
    (by positivity) (by positivity) (by positivity) (by positivity) lower upper l u lo up
  have pl := facts i hi.le
  have pu := facts (i+1) hi
  have el : endAt q jl=x := posNode_eq _ _
  have eu : endAt q ju=y := posNode_eq _ _
  have bl : pin q x jl=true := by rw [← el]; exact pl.pin_ok
  have bu : pin q y ju=true := by rw [← eu]; exact pu.pin_ok
  have xy : x ≤ y := by
    rw [← el,← eu,pl.edge,pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [jl,ju,nodeBin]; omega)
  change GridTree.check q _ _ (semantic t jl) (semantic t ju)=true
  simp only [GridTree.check,semantic,el,eu,bl,bu,Bool.and_eq_true_iff,Nat.ble_eq,Nat.blt_eq,
    CellCheck.test,decide_eq_true_eq,true_and]
  exact ⟨⟨⟨⟨⟨ge.trans A.1,xy⟩,B.2.trans top⟩,bounded _ _ _⟩,bounded _ _ _⟩,finals⟩

abbrev Pins (q a n : ℕ) := ∀ (v : ℕ), (a ≤ v) → (v < a+n) → EdgeFacts q (4*v+phase q)

theorem pinBlock {q k a : ℕ} (hm : Good q) (ok : checkPins q (phase q) k a=true) :
    Pins q (a*2^k) (2^k) := by
  have hr : phase q ≤ 2 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  simp only [checkPins,TileEdges.quick_eq] at ok
  intro v lo hi
  exact pinsTree_ok hm hr k a ok v lo (by simpa only [Nat.add_mul,Nat.one_mul] using hi)

theorem pinJoin {q s n m : ℕ} (l : Pins q s n) (r : Pins q (s+n) m) : Pins q s (n+m) := by
  intro v lo hi
  by_cases h : v<s+n
  · exact l _ lo h
  · exact r _ (by omega) (by omega)

private theorem idx (q i : ℕ) : 4*(origin q+i)+phase q=nodeBin q i := by
  have d : 4*(startBin q/4)+Nat.mod (startBin q) 4=startBin q := Nat.div_add_mod _ _
  dsimp only [origin,phase,nodeBin]
  rw [Nat.mul_add]; omega

def splitCheck {q : ℕ} (K : ℕ→ℕ) (t : Table q) : ℕ → ℕ → ℕ → Bool
  | 0,s,n => tests K t s n
  | k+1,s,n =>
    tests K t s n || (splitCheck K t k s (n/2) && splitCheck K t k (s+n/2) (n-n/2))

theorem split_ok {q s n : ℕ} (hm : Good q) (K : ℕ→ℕ) (t : Table q)
    (all : Pins q (origin q) (cellCount q+1)) (lim : s+n ≤ cellCount q)
    (k : ℕ) (ok : splitCheck K t k s n=true) : Span q K t (origin q+s) n := by
  have base {s n : ℕ} (cap : s+n ≤ cellCount q) (pass : tests K t s n=true) : Span q K t (origin q+s) n := by
    have facts (u : ℕ) (hu : u≤n) : EdgeFacts q (nodeBin q (s+u)) := by
      rw [← idx]
      exact all _ (by omega) (by omega)
    intro v lo up
    let i := v-(origin q+s)
    have off : v=origin q+(s+i) := by dsimp [i]; omega
    have eqn : v+1=origin q+(s+(i+1)) := by omega
    have h := sound hm K t facts pass (show i<n by dsimp [i]; omega)
    change GridTree.check q (level K false (v-origin q)) (level K true (v-origin q))
      (semantic t (4*v+phase q)) (semantic t (4*(v+1)+phase q))=true
    rw [eqn,off,Nat.add_sub_cancel_left,idx,idx]; exact h
  induction k generalizing s n with
  | zero => exact base lim ok
  | succ k ih =>
    simp only [splitCheck,Bool.or_eq_true_iff,Bool.and_eq_true_iff] at ok
    rcases ok with h | ⟨a,b⟩
    · exact base lim h
    · have l := ih (s:=s) (n:=n/2) (by omega) a
      have r := ih (s:=s+n/2) (n:=n-n/2) (by omega) b
      rw [← Nat.add_assoc] at r
      simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using KnotGrid.append l r

def extent (q p : ℕ) := min 64 (cellCount q-64*p)
end PrimePowerAP.RangeEnvelope

namespace PrimePowerAP.DistinctRegisters
open Registers Mesh LogShort

def rows {q : ℕ} (t : Table q) (start n : ℕ) (f : Reg→Bool) :=
  (List.range n).all fun i=>
    if i=0 ∨ 9500<start+i ∨ (start+i).Coprime wheel then f (t.data (start+i)) else true

private theorem previous {q d : ℕ} (t : Table q) (within : d+1≤9500) (inactive : ¬(d+1).Coprime wheel) :
    t.data (d+1)=t.data d := by
  rw [t.correct _ within,t.correct _ (by omega),record,moeb,ite_eq_right inactive,no_change]

theorem rows_eq {q : ℕ} (t : Table q) (start n : ℕ) (f : Reg→Bool) :
    rows t start n f=(List.range n).all (fun i=>f (t.data (start+i))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro ok
    have accepted (i : ℕ) (hi : i<n) := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    have go (i : ℕ) (hi : i<n) : f (t.data (start+i))=true := by
      induction i with
      | zero => simpa using accepted 0 hi
      | succ i ih =>
        by_cases h : i+1=0 ∨ 9500<start+(i+1) ∨ (start+(i+1)).Coprime wheel
        · simpa only [ite_eq_left h] using accepted (i+1) hi
        · have cap : start+i+1≤9500 := by
            by_contra! bad
            exact h (Or.inr (Or.inl bad))
          have inactive : ¬(start+i+1).Coprime wheel := fun e=>h (Or.inr (Or.inr e))
          exact (congrArg f (previous t cap inactive)).trans (ih (by omega))
    exact List.all_eq_true.mpr (fun i hi=>go i (List.mem_range.mp hi))
  · intro ok
    apply List.all_eq_true.mpr
    intro i hi
    split
    · exact List.all_eq_true.mp ok i hi
    · rfl

end PrimePowerAP.DistinctRegisters

namespace PrimePowerAP.FastEnd
open Edges TileEdges Mesh Thresholds

private def bank9 (p : ℕ) : ℕ :=
  bif Nat.blt p 9 then
    bif Nat.blt p 4 then
      bif Nat.blt p 2 then
        bif Nat.blt p 1 then
          CertificateNumbers.xd3ce8a09becd
        else
          CertificateNumbers.x1e1ab641c8ef
      else
        bif Nat.blt p 3 then
          CertificateNumbers.x2f6f2ee72f4f
        else
          CertificateNumbers.x88ce7c9909b8
    else
      bif Nat.blt p 6 then
        bif Nat.blt p 5 then
          CertificateNumbers.xc393cbc2adbd
        else
          CertificateNumbers.x3b0356a68fdf
      else
        bif Nat.blt p 7 then
          CertificateNumbers.xa676b6288463
        else
          bif Nat.blt p 8 then
            CertificateNumbers.xba476ee1f39b
          else
            CertificateNumbers.x3284f0a51af9
  else
    bif Nat.blt p 13 then
      bif Nat.blt p 11 then
        bif Nat.blt p 10 then
          CertificateNumbers.xb169f672ede6
        else
          CertificateNumbers.x34e07f6dbd06
      else
        bif Nat.blt p 12 then
          CertificateNumbers.xb84116a56e30
        else
          CertificateNumbers.xa2babafb21e4
    else
      bif Nat.blt p 15 then
        bif Nat.blt p 14 then
          CertificateNumbers.xca5160999088
        else
          CertificateNumbers.xd2ffa2d2496b
      else
        bif Nat.blt p 16 then
          CertificateNumbers.xe4182a0c8ad9
        else
          bif Nat.blt p 17 then
            CertificateNumbers.xfc7b083ad4e9
          else
            CertificateNumbers.x8f7c241a7532

private def bank25 (p : ℕ) : ℕ :=
  bif Nat.blt p 4 then
    bif Nat.blt p 2 then
      bif Nat.blt p 1 then
        CertificateNumbers.x689cb4388700
      else
        CertificateNumbers.x86c01653a25a
    else
      bif Nat.blt p 3 then
        CertificateNumbers.x0ab00b6cdf16
      else
        CertificateNumbers.x299c4d56eee4
  else
    bif Nat.blt p 6 then
      bif Nat.blt p 5 then
        CertificateNumbers.x389a8fd33288
      else
        CertificateNumbers.x6d39b1191e55
    else
      bif Nat.blt p 7 then
        CertificateNumbers.x1041da3db760
      else
        bif Nat.blt p 8 then
          CertificateNumbers.xeaa565e5eeb5
        else
          CertificateNumbers.x62900a6394aa

private def bank49 (p : ℕ) : ℕ :=
  bif Nat.blt p 2 then
    bif Nat.blt p 1 then
      CertificateNumbers.x06345f90ee86
    else
      CertificateNumbers.x995ed5043180
  else
    bif Nat.blt p 3 then
      CertificateNumbers.xf8a900f5a0b6
    else
      bif Nat.blt p 4 then
        CertificateNumbers.x647b0ff3bb45
      else
        CertificateNumbers.x2e8204c7d4c9

def first (q : ℕ) := if q=9 then 3536 else if q=49 then 884 else if q=25 ∨ q=27 then 1768 else 0
def count (q : ℕ) := if q=9 then 288 else if q=49 then 71 else if q=25 ∨ q=27 then 143 else 0

def get (q i : ℕ) :=
  let page:=if q=9 then bank9 (i/16) else if q=49 then bank49 (i/16) else bank25 (i/16)
  (page >>> (164*Nat.mod i 16)) &&& ((1 <<< 164)-1)

def valid (q : ℕ) := (List.range (count q)).all fun i=>Nat.beq (get q i) (descend (seed q) 13 (first q+i)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified (q : ℕ) : valid q=true := by
  by_cases a : q=9
  · subst q;decide +kernel
  by_cases b : q=25
  · subst q;decide +kernel
  by_cases c : q=27
  · subst q;decide +kernel
  by_cases d : q=49
  · subst q;decide +kernel
  simp [valid,count,a,b,c,d]

theorem get_eq (q i : ℕ) (hi : i<count q) : get q i=(descend (seed q) 13 (first q+i)).1 :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp (verified q) i (List.mem_range.mpr hi))

def extend (s a : ℕ) : ℕ→ℕ→ℕ
  | 0,_ => a
  | d+1,j =>
    let p:=extend s a d (j/2)
    let sq:=(p*p) >>> 160
    if Nat.mod j 2=0 then sq else (sq*s) >>> 160

private theorem descend_zero (s k : ℕ) : descend s k 0=one := by cases k <;> rfl

private theorem extend_zero (s d : ℕ) : extend s scale d 0=scale := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (extend s scale d 0 * extend s scale d 0) >>> 160=scale
    rw [ih];decide

theorem extend_eq (s k d j : ℕ) : extend s (descend s k (j/(2^d))).1 d j=(descend s (k+d) j).1 := by
  induction d generalizing j with
  | zero => simp [extend]
  | succ d ih =>
    by_cases z : j=0
    · subst j;simp only [Nat.zero_div,descend_zero];exact extend_zero s (d+1)
    have ix : j/(2^(d+1))=(j/2)/(2^d) := by rw [Nat.div_div_eq_div_mul,pow_succ']
    rw [extend,ix,ih,Nat.add_succ,descend,ite_eq_right z]
    by_cases e : Nat.mod j 2=0
    · simp only [e,ite_true,Nat.shiftRight_eq_div_pow,mul]
    · simp only [e,ite_false,Nat.shiftRight_eq_div_pow,mul,unit]

def value (q j : ℕ) :=
  let x:=j/4096
  if j<33554432 ∧ first q≤x ∧ x<first q+count q then
    (extend (seed q) (get q (x-first q)) 12 j + scale-1) >>> 160
  else endAt q j

theorem value_eq (q j : ℕ) : value q j=endAt q j := by
  dsimp only [value]
  split_ifs with h
  · have hz : j/4096-first q<count q := by omega
    have add : first q+(j/4096-first q)=j/4096 := by omega
    rw [get_eq q _ hz,add]
    have part : extend (seed q) (descend (seed q) 13 (j/4096)).1 12 j=(descend (seed q) 25 j).1 :=
      extend_eq (seed q) 13 12 j
    rw [part,endAt,quick,ite_eq_left h.1,up,Nat.shiftRight_eq_div_pow]
  · rfl

end PrimePowerAP.FastEnd

namespace PrimePowerAP.CombinedPage
open ClassProduct Mesh Registers HistBank Thresholds KnotGrid CubicEnvelope GridTree AffineEdges RangeEnvelope NodeCertificate

def affine (v i : ℕ) (u : Bool) : Line :=
  ⟨(KnotGrid.line v i u:ℤ)-Thresholds.bias,(unitSize:ℤ)*((delta v u:ℤ)-1024)⟩

def tests {q : ℕ} (K : ℕ→ℕ) (t : Table q) (s n : ℕ) :=
  force (FastEnd.value q (nodeBin q s)) fun a =>
  force (FastEnd.value q (nodeBin q (s+n))) fun b =>
  force (downStep q a) fun d =>
  force (upStep q b) fun e =>
  force (K (s/64)) fun v =>
  let lo:=a-1
  let top:=a+1+n*e
  let l:Line:=⟨lo,d⟩
  let u:Line:=⟨(a:ℤ)+1+e,e⟩
  let start:=lo/cap
  let stop:=top/cap
  let j:=nodeBin q s
  decide (Nat.mod s 64+n≤64 ∧ 3≤lo ∧ top≤9500000000000 ∧ (rate q:ℕ)≤j) &&
    DistinctRegisters.rows t start (stop+1-start) (fun reg=>
      CubicEnvelope.test q reg false l u (affine v (Nat.mod s 64) false) j (n-1) &&
      CubicEnvelope.test q reg true l u (affine v (Nat.mod s 64) true) j (n-1))

theorem tests_eq {q : ℕ} (K : ℕ→ℕ) (t : Table q) (s n : ℕ) : tests K t s n=RangeEnvelope.tests K t s n := by
  simp only [tests,DistinctRegisters.rows_eq,ClassProduct.force_eq,FastEnd.value_eq]
  rfl

def split {q : ℕ} (K : ℕ→ℕ) (t : Table q) : ℕ→ℕ→ℕ→Bool
  | 0,s,n => tests K t s n
  | k+1,s,n => tests K t s n || (split K t k s (n/2) && split K t k (s+n/2) (n-n/2))

theorem split_eq {q : ℕ} (K : ℕ→ℕ) (t : Table q) (k s n : ℕ) : split K t k s n=splitCheck K t k s n := by
  induction k generalizing s n with
  | zero => exact tests_eq K t s n
  | succ k ih => simp only [split,splitCheck,tests_eq,ih]

end PrimePowerAP.CombinedPage

namespace PrimePowerAP.RangeEnvelope
open Mesh Registers NodeCertificate HistBank Thresholds KnotGrid CubicEnvelope GridTree CellPages AffineEdges

def pageTest {q : ℕ} (K : ℕ→ℕ) (t : Table q) (p n : ℕ) :=
  (List.range n).all fun j => CombinedPage.split K t 3 (64*(p+j)) (extent q (p+j))

abbrev PageOK (q : ℕ) (K : ℕ→ℕ) (t : Table q) (p n : ℕ) :=
  ∀ j, (p ≤ j) → (j < p+n) → splitCheck K t 3 (64*j) (extent q j)=true

theorem page_ok {q p n : ℕ} {K : ℕ→ℕ} {t : Table q} (ok : pageTest K t p n=true) : PageOK q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j-p) (List.mem_range.mpr (by omega))
  simpa only [CombinedPage.split_eq,Nat.add_sub_of_le lo] using v

theorem page_join {q s n m : ℕ} {K : ℕ→ℕ} {t : Table q}
    (l : PageOK q K t s n) (r : PageOK q K t (s+n) m) : PageOK q K t s (n+m) := by
  intro i lo hi
  by_cases small : i<s+n
  · exact l i lo small
  · exact r i (by omega) (by omega)

theorem span {q : ℕ} (hm : Good q) (K : ℕ→ℕ) (t : Table q)
    (pins : Pins q (origin q) (cellCount q+1)) (all : PageOK q K t 0 ((cellCount q+63)/64)) :
    Span q K t (origin q) (cellCount q) := by
  intro v before after
  let i := v-origin q
  let p := i/64
  have inGrid : i<cellCount q := by dsimp [i]; omega
  have gate := all p (Nat.zero_le _) (by dsimp [p]; omega)
  have lo : 64*p ≤ i := by dsimp [p]; omega
  have hi : i<64*p+64 := by dsimp [p]; omega
  have cap : 64*p+extent q p ≤ cellCount q := by unfold extent; omega
  have b := split_ok hm K t pins cap 3 gate
  exact b v (by dsimp [i] at lo; omega) (by dsimp [i] at inGrid hi; unfold extent; omega)

end PrimePowerAP.RangeEnvelope

namespace PrimePowerAP.RangeEnvelope
open Edges Mesh TileEdges HistBank Registers GridTree Thresholds KnotGrid

private theorem separated {q j : ℕ} (hm : Good q) (hj : startBin q ≤ j) :
    ideal (rate q) j < ideal (rate q) (j+1) := by
  let R := rate q
  let Y := Real.exp ((j:ℝ)/(R:ℕ))
  have rp : (0:ℝ)<(R:ℕ) := Nat.cast_pos.mpr R.2
  have base : scale*(R:ℕ) ≤ (atIndex (seed q) (startBin q)).1 := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  have cover := (atIndex_covers (seed_ok hm) (startBin q)).1
  have lb : (R:ℕ) ≤ Real.exp ((startBin q:ℝ)/(R:ℕ)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<scale by norm_num)
    exact (show (scale:ℝ)*(R:ℕ) ≤ (atIndex (seed q) (startBin q)).1 by exact_mod_cast base).trans cover
  have rise : ((R:ℕ):ℝ) ≤ Y := lb.trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) rp.le))
  have t : (1:ℝ) ≤ Y/(R:ℕ) := (one_le_div₀ rp).mpr rise
  have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/((R:ℕ):ℝ))) (show 0 ≤ Y from (Real.exp_pos _).le)
  have ex : Real.exp (((j+1:ℕ):ℝ)/(R:ℕ)) = Y*Real.exp (1/((R:ℕ):ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one,add_div,Real.exp_add]
  have gap : Y+1 ≤ Real.exp (((j+1:ℕ):ℝ)/(R:ℕ)) := by
    rw [ex]; calc
      _ ≤ Y+Y/(R:ℕ) := by linarith only [t]
      _ = Y*(1/((R:ℕ):ℝ)+1) := by ring
      _ ≤ _ := step
  exact_mod_cast ((Nat.ceil_lt_add_one (show 0 ≤ Y from (Real.exp_pos _).le)).trans_le
    (gap.trans (Nat.le_ceil _)) : (⌈Y⌉₊:ℝ)<⌈Real.exp (((j+1:ℕ):ℝ)/(R:ℕ))⌉₊)

private theorem exact_facts {q j : ℕ} (hm : Good q) (hj : startBin q ≤ j)
    (a : exactEdge (atIndex (seed q) j)=true) (b : exactEdge (atIndex (seed q) (j+1))=true) :
    EdgeFacts q j := by
  have e : endAt q j=ideal (rate q) j := by rw [endAt,quick_eq]; exact terminal hm a
  have sep : up (atIndex (seed q) j).1<up (atIndex (seed q) (j+1)).1 := by
    rw [terminal hm a,terminal hm b]; exact separated hm hj
  have pos : 0<endAt q j := by rw [e]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have pinOk : pin q (endAt q j) j=true := by
    simp only [pin,endAt,quick_eq,a,b,Nat.ble_eq,Nat.blt_eq,Bool.and_eq_true_iff,le_refl,and_true,true_and]
    exact sep
  exact ⟨e,pin_sound hm pos pinOk,pinOk⟩

def firstTile (q : ℕ) := startBin q/256
def tileCount (q : ℕ) := (nodeBin q (cellCount q)+1)/256+1-firstTile q
abbrev Tiles (q s n : ℕ) := ∀ (t : ℕ), (s ≤ t) → (t < s+n) → buffered q (256*t)=true
def testTiles (q s n : ℕ) := (List.range n).all fun i => buffered q (256*(s+i))

theorem tileBatch {q s n : ℕ} (h : testTiles q s n=true) : Tiles q s n := by
  intro t l u
  have v := List.all_eq_true.mp h (t-s) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using v

theorem tileJoin {q s n m : ℕ} (a : Tiles q s n) (b : Tiles q (s+n) m) : Tiles q s (n+m) := by
  intro t lo hi
  by_cases l : t<s+n
  · exact a t lo l
  · exact b t (by omega) (by omega)

theorem allPins {q : ℕ} (hm : Good q) (tiles : Tiles q (firstTile q) (tileCount q)) :
    Pins q (origin q) (cellCount q+1) := by
  have maxJ : nodeBin q (cellCount q)+1 < 2^(depth q) := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have edge {j : ℕ} (lo : startBin q ≤ j) (hi : j ≤ nodeBin q (cellCount q)+1) :
      exactEdge (atIndex (seed q) j)=true := by
    have mid := tiles (j/256) (by dsimp only [firstTile]; omega) (by dsimp only [firstTile,tileCount]; omega)
    have e : 256*(j/256)+Nat.mod j 256=j := Nat.div_add_mod .. 
    have result := buffered_exact (i:=Nat.mod j 256) hm (Nat.mod_lt j (by decide : 0<256)) (by rw [e]; omega) mid
    rwa [e] at result
  intro v lo hi
  let i := v-origin q
  have dom : i ≤ cellCount q := by dsimp [i]; omega
  have vEq : v=origin q+i := by dsimp [i]; omega
  rw [vEq,idx]
  have a : startBin q ≤ nodeBin q i := Nat.le_add_right .. 
  have b : nodeBin q i ≤ nodeBin q (cellCount q) := by unfold nodeBin; omega
  exact exact_facts hm a (edge a (by omega)) (edge (by omega) (by omega))

end PrimePowerAP.RangeEnvelope

namespace PrimePowerAP.Q25Registers
open Registers

private def indexPage (t : ℕ) : ℕ :=
  bif Nat.blt t 37 then
    bif Nat.blt t 18 then
      bif Nat.blt t 9 then
        bif Nat.blt t 4 then
          bif Nat.blt t 2 then
            bif Nat.blt t 1 then
              CertificateNumbers.x184177fc66ae
            else
              CertificateNumbers.xad181fc085be
          else
            bif Nat.blt t 3 then
              CertificateNumbers.x0b0531b1ff53
            else
              CertificateNumbers.x1cbca5d2f98f
        else
          bif Nat.blt t 6 then
            bif Nat.blt t 5 then
              CertificateNumbers.x3770638e7e19
            else
              CertificateNumbers.x4f9648ca3ffa
          else
            bif Nat.blt t 7 then
              CertificateNumbers.xc9d0c0495381
            else
              bif Nat.blt t 8 then
                CertificateNumbers.xc9d1b5cb14f7
              else
                CertificateNumbers.x2a5ed860584d
      else
        bif Nat.blt t 13 then
          bif Nat.blt t 11 then
            bif Nat.blt t 10 then
              CertificateNumbers.x4b893d917313
            else
              CertificateNumbers.x506109debb94
          else
            bif Nat.blt t 12 then
              CertificateNumbers.x63854b054911
            else
              CertificateNumbers.x79c716c91f89
        else
          bif Nat.blt t 15 then
            bif Nat.blt t 14 then
              CertificateNumbers.x701438cf1cf2
            else
              CertificateNumbers.xb7f9b412180b
          else
            bif Nat.blt t 16 then
              CertificateNumbers.xaada71c94721
            else
              bif Nat.blt t 17 then
                CertificateNumbers.x23505120a86b
              else
                CertificateNumbers.x5479d7287f08
    else
      bif Nat.blt t 27 then
        bif Nat.blt t 22 then
          bif Nat.blt t 20 then
            bif Nat.blt t 19 then
              CertificateNumbers.xdbed7671ff19
            else
              CertificateNumbers.x9fbc79596252
          else
            bif Nat.blt t 21 then
              CertificateNumbers.xe5381274d032
            else
              CertificateNumbers.x9003ff8c3f47
        else
          bif Nat.blt t 24 then
            bif Nat.blt t 23 then
              CertificateNumbers.x73b244643877
            else
              CertificateNumbers.xec35b62c893a
          else
            bif Nat.blt t 25 then
              CertificateNumbers.xe9d9e50bc12b
            else
              bif Nat.blt t 26 then
                CertificateNumbers.xdacaedc362f5
              else
                CertificateNumbers.x119ad6f364d0
      else
        bif Nat.blt t 32 then
          bif Nat.blt t 29 then
            bif Nat.blt t 28 then
              CertificateNumbers.x371058fb8dfb
            else
              CertificateNumbers.x50fa75fe6d8f
          else
            bif Nat.blt t 30 then
              CertificateNumbers.x7a4c1da5be00
            else
              bif Nat.blt t 31 then
                CertificateNumbers.xa5cd81dfb8ad
              else
                CertificateNumbers.xdf17a744166c
        else
          bif Nat.blt t 34 then
            bif Nat.blt t 33 then
              CertificateNumbers.x679005d66187
            else
              CertificateNumbers.x367a76f6011a
          else
            bif Nat.blt t 35 then
              CertificateNumbers.xab94e18278b1
            else
              bif Nat.blt t 36 then
                CertificateNumbers.x9e882e203d5e
              else
                CertificateNumbers.x52e50d2de4e9
  else
    bif Nat.blt t 56 then
      bif Nat.blt t 46 then
        bif Nat.blt t 41 then
          bif Nat.blt t 39 then
            bif Nat.blt t 38 then
              CertificateNumbers.x56610c7bf018
            else
              CertificateNumbers.xb33ae27fbbd5
          else
            bif Nat.blt t 40 then
              CertificateNumbers.xb6c36bff5bde
            else
              CertificateNumbers.xe81bf7dd1ccd
        else
          bif Nat.blt t 43 then
            bif Nat.blt t 42 then
              CertificateNumbers.x42c880fcef38
            else
              CertificateNumbers.x8cc4a2063f5a
          else
            bif Nat.blt t 44 then
              CertificateNumbers.x9fd00cd32ac3
            else
              bif Nat.blt t 45 then
                CertificateNumbers.xf77f040f1f19
              else
                CertificateNumbers.x180696f88ae9
      else
        bif Nat.blt t 51 then
          bif Nat.blt t 48 then
            bif Nat.blt t 47 then
              CertificateNumbers.x2dd9a2dde874
            else
              CertificateNumbers.xeaa6bc97f3cb
          else
            bif Nat.blt t 49 then
              CertificateNumbers.x6e7458f4b23a
            else
              bif Nat.blt t 50 then
                CertificateNumbers.x26c59d0d0be0
              else
                CertificateNumbers.xef41fdda6511
        else
          bif Nat.blt t 53 then
            bif Nat.blt t 52 then
              CertificateNumbers.xd4dc7edc6025
            else
              CertificateNumbers.x93cd6721dc09
          else
            bif Nat.blt t 54 then
              CertificateNumbers.xa1b219dc5715
            else
              bif Nat.blt t 55 then
                CertificateNumbers.xa3c754f21e24
              else
                CertificateNumbers.x1b7e001a9fb7
    else
      bif Nat.blt t 65 then
        bif Nat.blt t 60 then
          bif Nat.blt t 58 then
            bif Nat.blt t 57 then
              CertificateNumbers.x66c9d37eff35
            else
              CertificateNumbers.xe448811a3df7
          else
            bif Nat.blt t 59 then
              CertificateNumbers.x2cb21a575c6f
            else
              CertificateNumbers.x8965815aa61e
        else
          bif Nat.blt t 62 then
            bif Nat.blt t 61 then
              CertificateNumbers.x19951f40b33f
            else
              CertificateNumbers.xee3eb9082bca
          else
            bif Nat.blt t 63 then
              CertificateNumbers.xa28968a4e34d
            else
              bif Nat.blt t 64 then
                CertificateNumbers.xc4daae95b091
              else
                CertificateNumbers.x10eaa16605af
      else
        bif Nat.blt t 70 then
          bif Nat.blt t 67 then
            bif Nat.blt t 66 then
              CertificateNumbers.x234a950a32e0
            else
              CertificateNumbers.x4fd42e7e7684
          else
            bif Nat.blt t 68 then
              CertificateNumbers.x632f7b2e87d2
            else
              bif Nat.blt t 69 then
                CertificateNumbers.x32d5234d33c4
              else
                CertificateNumbers.x2ae81e78fd93
        else
          bif Nat.blt t 72 then
            bif Nat.blt t 71 then
              CertificateNumbers.x46848b506c92
            else
              CertificateNumbers.x9f02719758f0
          else
            bif Nat.blt t 73 then
              CertificateNumbers.xf22500e0b916
            else
              bif Nat.blt t 74 then
                CertificateNumbers.x3d310510f85b
              else
                0x543a8750ea1d42a8550aa1542a85506a0d41a83502a0540a81502a0540a814fe9fd3fa7f4fe9fd3e
private def index (n : ℕ) := ((indexPage (n >>> 7)) >>> (11*(n &&& 127))) &&& 2047

private def packedRegPage (t : ℕ) : ℕ :=
  bif Nat.blt t 11 then
    bif Nat.blt t 5 then
      bif Nat.blt t 2 then
        bif Nat.blt t 1 then
          CertificateNumbers.x61858d3521b9
        else
          CertificateNumbers.xbbd45f84f49b
      else
        bif Nat.blt t 3 then
          CertificateNumbers.x599390381943
        else
          bif Nat.blt t 4 then
            CertificateNumbers.xeaa98dfd9c2d
          else
            CertificateNumbers.x40277cc9a0da
    else
      bif Nat.blt t 8 then
        bif Nat.blt t 6 then
          CertificateNumbers.xe8fb4451a9a7
        else
          bif Nat.blt t 7 then
            CertificateNumbers.xc87c44866f2b
          else
            CertificateNumbers.x62cc959bb1c2
      else
        bif Nat.blt t 9 then
          CertificateNumbers.x17bdfdb318a9
        else
          bif Nat.blt t 10 then
            CertificateNumbers.x499438ea9792
          else
            CertificateNumbers.xb14279552145
  else
    bif Nat.blt t 16 then
      bif Nat.blt t 13 then
        bif Nat.blt t 12 then
          CertificateNumbers.x4077bbfab601
        else
          CertificateNumbers.x8679ae4719e3
      else
        bif Nat.blt t 14 then
          CertificateNumbers.x845b6faff860
        else
          bif Nat.blt t 15 then
            CertificateNumbers.x7d75523517c1
          else
            CertificateNumbers.x1bfee2647b57
    else
      bif Nat.blt t 19 then
        bif Nat.blt t 17 then
          CertificateNumbers.xcb999594fa1a
        else
          bif Nat.blt t 18 then
            CertificateNumbers.x56d72e9c85dc
          else
            CertificateNumbers.xe195525f4a1d
      else
        bif Nat.blt t 20 then
          CertificateNumbers.x777855677e7f
        else
          bif Nat.blt t 21 then
            CertificateNumbers.xa3aa02e6b9ea
          else
            0x49451550ea1a1895c18415d4215ec514b3fafa4a1e4a855090c9425d80b2a08af7e24ac8775250bb541a82866eb4d105b50057cce1bb5506928266a0540432509ad82ca7e2bdf886c5500
private def packedReg (n : ℕ) := ((packedRegPage (n >>> 6)) >>> (149*(n &&& 63))) &&& 713623846352979940529142984724747568191373311

private def value (n : ℕ) := packedReg (index n)
private def fieldAt (v s mask : ℕ) := (v >>> s) &&& mask
private def reg (n : ℕ) : Reg :=
  let v := value n
  let il := fieldAt v 0 562949953421311
  let ll : ℤ := (fieldAt v 71 8589934591 : ℕ) - (4294967296 : ℤ)
  ⟨il, il+fieldAt v 49 2047, (fieldAt v 60 2047 : ℕ) - (1024 : ℤ),
     ll,ll+fieldAt v 104 2047,fieldAt v 115 2047⟩
private def logs (n : ℕ) := (value n) >>> 126

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x74 : Valid 25 reg logs 0 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 0 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check74x148 : Valid 25 reg logs 74 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 74 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x148 : Valid 25 reg logs 0 148 :=
  Registers.append check0x74 check74x148
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check148x222 : Valid 25 reg logs 148 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 148 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check222x296 : Valid 25 reg logs 222 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 222 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check148x296 : Valid 25 reg logs 148 148 :=
  Registers.append check148x222 check222x296
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x296 : Valid 25 reg logs 0 296 :=
  Registers.append check0x148 check148x296
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x370 : Valid 25 reg logs 296 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 296 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check370x444 : Valid 25 reg logs 370 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 370 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x444 : Valid 25 reg logs 296 148 :=
  Registers.append check296x370 check370x444
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check444x518 : Valid 25 reg logs 444 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 444 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check518x593 : Valid 25 reg logs 518 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 518 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check444x593 : Valid 25 reg logs 444 149 :=
  Registers.append check444x518 check518x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x593 : Valid 25 reg logs 296 297 :=
  Registers.append check296x444 check444x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x593 : Valid 25 reg logs 0 593 :=
  Registers.append check0x296 check296x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x667 : Valid 25 reg logs 593 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 593 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check667x741 : Valid 25 reg logs 667 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 667 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x741 : Valid 25 reg logs 593 148 :=
  Registers.append check593x667 check667x741
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check741x815 : Valid 25 reg logs 741 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 741 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check815x890 : Valid 25 reg logs 815 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 815 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check741x890 : Valid 25 reg logs 741 149 :=
  Registers.append check741x815 check815x890
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x890 : Valid 25 reg logs 593 297 :=
  Registers.append check593x741 check741x890
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x964 : Valid 25 reg logs 890 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 890 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check964x1038 : Valid 25 reg logs 964 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 964 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x1038 : Valid 25 reg logs 890 148 :=
  Registers.append check890x964 check964x1038
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1038x1112 : Valid 25 reg logs 1038 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1038 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1112x1187 : Valid 25 reg logs 1112 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1112 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1038x1187 : Valid 25 reg logs 1038 149 :=
  Registers.append check1038x1112 check1112x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x1187 : Valid 25 reg logs 890 297 :=
  Registers.append check890x1038 check1038x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x1187 : Valid 25 reg logs 593 594 :=
  Registers.append check593x890 check890x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x1187 : Valid 25 reg logs 0 1187 :=
  Registers.append check0x593 check593x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1261 : Valid 25 reg logs 1187 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1187 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1261x1335 : Valid 25 reg logs 1261 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1261 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1335 : Valid 25 reg logs 1187 148 :=
  Registers.append check1187x1261 check1261x1335
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1335x1409 : Valid 25 reg logs 1335 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1335 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1409x1484 : Valid 25 reg logs 1409 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1409 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1335x1484 : Valid 25 reg logs 1335 149 :=
  Registers.append check1335x1409 check1409x1484
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1484 : Valid 25 reg logs 1187 297 :=
  Registers.append check1187x1335 check1335x1484
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1558 : Valid 25 reg logs 1484 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1484 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1558x1632 : Valid 25 reg logs 1558 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1558 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1632 : Valid 25 reg logs 1484 148 :=
  Registers.append check1484x1558 check1558x1632
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1632x1706 : Valid 25 reg logs 1632 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1632 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1706x1781 : Valid 25 reg logs 1706 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1706 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1632x1781 : Valid 25 reg logs 1632 149 :=
  Registers.append check1632x1706 check1706x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1781 : Valid 25 reg logs 1484 297 :=
  Registers.append check1484x1632 check1632x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1781 : Valid 25 reg logs 1187 594 :=
  Registers.append check1187x1484 check1484x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x1855 : Valid 25 reg logs 1781 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1781 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1855x1929 : Valid 25 reg logs 1855 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1855 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x1929 : Valid 25 reg logs 1781 148 :=
  Registers.append check1781x1855 check1855x1929
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1929x2003 : Valid 25 reg logs 1929 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 1929 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2003x2078 : Valid 25 reg logs 2003 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2003 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1929x2078 : Valid 25 reg logs 1929 149 :=
  Registers.append check1929x2003 check2003x2078
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x2078 : Valid 25 reg logs 1781 297 :=
  Registers.append check1781x1929 check1929x2078
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2152 : Valid 25 reg logs 2078 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2078 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2152x2226 : Valid 25 reg logs 2152 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2152 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2226 : Valid 25 reg logs 2078 148 :=
  Registers.append check2078x2152 check2152x2226
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2226x2300 : Valid 25 reg logs 2226 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2226 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2300x2375 : Valid 25 reg logs 2300 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2300 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2226x2375 : Valid 25 reg logs 2226 149 :=
  Registers.append check2226x2300 check2300x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2375 : Valid 25 reg logs 2078 297 :=
  Registers.append check2078x2226 check2226x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x2375 : Valid 25 reg logs 1781 594 :=
  Registers.append check1781x2078 check2078x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x2375 : Valid 25 reg logs 1187 1188 :=
  Registers.append check1187x1781 check1781x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x2375 : Valid 25 reg logs 0 2375 :=
  Registers.append check0x1187 check1187x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2449 : Valid 25 reg logs 2375 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2375 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2449x2523 : Valid 25 reg logs 2449 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2449 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2523 : Valid 25 reg logs 2375 148 :=
  Registers.append check2375x2449 check2449x2523
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2523x2597 : Valid 25 reg logs 2523 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2523 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2597x2671 : Valid 25 reg logs 2597 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2597 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2523x2671 : Valid 25 reg logs 2523 148 :=
  Registers.append check2523x2597 check2597x2671
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2671 : Valid 25 reg logs 2375 296 :=
  Registers.append check2375x2523 check2523x2671
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2745 : Valid 25 reg logs 2671 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2671 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2745x2819 : Valid 25 reg logs 2745 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2745 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2819 : Valid 25 reg logs 2671 148 :=
  Registers.append check2671x2745 check2745x2819
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2819x2893 : Valid 25 reg logs 2819 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2819 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2893x2968 : Valid 25 reg logs 2893 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2893 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2819x2968 : Valid 25 reg logs 2819 149 :=
  Registers.append check2819x2893 check2893x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2968 : Valid 25 reg logs 2671 297 :=
  Registers.append check2671x2819 check2819x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2968 : Valid 25 reg logs 2375 593 :=
  Registers.append check2375x2671 check2671x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3042 : Valid 25 reg logs 2968 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 2968 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3042x3116 : Valid 25 reg logs 3042 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3042 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3116 : Valid 25 reg logs 2968 148 :=
  Registers.append check2968x3042 check3042x3116
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3116x3190 : Valid 25 reg logs 3116 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3116 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3190x3265 : Valid 25 reg logs 3190 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3190 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3116x3265 : Valid 25 reg logs 3116 149 :=
  Registers.append check3116x3190 check3190x3265
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3265 : Valid 25 reg logs 2968 297 :=
  Registers.append check2968x3116 check3116x3265
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3339 : Valid 25 reg logs 3265 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3265 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3339x3413 : Valid 25 reg logs 3339 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3339 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3413 : Valid 25 reg logs 3265 148 :=
  Registers.append check3265x3339 check3339x3413
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3413x3487 : Valid 25 reg logs 3413 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3413 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3487x3562 : Valid 25 reg logs 3487 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3487 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3413x3562 : Valid 25 reg logs 3413 149 :=
  Registers.append check3413x3487 check3487x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3562 : Valid 25 reg logs 3265 297 :=
  Registers.append check3265x3413 check3413x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3562 : Valid 25 reg logs 2968 594 :=
  Registers.append check2968x3265 check3265x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x3562 : Valid 25 reg logs 2375 1187 :=
  Registers.append check2375x2968 check2968x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3636 : Valid 25 reg logs 3562 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3562 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3636x3710 : Valid 25 reg logs 3636 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3636 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3710 : Valid 25 reg logs 3562 148 :=
  Registers.append check3562x3636 check3636x3710
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3710x3784 : Valid 25 reg logs 3710 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3710 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3784x3859 : Valid 25 reg logs 3784 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3784 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3710x3859 : Valid 25 reg logs 3710 149 :=
  Registers.append check3710x3784 check3784x3859
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3859 : Valid 25 reg logs 3562 297 :=
  Registers.append check3562x3710 check3710x3859
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x3933 : Valid 25 reg logs 3859 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3859 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3933x4007 : Valid 25 reg logs 3933 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 3933 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x4007 : Valid 25 reg logs 3859 148 :=
  Registers.append check3859x3933 check3933x4007
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4007x4081 : Valid 25 reg logs 4007 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4007 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4081x4156 : Valid 25 reg logs 4081 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4081 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4007x4156 : Valid 25 reg logs 4007 149 :=
  Registers.append check4007x4081 check4081x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x4156 : Valid 25 reg logs 3859 297 :=
  Registers.append check3859x4007 check4007x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x4156 : Valid 25 reg logs 3562 594 :=
  Registers.append check3562x3859 check3859x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4230 : Valid 25 reg logs 4156 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4156 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4230x4304 : Valid 25 reg logs 4230 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4230 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4304 : Valid 25 reg logs 4156 148 :=
  Registers.append check4156x4230 check4230x4304
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4304x4378 : Valid 25 reg logs 4304 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4304 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4378x4453 : Valid 25 reg logs 4378 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4378 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4304x4453 : Valid 25 reg logs 4304 149 :=
  Registers.append check4304x4378 check4378x4453
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4453 : Valid 25 reg logs 4156 297 :=
  Registers.append check4156x4304 check4304x4453
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4527 : Valid 25 reg logs 4453 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4453 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4527x4601 : Valid 25 reg logs 4527 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4527 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4601 : Valid 25 reg logs 4453 148 :=
  Registers.append check4453x4527 check4527x4601
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4601x4675 : Valid 25 reg logs 4601 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4601 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4675x4750 : Valid 25 reg logs 4675 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4675 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4601x4750 : Valid 25 reg logs 4601 149 :=
  Registers.append check4601x4675 check4675x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4750 : Valid 25 reg logs 4453 297 :=
  Registers.append check4453x4601 check4601x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4750 : Valid 25 reg logs 4156 594 :=
  Registers.append check4156x4453 check4453x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x4750 : Valid 25 reg logs 3562 1188 :=
  Registers.append check3562x4156 check4156x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x4750 : Valid 25 reg logs 2375 2375 :=
  Registers.append check2375x3562 check3562x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x4750 : Valid 25 reg logs 0 4750 :=
  Registers.append check0x2375 check2375x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x4824 : Valid 25 reg logs 4750 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4750 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4824x4898 : Valid 25 reg logs 4824 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4824 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x4898 : Valid 25 reg logs 4750 148 :=
  Registers.append check4750x4824 check4824x4898
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4898x4972 : Valid 25 reg logs 4898 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4898 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4972x5046 : Valid 25 reg logs 4972 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 4972 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4898x5046 : Valid 25 reg logs 4898 148 :=
  Registers.append check4898x4972 check4972x5046
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5046 : Valid 25 reg logs 4750 296 :=
  Registers.append check4750x4898 check4898x5046
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5120 : Valid 25 reg logs 5046 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5046 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5120x5194 : Valid 25 reg logs 5120 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5120 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5194 : Valid 25 reg logs 5046 148 :=
  Registers.append check5046x5120 check5120x5194
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5194x5268 : Valid 25 reg logs 5194 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5194 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5268x5343 : Valid 25 reg logs 5268 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5268 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5194x5343 : Valid 25 reg logs 5194 149 :=
  Registers.append check5194x5268 check5268x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5343 : Valid 25 reg logs 5046 297 :=
  Registers.append check5046x5194 check5194x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5343 : Valid 25 reg logs 4750 593 :=
  Registers.append check4750x5046 check5046x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5417 : Valid 25 reg logs 5343 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5343 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5417x5491 : Valid 25 reg logs 5417 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5417 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5491 : Valid 25 reg logs 5343 148 :=
  Registers.append check5343x5417 check5417x5491
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5491x5565 : Valid 25 reg logs 5491 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5491 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5565x5640 : Valid 25 reg logs 5565 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5565 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5491x5640 : Valid 25 reg logs 5491 149 :=
  Registers.append check5491x5565 check5565x5640
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5640 : Valid 25 reg logs 5343 297 :=
  Registers.append check5343x5491 check5491x5640
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5714 : Valid 25 reg logs 5640 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5640 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5714x5788 : Valid 25 reg logs 5714 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5714 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5788 : Valid 25 reg logs 5640 148 :=
  Registers.append check5640x5714 check5714x5788
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5788x5862 : Valid 25 reg logs 5788 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5788 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5862x5937 : Valid 25 reg logs 5862 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5862 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5788x5937 : Valid 25 reg logs 5788 149 :=
  Registers.append check5788x5862 check5862x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5937 : Valid 25 reg logs 5640 297 :=
  Registers.append check5640x5788 check5788x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5937 : Valid 25 reg logs 5343 594 :=
  Registers.append check5343x5640 check5640x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5937 : Valid 25 reg logs 4750 1187 :=
  Registers.append check4750x5343 check5343x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6011 : Valid 25 reg logs 5937 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 5937 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6011x6085 : Valid 25 reg logs 6011 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6011 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6085 : Valid 25 reg logs 5937 148 :=
  Registers.append check5937x6011 check6011x6085
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6085x6159 : Valid 25 reg logs 6085 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6085 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6159x6234 : Valid 25 reg logs 6159 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6159 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6085x6234 : Valid 25 reg logs 6085 149 :=
  Registers.append check6085x6159 check6159x6234
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6234 : Valid 25 reg logs 5937 297 :=
  Registers.append check5937x6085 check6085x6234
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6308 : Valid 25 reg logs 6234 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6234 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6308x6382 : Valid 25 reg logs 6308 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6308 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6382 : Valid 25 reg logs 6234 148 :=
  Registers.append check6234x6308 check6308x6382
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6382x6456 : Valid 25 reg logs 6382 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6382 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6456x6531 : Valid 25 reg logs 6456 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6456 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6382x6531 : Valid 25 reg logs 6382 149 :=
  Registers.append check6382x6456 check6456x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6531 : Valid 25 reg logs 6234 297 :=
  Registers.append check6234x6382 check6382x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6531 : Valid 25 reg logs 5937 594 :=
  Registers.append check5937x6234 check6234x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6605 : Valid 25 reg logs 6531 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6531 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6605x6679 : Valid 25 reg logs 6605 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6605 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6679 : Valid 25 reg logs 6531 148 :=
  Registers.append check6531x6605 check6605x6679
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6679x6753 : Valid 25 reg logs 6679 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6679 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6753x6828 : Valid 25 reg logs 6753 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6753 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6679x6828 : Valid 25 reg logs 6679 149 :=
  Registers.append check6679x6753 check6753x6828
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6828 : Valid 25 reg logs 6531 297 :=
  Registers.append check6531x6679 check6679x6828
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x6902 : Valid 25 reg logs 6828 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6828 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6902x6976 : Valid 25 reg logs 6902 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6902 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x6976 : Valid 25 reg logs 6828 148 :=
  Registers.append check6828x6902 check6902x6976
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6976x7050 : Valid 25 reg logs 6976 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 6976 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7050x7125 : Valid 25 reg logs 7050 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7050 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6976x7125 : Valid 25 reg logs 6976 149 :=
  Registers.append check6976x7050 check7050x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x7125 : Valid 25 reg logs 6828 297 :=
  Registers.append check6828x6976 check6976x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x7125 : Valid 25 reg logs 6531 594 :=
  Registers.append check6531x6828 check6828x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x7125 : Valid 25 reg logs 5937 1188 :=
  Registers.append check5937x6531 check6531x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x7125 : Valid 25 reg logs 4750 2375 :=
  Registers.append check4750x5937 check5937x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7199 : Valid 25 reg logs 7125 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7125 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7199x7273 : Valid 25 reg logs 7199 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7199 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7273 : Valid 25 reg logs 7125 148 :=
  Registers.append check7125x7199 check7199x7273
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7273x7347 : Valid 25 reg logs 7273 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7273 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7347x7421 : Valid 25 reg logs 7347 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7347 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7273x7421 : Valid 25 reg logs 7273 148 :=
  Registers.append check7273x7347 check7347x7421
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7421 : Valid 25 reg logs 7125 296 :=
  Registers.append check7125x7273 check7273x7421
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7495 : Valid 25 reg logs 7421 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7421 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7495x7569 : Valid 25 reg logs 7495 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7495 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7569 : Valid 25 reg logs 7421 148 :=
  Registers.append check7421x7495 check7495x7569
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7569x7643 : Valid 25 reg logs 7569 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7569 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7643x7718 : Valid 25 reg logs 7643 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7643 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7569x7718 : Valid 25 reg logs 7569 149 :=
  Registers.append check7569x7643 check7643x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7718 : Valid 25 reg logs 7421 297 :=
  Registers.append check7421x7569 check7569x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7718 : Valid 25 reg logs 7125 593 :=
  Registers.append check7125x7421 check7421x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x7792 : Valid 25 reg logs 7718 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7718 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7792x7866 : Valid 25 reg logs 7792 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7792 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x7866 : Valid 25 reg logs 7718 148 :=
  Registers.append check7718x7792 check7792x7866
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7866x7940 : Valid 25 reg logs 7866 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7866 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7940x8015 : Valid 25 reg logs 7940 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 7940 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7866x8015 : Valid 25 reg logs 7866 149 :=
  Registers.append check7866x7940 check7940x8015
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x8015 : Valid 25 reg logs 7718 297 :=
  Registers.append check7718x7866 check7866x8015
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8089 : Valid 25 reg logs 8015 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8015 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8089x8163 : Valid 25 reg logs 8089 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8089 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8163 : Valid 25 reg logs 8015 148 :=
  Registers.append check8015x8089 check8089x8163
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8163x8237 : Valid 25 reg logs 8163 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8163 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8237x8312 : Valid 25 reg logs 8237 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8237 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8163x8312 : Valid 25 reg logs 8163 149 :=
  Registers.append check8163x8237 check8237x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8312 : Valid 25 reg logs 8015 297 :=
  Registers.append check8015x8163 check8163x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x8312 : Valid 25 reg logs 7718 594 :=
  Registers.append check7718x8015 check8015x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x8312 : Valid 25 reg logs 7125 1187 :=
  Registers.append check7125x7718 check7718x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8386 : Valid 25 reg logs 8312 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8312 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8386x8460 : Valid 25 reg logs 8386 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8386 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8460 : Valid 25 reg logs 8312 148 :=
  Registers.append check8312x8386 check8386x8460
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8460x8534 : Valid 25 reg logs 8460 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8460 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8534x8609 : Valid 25 reg logs 8534 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8534 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8460x8609 : Valid 25 reg logs 8460 149 :=
  Registers.append check8460x8534 check8534x8609
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8609 : Valid 25 reg logs 8312 297 :=
  Registers.append check8312x8460 check8460x8609
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8683 : Valid 25 reg logs 8609 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8609 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8683x8757 : Valid 25 reg logs 8683 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8683 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8757 : Valid 25 reg logs 8609 148 :=
  Registers.append check8609x8683 check8683x8757
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8757x8831 : Valid 25 reg logs 8757 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8757 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8831x8906 : Valid 25 reg logs 8831 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8831 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8757x8906 : Valid 25 reg logs 8757 149 :=
  Registers.append check8757x8831 check8831x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8906 : Valid 25 reg logs 8609 297 :=
  Registers.append check8609x8757 check8757x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8906 : Valid 25 reg logs 8312 594 :=
  Registers.append check8312x8609 check8609x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x8980 : Valid 25 reg logs 8906 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8906 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8980x9054 : Valid 25 reg logs 8980 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 8980 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9054 : Valid 25 reg logs 8906 148 :=
  Registers.append check8906x8980 check8980x9054
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9054x9128 : Valid 25 reg logs 9054 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9054 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9128x9203 : Valid 25 reg logs 9128 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9128 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9054x9203 : Valid 25 reg logs 9054 149 :=
  Registers.append check9054x9128 check9128x9203
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9203 : Valid 25 reg logs 8906 297 :=
  Registers.append check8906x9054 check9054x9203
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9277 : Valid 25 reg logs 9203 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9203 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9277x9351 : Valid 25 reg logs 9277 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9277 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9351 : Valid 25 reg logs 9203 148 :=
  Registers.append check9203x9277 check9277x9351
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9351x9425 : Valid 25 reg logs 9351 74 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9351 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9425x9500 : Valid 25 reg logs 9425 75 :=
  batch_ok (by decide +kernel : batch 25 reg logs 9425 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9351x9500 : Valid 25 reg logs 9351 149 :=
  Registers.append check9351x9425 check9425x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9500 : Valid 25 reg logs 9203 297 :=
  Registers.append check9203x9351 check9351x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9500 : Valid 25 reg logs 8906 594 :=
  Registers.append check8906x9203 check9203x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x9500 : Valid 25 reg logs 8312 1188 :=
  Registers.append check8312x8906 check8906x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x9500 : Valid 25 reg logs 7125 2375 :=
  Registers.append check7125x8312 check8312x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x9500 : Valid 25 reg logs 4750 4750 :=
  Registers.append check4750x7125 check7125x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x9500 : Valid 25 reg logs 0 9500 :=
  Registers.append check0x4750 check4750x9500

def table : Table 25 := checkedTable (by decide) reg logs (by decide +kernel) check0x9500

end PrimePowerAP.Q25Registers

namespace PrimePowerAP.ExactClassGate
open WordOps LaneTools HistBank PackedPower ScalarLayers NodeMoments ClassProduct SignedRows Mesh CellPages

def words {q : ℕ} (f : Family q) (c i : ℕ) :=
  if h : i<7 then (f.rows ⟨i,h⟩).data c else 0

def moment (q k x : ℕ) (u : Bool) :=
  sampleWord (width q) (gridDepth q) (cellCount q) (cut0 q k u) (offset q k u) x

def partWord (q : ℕ) (xs : List ℕ) (u minus : Bool) :=
  SignedRows.part minus (fun m => moment q (m.val+1) (ClassProduct.read xs m.val) (u.xor minus))

def test (q l h : ℕ) (xs : List ℕ) :=
  let n := cellCount q
  let w := 4*width q
  ClassProduct.force (ones w n * Thresholds.bias) fun b =>
  pageTest w n (l+cut w n 0 (partWord q xs false true)) (b+cut w n 0 (partWord q xs false false)) &&
  pageTest w n (b+cut w n 1 (partWord q xs true false)) (h+cut w n 1 (partWord q xs true true))

def run (q l h : ℕ) (input : ℕ→ℕ) := ClassProduct.collect input (test q l h) 7 []

private theorem part_eq {q : ℕ} (f : Family q) (c : ℕ) (u m : Bool) :
    partWord q ((List.range 7).map (words f c)) u m=SignedRows.aggregate f c u m := by
  apply congrArg (SignedRows.part m)
  funext j
  have read : ClassProduct.read ((List.range 7).map (words f c)) j.val=words f c j.val := by
    simp [ClassProduct.read,j.isLt]
  rw [read,words,dite_eq_left j.isLt]
  rfl

theorem run_eq {q : ℕ} (g : Grid q 0 (cellCount q)) (f : Family q) (c : ℕ) :
    run q g.lo g.hi (words f c)=CellPages.check g f c := by
  simp only [run,ClassProduct.collect_eq,List.append_nil,test,ClassProduct.force_eq,part_eq]
  rfl

abbrev Cache (x : ℕ) := {v : ℕ // v=Nat.mul x 1}

theorem from_cache {q : ℕ} (g : Grid q 0 (cellCount q)) (f : Family q) (c : ℕ)
    (l : Cache g.lo) (h : Cache g.hi) (certificate : {_u : PUnit // run q l.val h.val (words f c)=true}) :
    CellPages.check g f c=true := by
  have lower : l.val=g.lo := l.property.trans (Nat.mul_one _)
  have upper : h.val=g.hi := h.property.trans (Nat.mul_one _)
  have yes:=certificate.property
  rw [lower,upper,run_eq] at yes
  exact yes

theorem checked {q c : ℕ} (g : Grid q 0 (cellCount q)) (f : Family q) {l h : ℕ}
    (hl : l=g.lo) (hh : h=g.hi) {input : ℕ→ℕ} (hin : ∀ i<7,input i=words f c i)
    (ok : run q l h input=true) : CellPages.check g f c=true := by
  have same : (List.range 7).map input=(List.range 7).map (words f c) :=
    List.map_congr_left (fun _ hi=>hin _ (List.mem_range.mp hi))
  rw [←run_eq,←hl,←hh]
  simpa only [run,ClassProduct.collect_eq,same] using ok

end PrimePowerAP.ExactClassGate

namespace PrimePowerAP.JointMoments
open Packing WordOps LaneTools MomentWords NodeMoments PackedPower ClassProduct Mesh

def statsStep (w len x mod1 : ℕ) {α : Type} (next : ℕ→ℕ→α) : ℕ→ℕ→ℕ→α
  | 0,t,s => next t s
  | r+1,t,s =>
    force (Nat.mod (stripe w len r x) (mod1*mod1)) fun z =>
    force (Nat.mod z mod1) fun hits =>
    statsStep w len x mod1 next r (t+hits) (s+r*hits+4*(z/mod1))

def withStats (w n x : ℕ) {α : Type} (next : ℕ→ℕ→α) :=
  force (ScalarLayers.trim w n x) fun z => statsStep w ((n+3)/4) z ((1 <<< (4*w))-1) next 4 0 0

def suffix (w offset x : ℕ) : ℕ→ℕ
  | 0 => 0
  | j+1 => suffix w offset x j+(offset+j)*cut w 1 j x

def atHead (w d n start offset x head one : ℕ) :=
  one*head+((prefixW (4*w) n (deltaWord w d n start offset x)) <<< (4*w))

def pair (q k x : ℕ) {α : Type} (next : ℕ→ℕ→α) :=
  let w:=width q
  let n:=cellCount q
  let lo:=cut0 q k false
  let off:=offset q k false
  withStats w lo x fun t s =>
  force (cut w k lo x) fun extra =>
  force (ones (4*w) (n+1)) fun one =>
  force (atHead w (gridDepth q) n lo off x (off*t+s) one) fun l =>
  force (atHead w (gridDepth q) n (cut0 q k true) (offset q k true) x
    ((offset q k true)*t+s+suffix w (offset q k true+lo) extra k) one) (next l)

end PrimePowerAP.JointMoments

namespace PrimePowerAP.JointMoments
open Finset Packing WordOps LaneTools MomentWords NodeMoments PackedPower ClassProduct ScalarLayers Mesh

def rowStats (w m x r : ℕ) := stats (4*w) (stripe w m r x)
def hits (w m x i : ℕ) := ∑ r ∈ range i,(rowStats w m x r).1
def weights (w m x i : ℕ) := ∑ r ∈ range i,(r*(rowStats w m x r).1+4*(rowStats w m x r).2)

theorem statsStep_eq {α : Type} (w m x : ℕ) (next : ℕ→ℕ→α) (i t s : ℕ) :
    statsStep w m x ((1 <<< (4*w))-1) next i t s=next (t+hits w m x i) (s+weights w m x i) := by
  induction i generalizing t s with
  | zero => simp [statsStep,hits,weights]
  | succ i ih =>
    rw [statsStep,ClassProduct.force_eq,ClassProduct.force_eq,ih]
    simp only [hits,weights,sum_range_succ,rowStats,stats]
    congr 1 <;> omega

theorem withStats_eq {α : Type} (w n x : ℕ) (next : ℕ→ℕ→α) :
    withStats w n x next=next (hits w ((n+3)/4) (trim w n x) 4) (weights w ((n+3)/4) (trim w n x) 4) := by
  rw [withStats,ClassProduct.force_eq,statsStep_eq,Nat.zero_add,Nat.zero_add]

theorem low_eq (w n offset x : ℕ) : lowMoment w n offset x=
    offset*(hits w ((n+3)/4) (trim w n x) 4)+weights w ((n+3)/4) (trim w n x) 4 := by
  simp only [lowMoment,hits,weights,rowStats,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

theorem hits_eq {w n len : ℕ} (hw : 24≤w) (up : w≤26) (hn : n≤len) (short : len≤2^24)
    (f : ℕ→ℕ) (fit : Fits w len f) :
    hits w ((n+3)/4) (trim w n (packed w len f)) 4=∑ i ∈ range n,f i := by
  have a:=lowMoment_eq hw up hn short 0 f fit
  have b:=lowMoment_eq hw up hn short 1 f fit
  rw [low_eq] at a b
  simp only [zero_mul,zero_add,moment] at a
  simp only [one_mul,moment,add_mul,sum_add_distrib] at b
  omega

theorem suffix_eq {w k : ℕ} (p : ℕ→ℕ) (fit : Fits w k p) (off v : ℕ) (hv : v≤k) :
    suffix w off (packed w k p) v=∑ i ∈ range v,(off+i)*p i := by
  induction v with
  | zero => simp [suffix]
  | succ v ih =>
    rw [suffix,ih (by omega),cut_eq p fit (by omega : v+1≤k),sum_range_succ]
    simp [packed,word]

theorem pair_eq {q k c : ℕ} (hm : HistBank.Good q) (hk : k≤7) (hc : c<Cyclic.size q)
    (rows : Rows q k) (sc : Scalar q k) {α : Type} (next : ℕ→ℕ→α) :
    pair q k (rows.data c) next=next (momentWord rows c false) (momentWord rows c true) := by
  obtain ⟨wl,wu,_,cap,lim,_,big⟩:=dimensions hm hk false
  obtain ⟨_,_,_,_,limU,_,_⟩:=dimensions hm hk true
  let f := (CP q k c).coeff
  let w:=width q
  let n:=cut0 q k false
  let len:=span q k
  let off:=offset q k false
  let x:=rows.data c
  have fit : Fits w len f := fun i hi=>(class_le_scalar hm hc k i).trans_lt (sc.fits i hi)
  have pack : x=packed w len f := lanes hm rows sc hc
  have upper : n+k=cut0 q k true := by
    change startBin q+1-(k*baseBin q+k)+k=startBin q+1-(k*baseBin q+0)
    omega
  have hp : n+k≤len := by rw [upper];exact (Nat.le_add_right _ _).trans limU
  have caplow : n≤len := (Nat.le_add_right _ _).trans hp
  let C:=hits w ((n+3)/4) (trim w n x) 4
  let M:=weights w ((n+3)/4) (trim w n x) 4
  have eqC : C=∑ i ∈ range n,f i := by
    dsimp only [C];rw [pack];exact hits_eq wl wu caplow cap f fit
  have eqM : M=∑ i ∈ range n,i*f i := by
    have a:=lowMoment_eq wl wu caplow cap 0 f fit
    rw [←pack,low_eq] at a
    simpa only [zero_mul,Nat.zero_add,moment] using a
  have eqL : off*C+M=lowMoment w n off x := (low_eq ..).symm
  let offU:=offset q k true
  have eqU : offU*C+M+suffix w (offU+n) (cut w k n x) k=lowMoment w (cut0 q k true) offU x := by
    rw [eqC,eqM,pack,cut_eq f fit hp,suffix_eq _ (fun j hj=>fit _ (by omega)) _ _ (le_refl _),←upper]
    rw [lowMoment_eq wl wu hp cap offU f fit,moment,sum_range_add,mul_sum,←sum_add_distrib]
    congr 1
    · exact sum_congr rfl (fun i _=>by ring)
    · exact sum_congr rfl (fun i _=>by ring)
  unfold pair
  rw [withStats_eq,ClassProduct.force_eq,ClassProduct.force_eq,ClassProduct.force_eq,ClassProduct.force_eq]
  change next (atHead w (gridDepth q) (cellCount q) n off x (off*C+M) _)
    (atHead w (gridDepth q) (cellCount q) (cut0 q k true) offU x
      (offU*C+M+suffix w (offU+n) (cut w k n x) k) _)=_
  rw [eqL,eqU]
  rfl

end PrimePowerAP.JointMoments

namespace PrimePowerAP.JointClassGate
open WordOps LaneTools HistBank PackedPower ScalarLayers NodeMoments ClassProduct SignedRows Mesh CellPages

def consume (q : ℕ) (input : ℕ→ℕ) (next : List ℕ→List ℕ→Bool) : ℕ→List ℕ→List ℕ→Bool
  | 0,ls,us => next ls us
  | j+1,ls,us => ClassProduct.force (input j) fun x =>
    JointMoments.pair q (j+1) x fun l u => consume q input next j (l::ls) (u::us)

def value (ls us : List ℕ) (upper minus : Bool) :=
  part minus (fun m=>ClassProduct.read (if upper.xor minus then us else ls) m.val)

def test (q l h : ℕ) (ls us : List ℕ) :=
  let n:=cellCount q
  let w:=4*width q
  ClassProduct.force (ones w n*Thresholds.bias) fun b=>
  pageTest w n (l+cut w n 0 (value ls us false true)) (b+cut w n 0 (value ls us false false)) &&
  pageTest w n (b+cut w n 1 (value ls us true false)) (h+cut w n 1 (value ls us true true))

def run (q l h : ℕ) (input : ℕ→ℕ) := consume q input (test q l h) 7 [] []

def bound {q : ℕ} (f : Family q) (c : ℕ) (u : Bool) (i : ℕ) :=
  if hi : i<7 then momentWord (f.rows ⟨i,hi⟩) c u else 0

theorem consume_eq {q c : ℕ} (hm : Good q) (hc : c<Cyclic.size q) (f : Family q)
    (next : List ℕ→List ℕ→Bool) (j : ℕ) (hj : j≤7) (ls us : List ℕ) :
    consume q (ExactClassGate.words f c) next j ls us =
      next ((List.range j).map (bound f c false)++ls) ((List.range j).map (bound f c true)++us) := by
  induction j generalizing ls us with
  | zero => rfl
  | succ j ih =>
    have hi : j<7 := by omega
    rw [consume,ClassProduct.force_eq,ExactClassGate.words,dite_eq_left hi]
    rw [JointMoments.pair_eq hm hj hc (f.rows ⟨j,hi⟩) (f.scalar ⟨j,hi⟩),ih (by omega)]
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
      List.nil_append,bound,dite_eq_left hi]

theorem value_eq {q : ℕ} (f : Family q) (c : ℕ) (u neg : Bool) :
    value ((List.range 7).map (bound f c false)) ((List.range 7).map (bound f c true)) u neg =
      SignedRows.aggregate f c u neg := by
  apply congrArg (SignedRows.part neg)
  funext j
  have get (b : Bool) : ClassProduct.read ((List.range 7).map (bound f c b)) j.val=bound f c b j.val := by
    simp [ClassProduct.read,j.isLt]
  cases e : u.xor neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,get,bound,dite_eq_left j.isLt]

theorem run_eq {q : ℕ} (hm : Good q) (g : Grid q 0 (cellCount q)) (f : Family q) (c : ℕ) (hc : c<Cyclic.size q) :
    run q g.lo g.hi (ExactClassGate.words f c)=CellPages.check g f c := by
  simp only [run,consume_eq hm hc f _ _ (le_refl 7),List.append_nil,test,ClassProduct.force_eq,value_eq]
  rfl

theorem from_cache {q : ℕ} (hm : Good q) (g : Grid q 0 (cellCount q)) (f : Family q) (c : ℕ) (hc : c<Cyclic.size q)
    (l : ExactClassGate.Cache g.lo) (h : ExactClassGate.Cache g.hi)
    (certificate : {_u : PUnit // run q l.val h.val (ExactClassGate.words f c)=true}) : CellPages.check g f c=true := by
  have lower : l.val=g.lo := l.property.trans (Nat.mul_one _)
  have upper : h.val=g.hi := h.property.trans (Nat.mul_one _)
  have yes:=certificate.property
  rw [lower,upper,run_eq hm _ _ _ hc] at yes
  exact yes

end PrimePowerAP.JointClassGate
