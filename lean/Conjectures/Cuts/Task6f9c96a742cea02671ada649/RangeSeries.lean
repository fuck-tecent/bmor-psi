import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeProducts
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeEstimates
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank Task0ad539d6 NodeBoxes, @albertlong007 and the Astra pilot.
Codex, 2026-12-12. Modified to prove the signed weighted sums for nonintegral rates with scale 420. -/

namespace Astra.Law
open PrimePowerAP PrimePowerAP.BinTransfer Finset Goldbach.PrimePilot Goldbach.PrimePilot.Group
open Goldbach.PrimePilot.Stride Goldbach.PrimePilot.Stride.ShortMass

noncomputable def rate (p : Spec) (ok : Sound p) : {r : ℝ // 0 < r} :=
  ⟨4194304 / (p.d:ℝ),div_pos (by norm_num) (by exact_mod_cast ok.dp)⟩

theorem log_key (p : Spec) (ok : Sound p) {n : ℕ} (hn : 1 ≤ n) :
    binOf p n=Stride.Bins.logBin (rate p ok) n := by
  exact GridGuard.log_stride _ _ ok.dp hn

theorem good_keys (p : Spec) (ok : Sound p) :
    Stride.Bins.binGood (rate p ok) 1000000000 (binOf p) := by
  intro a
  rw [log_key p ok (AtomTuples.value_pos a)]
  exact Stride.Bins.logBin_good _ _ a

def side (upper : Bool) (m : ℕ) := upper == decide (m % 2=0)
def gain (m : ℕ) : ℤ := if m % 2=0 then (420/(m+1):ℕ) else -((420/(m+1):ℕ):ℤ)
def plus (advance : Bool) (k : ℕ) := if advance then k else 0
def lag (advance : Bool) (k : ℕ) := if advance then 0 else k

noncomputable def shortTerm (p : Spec) (a k j : ℕ) (adv : Bool) :=
  ∑ i ∈ range (j+1-lag adv k),
    (i+plus adv k)*BinTransfer.count p.q 1000000000 (binOf p) k a i

noncomputable def signed (p : Spec) (a j : ℕ) (upper : Bool) : ℤ :=
  ∑ m ∈ range 7, gain m * (shortTerm p a (m+1) j (side upper m):ℤ)

theorem natural_terms (p : Spec) (a k j : ℕ) (R : {r : ℝ // 0 < r}) :
    (shortTerm p a k j false:ℝ) = R.val * lo R p.q 1000000000 (binOf p) k a j ∧
    (shortTerm p a k j true:ℝ) = R.val * hi R p.q 1000000000 (binOf p) k a j := by
  have sub : (range (j+1)).filter (fun i => i+k≤j) = range (j+1-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hr := R.property
  constructor
  · simp only [shortTerm,lag,plus,Bool.false_eq_true,ite_false,Nat.add_zero,lo,sub,
      Stride.Bins.lowWeight,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp
  · simp only [shortTerm,lag,plus,ite_true,Nat.sub_zero,hi,Stride.Bins.highWeight,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_add,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp

theorem coefficient_side {l u : ℝ} {t : Bool→ℕ} {R : ℝ}
    (a : (t false:ℝ) = R*l) (b : (t true:ℝ) = R*u) {m : ℕ} (hm : m<7) (upper : Bool) :
    (gain m:ℝ)*(t (side upper m) : ℝ) =
      420*R*(shortWeight m*(if upper=decide (0 ≤ shortWeight m) then u else l)) := by
  cases upper <;> interval_cases m <;>
    norm_num [gain,side,shortWeight,a,b] <;> ring

theorem signed_eq (p : Spec) (a j : ℕ) (R : {r : ℝ // 0<r}) (upper : Bool) :
    (signed p a j upper:ℝ) =
    420*R.val*Stride.ShortMass.bound R upper p.q 1000000000 (binOf p) a j := by
  simp only [signed,Stride.ShortMass.bound,LogShort.terms,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,mul_sum]
  apply sum_congr rfl
  intro m hm
  exact coefficient_side (t:=shortTerm p a (m+1) j)
    (natural_terms p a (m+1) j R).1 (natural_terms p a (m+1) j R).2 (mem_range.mp hm) upper

theorem term_shifted {p : Spec} {g : ResidueTable p.q} (ok : Aligned p g) (c k j : ℕ) (adv : Bool) :
    shortTerm p (g.residue c) k j adv =
    momentSum (k*p.base+plus adv k) (series p g k c) (j+1-lag adv k-k*p.base) :=
  initial_sum ok k c _ _

end Astra.Law
end

section
/- Apache License 2.0. Based on the endpoint Abel sum of @albertlong007 and the Astra grid.
Codex, 2026-12-12. Modified to derive both exact integer lines from the real Chebyshev mass with no high interval hypothesis. -/

namespace Astra.Distance
open Finset PrimePowerAP Goldbach.PrimePilot Goldbach.PrimePilot.Bucket Astra.Law
open Goldbach.PrimePilot.Affine

noncomputable def approx (p : Spec) (ok : Sound p) (a j : ℕ) (upper : Bool) :=
  Stride.ShortMass.bound (rate p ok) upper p.q 1000000000 (binOf p) a j

theorem real_amount (p : Spec) (ok : Sound p) (a j : ℕ) (u : Bool) :
    (signed p a j u:ℝ)*p.d=420*R*approx p ok a j u := by
  have dp : (0:ℝ)<p.d := by exact_mod_cast ok.dp
  rw [signed_eq p a j (rate p ok),approx]
  unfold rate
  norm_num [R]
  field_simp
  ring

theorem coarse_log (p : Spec) (ok : Sound p) {x : ℕ} (xp : 0<x) :
    (binOf p x:ℝ)*p.d ≤ (R:ℝ)*Real.log x ∧
      (R:ℝ)*Real.log x ≤ ((binOf p x:ℝ)+1)*p.d := by
  have dp : (0:ℝ)<p.d := by exact_mod_cast ok.dp
  have v := Stride.Bins.logBin_bounds (rate p ok) xp
  rw [←log_key p ok xp] at v
  change (binOf p x:ℝ)/(4194304/p.d) ≤ Real.log x ∧ Real.log x < ((binOf p x:ℝ)+1)/(4194304/p.d) at v
  rw [div_div_eq_mul_div,div_div_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<4194304),
    lt_div_iff₀ (by norm_num : (0:ℝ)<4194304)] at v
  norm_num [R]
  exact ⟨by linarith only [v.1],by linarith only [v.2]⟩

variable {p : Spec} [NeZero p.q] {a x : ℕ} {f : ℕ→ℕ→ℕ} {ρ : ℚ} {E : ℕ}

theorem analytic (ok : Sound p) (ha : a<p.q) (hc : a.Coprime p.q)
    (xl : 10^11 < x) (xu : x ≤ 10^12)
    (rank : Rank.RankCorrect p.q LogShort.wheel f)
    (den : Density.ErrorBound p.q LogShort.wheel (ρ:ℝ) (E:ℝ)) :
    let main := (ρ:ℝ)*slope p.q 1000000000 x * x * (Real.log x-1) +
      intercept p.q a 1000000000 x f ρ
    let err := tax E (divisors p.q 1000000000 x).card
    approx p ok a (binOf p x) false + main - err ≤ Abel.psi p.q a x ∧
      Abel.psi p.q a x ≤ approx p ok a (binOf p x) true + main + err + 364 := by
  dsimp only
  have xp : 0<x := by omega
  have lb := Stride.Bins.logBin_bounds (rate p ok) xp
  rw [←log_key p ok xp] at lb
  have short := Abel.psi_from_budget (NeZero.pos _) ha hc den (Nat.cast_nonneg E) xp xu
    (Abel.logBudget155 xp xu) (good_keys _ ok) lb.1 lb.2
  rw [show (10:ℕ)^9=1000000000 by decide] at short
  have err := center_bound (B:=1000000000) ha hc xp rank den
  rw [model_eq] at err
  have upper := GridGuard.endpoint_log (by exact_mod_cast xp : 0 < (x:ℝ)) (by exact_mod_cast xu)
  have t := mul_le_mul_of_nonneg_left upper (show 0 ≤ ((divisors p.q 1000000000 x).card:ℝ)*E by positivity)
  have cash := tax_real E (divisors p.q 1000000000 x).card
  rw [abs_le] at err
  unfold approx
  constructor
  · linarith only [short.1,err.1,t,cash]
  · linarith only [short.2,err.2,t,cash,upper]

def rise (h d j : ℕ) (s : ℤ) :=
  (h:ℤ)*420*s*((j:ℤ)*d-R)-D

def floorLine (h d E j x : ℕ) (v : Amount) (l : ℤ) :=
  (h:ℤ)*P*d*l + rise h d j v.sl * x + (D:ℤ)*h*(v.cl-tax E v.card)

def ceilLine (h d E j x : ℕ) (v : Amount) (u : ℤ) :=
  (h:ℤ)*P*d*u + rise h d (j+1) v.su * x + (D:ℤ)*h*(v.cu+tax E v.card+364)

theorem bind_scaled {h d E j x : ℕ} {v : Amount} {t ψ l u f c : ℝ} {L U : ℤ}
    (hp : 0<h) (slp : 0≤v.sl) (sup : 0≤v.su) (nz : R≤j*d)
    (lb : (j:ℝ)*d ≤ R*t) (ub : R*t≤ ((j:ℝ)+1)*d)
    (sl : (v.sl:ℝ)≤ P*f) (su : P*f ≤ (v.su:ℝ))
    (ml : (v.cl:ℝ)≤ c) (mu : c≤ (v.cu:ℝ))
    (left : l + (f*x*(t-1)+c) - tax E v.card ≤ ψ)
    (right : ψ≤u+(f*x*(t-1)+c)+tax E v.card+364)
    (vl : (L:ℝ)*d=420*R*l) (vu : (U:ℝ)*d=420*R*u) :
    (floorLine h d E j x v L:ℝ) ≤ (D:ℝ)*h*ψ-D*(x:ℝ) ∧
      (D:ℝ)*h*ψ-D*(x:ℝ) ≤ (ceilLine h d E j x v U:ℝ) := by
  rw [←add_assoc] at left right
  have out := compare_scaled (j:=(j:ℝ)) (x:=(x:ℝ)) (d:=(d:ℝ)) (h:=(h:ℝ))
    (f:=f) (c:=c) (ψ:=ψ) (e:=(tax E v.card:ℝ)) (lo:=l) (hi:=u) (t:=t)
    (a:=(v.sl:ℝ)) (b:=(v.su:ℝ)) (cl:=(v.cl:ℝ)) (cu:=(v.cu:ℝ)) (l:=(L:ℝ)) (u:=(U:ℝ))
    (by exact_mod_cast hp) (Nat.cast_nonneg x) (by exact_mod_cast slp) (by exact_mod_cast sup)
    (by exact_mod_cast nz) lb ub sl su ml mu left right vl vu
  unfold floorLine ceilLine rise
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact out

set_option maxHeartbeats 500000 in
theorem scaled {j : ℕ} {v : Amount} (ok : Sound p) (ha : a<p.q) (hc : a.Coprime p.q)
    (xl : 10^11<x) (xu : x≤10^12) (sel : j=binOf p x)
    (rank : Rank.RankCorrect p.q LogShort.wheel f)
    (den : Density.ErrorBound p.q LogShort.wheel (ρ:ℝ) (E:ℝ))
    (look : v=tabulate p.q a P f ρ (x/1000000000))
    (nz : R≤j*p.d) (slp : 0≤v.sl) (sup : 0≤v.su) :
    let h := p.q-1
    let val := (D:ℝ)*h*Abel.psi p.q a x-D*(x:ℝ)
    ((floorLine h p.d E j x v (signed p a j false)):ℝ) ≤ val ∧
      val ≤ ((ceilLine h p.d E j x v (signed p a j true)):ℝ) := by
  subst j
  have xp : 0<x := by omega
  have actual := analytic ok ha hc xl xu rank den
  have cc := ledger_bounds p.q a P x f ρ xu
  dsimp only at cc actual
  rw [← look] at cc
  rw [← cc.2.2.2.2] at actual
  obtain ⟨l,r⟩ := coarse_log p ok xp
  exact bind_scaled (x:=x) (v:=v) (h:=p.q-1) (j:=binOf p x) (d:=p.d) (E:=E)
    (ψ:=Abel.psi p.q a x) (t:=Real.log x) (f:=(ρ:ℝ)*slope p.q 1000000000 x)
    (c:=intercept p.q a 1000000000 x f ρ)
    (l:=approx p ok a (binOf p x) false) (u:=approx p ok a (binOf p x) true)
    (L:=signed p a (binOf p x) false) (U:=signed p a (binOf p x) true)
    (Nat.sub_pos_of_lt ok.qp) slp sup nz l r
    (by rw [←mul_assoc]; exact cc.1)
    (by rw [←mul_assoc];exact cc.2.1) cc.2.2.1 cc.2.2.2.1 actual.1 actual.2
    (real_amount p ok a _ false) (real_amount p ok a _ true)
end Astra.Distance
end

section
/- Apache License 2.0. Based on the Astra affine grid and @wanyank packed word identities.
Codex, 2026-12-12. Modified to verify both signs on complete pages with scalar tests across ledger cuts. -/

namespace Astra.Meter
open Goldbach.PrimePilot.Bucket Astra.Distance
abbrev bits : ℕ := 80
abbrev bot : ℕ := 100000000001
abbrev top : ℕ := 1000000000000

structure Row where
  h : ℕ
  d : ℕ
  err : ℕ
  fee : ℕ → Amount
  x : ℕ → ℕ

structure Score where
  l : ℤ
  u : ℤ
  deriving DecidableEq

structure Out where
  more : ℤ
  pos : ℕ
  neg : ℕ

def cost (w x : ℕ) : ℕ :=
  let den := mask bits
  keep (Nat.mod x (den*den)) fun y => y/den+w*(Nat.mod y den)

def isAhead (side : Bool) (k : ℕ) := side == (Nat.mod k 2 == 1)
def weight (ahead : Bool) (j k : ℕ) := if ahead then j+k else j-k

def account (z : Out) (word k j n : ℕ) (advance : Bool) : Out :=
  let unit := 420/k
  let start := weight advance j k
  let t : ℤ := ↑(unit*cost start word)
  if advance then ⟨z.more-t,z.pos,z.neg+word*(unit*(start+n-1))⟩
  else ⟨z.more+t,z.pos+word*(unit*start),z.neg⟩

def calculate (data : ℕ→ℕ) (side : Bool) (j start n : ℕ) : ℕ→Out
  | 0 => ⟨0,0,0⟩
  | k+1 =>
    let moving := isAhead side (k+1)
    let shift := if moving then k+1 else 0
    keep (cut bits n (start+shift) (data (k+1))) fun u =>
      account (calculate data side j start n k) u (k+1) j n moving

def advance (n v : ℕ) :=
  ((Nat.mod v (mask bits) <<< (bits*n))-v)/(mask bits)

def tags (n : ℕ) (a b : ℤ) (v : Out) : Bool :=
  keep (ones bits n) fun m =>
  keep (advance n m-m) fun ramp =>
  keep (m <<< (bits-1)) fun guard =>
  keep (m*a.toNat + ramp*b.toNat + advance n v.pos) fun lhs =>
  keep (m*(-a).toNat + ramp*(-b).toNat + advance n v.neg) fun rhs =>
    decide (|a| ≤ (2:ℤ)^74 ∧ |b| ≤ (2:ℤ)^64) &&
    (Nat.land (guard+lhs-rhs) guard == guard)

def eligible (r : Row) (j : ℕ) (v : Amount) : Prop :=
  0≤v.sl ∧ 0≤v.su ∧ 0≤rise r.h r.d j v.sl ∧ 0≤rise r.h r.d (j+1) v.su

def safeFlags (r : Row) (j : ℕ) (v : Amount) :=
  decide (0≤v.sl ∧ 0≤v.su ∧ 0≤rise r.h r.d j v.sl ∧ 0≤rise r.h r.d (j+1) v.su)

def cl (r : Row) (v : Amount) (x : ℕ) : ℤ :=
  D*(r.h:ℤ)*(v.cl-tax r.err v.card+4*(Nat.sqrt x:ℤ))
def cu (r : Row) (v : Amount) (x : ℕ) : ℤ :=
  D*(r.h:ℤ)*(4*(Nat.sqrt x:ℤ)-v.cu-tax r.err v.card-364)
def divs (r : Row) : ℤ := (r.h:ℤ)*P*r.d
def stepLow (d x : ℕ) := ((x-1)*d)/R
def stepHigh (d z : ℕ) := ((z+1)*d+R-1)/R

def lower (r : Row) (v : Amount) (j n x y z : ℕ) (seed : ℤ) (out : Out) :=
  let m := rise r.h r.d j v.sl
  let delta := (r.h:ℤ)*420*v.sl*r.d
  tags n ((m*x+cl r v x)/divs r + seed)
    ((m*stepLow r.d x+delta*x)/divs r) out

def upper (r : Row) (v : Amount) (j n x y z : ℕ) (seed : ℤ) (out : Out) :=
  let m := rise r.h r.d (j+1) v.su
  let delta := (r.h:ℤ)*420*v.su*r.d
  let du : ℤ := stepHigh r.d z
  tags n ((cu r v x-m*y)/divs r + seed)
    ((-m*du-delta*(y+du*(n-1:ℤ)))/divs r) out

def bulk (r : Row) (j n x y z : ℕ) (seed : Score) (low high : Out) :=
  let f := r.fee (x/1000000000)
  decide (bot≤x ∧ z≤top ∧ f.card=(r.fee (z/1000000000)).card) &&
  safeFlags r j f && lower r f j n x y z seed.l low && upper r f j n x y z seed.u high

def exactAt (r : Row) (j x y : ℕ) (endv : Score) :=
  let f := r.fee (x/1000000000)
  decide (x≤y ∧ x/1000000000=y/1000000000) &&
  safeFlags r j f &&
  decide (0 ≤ divs r*endv.l + rise r.h r.d j f.sl*x + cl r f x ∧
          0 ≤ divs r*endv.u - rise r.h r.d (j+1) f.su*y + cu r f x)

def individual (r : Row) (j a b : ℕ) (endv : Score) :=
  let x := max bot a
  let y := min top b
  let splitAt := (x/1000000000+1)*1000000000
  if splitAt≤y then exactAt r j x (splitAt-1) endv && exactAt r j splitAt y endv
  else exactAt r j x y endv

def boundaryAt (r : Row) (j n : ℕ) (seed : Score) (lo hi : Out) :=
  let x := r.x (r.d*j)+1
  let y := r.x (r.d*(j+1))
  let z := r.x (r.d*(j+n))
  if n=1 then individual r j x y ⟨seed.l+lo.more,seed.u+hi.more⟩
  else bulk r j n x y z seed lo hi

def check (r : Row) (data : ℕ→ℕ) (J K : ℕ) (finish : Score) :
    ℕ → ℕ → ℕ → Score → Bool
  | 0,_,offset,seed => decide (offset=K ∧ seed=finish)
  | i+1,path,offset,seed =>
    let n := take 12 path
    let j := J+offset
    if 0<n ∧ n≤2048 ∧ offset+n≤K then
      let lo := calculate data false j offset n 7
      let hi := calculate data true j offset n 7
      if boundaryAt r j n seed lo hi then
        check r data J K finish i (Nat.shiftRight path 12) (offset+n) ⟨seed.l+lo.more,seed.u+hi.more⟩
      else false
    else false

def block (p : ℕ→Pulse) (c j n k : ℕ) := (p k).read c (j-k) (n+k)

def inspect (r : Row) (p : ℕ→Pulse) (c j n depth path : ℕ) (seed finish : Score) : Bool :=
  check r (block p c j n) j n finish depth path 0 seed

def opening (side : Bool) (p : ℕ→Pulse) (c j : ℕ) (k : ℕ) : ℤ :=
  let i := k+1
  let onset := p i
  let h := (420/i : ℕ)
  if isAhead side i then
    -((h:ℤ)*(onset.integral c+i*onset.previous c+cost j (onset.read c (j-i) i):ℕ))
  else (h:ℤ)*onset.integral c

def begins (p : ℕ→Pulse) (c j : ℕ) : Score :=
  ⟨∑ k ∈ Finset.range 7, opening false p c j k,∑ k ∈ Finset.range 7, opening true p c j k⟩

noncomputable def boundary (j : ℕ) :=
  atW 40 (Nat.mod j 65536) (Store.bankLarge.get (j/65536))

end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra and the @wanyank logarithmic grid.
Codex, 2026-12-12. Modified to prove the exact range of each physical line and equality of adjacent fee tables. -/

namespace Astra.Meter
open PrimePowerAP TileEdges BinTransfer Astra.Law Astra.Distance
open Goldbach.PrimePilot Goldbach.PrimePilot.Bucket

theorem slice_mod (v s n w : ℕ) (lt : s+w≤n) :
    ((v % 2^n)/2^s) % 2^w = (v/2^s) % 2^w := by
  have dv : 2^s*2^w ∣ (2:ℕ)^n := by rw [← pow_add]; exact pow_dvd_pow _ lt
  have h := Nat.mod_add_div v (2^n)
  obtain ⟨d,hd⟩ := dv
  conv_rhs => rw [←h]
  rw [hd,Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [Nat.mul_assoc (2^w) d (v / _),Nat.add_mul_mod_self_left]

theorem boundary_eq {j : ℕ} (lo : 106233856 ≤ j) (hi : j<115933184) :
    boundary j=tick j := by
  let i := j/65536
  have low : 1621 ≤ i := by unfold i;omega
  have top : i<1769 := by unfold i;omega
  obtain ⟨a,b⟩ := view Store.bankLarge (by decide) (by rw [pins40];decide)
    (by decide) _ low top
  have h := get_eq _ b (show j % 65536<65536 from Nat.mod_lt _ (by decide))
  rw [←a] at h
  have who : 65536*i+j % 65536=j := Nat.div_add_mod _ _
  rw [who] at h
  unfold boundary
  let v := Store.bankLarge.get i
  change atW 40 (j % 65536) v=_
  have same : atW 40 (j % 65536) (take (40*65536) v)=atW 40 (j % 65536) v := by
    have lim : 40*(j % 65536)+40 ≤ 40*65536 := by omega
    have equals (x : ℕ) : atW 40 (j % 65536) x = (x / 2^(40*(j % 65536))) % 2^40 := by
      rw [atW,low_eq]
      exact congrArg (fun i => i % 2^40) (Nat.shiftRight_eq_div_pow _ _)
    rw [equals,equals,low_eq]
    generalize 40*(j % 65536)=s at *
    change ((v % 2^(40*65536))/2^s) % 2^40 = _
    exact slice_mod _ _ _ _ lim
  exact same.symm.trans h

theorem tick_bounds (j : ℕ) :
    (tick j:ℝ)<Real.exp ((j:ℝ)/R) ∧ Real.exp ((j:ℝ)/R)≤tick j+1 := by
  have b : tick j+1=ideal fine j := Nat.sub_add_cancel (tick_large j)
  have e : (tick j:ℝ)+1=ideal fine j := by exact_mod_cast b
  have u : Real.exp ((j:ℝ)/R) ≤ ideal fine j := Nat.le_ceil _
  have l : (ideal fine j:ℝ)<Real.exp ((j:ℝ)/R)+1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  constructor <;> linarith only [u,e,l]

theorem forward {d j : ℕ} (i : ℕ) :
    (tick (d*j)+1)+stepLow d (tick (d*j)+1)*i ≤ tick (d*(j+i))+1 := by
  let x := tick (d*j)
  let delta := stepLow d (x+1)
  have lo : (x:ℝ)<Real.exp (((d*j:ℕ):ℝ)/R) := (tick_bounds _).1
  have dR : (0:ℝ)<R := by norm_num [R]
  have dl : delta * R ≤ x*d := by
    simp only [delta,stepLow,Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  have cast : (delta:ℝ) ≤ x*(d:ℝ)/R :=
    (le_div_iff₀ dR).mpr (by exact_mod_cast dl)
  let v := ((d*i:ℕ):ℝ)/R
  have pv : 0≤v := by unfold v; positivity
  have h : (x:ℝ) + delta*i < Real.exp (((d*(j+i):ℕ):ℝ)/R) := by
    rw [Nat.mul_add,Nat.cast_add,add_div,Real.exp_add]
    calc
      _ ≤ x*(v+1) := by
        have q := mul_le_mul_of_nonneg_right cast (Nat.cast_nonneg (α:=ℝ) i)
        unfold v
        rw [Nat.cast_mul]
        linarith only [q]
      _ < _ := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg lo (Real.add_one_le_exp v)
        (by linarith only [pv]) (Real.exp_pos _).le
  have u := (tick_bounds (d*(j+i))).2
  have t : x+delta*i < tick (d*(j+i))+1 := by exact_mod_cast (h.trans_le u)
  change x+1+delta*i≤_
  omega

theorem backward {d j n i : ℕ} (lt : i<n) :
    tick (d*(j+i+1)) ≤ tick (d*(j+1))+stepHigh d (tick (d*(j+n)))*i := by
  let y := tick (d*(j+1))
  let z := tick (d*(j+n))
  let a := tick (d*(j+i+1))
  let delta := stepHigh d z
  have u : Real.exp (((d*(j+1):ℕ):ℝ)/R)≤y+1 := (tick_bounds _).2
  have l : (a:ℝ)<Real.exp (((d*(j+i+1):ℕ):ℝ)/R) := (tick_bounds _).1
  have ez : Real.exp (((d*(j+i+1):ℕ):ℝ)/R)≤z+1 := by
    have e : d*(j+i+1) ≤ d*(j+n) := Nat.mul_le_mul_left _ (by omega)
    exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast e)
      (Nat.cast_nonneg _))).trans (tick_bounds _).2
  let v := ((d*i:ℕ):ℝ)/R
  have pos : 0≤v := by unfold v; positivity
  have h : (z+1)*d ≤ delta*R := by unfold delta stepHigh R; omega
  have hp : (0:ℝ)<R := by norm_num [R]
  have cast : ((z:ℝ)+1)*d/R ≤ delta :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast h)
  let p := Real.exp (((d*(j+i+1):ℕ):ℝ)/R)
  have diff : p*Real.exp (-v) = Real.exp (((d*(j+1):ℕ):ℝ)/R) := by
    unfold p v
    rw [←Real.exp_add,show j+i+1=j+1+i by omega,Nat.mul_add,Nat.cast_add,add_div]
    congr 1
    ring
  have slope : p*(-v+1)≤(y:ℝ)+1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans (diff.le.trans u)
  have right : p*v ≤ (delta:ℝ)*i := by
    refine (mul_le_mul_of_nonneg_right ez pos).trans ?_
    have aux := mul_le_mul_of_nonneg_right cast (Nat.cast_nonneg (α:=ℝ) i)
    rw [show v=(d:ℝ)*i/R by simp [v]]
    linarith only [aux]
  have fin : (a:ℝ)<y+1+(delta:ℝ)*i := by
    change (a:ℝ)<p at l
    linarith only [slope,right,l]
  have f : a<y+1+delta*i := by exact_mod_cast fin
  change a≤y+delta*i
  omega

theorem flat_fee {q a : ℕ} [NeZero q] {f : ℕ→ℕ→ℕ} {ρ : ℚ}
    (pay : ℕ→Amount) (valid : ∀ t≤1000,pay t=tabulate q a P f ρ t)
    {l u t : ℕ} (lo : l≤t) (hi : t≤u) (cap : u≤1000)
    (eq : (pay l).card=(pay u).card) : pay t=pay l := by
  have hold (v : ℕ) (b : v≤1000) : pay v=sums q a P v f ρ :=
    (valid v b).trans (tabulate_eq _ _ _ _ _ _)
  have low := lo.trans (hi.trans cap)
  rw [hold l low,hold u cap] at eq
  change (members q l).card=(members q u).card at eq
  have sub {x y : ℕ} (le : x≤y) : members q x ⊆ members q y := by
    intro i e
    simp only [members,Finset.mem_filter,Finset.mem_Icc] at e ⊢
    exact ⟨⟨e.1.1,e.1.2.trans le⟩,e.2⟩
  have e : members q t=members q l :=
    Finset.Subset.antisymm ((sub hi).trans (Finset.eq_of_subset_of_card_le (sub (lo.trans hi)) eq.ge).symm.subset)
      (sub lo)
  rw [hold t (hi.trans cap),hold l low,sums,sums,e]

end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to prove long intervals by composing finite window transitions. -/

namespace Astra.Meter
inductive Trail (r : Row) (p : ℕ→Pulse) (c : ℕ) : ℕ→ℕ→Score→Score→Prop where
  | leaf (j n depth path : ℕ) (seed finish : Score)
      (ok : inspect r p c j n depth path seed finish = true) :
      Trail r p c j (j+n) seed finish
  | add {j k l : ℕ} {a b f : Score} (x : Trail r p c j k a b)
      (y : Trail r p c k l b f) : Trail r p c j l a f

def traceStep (r : Row) (p : ℕ→Pulse) (c j n depth path : ℕ) (seed finish : Score)
    (ok : inspect r p c j n depth path seed finish = true) :
    PLift (Trail r p c j (j+n) seed finish) :=
  ⟨Trail.leaf j n depth path seed finish ok⟩

def Completed (r : Row) (p : ℕ→Pulse) (c j last : ℕ) :=
  ∃ endv, Trail r p c j last (begins p c j) endv

theorem finishTrace {r : Row} {p : ℕ→Pulse} {c j last : ℕ} (s : Score)
    (checkHead : begins p c j=s) {vv : Score} (passed : Trail r p c j last s vv) :
    Completed r p c j last := by
  rw [←checkHead] at passed
  exact ⟨_,passed⟩

end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to differentiate active diagonal storage from moment-only ranges. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset

def extendRows (n : ℕ) (f : Field) : Field := fun c => extend n (f c)

theorem lower_plane (w h m : ℕ) (f : Field) :
    plate w h m f = plane w h (2*m) (extendRows m f) := by
  unfold plate plane
  apply pack_congr
  exact fun i _ => (pad (show m ≤ 2*m by omega) _).symm

theorem lower_mass (h m : ℕ) (f : Field) :
    size h (2*m) (extendRows m f)=size h m f := by
  apply sum_congr rfl
  intro c _
  have t : (range (2*m)).filter (fun j => j< m) = range m := by ext; simp;omega
  simp only [extendRows,extend,← sum_filter,t]

theorem plate_total {w h m : ℕ} {f : Field} (mp : 0 < m)
    (fit : Bounded w h m f) (rm : Room w (2*m*h)) :
    mass4 w (2*m*h/4) (plate w h m f) = size h m f := by
  obtain ⟨wp,_,n,c⟩ := rm
  have np : 0<2*m := by omega
  have ff : Bounded w h (2*m) (extendRows m f) := fun i hi => extend_fit (fit i hi) _
  rw [lower_plane,←lower_mass h m f,serial_plane np,serial_total np]
  have sf := (serialized np _).mpr ff
  generalize eq : 2*m*h/4=j at *
  rw [← n] at sf ⊢
  exact four_eq wp c _ sf

theorem head_eq {h m n : ℕ} {f : Field} (len : n≤2*m) (sm : n≤16000000)
    (fit : Bounded 20 h (2*m) f) :
    heads h m 20 n (plane 20 h (2*m) f)=packed 160 h (fun c => price (f c) n) := by
  rw [heads]
  split
  next nz => subst n; simp [packed,word,total,price,m1]
  next =>
    dsimp only
    rw [←fill 20 (2*m) (capPow h)]
    rw [readStats _ len sm (blank_fit fit _)]
    have ho : (fun c => price (blank h f c) n) =
        fun c => if c<h then price (f c) n else 0 := by
      funext c
      by_cases hc : c<h <;> simp [blank,hc,price,total,m1]
    rw [ho]
    exact pad (capPow h) _

theorem unload {f g : ℕ→ℕ} {v z : ℕ} (eq : v=ensure f g z) (ok : v≠0) :
    g (v-1)=z := by
  rw [eq] at ok ⊢
  simp only [ensure,strict_eq] at ok ⊢
  split at ok
  next h => rw [ite_eq_left h,Nat.add_sub_cancel,h]
  next => exact (ok rfl).elim

theorem grow_plane {w h m : ℕ} {f : Field} (wp : 0<w) (wu : w≤20)
    (mp : 0 < m) (fit : Bounded w h (2*m) f) :
    adjust w h m (plane w h (2*m) f) = plane 20 h (2*m) f := by
  unfold adjust
  split
  · subst w; rfl
  · have np : 0<2*m := by omega
    rw [serial_plane np,serial_plane np]
    have eq := growLen wp wu (capPow _) _ ((serialized np _).mpr fit)
    split
    next hz => rw [←eq,hz,general_spread _ _ _ _ wu]
    next => exact eq

theorem grow_plate {w h m : ℕ} {f : Field} (wp : 0<w) (wu : w≤20)
    (mp : 0 < m) (fit : Bounded w h m f) :
    adjust w h m (plate w h m f) = plate 20 h m f := by
  rw [lower_plane,lower_plane]
  exact grow_plane wp wu mp (fun c hc => extend_fit (fit c hc) _)

theorem showHeads {w h m n : ℕ} {f : Field} (wp : 0<w) (wu : w≤20)
    (mp : 0 < m) (len : n≤2*m) (sm : n≤16000000)
    (fit : Bounded w h (2*m) f) :
    heads h m w n (plane w h (2*m) f)=packed 160 h (fun c => price (f c) n) := by
  have high : Bounded 20 h (2*m) f := fun c hc i hi =>
    (fit c hc i hi).trans_le (Nat.pow_le_pow_right (by decide) wu)
  have e := head_eq len sm high
  by_cases he : w=20
  · subst w; exact e
  · simpa only [heads,ite_eq_right he,grow_plane wp wu mp fit,ite_true] using
      (show heads h m w n (plane w h (2*m) f)=packed 160 h (fun c => price (f c) n) from by
        simp only [heads,ite_eq_right he,grow_plane wp wu mp fit,ite_true]
        simpa only [heads,ite_true] using e)

def leading (h m : ℕ) (a : SliceKey) := a.route.low h m a.value
def trailing (h m : ℕ) (a : SliceKey) := a.route.high h m a.value
def dots (h : ℕ) (a : SliceKey) := a.route.data h a.value
def earlier (h : ℕ) (a : SliceKey) := a.route.recorded h a.value

structure Snapshot (h m : ℕ) (a : SliceKey) (f : Field) : Prop where
  fit : Bounded 20 h (2*m) f ∨ (a.route.skip=2*m ∧ size h (2*m) f≤2^40)
  card : a.route.total = size h (2*m) f
  low : a.route.left.bits≠0 → leading h m a=plate 20 h m f
  lowSize : a.route.left.bits≠0 → a.route.lowMass=size h m f
  high : a.route.right.bits≠0 → trailing h m a=plate 20 h m (fragment f m)
  data : dots h a=plane a.route.bits h a.route.len (fragment f a.route.skip)
  bounded : Bounded a.route.bits h a.route.len (fragment f a.route.skip)
  stats : earlier h a=packed 160 h (fun c => price (f c) a.route.skip)

theorem snapshot {w h m : ℕ} {a : SliceKey} {f : Field}
    (mp : 0 < m) (sm : 2*m≤16000000) (wu : w≤20)
    (rm : Room w (2*m*h)) (bits : a.route.bits≤w)
    (inside : a.route.skip + a.route.len ≤ 2*m)
    (fit : Bounded w h (2*m) f)
    (val : a.route.total = size h (2*m) f)
    (ready : Checked a.route h m w (plane w h (2*m) f) a.value) :
    Snapshot h m a f := by
  have loFit : Bounded w h m f := fun c hc i hi => fit c hc i (by omega)
  have hiFit : Bounded w h m (fragment f m) := fun c hc i hi => fit c hc _ (by omega)
  have low (ok : a.route.left.bits≠0) : reqLow a.route h m w (plane w h (2*m) f) = plate w h m f := by
    rw [reqLow,ite_eq_right ok,lower_eq rm.1 mp fit]
  have data := ready.compacted
  rw [extract_eq rm.1 mp fit _ _ inside] at data
  have dv := reduced_data rm.1 (fragment_bounded fit inside) bits data
  refine ⟨Or.inl (fun c hc j hj => (fit c hc j hj).trans_le (Nat.pow_le_pow_right (by decide) wu)),
    val,?_,?_,?_,?_,dv.2,?_⟩
  · intro ok
    rw [leading,ready.lo,low ok,grow_plate rm.1 wu mp loFit]
  · intro ok
    have hc := ready.partialMass.resolve_left ok
    rw [low ok] at hc
    exact ((plate_total mp loFit rm).symm.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2)).symm
  · intro ok
    rw [trailing,ready.hi,reqHigh,ite_eq_right ok,upper_eq rm.1 mp fit,grow_plate rm.1 wu mp hiFit]
  · rw [dots,ready.eq,extract_eq rm.1 mp fit _ _ inside,dv.1]
  · rw [earlier,ready.mom]
    exact showHeads rm.1 wu mp (by omega) (by omega) fit
end Astra.Law
namespace Astra.Law
open PrimePowerAP Packing WordOps Finset

theorem per_class {h n : ℕ} (f : Field) (c : ℕ) (hc : c<h) :
    total (f c) n ≤ size h n f :=
  single_le_sum (f:=fun j => total (f j) n) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)

theorem first_bound {h n : ℕ} {f : Field} (count : size h n f≤2^40) (sm : n≤16000000)
    (c : ℕ) (hc : c<h) :
    total (f c) n < 2^80-1 ∧ m1 (f c) n < 2^80-1 := by
  have amt := (per_class f c hc).trans count
  have bound : m1 (f c) n ≤ 16000000*total (f c) n := by
    rw [m1,total,mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ ((mem_range.mp hi).le.trans sm)
  omega

theorem cost_lt' {n : ℕ} (f : ℕ→ℕ) (ok : total f n < 2^80-1 ∧ m1 f n < 2^80-1) :
    price f n < 2^160 := by
  unfold price
  omega

theorem snapshot_limits {h m c : ℕ} {a : SliceKey} {f : Field} (snap : Snapshot h m a f)
    (le : a.route.skip≤2*m) (sm : 2*m≤16000000) (hc : c<h) :
    total (f c) a.route.skip < 2^80-1 ∧ m1 (f c) a.route.skip < 2^80-1 := by
  rcases snap.fit with orig|⟨eq,vol⟩
  · exact limits _ (by omega) (fun i hi => orig c hc i (hi.trans_le le))
  · rw [eq]
    exact first_bound vol sm c hc

theorem value_parts {n : ℕ} (f : ℕ→ℕ) (ok : total f n < 2^80-1 ∧ m1 f n < 2^80-1) :
    take 80 (price f n) = total f n ∧ Nat.shiftRight (price f n) 80 = m1 f n := by
  have h : total f n < 2^80 := by omega
  change take 80 _ = _ ∧ price f n >>> 80 = _
  rw [low_eq,price,Nat.shiftRight_eq_div_pow]
  exact ⟨(Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h),by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]⟩
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the active window and the mass of the preceding segment. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset

def cropAt (start length : ℕ) (f : ℕ→ℕ) (i : ℕ) :=
  if start≤ i ∧ i < start+length then f (i-start) else 0

theorem crop_pack (w start length edge len : ℕ) (f : ℕ→ℕ) :
    let gap := start-edge
    let away := edge-start
    let takeN := min (length-away) (len-gap)
    packed w takeN (fun i => f (away+i)) <<< (w*gap) =
      packed w len (fun i => cropAt start length f (edge+i)) := by
  dsimp only
  rw [Nat.shiftLeft_eq,pow_mul]
  simp only [packed,word,cropAt,ite_mul,zero_mul,sum_mul,←sum_filter]
  apply sum_bij' (fun i _ => start-edge+i) (fun j _ => j-(start-edge))
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  · exact fun i _ => by omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    omega
  · intro i hi
    rw [Nat.mul_assoc,←pow_add,Nat.add_comm i,show edge-start+i=edge+(start-edge+i)-start by omega]

theorem shifted_cut {w m h lo n c : ℕ} (f : Field) (fit : Bounded w h m f) (hc : c<h)
    (le : lo+n≤ m) : cut w n (m*c+lo) (plane w h m f) =
      packed w n (fun i => f c (lo+i)) := by
  by_cases mp : m=0
  · have z : n=0 := by omega
    simp [cut,z,packed,word]
  have b := Nat.mul_le_mul_left m hc
  rw [Nat.mul_succ] at b
  rw [serial_plane (by omega),subword _ ((serialized (by omega) f).mpr fit) (by omega)]
  apply pack_congr
  intro i hi
  rw [Nat.add_assoc,serial_at (by omega) _ _ _ (by omega)]

theorem widening {w n : ℕ} (ok : w ≤ 80) (f : ℕ→ℕ) (fit : Fits w n f) :
    spread ((n-1).log2+1) w 80 (packed w n f) ((n-1).log2+1) = packed 80 n f := by
  by_cases wp : w=0
  · subst w
    have zero (i : ℕ) (hi : i<n) : f i=0 := by have := fit i hi;omega
    have e (v : ℕ) : packed v n f=0 := by
      unfold packed word
      exact sum_eq_zero fun i hi => by rw [zero i (mem_range.mp hi),zero_mul]
    rw [e,e,general_spread _ _ _ _ (by decide)]
  · exact growLen (by omega) ok (capPow n) _ fit

theorem cutRead_ok {a : SliceKey} (edge start len : ℕ) {c h : ℕ} (hc : c<h)
    (f : Field) {m : ℕ} (snap : Snapshot h m a f) (bits : a.route.bits≤80) :
    cutRead h start c 80 edge len a =
      packed 80 len (fun j => cropAt (start+a.route.skip) a.route.len
        (fragment f a.route.skip c) (edge+j)) := by
  rw [← crop_pack]
  unfold cutRead
  dsimp only
  split
  next z =>
    rw [z]
    simp [packed,word]
  next nz =>
    have top : edge-(start+a.route.skip)+min (a.route.len-(edge-(start+a.route.skip)))
        (len-(start+a.route.skip-edge)) ≤ a.route.len := by omega
    have e : a.route.data h a.value = plane a.route.bits h a.route.len (fragment f a.route.skip) := snap.data
    rw [strict_eq,strict_eq,Route.slice_eq,e,shifted_cut _ snap.bounded hc top]
    rw [widening bits _ (fun i hi => snap.bounded c hc _ (by omega))]

theorem price_dec {n : ℕ} (f : ℕ→ℕ) (sm : n≤16000000) (fit : Fits 20 n f) :
    take 80 (price f n) = total f n ∧ Nat.shiftRight (price f n) 80 = m1 f n := by
  have lo := (limits f (by omega) fit).1
  have small : total f n < 2^80 := by omega
  change take 80 _ = _ ∧ price f n >>> 80 = _
  rw [low_eq,price,Nat.shiftRight_eq_div_pow]
  constructor
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt small)
  · rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,zero_add]

theorem inspect_ok {h m c : ℕ} {a : SliceKey} {f : Field} (snap : Snapshot h m a f)
    (le : a.route.skip≤2*m) (sm : 2*m≤16000000) (hc : c<h) :
    inspectRow h c a=price (f c) a.route.skip := by
  change atW 160 c (earlier h a) = _
  rw [snap.stats]
  exact get_eq _ (fun j hj => cost_lt' _ (snapshot_limits snap le sm hj)) hc

theorem massLeaf {h m c : ℕ} {a : SliceKey} {f : Field} (snap : Snapshot h m a f)
    (le : a.route.skip≤2*m) (sm : 2*m≤16000000) (hc : c<h) :
    cellMass h c a=total (f c) a.route.skip := by
  rw [cellMass,inspect_ok snap le sm hc]
  exact (value_parts _ (snapshot_limits snap le sm hc)).1

theorem plus_total (offset : ℕ) (f : ℕ→ℕ) (n : ℕ) :
    m1 f n+offset*total f n=momentSum offset f n := by
  simp only [m1,total,momentSum,add_mul,sum_add_distrib,mul_sum]
  rw [Nat.add_comm]

theorem momentLeaf {h m c : ℕ} {a : SliceKey} {f : Field} (snap : Snapshot h m a f)
    (le : a.route.skip≤2*m) (sm : 2*m≤16000000) (hc : c<h) (offset : ℕ) :
    cellMoment h c offset a=momentSum offset (f c) a.route.skip := by
  have info := value_parts (f c) (snapshot_limits snap le sm hc)
  rw [cellMoment,strict_eq,inspect_ok snap le sm hc,info.1,info.2,plus_total]

end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra prime grid.
Codex, 2026-12-12. Modified to certify loading every parent block and merging adjacent diagonals. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset

abbrev Load := ℕ → ℕ → ℕ
abbrev LedgerFn := ℕ → ℕ
abbrev TapeFn := ℕ → SliceKey

def Inventory (h m n : ℕ) (f : Field) (x : Load) (a : LedgerFn) : Prop :=
  ∀ i<n, x i 20 = plate 20 h m (shard m i f) ∧ a i = size h m (shard m i f)

theorem inventoryShort {h m n k : ℕ} {f : Field} {x : Load} {a : LedgerFn}
    (good : Inventory h m n f x a) (le : k≤n) : Inventory h m k f x a :=
  fun i hi => good i (hi.trans_le le)

theorem inventory_item {h m : ℕ} (mp : 0< m) (room : Room 20 (2*m*h)) {f : Field}
    (fit : Bounded 20 h m f) (cfg : Codec) {fee x z : ℕ}
    (key : x=plate 20 h m f)
    (eq : z=precode h m fee cfg x) (ok : z≠0) :
    cfg.decode h m (z-1)=plate 20 h m f ∧ fee=size h m f := by
  rw [precode,strict_eq] at eq
  split at eq
  next yes =>
    have mass := (Bool.and_eq_true_iff.mp yes).2
    rw [key,plate_total mp fit room] at mass
    rw [← key]
    exact ⟨unload eq ok,(beq_iff_eq.mp mass).symm⟩
  next => exact (ok eq).elim

def inputReady (same : Bool) (h m s : ℕ) (x y : Load) (v : SliceKey) :=
  Checked v.route h m 20 (crossed same h m 20 s x y) v.value

def widthOK (h m low high need s : ℕ) (a b : LedgerFn) (v : SliceKey) : Prop :=
    v.route.skip=min (2*m) (low-m*s) ∧
    v.route.skip+v.route.len=min (2*m) (high-m*s) ∧
    v.route.bits≤20 ∧
    (s<need → v.route.left.bits≠0) ∧
    (s+1<need → v.route.right.bits≠0) ∧
    v.route.total=bill a b s

structure CheckedLayer (h m n low high need : ℕ) (f g : Field) (table : TapeFn) : Prop where
  mp : 0< m
  needSmall : need≤n
  allSmall : high≤ m*n
  order : low≤high
  point : ∀ s<n, Snapshot h m (table s) (diagonal h m s f g)
  beginAt : ∀ s<n, (table s).route.skip = min (2*m) (low-m*s)
  endAt : ∀ s<n, (table s).route.skip+(table s).route.len=min (2*m) (high-m*s)
  needL : ∀ s<need, (table s).route.left.bits≠0
  needR : ∀ s, s+1<need → (table s).route.right.bits≠0

theorem stage {h m n low high need : ℕ} {f g : Field} {x y : Load} {a b : LedgerFn}
    {table : TapeFn} {same : Bool}
    (mp : 0< m) (small : 2*m ≤ 16000000) (room : Room 20 (2*m*h))
    (ns : need≤n) (hs : high≤ m*n) (lh : low≤high)
    (symm : same=true → y=x)
    (l : Inventory h m n f x a) (r : Inventory h m n g y b)
    (layout : ∀ s : Fin n, widthOK h m low high need s.val a b (table s.val))
    (accept : ∀ s<n, inputReady same h m s x y (table s)) :
    CheckedLayer h m n low high need f g table := by
  have points (s : ℕ) (lt : s<n) : Snapshot h m (table s) (diagonal h m s f g) := by
    have good : widthOK h m low high need s a b (table s) := layout ⟨s,lt⟩
    obtain ⟨_,span,bit,_,_,vol⟩ := good
    have totalMass : (table s).route.total = volume h m s f g := by
      rw [vol,bill,sumUp_eq,total,volume]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [(l i (by omega)).2,(r (s-i) (by omega)).2]
    have xx : Reads h m 20 s f x := fun i hi => (l i (hi.trans_lt lt)).1
    have yy : Reads h m 20 s g y := fun i hi => (r i (hi.trans_lt lt)).1
    have acc := accept s lt
    unfold inputReady at acc
    have test := acc.whole
    rw [totalMass] at test
    obtain ⟨exactWord,fit⟩ := exactDiagonal symm xx yy room test
    rw [exactWord] at acc
    exact snapshot mp small le_rfl room bit (by omega) fit (totalMass.trans (volume_eq _ _ _ _ _)) acc
  refine ⟨mp,ns,hs,lh,points,?_,?_,?_,?_⟩
  · exact fun s ht => (layout ⟨s,ht⟩).1
  · exact fun s ht => (layout ⟨s,ht⟩).2.1
  · exact fun s ht => (layout ⟨s,ht.trans_le ns⟩).2.2.2.1 ht
  · exact fun s ht => (layout ⟨s,by omega⟩).2.2.2.2.1 ht

theorem mass_split (h m : ℕ) (f : Field) :
    size h (2*m) f=size h m f + size h m (fragment f m) := by
  unfold size
  rw [←sum_add_distrib,two_mul]
  exact sum_congr rfl fun c _ => sum_range_add _ _ _

theorem copy_plate {h m w : ℕ} (f g : Field)
    (e : ∀ c < h, ∀ i < m, f c i=g c i) : plate w h m f=plate w h m g := by
  apply pack_congr
  exact fun c hc => pack_congr _ _ (e c hc)

theorem copy_size {h m : ℕ} (f g : Field)
    (e : ∀ c < h, ∀ i < m, f c i=g c i) : size h m f=size h m g := by
  apply sum_congr rfl
  intro c hc
  exact sum_congr rfl (fun i hi => e c (mem_range.mp hc) i (mem_range.mp hi))

theorem plate_next {h m w : ℕ} (f g : Field) :
    plate w h m f + plate w h m g=plate w h m (fun c i => f c i+g c i) := by
  rw [plate,plate,pack_add]
  apply pack_congr
  intro i _
  exact pack_add _ _ _ _

theorem size_next {h m : ℕ} (f g : Field) :
    size h m f + size h m g=size h m (fun c i => f c i+g c i) := by
  unfold size
  simp only [sum_add_distrib]

theorem loc_zero {h m n : ℕ} (f g : Field) (hn : 0<n)
    (c i : ℕ) (hi : i < m) :
    convSum h f g c i=diagonal h m 0 f g c i := by
  have pos := Nat.le_mul_of_pos_right m hn
  rw [← partition h f g (by omega : 0< m) (hi.trans_le pos),
    sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp [locate,show i < 2*m by omega]
  · intro s _ nz
    have bound := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero nz)
    rw [locate,ite_eq_right (by omega)]

theorem loc_next {h m n : ℕ} (f g : Field) (s : ℕ) (hs : s+1<n)
    (c i : ℕ) (hi : i < m) :
    convSum h f g c (m*(s+1)+i) =
      diagonal h m s f g c (m+i)+diagonal h m (s+1) f g c i := by
  have cap := Nat.mul_le_mul_left m hs
  rw [Nat.mul_succ m (s+1)] at cap
  rw [←partition h f g (by omega : 0< m) (show m*(s+1)+i< m*n by omega)]
  let two : Finset ℕ := {s,s+1}
  have sub : two ⊆ range n := by
    intro z hz
    simp only [two,mem_insert,mem_singleton] at hz
    exact mem_range.mpr (by omega)
  rw [← sum_subset sub]
  · rw [show two={s,s+1} from rfl,sum_pair (show s≠s+1 by omega),locate,locate]
    rw [Nat.mul_succ]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),
        show m*s+m+i-m*s=m+i by omega, show m*s+m+i-(m*s+m)=i by omega]
  · intro j hj miss
    simp [two] at miss
    unfold locate
    apply ite_eq_right
    rcases lt_or_ge j s with jl|jl
    · have b := Nat.mul_le_mul_left m jl
      rw [Nat.mul_succ] at b ⊢
      omega
    · have b := Nat.mul_le_mul_left m (show s+1<j by omega)
      rw [Nat.mul_succ m (s+1)] at b
      omega

theorem recover_parent {h m n low high need : ℕ} {f g F : Field} {table : TapeFn}
    (layer : CheckedLayer h m n low high need f g table)
    (recurrence : ∀ c < h, ∀ j, F c j = convSum h f g c j) :
    Inventory h m need F (reload h m table) (amount table) := by
  have ns := layer.needSmall
  intro i hi
  have lt := hi.trans_le ns
  have got := layer.point i lt
  have ac := layer.needL i hi
  cases i with
  | zero =>
    have eq (c : ℕ) (hc : c<h) (j : ℕ) (hj : j< m) :
        shard m 0 F c j=diagonal h m 0 f g c j := by
      rw [shard,Nat.mul_zero,zero_add,recurrence c hc]
      exact loc_zero f g lt c j hj
    rw [copy_plate _ _ eq,copy_size _ _ eq]
    exact ⟨got.low ac,got.lowSize ac⟩
  | succ i =>
    have prev := layer.point i (by omega)
    have eq (c : ℕ) (hc : c<h) (j : ℕ) (hj : j< m) :
        shard m (i+1) F c j=fragment (diagonal h m i f g) m c j+diagonal h m (i+1) f g c j := by
      rw [shard,recurrence c hc]
      exact loc_next f g i lt c j hj
    have lo := prev.lowSize (layer.needL i (by omega))
    have cr := prev.card
    rw [mass_split] at cr
    rw [copy_plate _ _ eq,copy_size _ _ eq,←plate_next,←size_next]
    rw [reload,strict_eq,strict_eq,amount]
    exact ⟨congrArg₂ (·+·) (prev.high (layer.needR i hi)) (got.low ac),by rw [cr,lo,got.lowSize ac];omega⟩
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to merge the complete initial moments with the active event intervals. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset

def observed (b : ℕ) (f : ℕ→ℕ) (t : ℕ) :=
  if b≤t then f (t-b) else 0

def event (b a e : ℕ) (f : ℕ→ℕ) (t : ℕ) :=
  if a≤t ∧ t<e then observed b f t else 0

structure Responds (h b a e : ℕ) (f : Field) (z : Pulse) : Prop where
  card : ∀ c<h, z.previous c=total (f c) (a-b)
  prev : ∀ c<h, z.integral c=momentSum b (f c) (a-b)
  responds : ∀ c<h, ∀ i n, z.read c i n=packed 80 n (fun t => event b a e (f c) (i+t))
  bound : ∀ c<h, ∀ i, event b a e (f c) i < 2^26

theorem occupy (W : ℕ→ℕ) (f : Field) (s m c j : ℕ) :
    (∑ i ∈ range j, W i*locate m s f c i) =
      ∑ i ∈ range (min (2*m) (j-m*s)), W (m*s+i)*f c i := by
  simp only [locate,mul_ite,mul_zero,← sum_filter]
  symm
  apply sum_bij' (fun i _ => m*s+i) (fun t _ => t-m*s)
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢
    omega
  · exact fun _ _ => by omega
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    omega
  · intro i _
    rw [Nat.add_sub_cancel_left]

theorem across {h m n : ℕ} (mp : 0< m) (f g : Field) {j : ℕ} (hj : j≤ m*n)
    (W : ℕ→ℕ) (c : ℕ) :
    (∑ i ∈ range j, W i*convSum h f g c i) =
      ∑ s ∈ range n, ∑ i ∈ range (min (2*m) (j-m*s)), W (m*s+i)*diagonal h m s f g c i := by
  have eq (i : ℕ) (hi : i ∈ range j) :
      W i*convSum h f g c i=∑ s ∈ range n, W i*locate m s (diagonal h m s f g) c i := by
    rw [←mul_sum,partition _ _ _ mp ((mem_range.mp hi).trans_le hj)]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_congr rfl fun _ _ => occupy _ _ _ _ _ _

theorem phase_crop {b a e s h m : ℕ} {v : SliceKey} {f : Field} (c i : ℕ)
    (l : v.route.skip = min (2*m) ((a-b)-m*s))
    (u : v.route.skip+v.route.len = min (2*m) ((e-b)-m*s)) :
    cropAt (b+m*s+v.route.skip) v.route.len (fragment f v.route.skip c) i =
      if a≤ i ∧ i<e ∧ b≤ i then locate m s f c (i-b) else 0 := by
  unfold cropAt locate fragment
  split_ifs <;> first | rfl | omega | exact congrArg (f c) (by omega)

theorem packed_sum (b m n : ℕ) (A : ℕ→ℕ→ℕ) :
    (∑ s ∈ range n, packed b m (A s)) = packed b m (fun i => ∑ s ∈ range n, A s i) := by
  simp only [packed,word,sum_mul]
  rw [sum_comm]

variable {h m n a e b kept : ℕ} {x y : Field} {t : TapeFn}

theorem observed_sum (q : CheckedLayer h m n (a-b) (e-b) kept x y t) (c i : ℕ) :
    event b a e (convSum h x y c) i =
      ∑ s ∈ range n, (if a≤ i ∧ i<e ∧ b≤ i then locate m s (diagonal h m s x y) c (i-b) else 0) := by
  unfold event observed
  by_cases yes : a≤ i ∧ i<e ∧ b≤ i
  · have top := q.allSmall
    have look := partition h x y q.mp (show i-b < m*n by omega) c
    simp only [yes,yes.1,yes.2.1,yes.2.2,and_self,ite_true]
    exact look.symm
  · have hf : ∀ s ∈ range n, (if a≤ i ∧ i<e ∧ b≤ i then
        locate m s (diagonal h m s x y) c (i-b) else 0) = 0 :=
      fun _ _ => ite_eq_right yes
    rw [sum_eq_zero hf]
    split_ifs <;> first | rfl | omega

theorem paid_layer (q : CheckedLayer h m n (a-b) (e-b) kept x y t)
    (sm : 2*m≤16000000) (few : n≤24) (bits : ∀ s<n, (t s).route.bits ≤ 80)
    (c : ℕ) (hc : c<h) :
    (sample h m n b t).previous c = total (convSum h x y c) (a-b) ∧
    (sample h m n b t).integral c = momentSum b (convSum h x y c) (a-b) ∧
    (∀ i len, (sample h m n b t).read c i len =
        packed 80 len (fun j => event b a e (convSum h x y c) (i+j))) ∧
    (∀ i, event b a e (convSum h x y c) i ≤ 24*(2^20)) := by
  have top := q.order.trans q.allSmall
  have ok (s : ℕ) (hs : s<n) : (t s).route.skip ≤ 2*m := by rw [q.beginAt s hs];exact min_le_left _ _
  refine ⟨?_,?_,?_,?_⟩
  · have ab := across (h:=h) q.mp x y top (fun _=>1) c
    simp only [one_mul] at ab
    simp only [sample,sumUp_eq,total]
    rw [ab]
    apply sum_congr rfl
    intro s hs
    have lt := mem_range.mp hs
    rw [massLeaf (q.point _ lt) (ok _ lt) sm hc,q.beginAt _ lt]
    rfl
  · unfold sample
    dsimp only
    rw [sumUp_eq,total,momentSum,across q.mp _ _ top]
    apply sum_congr rfl
    intro s hs
    have lt := mem_range.mp hs
    rw [momentLeaf (q.point _ lt) (ok _ lt) sm hc,q.beginAt _ lt,momentSum]
    apply sum_congr rfl
    intro j _
    rw [show m*s+b+j=b+(m*s+j) by omega]
  · intro i len
    simp only [sample,sumUp_eq,total]
    let F := fun s j => if a≤ i+j ∧ i+j<e ∧ b≤ i+j then
          locate m s (diagonal h m s x y) c (i+j-b) else 0
    have use' (s : ℕ) (hs : s ∈ range n) :
        cutRead h (b+m*s) c 80 i len (t s) = packed 80 len (F s) := by
      have lt := mem_range.mp hs
      rw [cutRead_ok _ _ _ hc _ (q.point _ lt) (bits _ lt)]
      apply pack_congr
      intro j _
      exact phase_crop (m:=m) (h:=h) _ _ (q.beginAt _ lt) (q.endAt _ lt)
    rw [sum_congr rfl use',packed_sum]
    exact pack_congr _ _ fun j _ => (observed_sum q c (i+j)).symm
  · intro i
    rw [observed_sum q]
    refine le_trans (total_cap (L:=2^20) ?_) (Nat.mul_le_mul_right _ few)
    intro s hs
    dsimp only [locate]
    rcases (q.point s hs).fit with localFit|⟨done,_⟩
    · split_ifs <;> first | omega | exact Nat.le_of_lt (localFit c hc _ (by omega))
    · rw [q.beginAt _ hs] at done
      split_ifs <;> omega

theorem stated {F : Field} (q : CheckedLayer h m n (a-b) (e-b) kept x y t)
    (sm : 2*m≤16000000) (few : n≤24) (bits : ∀ s<n, (t s).route.bits≤80)
    (eq : ∀ c<h,∀ i,F c i=convSum h x y c i) :
    Responds h b a e F (sample h m n b t) := by
  have same (c : ℕ) (hc : c<h) : F c=convSum h x y c := funext (eq c hc)
  constructor
  · exact fun c hc => by rw [same c hc];exact (paid_layer q sm few bits c hc).1
  · exact fun c hc => by rw [same c hc];exact (paid_layer q sm few bits c hc).2.1
  · exact fun c hc => by rw [same c hc];exact (paid_layer q sm few bits c hc).2.2.1
  · intro c hc i
    rw [same c hc]
    exact ((paid_layer q sm few bits c hc).2.2.2 i).trans_lt (by decide)
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bind every input limb to actual prime power counts without assumptions. -/

namespace Astra.Law
open Goldbach.PrimePilot.Group PrimePowerAP WordOps
variable {p : Spec} {g : ResidueTable p.q}

theorem oneBound (ok : Aligned p g) (m i : ℕ) :
    Bounded 20 (p.q-1) m (shard m i (series p g 1)) := by
  intro c hc x _
  rw [shard,one_eq ok hc]
  exact (countBound p ok.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20)

theorem replaceWord {h m i z : ℕ} (f g : Field)
    (hword : z = plate 20 h m (fun c j => g c (m*i+j)))
    (eq : ∀ c<h, ∀ t, f c t=g c t) :
    z = plate 20 h m (shard m i f) :=
  hword.trans (copy_plate _ (shard m i f) (fun c hc j _ => (eq c hc (m*i+j)).symm))

theorem sourceBlock (ok : Aligned p g) {n i : ℕ}
    (v : Batch p (n*i) (n*(i+1))) :
    panel n i v 20 = plate 20 (p.q-1) (4096*n) (shard (4096*n) i (series p g 1)) := by
  exact replaceWord (i:=i) (series p g 1) (onePower p)
    (source_eq ok.toSound (by decide : 8≤20) n i v) (fun _ hc j => one_eq ok hc j)

theorem earlyInventory {h m : ℕ} (mp : 0< m) (room : Room 20 (2*m*h)) {f : Field}
    (fit : Bounded 20 h m f) (cfg : Codec) {fee x z : ℕ}
    (key : x=plate 20 h m f)
    (eq : z=retain h m cfg x) (ok : z≠0)
    (paid : massOK 20 (2*m*h/4) (cfg.decode h m (z-1)) fee = true) :
    cfg.decode h m (z-1)=plate 20 h m f ∧ fee=size h m f := by
  have proof : cfg.decode h m (z-1)=x := unload eq ok
  have mass := (Bool.and_eq_true_iff.mp paid).2
  rw [proof,key,plate_total mp fit room] at mass
  exact ⟨proof.trans key,(beq_iff_eq.mp mass).symm⟩

theorem vanishes {m i h : ℕ} (f : Field) (zero : ∀ c<h, ∀ t, m*i≤t → f c t=0) :
    0 = plate 20 h m (shard m i f) ∧ 0 = size h m (shard m i f) := by
  have eq (c : ℕ) (hc : c<h) (j : ℕ) (_ : j < m) :
      shard m i f c j = 0 := zero c hc (m*i+j) (Nat.le_add_right _ _)
  rw [copy_plate _ (fun _ _ => 0) eq,copy_size _ (fun _ _ => 0) eq]
  simp [plate,packed,Packing.word,size]

theorem inventoryOutside (ok : Aligned p g) {m i : ℕ}
    (stop : 86919677 ≤ p.d*(p.base+m*i)) :
    0 = plate 20 (p.q-1) m (shard m i (series p g 1)) ∧
    0 = size (p.q-1) m (shard m i (series p g 1)) := by
  exact vanishes (m:=m) (i:=i) (series p g 1)
    (fun c hc t ht => after_end ok hc (i:=t) (stop.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _))))

theorem buildInventory {h m n s e want : ℕ} {F G Z : Field} {tape : TapeFn}
    (certificate : CheckedLayer h m n s e want F G tape)
    (sum : ∀ c<h,∀ i,Z c i=convSum h F G c i) :
    Inventory h m want Z (reload h m tape) (amount tape) :=
  recover_parent certificate sum

end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to combine long products from their two exact and disjoint index ranges. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset Astra.Split

def partField (m cut : ℕ) (hi : Bool) (f : Field) : Field :=
  fun c i => if Astra.Split.choose hi cut (i/m) then f c i else 0

theorem parts {h m n : ℕ} {f : Field} {x : Load} {a : LedgerFn} (mp : 0< m)
    (inv : Inventory h m n f x a) (cut : ℕ) (hi : Bool) :
    Inventory h m n (partField m cut hi f) (sideInput hi cut x) (sideAmount hi cut a) := by
  intro i il
  obtain ⟨key,amt⟩ := inv i il
  by_cases pick : Astra.Split.choose hi cut i = true
  · have eq (c : ℕ) (_ : c<h) (j : ℕ) (lt : j< m) :
        shard m i (partField m cut hi f) c j = shard m i f c j := by
      rw [shard,partField,Nat.add_comm (m*i),Nat.add_mul_div_left j i mp,Nat.div_eq_of_lt lt,zero_add,
        ite_eq_left pick,shard,Nat.add_comm]
    rw [copy_plate _ _ eq,copy_size _ _ eq,sideInput,sideAmount,ite_eq_left pick,ite_eq_left pick]
    exact ⟨key,amt⟩
  · have eq (c : ℕ) (_ : c<h) (j : ℕ) (lt : j< m) :
        shard m i (partField m cut hi f) c j = 0 := by
      rw [shard,partField,Nat.add_comm (m*i),Nat.add_mul_div_left j i mp,Nat.div_eq_of_lt lt,zero_add,
        ite_eq_right pick]
    rw [copy_plate _ (fun _ _ => 0) eq,copy_size _ (fun _ _ => 0) eq,sideInput,sideAmount,
      ite_eq_right pick,ite_eq_right pick]
    simp [plate,packed,word,size]

theorem mask_eq {h m w s cut : ℕ} {hi : Bool} {x y : Load} :
    crossed false h m w s (sideInput hi cut x) (sideTail hi cut s y) =
      crossed false h m w s (sideInput hi cut x) y := by
  rw [crossed,crossed,sProd_sum _ _ _ _ (by intro e; cases e),sProd_sum _ _ _ _ (by intro e; cases e)]
  congr 1
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  simp only [sideInput,sideTail, show s-(s-i)=i by omega]
  split <;> simp

theorem early_mask {h m w s cut : ℕ} {x y : Load} (lt : s<cut) :
    crossed false h m w s (sideInput false cut x) y = crossed false h m w s x y := by
  rw [crossed,crossed,sProd_sum _ _ _ _ (by intro e; cases e),sProd_sum _ _ _ _ (by intro e; cases e)]
  congr 1
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  simp [sideInput,Astra.Split.choose,show ¬cut≤ i by omega]

theorem acceptMask {h m s cut : ℕ} {x y : Load} {v : SliceKey} {hi : Bool}
    (proof : inputReady false h m s (sideInput hi cut x) (sideTail hi cut s y) v) :
    inputReady false h m s (sideInput hi cut x) y v := by
  unfold inputReady at *
  rw [mask_eq] at proof
  exact proof

theorem acceptEarlier {h m s cut : ℕ} {x y : Load} {v : SliceKey}
    (lt : s<cut) (proof : inputReady false h m s x y v) :
    inputReady false h m s (sideInput false cut x) y v := by
  unfold inputReady at *
  rw [early_mask lt]
  exact proof

theorem first_part {h m n low high need cut : ℕ} {f g F : Field} {table : TapeFn}
    (layer : CheckedLayer h m n low high need (partField m cut false f) g table)
    (le : need≤cut) (recurrence : ∀ c < h, ∀ j, F c j=convSum h f g c j) :
    Inventory h m need F (reload h m table) (amount table) := by
  have present := recover_parent (F:=convSum h (partField m cut false f) g) layer
    (fun _ _ _ => rfl)
  intro i lt
  have eq (c : ℕ) (hc : c<h) (j : ℕ) (jt : j< m) :
      shard m i F c j=shard m i (convSum h (partField m cut false f) g) c j := by
    rw [shard,recurrence c hc,shard]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro z hz
    have := mem_range.mp hz
    have a := Nat.mul_le_mul_left m (lt.trans_le le)
    rw [Nat.mul_succ] at a
    have zt : z / m < cut := (Nat.div_lt_iff_lt_mul layer.mp).mpr (by rw [Nat.mul_comm];omega)
    simp [partField,Astra.Split.choose,not_le.mpr zt]
  rw [copy_plate _ _ eq,copy_size _ _ eq]
  exact present i lt

theorem add_parts (h m cut : ℕ) (f g : Field) (c i : ℕ) :
    convSum h f g c i=convSum h (partField m cut false f) g c i+
      convSum h (partField m cut true f) g c i := by
  simp only [convSum,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  by_cases sel : cut ≤ t/m <;> simp [partField,Astra.Split.choose,sel]

end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to sum ordered pairs for interior rectangles without constructing the coefficient vector. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset
open Astra.Collapse

def PriceRecord (h m edge : ℕ) (f : Field) (src : ℕ→ℕ) : Prop :=
  ∀ i<edge, ∀ c<h, atW 160 c (src i)=price (shard m i f c) m ∧
    total (shard m i f c) m < 2^80

theorem priceSmall {n : ℕ} (f : ℕ→ℕ) (le : n≤16000000) (fit : Fits 20 n f) :
    price f n < 2^160 ∧ total f n < 2^80 :=
  ⟨price_lt f (by omega) fit, (limits f (by omega) fit).1.trans (by decide)⟩

theorem gotPrices {h m : ℕ} (sm : m≤16000000) (f : Field)
    (fit : Bounded 20 h m f) (c : ℕ) (ch : c<h) :
    atW 160 c (heads h m 20 m (plate 20 h m f)) = price (f c) m ∧ total (f c) m < 2^80 := by
  rw [lower_plane]
  have ext : Bounded 20 h (2*m) (extendRows m f) := fun j hj => extend_fit (fit j hj) _
  have he : m ≤ 2*m := by omega
  rw [head_eq he sm ext,get_eq _
    (fun j hj => price_lt _ (by omega) (fun i hi => ext j hj i (hi.trans_le he))) ch]
  refine ⟨?_,(priceSmall _ sm (fit c ch)).2⟩
  unfold price total m1
  exact congrArg₂ (·+·) (sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi)))
    (congrArg (fun z => 2^80*z) (sum_congr rfl (fun i hi => congrArg (i*·) (ite_eq_left (mem_range.mp hi)))))

theorem priceRoot {h m n k : ℕ} {f : Field} {xs : Load} {ys : LedgerFn}
    (mp : m≤16000000) (inv : Inventory h m n f xs ys) (le : k≤n)
    (fit : ∀ c<h, ∀ j, f c j < 2^20) (book : ℕ→ℕ)
    (ok : ∀ i<k, heads h m 20 m (xs i 20)=book i) : PriceRecord h m k f book := by
  intro i hi c hc
  rw [←ok i hi,(inv i (hi.trans_le le)).1]
  exact gotPrices mp _ (fun c hc j _ => fit _ hc _) _ hc

theorem parentPrices {h m i n : ℕ} {f : Field} {xs : Load} {ys : LedgerFn}
    {z : ℕ} (mp : 0< m) (sm : m≤16000000) (room : Room 20 (2*m*h))
    (inv : Inventory h m n f xs ys) (hi : i<n)
    (eq : z=Collapse.balance h m xs ys i) (nz : z≠0) :
    ∀ c<h, atW 160 c (z-1) = price (shard m i f c) m ∧ total (shard m i f c) m < 2^80 := by
  rw [Collapse.balance,strict_eq] at eq
  split at eq
  next ok =>
    obtain ⟨raw,amt⟩ := inv i hi
    let g := extendRows m (shard m i f)
    have h2 : 0<2*m := by omega
    have wire : xs i 20=packed 20 (2*m*h) (serial (2*m) g) :=
      raw.trans ((lower_plane _ _ _ _).trans (serial_plane h2 _ _ _))
    have card : ys i=total (serial (2*m) g) (2*m*h) :=
      amt.trans ((lower_mass h m _).symm.trans (serial_total h2 _ _))
    obtain ⟨lim,hf⟩ := mass_sound room ok
    rw [wire,card] at hf
    have hfit := (noncarry (by decide : 1<2^20) _ (serial (2*m) g) 0).2.2 (by rw [zero_add,zero_add]; exact hf)
    have wide := (serialized h2 g).mp hfit
    have fit : Bounded 20 h m (shard m i f) := by
      intro c hc j hj
      have w := wide c hc j (by omega)
      simpa only [g,extendRows,extend,ite_eq_left hj] using w
    rw [eq,Nat.add_sub_cancel,raw]
    exact gotPrices sm _ fit
  next => exact (nz eq).elim

theorem pair_apply (x y a b c d : ℕ) (xa : take 80 x = a) (xb : x/2^80 = b)
    (yc : take 80 y = c) (yd : y/2^80 = d) :
    Collapse.pair x y = a*c + (b*c+a*d)*2^80 := by
  subst a b c d
  rfl

theorem scalar_distribute (a b : ℕ→ℕ) (m r : ℕ) :
    total a m*total b m+(m1 a m*total b m+total a m*m1 b m)*r =
      ∑ i ∈ range m, ∑ j ∈ range m, a i * b j * (1+r*(i+j)) := by
  have inner (i : ℕ) : (∑ j ∈ range m, a i*b j*(1+r*(i+j))) =
      a i*total b m+(i*a i*total b m+a i*m1 b m)*r := by
    simp only [total,m1,mul_sum,sum_mul,←sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [sum_congr rfl (fun i _ => inner i)]
  simp only [total,m1,sum_add_distrib,←sum_mul]

theorem pair_price (a b : ℕ→ℕ) (m : ℕ) (ha : total a m < 2^80) (hb : total b m < 2^80) :
    Collapse.pair (price a m) (price b m) =
      ∑ i ∈ range m, ∑ j ∈ range m, a i * b j * (1+2^80*(i+j)) := by
  have takeP (f : ℕ→ℕ) (small : total f m<2^80) :
      take 80 (price f m)=total f m ∧ price f m/2^80=m1 f m := by
    rw [low_eq,price]
    exact ⟨(Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt small), by
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,zero_add]⟩
  exact (pair_apply _ _ _ _ _ _ (takeP _ ha).1 (takeP _ ha).2 (takeP _ hb).1 (takeP _ hb).2).trans
    (scalar_distribute a b m (2^80))

theorem price_as_sum (f : ℕ→ℕ) (n : ℕ) :
    price f n = ∑ i ∈ range n, f i * (1+2^80*i) := by
  simp only [price,total,m1,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem scalar_price {h m n : ℕ} {a b : Field} {src dst : ℕ→ℕ}
    (xa : PriceRecord h m n a src) (xb : PriceRecord h m n b dst)
    (s : ℕ) (lt : s<n) :
    priceWord h s src dst=packed 160 h (fun c => price (diagonal h m s a b c) (2*m)) := by
  rw [priceWord,flat_eq]
  apply pack_congr
  intro c hc
  rw [price_as_sum]
  simp only [diagonal,rectMul,sum_mul,ite_mul,zero_mul,Collapse.row,sumUp_eq,total]
  rw [sum_comm (s:=range (2*m))]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=range (2*m))]
  apply sum_congr rfl
  intro r hr
  have hp : 0<h := by omega
  have P := xa i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt lt) r (mem_range.mp hr)
  have Q := xb (s-i) (by omega) (diff h c r) (Nat.mod_lt _ hp)
  rw [P.1,show (c+h-r) % h=diff h c r by rfl,Q.1,pair_price _ _ _ P.2 Q.2]
  rw [sum_comm (s:=range (2*m))]
  apply sum_congr rfl
  intro x hx
  symm
  exact spatial_sum (mem_range.mp hx) (fun j y =>
    shard m i a r x * shard m (s-i) b (diff h c r) y * (1+2^80*j))
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to handle complete interior moments without creating unused coefficient vectors. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset

structure BalanceOnly (h m : ℕ) (a : SliceKey) (f : Field) : Prop where
  initial : a.route.skip=2*m
  complete : a.route.len=0
  neededL : a.route.left.bits=0
  neededR : a.route.right.bits=0
  volume : a.route.total ≤ 2^40
  equality : a.value=packed 160 h (fun c => price (f c) (2*m))

theorem opening_record {h m : ℕ} {a : SliceKey} {f : Field}
    (saved : BalanceOnly h m a f) (cost : a.route.total=size h (2*m) f) (cap : 2*m≤16000000) :
    Snapshot h m a f := by
  have totalH := cost.ge.trans saved.volume
  refine ⟨Or.inr ⟨saved.initial,totalH⟩,cost,?_,?_,?_,?_,?_,?_⟩
  · exact fun bad => False.elim (bad saved.neededL)
  · exact fun bad => False.elim (bad saved.neededL)
  · exact fun bad => False.elim (bad saved.neededR)
  · simp [dots,Route.data,saved.complete,plane,packed,word]
  · rw [saved.complete]
    intro _ _ i lt
    omega
  · rw [earlier,Route.recorded,saved.equality,saved.initial,low_eq]
    exact Nat.mod_eq_of_lt (packed_lt _ _ _ (fun c hc => cost_lt' _ (first_bound totalH cap c hc)))

def Delivered (same : Bool) (h m s : ℕ) (x y : Load) (f g : Field) (v : SliceKey) : Prop :=
  inputReady same h m s x y v ∨ BalanceOnly h m v (diagonal h m s f g)

def tinyData (m : ℕ) (v : SliceKey) :=
  v.route.skip=2*m ∧ v.route.len=0 ∧ v.route.left.bits=0 ∧ v.route.right.bits=0 ∧ v.route.total≤2^40

theorem onlyPrice {same : Bool} {h m s : ℕ} {x y : Load} {f g : Field}
    {e : ℕ} {src dst : ℕ→ℕ} {v : SliceKey}
    (l : PriceRecord h m e f src) (r : PriceRecord h m e g dst) (lt : s<e)
    (zero : tinyData m v) (eq : v.value=Collapse.priceWord h s src dst) :
    Delivered same h m s x y f g v := by
  obtain ⟨a,b,c,d,e⟩ := zero
  exact Or.inr ⟨a,b,c,d,e,eq.trans (scalar_price l r _ lt)⟩

theorem cost_part {h m e cut : ℕ} {f : Field} {src : ℕ → ℕ} (mp : 0 < m)
    (header : PriceRecord h m e f src) (hi : Bool) :
    PriceRecord h m e (partField m cut hi f)
      (fun i => if Astra.Split.choose hi cut i then src i else 0) := by
  intro i lt c hc
  have e' (j : ℕ) (hj : j < m) :
      shard m i (partField m cut hi f) c j =
       if Astra.Split.choose hi cut i then shard m i f c j else 0 := by
    rw [shard,partField,Nat.add_comm (m*i),Nat.add_mul_div_left j i mp,Nat.div_eq_of_lt hj,
      zero_add,Nat.add_comm j,shard]
  have total_eq (p : ℕ→ℕ) :
      (∑ j ∈ range m,p j * shard m i (partField m cut hi f) c j) =
      if Astra.Split.choose hi cut i then ∑ j ∈ range m,p j*shard m i f c j else 0 := by
    split
    next h => exact sum_congr rfl fun j hj => by rw [e' j (mem_range.mp hj),ite_eq_left h]
    next h => exact sum_eq_zero fun j hj => by rw [e' j (mem_range.mp hj),ite_eq_right h,mul_zero]
  have co := total_eq (fun _ => 1)
  have mo := total_eq id
  simp only [one_mul,id] at co mo
  have H := header i lt c hc
  unfold price total m1 at *
  rw [co,mo]
  split
  next pick => simpa only [ite_eq_left pick] using H
  next pick => simp [pick,atW,take]

end Astra.Law

namespace Astra.Law
theorem balanceID {h s z : ℕ} {xs ys : ℕ→ℕ}
    (eq : z=Collapse.priceWord h s xs ys+1) :
    z-1=Collapse.priceWord h s xs ys := eq ▸ (Nat.add_sub_cancel _ _)
end Astra.Law

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset
theorem flexible {h m n low high need : ℕ} {f g : Field} {x y : Load} {a b : LedgerFn}
    {table : TapeFn} {same : Bool}
    (mp : 0< m) (small : 2*m ≤ 16000000) (room : Room 20 (2*m*h))
    (ns : need≤n) (hs : high≤ m*n) (lh : low≤high)
    (symm : same=true → y=x)
    (l : Inventory h m n f x a) (r : Inventory h m n g y b)
    (layout : ∀ s : Fin n, widthOK h m low high need s.val a b (table s.val))
    (accept : ∀ s<n, Delivered same h m s x y f g (table s)) :
    CheckedLayer h m n low high need f g table := by
  have points (s : ℕ) (lt : s<n) : Snapshot h m (table s) (diagonal h m s f g) := by
    have good : widthOK h m low high need s a b (table s) := layout ⟨s,lt⟩
    obtain ⟨_,span,bit,_,_,vol⟩ := good
    have totalMass : (table s).route.total = volume h m s f g := by
      rw [vol,bill,sumUp_eq,total,volume]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [(l i (by omega)).2,(r (s-i) (by omega)).2]
    have xx : Reads h m 20 s f x := fun i hi => (l i (hi.trans_lt lt)).1
    have yy : Reads h m 20 s g y := fun i hi => (r i (hi.trans_lt lt)).1
    rcases accept s lt with acc|other
    case inr => exact opening_record other (totalMass.trans (volume_eq _ _ _ _ _)) small
    unfold inputReady at acc
    have test := acc.whole
    rw [totalMass] at test
    obtain ⟨exactWord,fit⟩ := exactDiagonal symm xx yy room test
    rw [exactWord] at acc
    exact snapshot mp small le_rfl room bit (by omega) fit (totalMass.trans (volume_eq _ _ _ _ _)) acc
  refine ⟨mp,ns,hs,lh,points,?_,?_,?_,?_⟩
  · exact fun s ht => (layout ⟨s,ht⟩).1
  · exact fun s ht => (layout ⟨s,ht⟩).2.1
  · exact fun s ht => (layout ⟨s,ht.trans_le ns⟩).2.2.2.1 ht
  · exact fun s ht => (layout ⟨s,by omega⟩).2.2.2.2.1 ht


end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to join signed event streams and specialize the first power before the active band. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset

theorem event_add {f x y : ℕ→ℕ} (b a e : ℕ) (h : ∀ j, f j=x j+y j) (i : ℕ) :
    event b a e f i=event b a e x i+event b a e y i := by
  unfold event observed
  split_ifs <;> simp only [h,Nat.add_zero]

theorem mix {F X Y : Field} {h b a e : ℕ} {p q : Pulse}
    (left : Responds h b a e X p) (right : Responds h b a e Y q)
    (both : ∀ c<h, ∀ i, F c i=X c i+Y c i)
    (lx : ∀ c<h,∀ i,event b a e (X c) i ≤ 24*(2^20))
    (rx : ∀ c<h,∀ i,event b a e (Y c) i ≤ 24*(2^20)) :
    Responds h b a e F (p.add q) := by
  constructor
  · intro c hc
    simp only [Pulse.add,left.card c hc,right.card c hc,total,both c hc,sum_add_distrib]
  · intro c hc
    simp only [Pulse.add,left.prev c hc,right.prev c hc,momentSum,both c hc,mul_add,sum_add_distrib]
  · intro c hc i n
    simp only [Pulse.add,left.responds c hc,right.responds c hc,pack_add]
    exact pack_congr _ _ (fun j _ => (event_add b a e (both c hc) (i+j)).symm)
  · intro c hc i
    rw [event_add b a e (both c hc)]
    exact (Nat.add_le_add (lx _ hc i) (rx _ hc i)).trans_lt (by decide)

theorem initialRows {h m n a b e : ℕ} {F : Field} {x : Load} {l : LedgerFn} {book : ℕ→ℕ}
    (inv : Inventory h m n F x l)
    (fit : ∀ c<h,∀ j,F c j<2^20)
    (sm : m≤16000000) (bnd : m*n≤ a-b)
    (zero : ∀ c<h, ∀ i,m*n≤ i → F c i=0)
    (tests : ∀ i<n, heads h m 20 m (x i 20)=book i) :
    Responds h b a e F (initial m n b book) := by
  have leaf (j : ℕ) (hj : j<n) : book j=packed 160 h (fun c => price (shard m j F c) m) := by
    rw [←tests j hj,(inv j hj).1,lower_plane]
    have hb : Bounded 20 h (2*m) (extendRows m (shard m j F)) :=
      fun c hc => extend_fit (fun i _ => fit c hc _) _
    rw [head_eq (by omega) sm hb]
    apply pack_congr
    intro c _
    unfold price total m1
    exact congrArg₂ (·+·) (sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi)))
      (congrArg (fun z => 2^80*z) (sum_congr rfl (fun i hi => congrArg (i*·) (ite_eq_left (mem_range.mp hi)))))
  have read (j : ℕ) (hj : j<n) (c : ℕ) (hc : c<h) :
      atW 160 c (book j)=price (shard m j F c) m := by
    rw [leaf _ hj]
    exact get_eq _ (fun t ht => price_lt _ (by omega) (fun i _ => fit t ht _)) hc
  have full (c : ℕ) (hc : c<h) (W : ℕ→ℕ) :
      (∑ i ∈ range (a-b), W i * F c i) = ∑ j ∈ range n, ∑ i ∈ range m, W (m*j+i) * F c (m*j+i) := by
    rw [←sum_subset (range_mono bnd)]
    · exact group_sum _ _ _
    · intro i _ m0
      rw [zero c hc i (not_lt.mp (fun z => m0 (mem_range.mpr z))),mul_zero]
  have no (c : ℕ) (hc : c<h) (i : ℕ) : event b a e (F c) i=0 := by
    unfold event observed
    split_ifs <;> first | rfl | exact zero c hc _ (by omega)
  constructor
  · intro c hc
    have all := full c hc (fun _=>1)
    simp only [one_mul] at all
    simp only [initial,sumUp_eq,total]
    rw [all]
    apply sum_congr rfl
    intro j hj
    rw [read _ (mem_range.mp hj) _ hc]
    exact (price_dec (shard m j F c) sm (fun i _ => fit c hc _)).1
  · intro c hc
    simp only [initial,sumUp_eq,total,strict_eq,momentSum]
    rw [full c hc]
    apply sum_congr rfl
    intro j hj
    have r := price_dec (shard m j F c) sm (fun i _ => fit c hc _)
    rw [read _ (mem_range.mp hj) _ hc,r.1,r.2,plus_total,momentSum]
    apply sum_congr rfl
    intro i _
    rw [show m*j+b+i=b+(m*j+i) by omega]
    rfl
  · intro c hc i len
    simp [initial,packed,word,no c hc]
  · intro c hc i
    rw [no c hc];decide

end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to identify every signed event from the seven verified power streams. -/

namespace Astra.Meter
open Astra.Law Goldbach.PrimePilot Goldbach.PrimePilot.Group
open PrimePowerAP WordOps Packing Finset
noncomputable def counts (s : Spec) (a : ℕ) : Field :=
  fun k => BinTransfer.count s.q 1000000000 (binOf s) k a

def upTo (f : Field) (k n extra : ℕ) := ∑ i ∈ range n, (i+extra)*f k i

def chunk (f : Field) (front : Bool) (k j : ℕ) :=
  upTo f k (j-lag front k) (plus front k)

def partValue (f : Field) (side : Bool) (k j : ℕ) : ℤ :=
  let front := isAhead side k
  let val : ℤ := (420/k:ℕ)*chunk f front k j
  if front then -val else val

def flow (f : Field) (side : Bool) (j : ℕ) :=
  ∑ i ∈ range 7, partValue f side (i+1) j

def aim (f : Field) (j : ℕ) : Score := ⟨flow f false j, flow f true j⟩

theorem index_phase {i : ℕ} (le : i<7) (j : ℕ) (s : Spec) (a : ℕ) :
    gain i * (shortTerm s a (i+1) j (Astra.Law.side false i) : ℤ) =
       partValue (counts s a) false (i+1) (j+1) ∧
    -(gain i * (shortTerm s a (i+1) j (Astra.Law.side true i) : ℤ)) =
       partValue (counts s a) true (i+1) (j+1) := by
  have shape (a' : Bool) : shortTerm s a (i+1) j a' = chunk (counts s a) a' (i+1) (j+1) := rfl
  rw [shape,shape]
  unfold partValue
  interval_cases i <;> norm_num [gain,Astra.Law.side,isAhead]
  all_goals exact ⟨rfl,rfl⟩

theorem aim_eq (s : Spec) (a j : ℕ) :
    aim (counts s a) (j+1) = ⟨signed s a j false, -signed s a j true⟩ := by
  simp only [aim,flow,signed,←sum_neg_distrib,Score.mk.injEq]
  exact ⟨sum_congr rfl (fun _ hi => (index_phase (mem_range.mp hi) _ _ _).1.symm),
    sum_congr rfl (fun _ hi => (index_phase (mem_range.mp hi) _ _ _).2.symm)⟩

structure Correct (f : Field) (p : ℕ→Pulse) (c first finish : ℕ) : Prop where
  first_big : 7≤ first
  last_small : finish≤120000000
  startMass : ∀ k, 1≤k → k≤7 → (p k).previous c = total (f k) (first-k)
  startValue : ∀ k, 1≤k → k≤7 → (p k).integral c = upTo f k (first-k) 0
  window : ∀ k, 1≤k → k≤7 → ∀ i n, first-k ≤ i → i+n≤ finish →
    (p k).read c i n=packed bits n (fun t => f k (i+t))
  small : ∀ k, 1≤k → k≤7 → ∀ i, first-k ≤ i → i< finish → f k i < 2^26

theorem before_shift {s : Spec} {g : ResidueTable s.q} (ok : Aligned s g) (c k n : ℕ) :
    total (counts s (g.residue c) k) n=total (series s g k c) (n-k*s.base) := by
  let b := k*s.base
  by_cases hb : b≤n
  · have hz : (∑ i ∈ range b, counts s (g.residue c) k i)=0 :=
      sum_eq_zero fun _ hi => before ok (mem_range.mp hi)
    unfold total
    conv_lhs => rw [show n=b+(n-b) by omega,sum_range_add,hz,zero_add]
    exact sum_congr rfl fun _ _ => (series_eq ok _ _ _).symm
  · rw [show n-k*s.base=0 by change n-b=0;omega]
    unfold total
    rw [sum_range_zero]
    exact sum_eq_zero fun _ hi => before ok ((mem_range.mp hi).trans (lt_of_not_ge hb))

theorem obs_count {s : Spec} {g : ResidueTable s.q} (ok : Aligned s g) (c k i : ℕ) :
    observed (k*s.base) (series s g k c) i=counts s (g.residue c) k i := by
  unfold observed
  split
  next h =>
    exact (series_eq ok k c _).trans
      (congrArg (counts s (g.residue c) k) (Nat.add_sub_of_le h))
  next h => exact (before ok (lt_of_not_ge h)).symm

theorem certified {s : Spec} {g : ResidueTable s.q} (ok : Aligned s g)
    {p : ℕ→Pulse} {c first finish : ℕ} (hc : c< s.q-1)
    (low : 7≤ first) (high : finish≤120000000)
    (all : ∀ k, 1≤k → k≤7 → Responds (s.q-1) (k*s.base) (first-k) finish (series s g k) (p k)) :
    Correct (counts s (g.residue c)) p c first finish := by
  have ident (k i : ℕ) (hi : first-k≤ i) (ei : i< finish) :
      event (k*s.base) (first-k) finish (series s g k c) i=counts s (g.residue c) k i :=
    (ite_eq_left ⟨hi,ei⟩).trans (obs_count ok _ _ _)
  refine ⟨low,high,?_,?_,?_,?_⟩
  · exact fun k l u => ((all k l u).card c hc).trans (before_shift ok c k _).symm
  · intro k l u
    have h := initial_sum ok k c (first-k) 0
    rw [Nat.add_zero] at h
    exact ((all k l u).prev c hc).trans h.symm
  · intro k l u i n hi ei
    rw [(all k l u).responds c hc]
    exact pack_congr _ _ (fun j hj => ident k (i+j) (by omega) (by omega))
  · intro k l u i hi ei
    rw [←ident k i hi ei]
    exact (all k l u).bound c hc i

theorem cost_eq {n : ℕ} (f : ℕ→ℕ) (off : ℕ) (small : n≤2048)
    (fit : Fits 26 n f) :
    cost off (packed bits n f)=momentSum off f n := by
  have ml : total f n < 2^80-1 := by
    have b := total_cap (fun i hi => (fit i hi).le)
    omega
  have mu : m1 f n < 2^80-1 := by
    have b := total_cap (f:=fun i => i*f i) (n:=n)
      (fun i hi => Nat.mul_le_mul (hi.le.trans small) (fit i hi).le)
    exact b.trans_lt (by omega)
  have h := stat_exact f ml mu
  let r := 2^80-1
  have ez : mask bits=r := by rfl
  have rp : 0<r := by decide
  unfold cost
  dsimp only
  rw [ez,strict_eq]
  change Nat.mod (packed 80 n f) ((2^80-1)*(2^80-1)) / r +
    off* Nat.mod (Nat.mod (packed 80 n f) ((2^80-1)*(2^80-1))) r = _
  rw [h]
  change (total f n + r*m1 f n)/r + off*Nat.mod (total f n+r*m1 f n) r = _
  rw [show Nat.mod (total f n+r*m1 f n) r=total f n from
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt ml),
    Nat.add_mul_div_left _ _ rp,Nat.div_eq_of_lt ml,zero_add,plus_total]

end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the initial weighted sums and the advancing and lagged event windows. -/

namespace Astra.Meter
open Astra.Law PrimePowerAP WordOps Packing Finset

theorem upTo_append (f : Field) (k j n d : ℕ) :
    upTo f k (j+n) d = upTo f k j d + momentSum (j+d) (fun i => f k (j+i)) n := by
  rw [upTo,sum_range_add]
  exact congrArg (_+·) (sum_congr rfl (fun i _ => by rw [show j+i+d=j+d+i by omega]))

theorem chunk_append (f : Field) (k j n : ℕ) (a : Bool) (jl : k≤j) :
    chunk f a k (j+n) = chunk f a k j +
      momentSum (weight a j k) (fun i => f k (j-lag a k+i)) n := by
  have d : j+n-lag a k=j-lag a k+n := by cases a <;> simp [lag] <;> omega
  have o : j-lag a k+plus a k=weight a j k := by cases a <;> simp [lag,plus,weight]
  rw [chunk,d,upTo_append,o,chunk]

theorem translated (f : Field) (k t d : ℕ) :
    upTo f k t d = upTo f k t 0 + d * total (f k) t := by
  simp only [upTo,total,Nat.add_zero,add_mul,sum_add_distrib,mul_sum]

theorem start_ok {f : Field} {p : ℕ→Pulse} {c j endAt : ℕ} (ok : Correct f p c j endAt)
    (ej : j≤endAt) {m : ℕ} (mk : m<7) (u : Bool) :
    opening u p c j m = partValue f u (m+1) j := by
  let k := m+1
  have kp : 1≤k := Nat.succ_pos _
  have jb := ok.first_big
  have jk : k≤j := by unfold k;omega
  have small := ok.small k kp mk
  have eq : cost j ((p k).read c (j-k) k) =
      momentSum j (fun i => f k (j-k+i)) k := by
    rw [ok.window k kp mk _ k le_rfl (by omega)]
    exact cost_eq _ _ (by omega) (fun i hi => small _ (by omega) (by omega))
  have add : chunk f true k j = upTo f k (j-k) 0+k*total (f k) (j-k)+
      momentSum j (fun i => f k (j-k+i)) k := by
    have e := upTo_append f k (j-k) k k
    rw [Nat.sub_add_cancel jk,translated f k (j-k) k] at e
    exact e
  have ln : chunk f false k j = upTo f k (j-k) 0 := rfl
  unfold opening partValue
  dsimp only
  rw [ok.startValue k kp mk,ok.startMass k kp mk,eq]
  by_cases a : isAhead u k=true
  · change isAhead u (m+1) = true at a
    rw [a]
    simp only [ite_true]
    change chunk f true (m+1) j = _ at add
    rw [add]
  · have e : isAhead u k=false := Bool.eq_false_iff.mpr a
    change isAhead u (m+1) = false at e
    rw [e]
    simp only [Bool.false_eq_true,ite_false,Nat.cast_mul]
    rfl

theorem begins_eq {f : Field} {p : ℕ→Pulse} {c j last : ℕ} (ok : Correct f p c j last)
    (ej : j≤last) : begins p c j=aim f j := by
  unfold begins aim flow
  exact congrArg₂ Score.mk
    (sum_congr rfl (fun _ h => start_ok ok ej (mem_range.mp h) false))
    (sum_congr rfl (fun _ h => start_ok ok ej (mem_range.mp h) true))

structure Sheet (f : Field) (J K : ℕ) (data : ℕ→ℕ) : Prop where
  first : 7≤J
  last : J+K ≤ 120000000
  exactWord : ∀ k, 1≤k → k≤7 → data k=packed bits (K+k) (fun t => f k (J-k+t))
  bound : ∀ k, 1≤k → k≤7 → ∀ i, J-k ≤ i → i<J+K → f k i < 2^26

theorem printSheet {f : Field} {p : ℕ→Pulse} {c j last : ℕ} (ok : Correct f p c j last)
    {J K : ℕ} (jl : j≤J) (jr : J+K≤last) : Sheet f J K (block p c J K) := by
  have first := ok.first_big
  have finish := ok.last_small
  refine ⟨by omega,by omega,?_,?_⟩
  · intro k l u
    exact ok.window _ l u (J-k) (K+k) (by omega) (by omega)
  · intro k l u i il iu
    exact ok.small _ l u i (by omega) (by omega)

def item (f : Field) (u : Bool) (k j i : ℕ) := f k (j-lag (isAhead u k) k+i)
def gainLo (f : Field) (u : Bool) (k j i : ℕ) :=
  if isAhead u k then 0 else item f u k j i*((420/k)*(j-k))
def lossHi (f : Field) (u : Bool) (k j n i : ℕ) :=
  if isAhead u k then item f u k j i*((420/k)*(j+k+n-1)) else 0

theorem part_step (f : Field) (side : Bool) (j k n : ℕ) (jk : k≤j) :
    partValue f side k (j+n) = partValue f side k j +
      (if isAhead side k then -(((420/k)*momentSum (weight true j k) (item f side k j) n:ℕ):ℤ)
       else (((420/k)*momentSum (weight false j k) (item f side k j) n:ℕ):ℤ)) := by
  unfold partValue item
  simp only [chunk_append _ _ _ _ _ jk]
  cases h : isAhead side k <;> simp [mul_add] <;> ring

theorem part_rough (f : Field) (u : Bool) (j k i n : ℕ) (jk : k≤j) (hi : i<n) :
    (total (gainLo f u k j) (i+1):ℤ)-total (lossHi f u k j n) (i+1) ≤
    partValue f u k (j+(i+1))-partValue f u k j := by
  rw [part_step _ _ _ _ _ jk,add_sub_cancel_left]
  unfold gainLo lossHi
  cases h : isAhead u k
  · simp only [Bool.false_eq_true,ite_false,total,sum_const_zero,Nat.cast_zero,sub_zero,weight]
    apply Nat.cast_le.mpr
    rw [momentSum,mul_sum]
    apply sum_le_sum
    intro t _
    rw [mul_comm _ (420/k*_ : ℕ),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · simp only [ite_true,total,sum_const_zero,Nat.cast_zero,zero_sub,neg_le_neg_iff,weight]
    apply Nat.cast_le.mpr
    rw [momentSum,mul_sum]
    apply sum_le_sum
    intro t ht
    have := mem_range.mp ht
    rw [mul_comm (item f u k j t) (420/k*_ : ℕ),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

variable {J K start n : ℕ} {f : Field} {data : ℕ→ℕ}

theorem eventFits (sheet : Sheet f J K data) (inside : start+n≤K)
    (u : Bool) {k : ℕ} (l : 1≤k) (b : k≤7) : Fits 26 n (item f u k (J+start)) := by
  have := sheet.first
  intro i hi
  apply sheet.bound _ l b <;> unfold lag <;> split <;> omega

theorem subData (sheet : Sheet f J K data) (inside : start+n≤K)
    (u : Bool) {k : ℕ} (l : 1≤k) (b : k≤7) :
    cut bits n (start+(if isAhead u k then k else 0)) (data k) =
    packed bits n (item f u k (J+start)) := by
  have := sheet.first
  have small : Fits bits (K+k) (fun t => f k (J-k+t)) :=
    fun t ht => (sheet.bound k l b _ (by omega) (by omega)).trans_le (by decide : 2^26 < 2^bits).le
  rw [sheet.exactWord k l b,subword _ small (by split <;> omega)]
  apply pack_congr
  intro i _
  unfold item lag
  exact congrArg (f k) (by split <;> omega)

end Astra.Meter
end

section
/- Apache License 2.0. Based on @wanyank packed lane comparison and the Astra pilot.
Codex, 2026-12-12. Modified to test two integer inequalities simultaneously at every point of a page. -/

namespace Astra.Meter
open PrimePowerAP Packing WordOps Finset

theorem cumulative_bound {n : ℕ} (le : n≤2048) (f : ℕ→ℕ) (small : ∀ i<n, f i ≤ 2^65) :
    total f n < 2^bits-1 := by
  have := total_cap small
  unfold bits
  omega

theorem accumulated {n : ℕ} (le : n≤2048) (f : ℕ→ℕ) (small : ∀ i<n, f i ≤ 2^65) :
    advance n (packed bits n f) = packed bits n (cumulative f) := by
  have h := cumulative_bound le f small
  change ((Nat.mod _ ((1 <<< bits)-1) <<< (bits*n))-_) / ((1 <<< bits)-1) = _
  simp only [Nat.one_shiftLeft]
  exact prefix_eq (by decide) f _ h

theorem integer_ramp (n : ℕ) (le : n≤2048) :
    advance n (Astra.ones bits n)-Astra.ones bits n = packed bits n id := by
  have one : Astra.ones bits n = packed bits n (fun _ => 1) := ones_eq _ _ (by decide)
  rw [one,accumulated le _ (by intros;decide)]
  have h : cumulative (fun _ => 1) = Nat.succ := by funext i; simp [cumulative,total]
  rw [h,pack_sub _ _ _ _ (by intro i _;omega)]
  exact pack_congr _ _ fun i _ => by simp

def evalSide (a b : ℕ) (f : ℕ→ℕ) (i : ℕ) := a+i*b+cumulative f i

theorem tightSum {n : ℕ} (le : n≤2048) (f : ℕ→ℕ) (small : ∀ i<n, f i ≤ 2^65)
    (a b : ℕ) (ca : a≤2^74) (cb : b≤2^64) (i : ℕ) (hi : i<n) :
    evalSide a b f i < 2^(bits-1) := by
  have r : cumulative f i ≤ (i+1)*2^65 :=
    total_cap (fun k hk => small k (by omega))
  have y := Nat.mul_le_mul hi.le cb
  have z := Nat.mul_le_mul_left i cb
  unfold evalSide bits
  omega

theorem sumEval {n : ℕ} (le : n≤2048) (f : ℕ→ℕ) (small : ∀ i<n, f i ≤ 2^65) (a b : ℕ) :
    Astra.ones bits n*a+(advance n (Astra.ones bits n)-Astra.ones bits n)*b+
      advance n (packed bits n f) = packed bits n (evalSide a b f) := by
  rw [integer_ramp _ le,accumulated le _ small]
  have one : Astra.ones bits n*a = packed bits n (fun _ => a) := constant_eq _ _ _ (by decide)
  rw [one,pack_scale,pack_add,pack_add]
  rfl

theorem tags_sound {n : ℕ} {a b : ℤ} (v : Out)
    (le : n≤2048) (f g : ℕ→ℕ)
    (sf : ∀ i<n, f i ≤ 2^65) (sg : ∀ i<n, g i ≤ 2^65)
    (p : v.pos=packed bits n f) (m : v.neg=packed bits n g)
    (ok : tags n a b v = true) (i : ℕ) (hi : i<n) :
    0≤a+i*b+(cumulative f i:ℤ)-cumulative g i := by
  simp only [tags,strict_eq,p,m,sumEval le f sf,sumEval le g sg] at ok
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ca,cb⟩ := of_decide_eq_true bounds
  have ca' := abs_le.mp ca
  have cb' := abs_le.mp cb
  have guard : Astra.ones bits n <<< (bits-1)=WordOps.ones bits n * 2^(bits-1) :=
    Nat.shiftLeft_eq _ _
  rw [guard] at test
  have lhs := tightSum le f sf a.toNat b.toNat (by omega) (by omega)
  have rhs := tightSum le g sg (-a).toNat (-b).toNat (by omega) (by omega)
  have h := tagged_le (by decide : 0<bits) _ _ rhs lhs (beq_iff_eq.mp test) hi
  unfold evalSide at h
  have hh : (((-a).toNat:ℤ)+i*((-b).toNat:ℤ)+cumulative g i) ≤
      ((a.toNat:ℤ)+i*(b.toNat:ℤ)+cumulative f i) := by exact_mod_cast h
  have r : (b.toNat:ℤ)-(-b).toNat=b := by omega
  have s : (a.toNat:ℤ)-(-a).toNat=a := by omega
  linarith only [hh,s,congrArg (fun z : ℤ => (i:ℤ)*z) r]
end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to advance the exact signed moments and compare each restricted sum against the conservative event charges. -/

namespace Astra.Meter
open Astra.Law PrimePowerAP WordOps Packing Finset

def riseTotal (f : Field) (u : Bool) (j k i : ℕ) :=
  ∑ m ∈ range k, gainLo f u (m+1) j i

def fallTotal (f : Field) (u : Bool) (j n k i : ℕ) :=
  ∑ m ∈ range k, lossHi f u (m+1) j n i

def sectionVal (f : Field) (side : Bool) (j k : ℕ) :=
  ∑ i ∈ range k, partValue f side (i+1) j

structure Encoded (f : Field) (u : Bool) (j n k : ℕ) (z : Out) : Prop where
  more : z.more = sectionVal f u (j+n) k - sectionVal f u j k
  pos : z.pos = packed bits n (riseTotal f u j k)
  neg : z.neg = packed bits n (fallTotal f u j n k)

theorem sums_rough (f : Field) (u : Bool) {n j i : ℕ} (jk : 7≤j) (hi : i<n) :
    (cumulative (riseTotal f u j 7) i:ℤ) - cumulative (fallTotal f u j n 7) i ≤
      flow f u (j+(i+1))-flow f u j := by
  have left : cumulative (riseTotal f u j 7) i =
      ∑ m ∈ range 7, total (gainLo f u (m+1) j) (i+1) := by
    simp only [cumulative,total,riseTotal]
    rw [sum_comm]
  have right : cumulative (fallTotal f u j n 7) i =
      ∑ m ∈ range 7, total (lossHi f u (m+1) j n) (i+1) := by
    simp only [cumulative,total,fallTotal]
    rw [sum_comm]
  rw [left,right,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib,flow,flow,←sum_sub_distrib]
  apply sum_le_sum
  intro m hm
  have := mem_range.mp hm
  exact part_rough f u j (m+1) i n (by omega) hi

theorem applyEvent {f : Field} {side : Bool} {j n m : ℕ} {z : Out}
    (ok : Encoded f side j n m z) (small : n≤2048) (jk : m+1≤j)
    (fit : Fits 26 n (item f side (m+1) j)) :
    Encoded f side j n (m+1)
      (account z (packed bits n (item f side (m+1) j)) (m+1) j n (isAhead side (m+1))) := by
  have plus : riseTotal f side j (m+1) = fun i => riseTotal f side j m i+
      gainLo f side (m+1) j i := by funext i;exact sum_range_succ _ _
  have minus : fallTotal f side j n (m+1) = fun i => fallTotal f side j n m i+
      lossHi f side (m+1) j n i := by funext i;exact sum_range_succ _ _
  have bump : sectionVal f side (j+n) (m+1) - sectionVal f side j (m+1) =
      z.more + (partValue f side (m+1) (j+n) - partValue f side (m+1) j) := by
    rw [ok.more]
    unfold sectionVal
    rw [sum_range_succ,sum_range_succ _ (m)]
    ring
  constructor
  · rw [bump,part_step _ _ _ _ _ jk]
    simp only [account,cost_eq _ _ small fit]
    cases he : isAhead side (m+1) <;> simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  · rw [plus,←pack_add]
    simp only [account,gainLo]
    cases he : isAhead side (m+1) <;> simp only [ite_true,Bool.false_eq_true,ite_false,ok.pos,
      weight,pack_scale]
    all_goals first | rfl | simp [packed,word,gainLo,lossHi,he]
  · rw [minus,←pack_add]
    simp only [account,lossHi]
    cases he : isAhead side (m+1) <;> simp only [ite_true,Bool.false_eq_true,ite_false,ok.neg,
      weight,pack_scale]
    all_goals first | rfl | simp [packed,word,gainLo,lossHi,he]

variable {J K start n : ℕ} {f : Field} {data : ℕ→ℕ}

theorem calculated (sheet : Sheet f J K data) (inside : start+n≤K)
    (small : n≤2048) (u : Bool) {k : ℕ} (bound : k≤7) :
    Encoded f u (J+start) n k (calculate data u (J+start) start n k) := by
  induction k with
  | zero =>
    constructor <;> simp [calculate,sectionVal,packed,word,fallTotal,riseTotal]
  | succ k ih =>
    have low := sheet.first
    rw [calculate,strict_eq]
    rw [subData sheet inside u (Nat.succ_pos k) bound]
    exact applyEvent (ih (by omega)) small (by omega)
      (eventFits sheet inside u (Nat.succ_pos k) bound)

theorem credit_limit (sheet : Sheet f J K data) (inside : start+n≤K)
    (u : Bool) (i : ℕ) (hi : i<n) :
    riseTotal f u (J+start) 7 i ≤ 2^65 ∧ fallTotal f u (J+start) n 7 i ≤ 2^65 := by
  have e := sheet.last
  have bound (k t : ℕ) (hl : 1≤k) (hk : k≤7) (ht : t≤120000008) :
      item f u k (J+start) i * (420/k*t) ≤ 2^26*(420*120000008) :=
    Nat.mul_le_mul (eventFits sheet inside u hl hk _ hi).le
      (Nat.mul_le_mul (Nat.div_le_self _ _) ht)
  constructor <;> apply le_trans (total_cap (L:=2^26*(420*120000008)) ?_) (by decide)
  · intro k hk
    unfold gainLo
    split
    · exact Nat.zero_le _
    · exact bound _ _ (by omega) hk (by omega)
  · intro k hk
    unfold lossHi
    split
    · exact bound _ _ (by omega) hk (by omega)
    · exact Nat.zero_le _

theorem finish_value (sheet : Sheet f J K data) (inside : start+n≤K)
    (small : n≤2048) (u : Bool) :
    flow f u (J+start)+(calculate data u (J+start) start n 7).more =
      flow f u (J+start+n) := by
  rw [(calculated sheet inside small u le_rfl).more]
  change _+ (flow _ _ _ - flow _ _ _) = _
  omega

theorem earn (sheet : Sheet f J K data) (inside : start+n≤K)
    (small : n≤2048) (u : Bool) (a b : ℤ)
    (ok : tags n (a+flow f u (J+start)) b (calculate data u (J+start) start n 7) = true)
    (i : ℕ) (hi : i<n) :
    0 ≤ a+i*b+flow f u (J+start+(i+1)) := by
  have e := calculated sheet inside small u le_rfl
  have v := tags_sound _ small _ _
    (fun t ht => (credit_limit sheet inside u t ht).1)
    (fun t ht => (credit_limit sheet inside u t ht).2) e.pos e.neg ok i hi
  have c := sheet.first
  have lhs := sums_rough f u (show 7≤J+start by omega) hi
  omega

end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to preserve the exact scaled bounds on each subinterval and each directed affine ramp. -/

namespace Astra.Meter
open Astra.Distance Goldbach.PrimePilot.Bucket

def Guaranteed (r : Row) (j t : ℕ) (v : Score) : Prop :=
  let f := r.fee (t/1000000000)
  0 ≤ f.sl ∧ 0 ≤ f.su ∧
    0 ≤ divs r*v.l + rise r.h r.d j f.sl*t + cl r f t ∧
    0 ≤ divs r*v.u - rise r.h r.d (j+1) f.su*t + cu r f t

structure Ranges (r : Row) (first stop : ℕ) : Prop where
  hp : 0<r.h
  dp : 0<r.d
  lo : 106233856 ≤ r.d*first
  hi : r.d*stop<115933184
  atEdge : ∀ k, 106233856≤k → k<115933184 → r.x k=Law.tick k
  same : ∀ x y t : ℕ, x≤t → t≤y → y≤top →
    (r.fee (x/1000000000)).card=(r.fee (y/1000000000)).card →
    r.fee (t/1000000000)=r.fee (x/1000000000)

theorem cost_monotone (r : Row) (c : Amount) {x y : ℕ} (le : x≤y) :
    cl r c x≤cl r c y ∧ cu r c x≤cu r c y := by
  have hl : (Nat.sqrt x:ℤ)≤Nat.sqrt y := by exact_mod_cast Nat.sqrt_le_sqrt le
  have pos : 0 ≤ (D:ℤ)*r.h := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (by omega) pos,
    mul_le_mul_of_nonneg_left (by omega) pos⟩

theorem flags {r : Row} {j : ℕ} {f : Amount} (ok : safeFlags r j f = true) :
    0≤ f.sl ∧ 0≤ f.su ∧ 0≤rise r.h r.d j f.sl ∧ 0≤rise r.h r.d (j+1) f.su :=
  of_decide_eq_true ok

theorem exact_point {r : Row} {j x y t : ℕ} {v : Score}
    (ok : exactAt r j x y v = true) (xl : x≤t) (yu : t≤y) : Guaranteed r j t v := by
  simp only [exactAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,eq⟩,sign⟩,l,u⟩ := ok
  obtain ⟨a,b,lower,upper⟩ := flags sign
  have fee : t/1000000000 = x/1000000000 := by omega
  have lt : (x:ℤ) ≤ t := by exact_mod_cast xl
  have ut : (t:ℤ) ≤ y := by exact_mod_cast yu
  have sm := cost_monotone r (r.fee (x/1000000000)) xl
  unfold Guaranteed
  rw [fee]
  exact ⟨a,b,by linarith only [l,sm.1,mul_le_mul_of_nonneg_left lt lower],
    by linarith only [u,sm.2,mul_le_mul_of_nonneg_left ut upper]⟩

theorem individual_ok {r : Row} {j a b t : ℕ} {v : Score}
    (ok : individual r j a b v = true) (lo : bot≤t) (hi : t≤top) (xl : a≤t) (yu : t≤b) :
    Guaranteed r j t v := by
  unfold individual at ok
  dsimp only at ok
  split at ok
  · obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp ok
    by_cases cut : (max bot a/1000000000+1)*1000000000≤t
    · exact exact_point u cut (by omega)
    · exact exact_point l (by omega) (by omega)
  · exact exact_point ok (by omega) (by omega)

theorem floor_sum {A B s i d : ℤ} (dp : 0<d) (ip : 0≤ i) (ok : 0≤A/d+s+i*(B/d)) :
    0≤A+i*B+d*s := by
  have ma : A/d*d ≤ A := Int.ediv_mul_le A dp.ne'
  have mb : B/d*d ≤ B := Int.ediv_mul_le B dp.ne'
  have left := mul_nonneg ok dp.le
  linarith only [ma,mul_le_mul_of_nonneg_left mb ip,left]

theorem turn_add (r : Row) (j i : ℕ) (f : ℤ) :
    rise r.h r.d (j+i) f=rise r.h r.d j f+i*((r.h:ℤ)*420*f*r.d) := by
  simp only [rise,Nat.cast_add]
  ring

theorem lower_exact {r : Row} {j i x t : ℕ} {v : Amount} {s : ℤ}
    (dp : 0<divs r) (sa : 0≤v.sl) (sm : 0≤rise r.h r.d j v.sl)
    (lo : x+stepLow r.d x*i≤t)
    (check : 0≤(rise r.h r.d j v.sl*x+cl r v x)/divs r+
      i*((rise r.h r.d j v.sl*stepLow r.d x+((r.h:ℤ)*420*v.sl*r.d)*x)/divs r)+s) :
    0 ≤ divs r*s + rise r.h r.d (j+i) v.sl*t + cl r v t := by
  rw [add_right_comm] at check
  have hr := floor_sum dp (Nat.cast_nonneg i) check
  have lt : (x:ℤ)+(stepLow r.d x:ℤ)*i≤t := by exact_mod_cast lo
  have l : x≤t := by omega
  have tl : (x:ℤ)≤t := by exact_mod_cast l
  have mf := mul_le_mul_of_nonneg_left lt sm
  have df := mul_le_mul_of_nonneg_left tl
    (show 0 ≤ (i:ℤ)*((r.h:ℤ)*420*v.sl*r.d) by positivity)
  rw [turn_add r]
  linarith only [hr,mf,df,(cost_monotone r v l).1]

theorem upper_exact {r : Row} {j i x y z t n : ℕ} {v : Amount} {s : ℤ}
    (dp : 0<divs r) (sa : 0≤v.su) (sm : 0≤rise r.h r.d (j+1) v.su)
    (lo : x≤t) (hi : t≤y+stepHigh r.d z*i) (ni : i<n)
    (check : 0≤(cu r v x-rise r.h r.d (j+1) v.su*y)/divs r+
      i*((-rise r.h r.d (j+1) v.su*stepHigh r.d z-
        ((r.h:ℤ)*420*v.su*r.d)*((y:ℤ)+stepHigh r.d z*((n:ℤ)-1)))/divs r)+s) :
    0 ≤ divs r*s - rise r.h r.d (j+i+1) v.su*t + cu r v t := by
  rw [add_right_comm] at check
  have hr := floor_sum dp (Nat.cast_nonneg i) check
  have ht : (t:ℤ)≤(y:ℤ)+(stepHigh r.d z:ℤ)*i := by exact_mod_cast hi
  have hs := mul_le_mul_of_nonneg_left ht sm
  have cp : (t:ℤ)≤y+stepHigh r.d z*((n:ℤ)-1) := ht.trans (by
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _))
  have df := mul_le_mul_of_nonneg_left cp
    (show 0 ≤ (i:ℤ)*((r.h:ℤ)*420*v.su*r.d) by positivity)
  rw [show j+i+1=j+1+i by omega,turn_add r]
  linarith only [hr,hs,df,(cost_monotone r v lo).2]
end Astra.Meter
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to transport every page and boundary case to the scaled inequality on all integral arguments. -/

namespace Astra.Meter
open Goldbach.PrimePilot.Bucket Astra.Law Astra.Distance

def Covered (r : Row) (f : Field) (j : ℕ) : Prop :=
  ∀ t, bot≤t → t≤top → tick (r.d*j)<t → t≤tick (r.d*(j+1)) → Guaranteed r j t (aim f (j+1))

variable {J K offset n : ℕ} {f : Field} {data : ℕ→ℕ} {r : Row} {first stop : ℕ}

theorem Ranges.closed (ok : Ranges r first stop) {j : ℕ} (lo : first≤j) (hi : j≤ stop) :
    r.x (r.d*j) = tick (r.d*j) :=
  ok.atEdge _ (ok.lo.trans (Nat.mul_le_mul_left _ lo)) ((Nat.mul_le_mul_left _ hi).trans_lt ok.hi)

theorem bulk_ok (frame : Ranges r first stop) (sheet : Sheet f J K data)
    (inside : offset+n≤K) (small : n≤2048)
    (ok : bulk r (J+offset) n (tick (r.d*(J+offset))+1) (tick (r.d*(J+offset+1)))
      (tick (r.d*(J+offset+n))) (aim f (J+offset))
      (calculate data false (J+offset) offset n 7)
      (calculate data true (J+offset) offset n 7) = true) (i : ℕ) (it : i<n) :
    Covered r f (J+offset+i) := by
  let j := J+offset
  let x := tick (r.d*j)+1
  let y := tick (r.d*(j+1))
  let z := tick (r.d*(j+n))
  let v := r.fee (x/1000000000)
  have hp := frame.hp
  have dp : 0<divs r := by
    have := frame.dp
    unfold divs
    positivity
  simp only [bulk,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,hz,hc⟩,sign⟩,l⟩,u⟩ := ok
  obtain ⟨sl,su,lowerPos,upperPos⟩ := flags sign
  unfold lower at l
  unfold upper at u
  simp only [aim] at l u
  have left := earn sheet inside small false _ _ l i it
  have right := earn sheet inside small true _ _ u i it
  intro t _ _ before after
  have hx : x+stepLow r.d x*i≤t := (forward (j:=j) (d:=r.d) i).trans before
  have ht : x≤t := (Nat.le_add_right _ _).trans hx
  have hy : t≤y+stepHigh r.d z*i := after.trans (backward (n:=n) it)
  have ht' : t≤z := after.trans (tick_mono (Nat.mul_le_mul_left _ (by unfold j;omega)))
  have price : r.fee (t/1000000000)=v := frame.same x z t ht ht' hz hc
  unfold Guaranteed
  rw [price]
  refine ⟨sl,su,?_,?_⟩
  · apply lower_exact dp sl lowerPos hx
    rw [show J+offset+i+1=J+offset+(i+1) by omega]
    exact left
  · apply upper_exact dp su upperPos ht hy it
    rw [show J+offset+i+1=J+offset+(i+1) by omega]
    exact right

theorem final_step (sheet : Sheet f J K data) (inside : offset+n≤K) (small : n≤2048) :
    Score.mk ((aim f (J+offset)).l + (calculate data false (J+offset) offset n 7).more)
       ((aim f (J+offset)).u + (calculate data true (J+offset) offset n 7).more) =
       aim f (J+offset+n) :=
  congrArg₂ Score.mk (finish_value sheet inside small false) (finish_value sheet inside small true)

theorem pageSound (frame : Ranges r first stop) (sheet : Sheet f J K data)
    (lo : first≤J) (up : J+K≤ stop) (inside : offset+n≤K) (nz : 0<n) (small : n≤2048)
    (ok : boundaryAt r (J+offset) n (aim f (J+offset))
      (calculate data false (J+offset) offset n 7)
      (calculate data true (J+offset) offset n 7) = true) (i : ℕ) (it : i<n) :
    Covered r f (J+offset+i) := by
  unfold boundaryAt at ok
  dsimp only at ok
  rw [frame.closed (j:=J+offset) (by omega) (by omega),
    frame.closed (j:=J+offset+1) (by omega) (by omega),
    frame.closed (j:=J+offset+n) (by omega) (by omega)] at ok
  by_cases one : n=1
  · subst n
    rw [ite_eq_left rfl,final_step sheet inside small] at ok
    rw [show i=0 by omega,Nat.add_zero]
    intro t h t1 l u
    exact individual_ok ok h t1 l u
  · rw [ite_eq_right one] at ok
    exact bulk_ok frame sheet inside small ok i it

theorem check_all (frame : Ranges r first stop) (sheet : Sheet f J K data)
    (lo : first≤J) (up : J+K≤ stop) (finish : Score) (d path start : ℕ)
    (ok : check r data J K finish d path start (aim f (J+start))=true) :
    finish=aim f (J+K) ∧ ∀ j,J+start ≤ j → j<J+K → Covered r f j := by
  induction d generalizing path start with
  | zero =>
    rw [check,decide_eq_true_eq] at ok
    obtain ⟨rfl,e⟩ := ok
    exact ⟨e.symm,fun j a b => by omega⟩
  | succ d ih =>
    rw [check] at ok
    dsimp only at ok
    split at ok
    next tests =>
      obtain ⟨nz,cutoff,inside⟩ := tests
      split at ok
      next good =>
        rw [final_step sheet inside cutoff,Nat.add_assoc J start] at ok
        obtain ⟨e,h⟩ := ih _ _ ok
        refine ⟨e,?_⟩
        intro j a b
        by_cases lt : j < J+start+take 12 path
        · have x := pageSound frame sheet lo up inside nz cutoff good (j-(J+start)) (by omega)
          rwa [Nat.add_sub_of_le a] at x
        · exact h j (by omega) b
      next => contradiction
    next => contradiction

theorem trail_ok {p : ℕ→Pulse} {c j e : ℕ} {a v : Score}
    (frame : Ranges r first stop) (basis : Correct f p c first stop)
    (run : Trail r p c j e a v) (lo : first≤j) (up : e≤ stop) (seed : a=aim f j) :
    v=aim f e ∧ ∀ t,j≤t → t<e → Covered r f t := by
  have mono {j e : ℕ} {a v : Score} (r0 : Trail r p c j e a v) : j ≤ e := by
    induction r0 with
    | leaf => omega
    | add x y l r => exact l.trans r
  induction run with
  | leaf j n d path start finish ok =>
    subst start
    exact check_all frame (printSheet basis lo up) lo up _ _ _ 0 ok
  | @add j k l a b w one two left right =>
    obtain ⟨bh,head⟩ := left lo ((mono two).trans up) seed
    obtain ⟨wh,tail⟩ := right (lo.trans (mono one)) up bh
    exact ⟨wh,fun t ht hu => if h : t<k then head t ht h else tail t (by omega) hu⟩

theorem cert_envelope {p : ℕ→Pulse} {c : ℕ}
    (frame : Ranges r first stop) (basis : Correct f p c first stop)
    (nonempty : first ≤ stop) (run : Completed r p c first stop) :
    ∀ j, first ≤ j → j< stop → Covered r f j := by
  obtain ⟨_,h⟩ := run
  exact (trail_ok frame basis h le_rfl le_rfl (begins_eq basis nonempty)).2
end Astra.Meter
end

section
/- Apache License 2.0. Based on the finite Abel comparison of @albertlong007 and the Astra prime project.
Codex, 2026-12-12. Modified to derive the exact von Mangoldt inequality from the checked trail and the rational ledger. -/

namespace Astra.Final
open Astra.Meter Astra.Distance Astra.Law PrimePowerAP
open Goldbach.PrimePilot Goldbach.PrimePilot.Bucket Goldbach.PrimePilot.Group

theorem realize {q d E j x : ℕ} (hp : 1<q) (p : Amount) (l u : ℤ) (ψ : ℝ)
    (scaledLo : (floorLine (q-1) d E j x p l : ℝ) ≤ D*(↑(q-1:ℕ):ℝ)*ψ-D*(x:ℝ))
    (scaledHi : D*(↑(q-1:ℕ):ℝ)*ψ-D*(x:ℝ) ≤ (ceilLine (q-1) d E j x p u:ℝ))
    (L : 0≤ floorLine (q-1) d E j x p l + (D:ℤ)*(↑(q-1:ℕ):ℤ)*(4*(Nat.sqrt x:ℤ)))
    (U : ceilLine (q-1) d E j x p u ≤ (D:ℤ)*(↑(q-1:ℕ):ℤ)*(4*(Nat.sqrt x:ℤ))) :
    |ψ-x/(↑(q-1:ℕ):ℝ)|≤4*Real.sqrt x := by
  have h : (0:ℝ)<(↑(q-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have r : (Nat.sqrt x:ℝ) ≤ Real.sqrt x := by
    have v : (Nat.sqrt x:ℝ)^2 ≤ x := by
      exact_mod_cast (show (Nat.sqrt x)^2 ≤ x by rw [pow_two]; exact Nat.sqrt_le _)
    simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt v
  have root := mul_le_mul_of_nonneg_left r (show (0:ℝ)≤4 by norm_num)
  have scale := mul_le_mul_of_nonneg_left root (show 0 ≤ (D:ℝ)*(↑(q-1:ℕ):ℝ) by positivity)
  have ll := Int.cast_nonneg (R:=ℝ) L
  have uu := (Int.cast_le (R:=ℝ)).mpr U
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at ll uu
  apply center_scaled h
  · linarith only [ll,scale,scaledLo]
  · exact scaledHi.trans (uu.trans scale)

noncomputable def frame (h d E : ℕ) (fee : ℕ→Amount) : Row :=
  ⟨h,d,E,fee,boundary⟩

theorem to_real {s : Spec} [NeZero s.q] {f : ℕ→ℕ→ℕ} {ρ : ℚ} {E x a j : ℕ}
    (ok : Sound s) (hp : Nat.Prime s.q) (ha : a< s.q) (hc : a.Coprime s.q)
    (rank : Rank.RankCorrect s.q LogShort.wheel f)
    (den : Density.ErrorBound s.q LogShort.wheel (ρ:ℝ) (E:ℝ))
    (fees : ℕ→Amount) (table : ∀ t ≤ 1000, fees t=tabulate s.q a P f ρ t)
    (xl : 10^11<x) (xu : x≤10^12) (sel : j=binOf s x)
    (nz : R≤j*s.d)
    (okline : Guaranteed (frame (s.q-1) s.d E fees) j x (aim (counts s a) (j+1))) :
    |Abel.psi s.q a x - x/(s.q.totient:ℝ)|≤4*Real.sqrt x := by
  let v := fees (x/1000000000)
  rw [aim_eq] at okline
  dsimp only [Guaranteed,divs,cl,cu,frame] at okline
  obtain ⟨sl,su,left,right⟩ := okline
  have e := scaled ok ha hc xl xu sel rank den (table (x/1000000000) (by omega)) nz sl su
  rw [Nat.totient_prime hp]
  apply realize ok.qp v (signed s a j false) (signed s a j true) _ e.1 e.2
  · unfold floorLine v
    linarith only [left]
  · unfold ceilLine v
    linarith only [right]

theorem finish_prime {s : Spec} [NeZero s.q] {g : ResidueTable s.q}
    {f : ℕ→ℕ→ℕ} {ρ : ℚ} {E first limit : ℕ}
    (ok : Aligned s g) (hp : Nat.Prime s.q)
    (rank : Rank.RankCorrect s.q LogShort.wheel f)
    (den : Density.ErrorBound s.q LogShort.wheel (ρ:ℝ) (E:ℝ))
    (fees : ℕ→ℕ→Amount)
    (bill : ∀ a< s.q, a.Coprime s.q → ∀ t ≤ 1000, fees a t=tabulate s.q a P f ρ t)
    (small : first=106235160/s.d)
    (big : limit=115892902/s.d+1)
    (low : 106233856 ≤ s.d*first)
    (high : s.d*limit < 115933184)
    (start : 7≤ first) (bottom : first≤limit) (top' : limit≤120000000)
    (rows : ℕ→Pulse)
    (ready : ∀ k, 1≤k → k≤7 → Responds (s.q-1) (k*s.base) (first-k) limit (series s g k) (rows k))
    (done : ∀ c< s.q-1,
      Completed (frame (s.q-1) s.d E (fees (g.residue c))) rows c first limit) :
    ∀ a : ℕ, a< s.q → a.Coprime s.q → ∀ x : ℕ, 10^11<x → x≤10^12 →
      |Abel.psi s.q a x - x/(s.q.totient:ℝ)|≤4*Real.sqrt x := by
  intro a ha hc x xl xu
  obtain ⟨hc0,ids,_⟩ := ok.validG ⟨a,ha⟩ hc
  let c := g.lookup a
  have clt : c<g.count := hc0
  have cn : c< s.q-1 := by rw [←ok.order]; exact clt
  have id : a=g.residue c := (ids ⟨c,clt⟩).mpr rfl
  have tv := bill a ha hc
  have win : Completed (frame (s.q-1) s.d E (fees a)) rows c first limit := by
    rw [id]
    exact done c cn
  have ranges : Ranges (frame (s.q-1) s.d E (fees a)) first limit := by
    refine ⟨Nat.sub_pos_of_lt ok.qp,ok.dp,low,high,fun _ => boundary_eq,?_⟩
    intro v w t x1 x2 cap same
    unfold top at cap
    exact flat_fee _ tv (Nat.div_le_div_right x1) (Nat.div_le_div_right x2) (by omega) same
  have active : Correct (counts s a) rows c first limit := by
    rw [id]
    exact certified ok cn start top' ready
  let j := binOf s x
  have lo : first≤j := by
    rw [small,←pinsStart]
    exact Nat.div_le_div_right (logBin_mono _ (by decide) (by omega))
  have up : j<limit := by
    rw [big,←pinsEnd]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (logBin_mono _ (by omega) xu))
  have pt := cert_envelope ranges active bottom win j lo up
  have xp : 0<x := by omega
  have hl : tick (s.d*j)<x := (tick_iff xp).mpr (Nat.mul_div_le _ _)
  have hu : x≤tick (s.d*(j+1)) := by
    apply not_lt.mp
    intro bad
    have out := (tick_iff xp).mp bad
    rw [Nat.mul_comm] at out
    exact Nat.not_succ_le_self j ((Nat.le_div_iff_mul_le ok.dp).mpr out)
  have nz : R ≤ j*s.d := by
    rw [Nat.mul_comm]
    exact le_trans (show R≤106233856 by decide) (low.trans (Nat.mul_le_mul_left _ lo))
  exact to_real ok.toSound hp ha hc rank den (fees a) tv xl xu rfl nz (pt x xl xu hl hu)

end Astra.Final
end

namespace Astra.Law
theorem joinInventory {h m n : ℕ} {f : Field} {x y : Load} {a : LedgerFn}
    (orig : Inventory h m n f x a) (eval : ∀ i<n, y i 20=x i 20) :
    Inventory h m n f y a := by
  intro i lt
  exact ⟨(eval i lt).trans (orig i lt).1,(orig i lt).2⟩
end Astra.Law
