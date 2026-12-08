import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum

-- Endpoint rank recurrence adapted from Ap105EndpointRank.
namespace PrimePowerAP.Rank
open Finset Density

def rank0 (q a n : ℕ) := (n+q-a)/q

def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n

theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n+q-a)/q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q*j+a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j+1 ≤ (n+q-a)/q by omega)
        have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
        have rem : (Nat.mod (q*j+a) q) = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
        have cop : (q*j+a).Coprime q := by
          change Nat.gcd (q*j+a) q = 1
          have red : Nat.gcd (q*j+a) q = Nat.gcd (Nat.mod (q*j+a) q) q :=
            (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
          rw [red,rem]
          exact hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cop,rem⟩
      · intro i hi j hj eq
        have h : q*i=q*j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_,h⟩,_,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ (Nat.mod m q) = a)
        have e : q*(m/q) + Nat.mod m q = m := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m/q,mem_range.mpr ?_,e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
        omega

def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((Nat.mod (a*z) q)) (n/p)

def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((Nat.mod (a.val*z) q)).Coprime q ∧ (Nat.mod (p*((Nat.mod (a.val*z) q))) q) = a.val

instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance

theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w*p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c,r⟩ := hz ⟨a,ha⟩ hc
  change ((Nat.mod (a*z) q)).Coprime q at c
  change (Nat.mod (p*((Nat.mod (a*z) q))) q) = a at r
  have b : Nat.mod (a*z) q < q := Nat.mod_lt (a*z) hq
  have eq := Density.split hp cw cq b r (t:=(n:ℝ)) (by positivity)
  have floors : count q w ((Nat.mod (a*z) q)) ((n:ℝ)/p) = count q w ((Nat.mod (a*z) q)) ((n/p : ℕ):ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
  rw [floors,hf a ha hc n,hf _ b c] at eq
  unfold step
  omega


abbrev numerator : ℕ := 44144787456000
def denominator (q : ℕ) := 304250263527210*q.totient
def errNum : ℕ → ℕ
  | 9 => 17160384713763060
  | 25 => 75940195925563200
  | 27 => 95656952703783240
  | 49 => 227456827162113780
  | _ => 0
noncomputable def rho (q : ℕ) : ℝ := (numerator : ℝ)/denominator q
noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ)/denominator q

def checked (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + errNum q ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + errNum q)

private theorem endpoint_of_rank {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3)
    (hd : 0 < denominator q) (ok : checked q f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (endpointError q) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n
      simp only [points,mem_filter,hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator*1000000000 + (errNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ)*1000000000 ≤ (denominator q : ℝ)*(f a 1000000000 : ℝ) + (errNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank,abs_le]
  unfold rho endpointError
  constructor <;> field_simp <;> linarith only [l,u]

def rank9 := (step 9 41 2 (step 9 37 1 (step 9 31 7 (step 9 29 5 (step 9 23 2 (step 9 19 1 (step 9 17 8 (step 9 13 7 (step 9 11 5 (step 9 7 4 (step 9 5 2 (step 9 2 5 (rank0 9)))))))))))))

theorem correct9 : RankCorrect 9 912750790581630 rank9 := by
  have h0 := initial (q:=9) (by decide)
  have h1 := extend (p:=2) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint9 : SharpLong.AtEndpoint 9 LogShort.wheel (rho 9) 1000000000 (endpointError 9) :=
  endpoint_of_rank correct9 (by decide) (by decide) (by decide) (by decide +kernel)

def rank25 := (step 25 41 11 (step 25 37 23 (step 25 31 21 (step 25 29 19 (step 25 23 12 (step 25 19 4 (step 25 17 3 (step 25 13 2 (step 25 11 16 (step 25 7 18 (step 25 3 17 (step 25 2 13 (rank0 25)))))))))))))

theorem correct25 : RankCorrect 25 1521251317636050 rank25 := by
  have h0 := initial (q:=25) (by decide)
  have h1 := extend (p:=2) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint25 : SharpLong.AtEndpoint 25 LogShort.wheel (rho 25) 1000000000 (endpointError 25) :=
  endpoint_of_rank correct25 (by decide) (by decide) (by decide) (by decide +kernel)

def rank27 := (step 27 41 2 (step 27 37 19 (step 27 31 7 (step 27 29 14 (step 27 23 20 (step 27 19 10 (step 27 17 8 (step 27 13 25 (step 27 11 5 (step 27 7 4 (step 27 5 11 (step 27 2 14 (rank0 27)))))))))))))

theorem correct27 : RankCorrect 27 2738252371744890 rank27 := by
  have h0 := initial (q:=27) (by decide)
  have h1 := extend (p:=2) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint27 : SharpLong.AtEndpoint 27 LogShort.wheel (rho 27) 1000000000 (endpointError 27) :=
  endpoint_of_rank correct27 (by decide) (by decide) (by decide) (by decide +kernel)

def rank49 := (step 49 41 6 (step 49 37 4 (step 49 31 19 (step 49 29 22 (step 49 23 32 (step 49 19 31 (step 49 17 26 (step 49 13 34 (step 49 11 9 (step 49 5 10 (step 49 3 33 (step 49 2 25 (rank0 49)))))))))))))

theorem correct49 : RankCorrect 49 2129751844690470 rank49 := by
  have h0 := initial (q:=49) (by decide)
  have h1 := extend (p:=2) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=5) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint49 : SharpLong.AtEndpoint 49 LogShort.wheel (rho 49) 1000000000 (endpointError 49) :=
  endpoint_of_rank correct49 (by decide) (by decide) (by decide) (by decide +kernel)

theorem endpoint {q : ℕ} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact endpoint9
  · exact endpoint25
  · exact endpoint27
  · exact endpoint49

end PrimePowerAP.Rank

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22400k7 : Cache ((collect FineGeometry.Nine.source 7 22400).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22400k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22400)) eb22400k7.val (endValue FineGeometry.Nine.source 7 22400)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22400k7 := input (q:=9) (k:=7) (t:=22400) (by decide) FineGeometry.Nine.source eb22400k7 vb22400k7 (by decide +kernel)
private noncomputable abbrev originalhb22400k7 := coarsen b22400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22400k7 : Cache (originalhb22400k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22400k7 : Cache (originalhb22400k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22400k7 := memo originalhb22400k7 ehb22400k7 vhb22400k7
private noncomputable abbrev originalub22400k7 := coarsen hb22400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22400k7 : Cache (originalub22400k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22400k7 : Cache (originalub22400k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22400k7 := memo originalub22400k7 eub22400k7 vub22400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22528k7 : Cache ((collect FineGeometry.Nine.source 7 22528).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22528k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22528)) eb22528k7.val (endValue FineGeometry.Nine.source 7 22528)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22528k7 := input (q:=9) (k:=7) (t:=22528) (by decide) FineGeometry.Nine.source eb22528k7 vb22528k7 (by decide +kernel)
private noncomputable abbrev originalhb22528k7 := coarsen b22528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22528k7 : Cache (originalhb22528k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22528k7 : Cache (originalhb22528k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22528k7 := memo originalhb22528k7 ehb22528k7 vhb22528k7
private noncomputable abbrev originalub22528k7 := coarsen hb22528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22528k7 : Cache (originalub22528k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22528k7 : Cache (originalub22528k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22528k7 := memo originalub22528k7 eub22528k7 vub22528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22656k7 : Cache ((collect FineGeometry.Nine.source 7 22656).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22656k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22656)) eb22656k7.val (endValue FineGeometry.Nine.source 7 22656)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22656k7 := input (q:=9) (k:=7) (t:=22656) (by decide) FineGeometry.Nine.source eb22656k7 vb22656k7 (by decide +kernel)
private noncomputable abbrev originalhb22656k7 := coarsen b22656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22656k7 : Cache (originalhb22656k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22656k7 : Cache (originalhb22656k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22656k7 := memo originalhb22656k7 ehb22656k7 vhb22656k7
private noncomputable abbrev originalub22656k7 := coarsen hb22656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22656k7 : Cache (originalub22656k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22656k7 : Cache (originalub22656k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22656k7 := memo originalub22656k7 eub22656k7 vub22656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22784k7 : Cache ((collect FineGeometry.Nine.source 7 22784).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22784k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22784)) eb22784k7.val (endValue FineGeometry.Nine.source 7 22784)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22784k7 := input (q:=9) (k:=7) (t:=22784) (by decide) FineGeometry.Nine.source eb22784k7 vb22784k7 (by decide +kernel)
private noncomputable abbrev originalhb22784k7 := coarsen b22784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22784k7 : Cache (originalhb22784k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22784k7 : Cache (originalhb22784k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22784k7 := memo originalhb22784k7 ehb22784k7 vhb22784k7
private noncomputable abbrev originalub22784k7 := coarsen hb22784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22784k7 : Cache (originalub22784k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22784k7 : Cache (originalub22784k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22784k7 := memo originalub22784k7 eub22784k7 vub22784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22912k7 : Cache ((collect FineGeometry.Nine.source 7 22912).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22912k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22912)) eb22912k7.val (endValue FineGeometry.Nine.source 7 22912)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22912k7 := input (q:=9) (k:=7) (t:=22912) (by decide) FineGeometry.Nine.source eb22912k7 vb22912k7 (by decide +kernel)
private noncomputable abbrev originalhb22912k7 := coarsen b22912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22912k7 : Cache (originalhb22912k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22912k7 : Cache (originalhb22912k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22912k7 := memo originalhb22912k7 ehb22912k7 vhb22912k7
private noncomputable abbrev originalub22912k7 := coarsen hb22912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22912k7 : Cache (originalub22912k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22912k7 : Cache (originalub22912k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22912k7 := memo originalub22912k7 eub22912k7 vub22912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23040k7 : Cache ((collect FineGeometry.Nine.source 7 23040).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23040k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23040)) eb23040k7.val (endValue FineGeometry.Nine.source 7 23040)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23040k7 := input (q:=9) (k:=7) (t:=23040) (by decide) FineGeometry.Nine.source eb23040k7 vb23040k7 (by decide +kernel)
private noncomputable abbrev originalhb23040k7 := coarsen b23040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23040k7 : Cache (originalhb23040k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23040k7 : Cache (originalhb23040k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23040k7 := memo originalhb23040k7 ehb23040k7 vhb23040k7
private noncomputable abbrev originalub23040k7 := coarsen hb23040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23040k7 : Cache (originalub23040k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23040k7 : Cache (originalub23040k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23040k7 := memo originalub23040k7 eub23040k7 vub23040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23168k7 : Cache ((collect FineGeometry.Nine.source 7 23168).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23168k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23168)) eb23168k7.val (endValue FineGeometry.Nine.source 7 23168)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23168k7 := input (q:=9) (k:=7) (t:=23168) (by decide) FineGeometry.Nine.source eb23168k7 vb23168k7 (by decide +kernel)
private noncomputable abbrev originalhb23168k7 := coarsen b23168k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23168k7 : Cache (originalhb23168k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23168k7 : Cache (originalhb23168k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23168k7 := memo originalhb23168k7 ehb23168k7 vhb23168k7
private noncomputable abbrev originalub23168k7 := coarsen hb23168k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23168k7 : Cache (originalub23168k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23168k7 : Cache (originalub23168k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23168k7 := memo originalub23168k7 eub23168k7 vub23168k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23296k7 : Cache ((collect FineGeometry.Nine.source 7 23296).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23296k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23296)) eb23296k7.val (endValue FineGeometry.Nine.source 7 23296)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23296k7 := input (q:=9) (k:=7) (t:=23296) (by decide) FineGeometry.Nine.source eb23296k7 vb23296k7 (by decide +kernel)
private noncomputable abbrev originalhb23296k7 := coarsen b23296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23296k7 : Cache (originalhb23296k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23296k7 : Cache (originalhb23296k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23296k7 := memo originalhb23296k7 ehb23296k7 vhb23296k7
private noncomputable abbrev originalub23296k7 := coarsen hb23296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23296k7 : Cache (originalub23296k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23296k7 : Cache (originalub23296k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23296k7 := memo originalub23296k7 eub23296k7 vub23296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23424k7 : Cache ((collect FineGeometry.Nine.source 7 23424).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23424k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23424)) eb23424k7.val (endValue FineGeometry.Nine.source 7 23424)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23424k7 := input (q:=9) (k:=7) (t:=23424) (by decide) FineGeometry.Nine.source eb23424k7 vb23424k7 (by decide +kernel)
private noncomputable abbrev originalhb23424k7 := coarsen b23424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23424k7 : Cache (originalhb23424k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23424k7 : Cache (originalhb23424k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23424k7 := memo originalhb23424k7 ehb23424k7 vhb23424k7
private noncomputable abbrev originalub23424k7 := coarsen hb23424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23424k7 : Cache (originalub23424k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23424k7 : Cache (originalub23424k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23424k7 := memo originalub23424k7 eub23424k7 vub23424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23552k7 : Cache ((collect FineGeometry.Nine.source 7 23552).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23552k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23552)) eb23552k7.val (endValue FineGeometry.Nine.source 7 23552)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23552k7 := input (q:=9) (k:=7) (t:=23552) (by decide) FineGeometry.Nine.source eb23552k7 vb23552k7 (by decide +kernel)
private noncomputable abbrev originalhb23552k7 := coarsen b23552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23552k7 : Cache (originalhb23552k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23552k7 : Cache (originalhb23552k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23552k7 := memo originalhb23552k7 ehb23552k7 vhb23552k7
private noncomputable abbrev originalub23552k7 := coarsen hb23552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23552k7 : Cache (originalub23552k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23552k7 : Cache (originalub23552k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23552k7 := memo originalub23552k7 eub23552k7 vub23552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23680k7 : Cache ((collect FineGeometry.Nine.source 7 23680).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23680k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23680)) eb23680k7.val (endValue FineGeometry.Nine.source 7 23680)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23680k7 := input (q:=9) (k:=7) (t:=23680) (by decide) FineGeometry.Nine.source eb23680k7 vb23680k7 (by decide +kernel)
private noncomputable abbrev originalhb23680k7 := coarsen b23680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23680k7 : Cache (originalhb23680k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23680k7 : Cache (originalhb23680k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23680k7 := memo originalhb23680k7 ehb23680k7 vhb23680k7
private noncomputable abbrev originalub23680k7 := coarsen hb23680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23680k7 : Cache (originalub23680k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23680k7 : Cache (originalub23680k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23680k7 := memo originalub23680k7 eub23680k7 vub23680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23808k7 : Cache ((collect FineGeometry.Nine.source 7 23808).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23808k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23808)) eb23808k7.val (endValue FineGeometry.Nine.source 7 23808)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23808k7 := input (q:=9) (k:=7) (t:=23808) (by decide) FineGeometry.Nine.source eb23808k7 vb23808k7 (by decide +kernel)
private noncomputable abbrev originalhb23808k7 := coarsen b23808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23808k7 : Cache (originalhb23808k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23808k7 : Cache (originalhb23808k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23808k7 := memo originalhb23808k7 ehb23808k7 vhb23808k7
private noncomputable abbrev originalub23808k7 := coarsen hb23808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23808k7 : Cache (originalub23808k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23808k7 : Cache (originalub23808k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23808k7 := memo originalub23808k7 eub23808k7 vub23808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb23936k7 : Cache ((collect FineGeometry.Nine.source 7 23936).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb23936k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 23936)) eb23936k7.val (endValue FineGeometry.Nine.source 7 23936)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b23936k7 := input (q:=9) (k:=7) (t:=23936) (by decide) FineGeometry.Nine.source eb23936k7 vb23936k7 (by decide +kernel)
private noncomputable abbrev originalhb23936k7 := coarsen b23936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb23936k7 : Cache (originalhb23936k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb23936k7 : Cache (originalhb23936k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb23936k7 := memo originalhb23936k7 ehb23936k7 vhb23936k7
private noncomputable abbrev originalub23936k7 := coarsen hb23936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub23936k7 : Cache (originalub23936k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub23936k7 : Cache (originalub23936k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub23936k7 := memo originalub23936k7 eub23936k7 vub23936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24064k7 : Cache ((collect FineGeometry.Nine.source 7 24064).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24064k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24064)) eb24064k7.val (endValue FineGeometry.Nine.source 7 24064)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24064k7 := input (q:=9) (k:=7) (t:=24064) (by decide) FineGeometry.Nine.source eb24064k7 vb24064k7 (by decide +kernel)
private noncomputable abbrev originalhb24064k7 := coarsen b24064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24064k7 : Cache (originalhb24064k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24064k7 : Cache (originalhb24064k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24064k7 := memo originalhb24064k7 ehb24064k7 vhb24064k7
private noncomputable abbrev originalub24064k7 := coarsen hb24064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24064k7 : Cache (originalub24064k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24064k7 : Cache (originalub24064k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24064k7 := memo originalub24064k7 eub24064k7 vub24064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24192k7 : Cache ((collect FineGeometry.Nine.source 7 24192).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24192k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24192)) eb24192k7.val (endValue FineGeometry.Nine.source 7 24192)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24192k7 := input (q:=9) (k:=7) (t:=24192) (by decide) FineGeometry.Nine.source eb24192k7 vb24192k7 (by decide +kernel)
private noncomputable abbrev originalhb24192k7 := coarsen b24192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24192k7 : Cache (originalhb24192k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24192k7 : Cache (originalhb24192k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24192k7 := memo originalhb24192k7 ehb24192k7 vhb24192k7
private noncomputable abbrev originalub24192k7 := coarsen hb24192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24192k7 : Cache (originalub24192k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24192k7 : Cache (originalub24192k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24192k7 := memo originalub24192k7 eub24192k7 vub24192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24320k7 : Cache ((collect FineGeometry.Nine.source 7 24320).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24320k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24320)) eb24320k7.val (endValue FineGeometry.Nine.source 7 24320)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24320k7 := input (q:=9) (k:=7) (t:=24320) (by decide) FineGeometry.Nine.source eb24320k7 vb24320k7 (by decide +kernel)
private noncomputable abbrev originalhb24320k7 := coarsen b24320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24320k7 : Cache (originalhb24320k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24320k7 : Cache (originalhb24320k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24320k7 := memo originalhb24320k7 ehb24320k7 vhb24320k7
private noncomputable abbrev originalub24320k7 := coarsen hb24320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24320k7 : Cache (originalub24320k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24320k7 : Cache (originalub24320k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24320k7 := memo originalub24320k7 eub24320k7 vub24320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24448k7 : Cache ((collect FineGeometry.Nine.source 7 24448).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24448k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24448)) eb24448k7.val (endValue FineGeometry.Nine.source 7 24448)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24448k7 := input (q:=9) (k:=7) (t:=24448) (by decide) FineGeometry.Nine.source eb24448k7 vb24448k7 (by decide +kernel)
private noncomputable abbrev originalhb24448k7 := coarsen b24448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24448k7 : Cache (originalhb24448k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24448k7 : Cache (originalhb24448k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24448k7 := memo originalhb24448k7 ehb24448k7 vhb24448k7
private noncomputable abbrev originalub24448k7 := coarsen hb24448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24448k7 : Cache (originalub24448k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24448k7 : Cache (originalub24448k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24448k7 := memo originalub24448k7 eub24448k7 vub24448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24576k7 : Cache ((collect FineGeometry.Nine.source 7 24576).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24576k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24576)) eb24576k7.val (endValue FineGeometry.Nine.source 7 24576)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24576k7 := input (q:=9) (k:=7) (t:=24576) (by decide) FineGeometry.Nine.source eb24576k7 vb24576k7 (by decide +kernel)
private noncomputable abbrev originalhb24576k7 := coarsen b24576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24576k7 : Cache (originalhb24576k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24576k7 : Cache (originalhb24576k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24576k7 := memo originalhb24576k7 ehb24576k7 vhb24576k7
private noncomputable abbrev originalub24576k7 := coarsen hb24576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24576k7 : Cache (originalub24576k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24576k7 : Cache (originalub24576k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24576k7 := memo originalub24576k7 eub24576k7 vub24576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24704k7 : Cache ((collect FineGeometry.Nine.source 7 24704).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24704k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24704)) eb24704k7.val (endValue FineGeometry.Nine.source 7 24704)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24704k7 := input (q:=9) (k:=7) (t:=24704) (by decide) FineGeometry.Nine.source eb24704k7 vb24704k7 (by decide +kernel)
private noncomputable abbrev originalhb24704k7 := coarsen b24704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24704k7 : Cache (originalhb24704k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24704k7 : Cache (originalhb24704k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24704k7 := memo originalhb24704k7 ehb24704k7 vhb24704k7
private noncomputable abbrev originalub24704k7 := coarsen hb24704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24704k7 : Cache (originalub24704k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24704k7 : Cache (originalub24704k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24704k7 := memo originalub24704k7 eub24704k7 vub24704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24832k7 : Cache ((collect FineGeometry.Nine.source 7 24832).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24832k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24832)) eb24832k7.val (endValue FineGeometry.Nine.source 7 24832)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24832k7 := input (q:=9) (k:=7) (t:=24832) (by decide) FineGeometry.Nine.source eb24832k7 vb24832k7 (by decide +kernel)
private noncomputable abbrev originalhb24832k7 := coarsen b24832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24832k7 : Cache (originalhb24832k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24832k7 : Cache (originalhb24832k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24832k7 := memo originalhb24832k7 ehb24832k7 vhb24832k7
private noncomputable abbrev originalub24832k7 := coarsen hb24832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24832k7 : Cache (originalub24832k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24832k7 : Cache (originalub24832k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24832k7 := memo originalub24832k7 eub24832k7 vub24832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb24960k7 : Cache ((collect FineGeometry.Nine.source 7 24960).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb24960k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 24960)) eb24960k7.val (endValue FineGeometry.Nine.source 7 24960)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b24960k7 := input (q:=9) (k:=7) (t:=24960) (by decide) FineGeometry.Nine.source eb24960k7 vb24960k7 (by decide +kernel)
private noncomputable abbrev originalhb24960k7 := coarsen b24960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb24960k7 : Cache (originalhb24960k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb24960k7 : Cache (originalhb24960k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb24960k7 := memo originalhb24960k7 ehb24960k7 vhb24960k7
private noncomputable abbrev originalub24960k7 := coarsen hb24960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub24960k7 : Cache (originalub24960k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub24960k7 : Cache (originalub24960k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub24960k7 := memo originalub24960k7 eub24960k7 vub24960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25088k7 : Cache ((collect FineGeometry.Nine.source 7 25088).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25088k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25088)) eb25088k7.val (endValue FineGeometry.Nine.source 7 25088)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25088k7 := input (q:=9) (k:=7) (t:=25088) (by decide) FineGeometry.Nine.source eb25088k7 vb25088k7 (by decide +kernel)
private noncomputable abbrev originalhb25088k7 := coarsen b25088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25088k7 : Cache (originalhb25088k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25088k7 : Cache (originalhb25088k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25088k7 := memo originalhb25088k7 ehb25088k7 vhb25088k7
private noncomputable abbrev originalub25088k7 := coarsen hb25088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25088k7 : Cache (originalub25088k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25088k7 : Cache (originalub25088k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25088k7 := memo originalub25088k7 eub25088k7 vub25088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25216k7 : Cache ((collect FineGeometry.Nine.source 7 25216).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25216k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25216)) eb25216k7.val (endValue FineGeometry.Nine.source 7 25216)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25216k7 := input (q:=9) (k:=7) (t:=25216) (by decide) FineGeometry.Nine.source eb25216k7 vb25216k7 (by decide +kernel)
private noncomputable abbrev originalhb25216k7 := coarsen b25216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25216k7 : Cache (originalhb25216k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25216k7 : Cache (originalhb25216k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25216k7 := memo originalhb25216k7 ehb25216k7 vhb25216k7
private noncomputable abbrev originalub25216k7 := coarsen hb25216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25216k7 : Cache (originalub25216k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25216k7 : Cache (originalub25216k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25216k7 := memo originalub25216k7 eub25216k7 vub25216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25344k7 : Cache ((collect FineGeometry.Nine.source 7 25344).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25344k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25344)) eb25344k7.val (endValue FineGeometry.Nine.source 7 25344)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25344k7 := input (q:=9) (k:=7) (t:=25344) (by decide) FineGeometry.Nine.source eb25344k7 vb25344k7 (by decide +kernel)
private noncomputable abbrev originalhb25344k7 := coarsen b25344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25344k7 : Cache (originalhb25344k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25344k7 : Cache (originalhb25344k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25344k7 := memo originalhb25344k7 ehb25344k7 vhb25344k7
private noncomputable abbrev originalub25344k7 := coarsen hb25344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25344k7 : Cache (originalub25344k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25344k7 : Cache (originalub25344k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25344k7 := memo originalub25344k7 eub25344k7 vub25344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25472k7 : Cache ((collect FineGeometry.Nine.source 7 25472).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25472k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25472)) eb25472k7.val (endValue FineGeometry.Nine.source 7 25472)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25472k7 := input (q:=9) (k:=7) (t:=25472) (by decide) FineGeometry.Nine.source eb25472k7 vb25472k7 (by decide +kernel)
private noncomputable abbrev originalhb25472k7 := coarsen b25472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25472k7 : Cache (originalhb25472k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25472k7 : Cache (originalhb25472k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25472k7 := memo originalhb25472k7 ehb25472k7 vhb25472k7
private noncomputable abbrev originalub25472k7 := coarsen hb25472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25472k7 : Cache (originalub25472k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25472k7 : Cache (originalub25472k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25472k7 := memo originalub25472k7 eub25472k7 vub25472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25600k7 : Cache ((collect FineGeometry.Nine.source 7 25600).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25600k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25600)) eb25600k7.val (endValue FineGeometry.Nine.source 7 25600)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25600k7 := input (q:=9) (k:=7) (t:=25600) (by decide) FineGeometry.Nine.source eb25600k7 vb25600k7 (by decide +kernel)
private noncomputable abbrev originalhb25600k7 := coarsen b25600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25600k7 : Cache (originalhb25600k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25600k7 : Cache (originalhb25600k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25600k7 := memo originalhb25600k7 ehb25600k7 vhb25600k7
private noncomputable abbrev originalub25600k7 := coarsen hb25600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25600k7 : Cache (originalub25600k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25600k7 : Cache (originalub25600k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25600k7 := memo originalub25600k7 eub25600k7 vub25600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25728k7 : Cache ((collect FineGeometry.Nine.source 7 25728).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25728k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25728)) eb25728k7.val (endValue FineGeometry.Nine.source 7 25728)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25728k7 := input (q:=9) (k:=7) (t:=25728) (by decide) FineGeometry.Nine.source eb25728k7 vb25728k7 (by decide +kernel)
private noncomputable abbrev originalhb25728k7 := coarsen b25728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25728k7 : Cache (originalhb25728k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25728k7 : Cache (originalhb25728k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25728k7 := memo originalhb25728k7 ehb25728k7 vhb25728k7
private noncomputable abbrev originalub25728k7 := coarsen hb25728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25728k7 : Cache (originalub25728k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25728k7 : Cache (originalub25728k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25728k7 := memo originalub25728k7 eub25728k7 vub25728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25856k7 : Cache ((collect FineGeometry.Nine.source 7 25856).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25856k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25856)) eb25856k7.val (endValue FineGeometry.Nine.source 7 25856)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25856k7 := input (q:=9) (k:=7) (t:=25856) (by decide) FineGeometry.Nine.source eb25856k7 vb25856k7 (by decide +kernel)
private noncomputable abbrev originalhb25856k7 := coarsen b25856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25856k7 : Cache (originalhb25856k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25856k7 : Cache (originalhb25856k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25856k7 := memo originalhb25856k7 ehb25856k7 vhb25856k7
private noncomputable abbrev originalub25856k7 := coarsen hb25856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25856k7 : Cache (originalub25856k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25856k7 : Cache (originalub25856k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25856k7 := memo originalub25856k7 eub25856k7 vub25856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb25984k7 : Cache ((collect FineGeometry.Nine.source 7 25984).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb25984k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 25984)) eb25984k7.val (endValue FineGeometry.Nine.source 7 25984)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b25984k7 := input (q:=9) (k:=7) (t:=25984) (by decide) FineGeometry.Nine.source eb25984k7 vb25984k7 (by decide +kernel)
private noncomputable abbrev originalhb25984k7 := coarsen b25984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb25984k7 : Cache (originalhb25984k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb25984k7 : Cache (originalhb25984k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb25984k7 := memo originalhb25984k7 ehb25984k7 vhb25984k7
private noncomputable abbrev originalub25984k7 := coarsen hb25984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub25984k7 : Cache (originalub25984k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub25984k7 : Cache (originalub25984k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub25984k7 := memo originalub25984k7 eub25984k7 vub25984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26112k7 : Cache ((collect FineGeometry.Nine.source 7 26112).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26112k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26112)) eb26112k7.val (endValue FineGeometry.Nine.source 7 26112)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26112k7 := input (q:=9) (k:=7) (t:=26112) (by decide) FineGeometry.Nine.source eb26112k7 vb26112k7 (by decide +kernel)
private noncomputable abbrev originalhb26112k7 := coarsen b26112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26112k7 : Cache (originalhb26112k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26112k7 : Cache (originalhb26112k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26112k7 := memo originalhb26112k7 ehb26112k7 vhb26112k7
private noncomputable abbrev originalub26112k7 := coarsen hb26112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26112k7 : Cache (originalub26112k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26112k7 : Cache (originalub26112k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26112k7 := memo originalub26112k7 eub26112k7 vub26112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26240k7 : Cache ((collect FineGeometry.Nine.source 7 26240).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26240k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26240)) eb26240k7.val (endValue FineGeometry.Nine.source 7 26240)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26240k7 := input (q:=9) (k:=7) (t:=26240) (by decide) FineGeometry.Nine.source eb26240k7 vb26240k7 (by decide +kernel)
private noncomputable abbrev originalhb26240k7 := coarsen b26240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26240k7 : Cache (originalhb26240k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26240k7 : Cache (originalhb26240k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26240k7 := memo originalhb26240k7 ehb26240k7 vhb26240k7
private noncomputable abbrev originalub26240k7 := coarsen hb26240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26240k7 : Cache (originalub26240k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26240k7 : Cache (originalub26240k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26240k7 := memo originalub26240k7 eub26240k7 vub26240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26368k7 : Cache ((collect FineGeometry.Nine.source 7 26368).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26368k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26368)) eb26368k7.val (endValue FineGeometry.Nine.source 7 26368)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26368k7 := input (q:=9) (k:=7) (t:=26368) (by decide) FineGeometry.Nine.source eb26368k7 vb26368k7 (by decide +kernel)
private noncomputable abbrev originalhb26368k7 := coarsen b26368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26368k7 : Cache (originalhb26368k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26368k7 : Cache (originalhb26368k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26368k7 := memo originalhb26368k7 ehb26368k7 vhb26368k7
private noncomputable abbrev originalub26368k7 := coarsen hb26368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26368k7 : Cache (originalub26368k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26368k7 : Cache (originalub26368k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26368k7 := memo originalub26368k7 eub26368k7 vub26368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26496k7 : Cache ((collect FineGeometry.Nine.source 7 26496).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26496k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26496)) eb26496k7.val (endValue FineGeometry.Nine.source 7 26496)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26496k7 := input (q:=9) (k:=7) (t:=26496) (by decide) FineGeometry.Nine.source eb26496k7 vb26496k7 (by decide +kernel)
private noncomputable abbrev originalhb26496k7 := coarsen b26496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26496k7 : Cache (originalhb26496k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26496k7 : Cache (originalhb26496k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26496k7 := memo originalhb26496k7 ehb26496k7 vhb26496k7
private noncomputable abbrev originalub26496k7 := coarsen hb26496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26496k7 : Cache (originalub26496k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26496k7 : Cache (originalub26496k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26496k7 := memo originalub26496k7 eub26496k7 vub26496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26624k7 : Cache ((collect FineGeometry.Nine.source 7 26624).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26624k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26624)) eb26624k7.val (endValue FineGeometry.Nine.source 7 26624)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26624k7 := input (q:=9) (k:=7) (t:=26624) (by decide) FineGeometry.Nine.source eb26624k7 vb26624k7 (by decide +kernel)
private noncomputable abbrev originalhb26624k7 := coarsen b26624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26624k7 : Cache (originalhb26624k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26624k7 : Cache (originalhb26624k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26624k7 := memo originalhb26624k7 ehb26624k7 vhb26624k7
private noncomputable abbrev originalub26624k7 := coarsen hb26624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26624k7 : Cache (originalub26624k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26624k7 : Cache (originalub26624k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26624k7 := memo originalub26624k7 eub26624k7 vub26624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26752k7 : Cache ((collect FineGeometry.Nine.source 7 26752).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26752k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26752)) eb26752k7.val (endValue FineGeometry.Nine.source 7 26752)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26752k7 := input (q:=9) (k:=7) (t:=26752) (by decide) FineGeometry.Nine.source eb26752k7 vb26752k7 (by decide +kernel)
private noncomputable abbrev originalhb26752k7 := coarsen b26752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26752k7 : Cache (originalhb26752k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26752k7 : Cache (originalhb26752k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26752k7 := memo originalhb26752k7 ehb26752k7 vhb26752k7
private noncomputable abbrev originalub26752k7 := coarsen hb26752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26752k7 : Cache (originalub26752k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26752k7 : Cache (originalub26752k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26752k7 := memo originalub26752k7 eub26752k7 vub26752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb26880k7 : Cache ((collect FineGeometry.Nine.source 7 26880).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb26880k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 26880)) eb26880k7.val (endValue FineGeometry.Nine.source 7 26880)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b26880k7 := input (q:=9) (k:=7) (t:=26880) (by decide) FineGeometry.Nine.source eb26880k7 vb26880k7 (by decide +kernel)
private noncomputable abbrev originalhb26880k7 := coarsen b26880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb26880k7 : Cache (originalhb26880k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb26880k7 : Cache (originalhb26880k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb26880k7 := memo originalhb26880k7 ehb26880k7 vhb26880k7
private noncomputable abbrev originalub26880k7 := coarsen hb26880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub26880k7 : Cache (originalub26880k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub26880k7 : Cache (originalub26880k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub26880k7 := memo originalub26880k7 eub26880k7 vub26880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27008k7 : Cache ((collect FineGeometry.Nine.source 7 27008).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27008k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27008)) eb27008k7.val (endValue FineGeometry.Nine.source 7 27008)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27008k7 := input (q:=9) (k:=7) (t:=27008) (by decide) FineGeometry.Nine.source eb27008k7 vb27008k7 (by decide +kernel)
private noncomputable abbrev originalhb27008k7 := coarsen b27008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27008k7 : Cache (originalhb27008k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27008k7 : Cache (originalhb27008k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27008k7 := memo originalhb27008k7 ehb27008k7 vhb27008k7
private noncomputable abbrev originalub27008k7 := coarsen hb27008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27008k7 : Cache (originalub27008k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27008k7 : Cache (originalub27008k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27008k7 := memo originalub27008k7 eub27008k7 vub27008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27136k7 : Cache ((collect FineGeometry.Nine.source 7 27136).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27136k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27136)) eb27136k7.val (endValue FineGeometry.Nine.source 7 27136)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27136k7 := input (q:=9) (k:=7) (t:=27136) (by decide) FineGeometry.Nine.source eb27136k7 vb27136k7 (by decide +kernel)
private noncomputable abbrev originalhb27136k7 := coarsen b27136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27136k7 : Cache (originalhb27136k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27136k7 : Cache (originalhb27136k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27136k7 := memo originalhb27136k7 ehb27136k7 vhb27136k7
private noncomputable abbrev originalub27136k7 := coarsen hb27136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27136k7 : Cache (originalub27136k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27136k7 : Cache (originalub27136k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27136k7 := memo originalub27136k7 eub27136k7 vub27136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27264k7 : Cache ((collect FineGeometry.Nine.source 7 27264).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27264k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27264)) eb27264k7.val (endValue FineGeometry.Nine.source 7 27264)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27264k7 := input (q:=9) (k:=7) (t:=27264) (by decide) FineGeometry.Nine.source eb27264k7 vb27264k7 (by decide +kernel)
private noncomputable abbrev originalhb27264k7 := coarsen b27264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27264k7 : Cache (originalhb27264k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27264k7 : Cache (originalhb27264k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27264k7 := memo originalhb27264k7 ehb27264k7 vhb27264k7
private noncomputable abbrev originalub27264k7 := coarsen hb27264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27264k7 : Cache (originalub27264k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27264k7 : Cache (originalub27264k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27264k7 := memo originalub27264k7 eub27264k7 vub27264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27392k7 : Cache ((collect FineGeometry.Nine.source 7 27392).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27392k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27392)) eb27392k7.val (endValue FineGeometry.Nine.source 7 27392)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27392k7 := input (q:=9) (k:=7) (t:=27392) (by decide) FineGeometry.Nine.source eb27392k7 vb27392k7 (by decide +kernel)
private noncomputable abbrev originalhb27392k7 := coarsen b27392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27392k7 : Cache (originalhb27392k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27392k7 : Cache (originalhb27392k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27392k7 := memo originalhb27392k7 ehb27392k7 vhb27392k7
private noncomputable abbrev originalub27392k7 := coarsen hb27392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27392k7 : Cache (originalub27392k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27392k7 : Cache (originalub27392k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27392k7 := memo originalub27392k7 eub27392k7 vub27392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27520k7 : Cache ((collect FineGeometry.Nine.source 7 27520).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27520k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27520)) eb27520k7.val (endValue FineGeometry.Nine.source 7 27520)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27520k7 := input (q:=9) (k:=7) (t:=27520) (by decide) FineGeometry.Nine.source eb27520k7 vb27520k7 (by decide +kernel)
private noncomputable abbrev originalhb27520k7 := coarsen b27520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27520k7 : Cache (originalhb27520k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27520k7 : Cache (originalhb27520k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27520k7 := memo originalhb27520k7 ehb27520k7 vhb27520k7
private noncomputable abbrev originalub27520k7 := coarsen hb27520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27520k7 : Cache (originalub27520k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27520k7 : Cache (originalub27520k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27520k7 := memo originalub27520k7 eub27520k7 vub27520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27648k7 : Cache ((collect FineGeometry.Nine.source 7 27648).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27648k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27648)) eb27648k7.val (endValue FineGeometry.Nine.source 7 27648)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27648k7 := input (q:=9) (k:=7) (t:=27648) (by decide) FineGeometry.Nine.source eb27648k7 vb27648k7 (by decide +kernel)
private noncomputable abbrev originalhb27648k7 := coarsen b27648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27648k7 : Cache (originalhb27648k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27648k7 : Cache (originalhb27648k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27648k7 := memo originalhb27648k7 ehb27648k7 vhb27648k7
private noncomputable abbrev originalub27648k7 := coarsen hb27648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27648k7 : Cache (originalub27648k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27648k7 : Cache (originalub27648k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27648k7 := memo originalub27648k7 eub27648k7 vub27648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27776k7 : Cache ((collect FineGeometry.Nine.source 7 27776).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27776k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27776)) eb27776k7.val (endValue FineGeometry.Nine.source 7 27776)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27776k7 := input (q:=9) (k:=7) (t:=27776) (by decide) FineGeometry.Nine.source eb27776k7 vb27776k7 (by decide +kernel)
private noncomputable abbrev originalhb27776k7 := coarsen b27776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27776k7 : Cache (originalhb27776k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27776k7 : Cache (originalhb27776k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27776k7 := memo originalhb27776k7 ehb27776k7 vhb27776k7
private noncomputable abbrev originalub27776k7 := coarsen hb27776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27776k7 : Cache (originalub27776k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27776k7 : Cache (originalub27776k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27776k7 := memo originalub27776k7 eub27776k7 vub27776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb27904k7 : Cache ((collect FineGeometry.Nine.source 7 27904).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb27904k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 27904)) eb27904k7.val (endValue FineGeometry.Nine.source 7 27904)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b27904k7 := input (q:=9) (k:=7) (t:=27904) (by decide) FineGeometry.Nine.source eb27904k7 vb27904k7 (by decide +kernel)
private noncomputable abbrev originalhb27904k7 := coarsen b27904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb27904k7 : Cache (originalhb27904k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb27904k7 : Cache (originalhb27904k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb27904k7 := memo originalhb27904k7 ehb27904k7 vhb27904k7
private noncomputable abbrev originalub27904k7 := coarsen hb27904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub27904k7 : Cache (originalub27904k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub27904k7 : Cache (originalub27904k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub27904k7 := memo originalub27904k7 eub27904k7 vub27904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28032k7 : Cache ((collect FineGeometry.Nine.source 7 28032).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28032k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28032)) eb28032k7.val (endValue FineGeometry.Nine.source 7 28032)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28032k7 := input (q:=9) (k:=7) (t:=28032) (by decide) FineGeometry.Nine.source eb28032k7 vb28032k7 (by decide +kernel)
private noncomputable abbrev originalhb28032k7 := coarsen b28032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28032k7 : Cache (originalhb28032k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28032k7 : Cache (originalhb28032k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28032k7 := memo originalhb28032k7 ehb28032k7 vhb28032k7
private noncomputable abbrev originalub28032k7 := coarsen hb28032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28032k7 : Cache (originalub28032k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28032k7 : Cache (originalub28032k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28032k7 := memo originalub28032k7 eub28032k7 vub28032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28160k7 : Cache ((collect FineGeometry.Nine.source 7 28160).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28160k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28160)) eb28160k7.val (endValue FineGeometry.Nine.source 7 28160)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28160k7 := input (q:=9) (k:=7) (t:=28160) (by decide) FineGeometry.Nine.source eb28160k7 vb28160k7 (by decide +kernel)
private noncomputable abbrev originalhb28160k7 := coarsen b28160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28160k7 : Cache (originalhb28160k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28160k7 : Cache (originalhb28160k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28160k7 := memo originalhb28160k7 ehb28160k7 vhb28160k7
private noncomputable abbrev originalub28160k7 := coarsen hb28160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28160k7 : Cache (originalub28160k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28160k7 : Cache (originalub28160k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28160k7 := memo originalub28160k7 eub28160k7 vub28160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28288k7 : Cache ((collect FineGeometry.Nine.source 7 28288).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28288k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28288)) eb28288k7.val (endValue FineGeometry.Nine.source 7 28288)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28288k7 := input (q:=9) (k:=7) (t:=28288) (by decide) FineGeometry.Nine.source eb28288k7 vb28288k7 (by decide +kernel)
private noncomputable abbrev originalhb28288k7 := coarsen b28288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28288k7 : Cache (originalhb28288k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28288k7 : Cache (originalhb28288k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28288k7 := memo originalhb28288k7 ehb28288k7 vhb28288k7
private noncomputable abbrev originalub28288k7 := coarsen hb28288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28288k7 : Cache (originalub28288k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28288k7 : Cache (originalub28288k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28288k7 := memo originalub28288k7 eub28288k7 vub28288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28416k7 : Cache ((collect FineGeometry.Nine.source 7 28416).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28416k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28416)) eb28416k7.val (endValue FineGeometry.Nine.source 7 28416)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28416k7 := input (q:=9) (k:=7) (t:=28416) (by decide) FineGeometry.Nine.source eb28416k7 vb28416k7 (by decide +kernel)
private noncomputable abbrev originalhb28416k7 := coarsen b28416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28416k7 : Cache (originalhb28416k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28416k7 : Cache (originalhb28416k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28416k7 := memo originalhb28416k7 ehb28416k7 vhb28416k7
private noncomputable abbrev originalub28416k7 := coarsen hb28416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28416k7 : Cache (originalub28416k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28416k7 : Cache (originalub28416k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28416k7 := memo originalub28416k7 eub28416k7 vub28416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28544k7 : Cache ((collect FineGeometry.Nine.source 7 28544).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28544k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28544)) eb28544k7.val (endValue FineGeometry.Nine.source 7 28544)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28544k7 := input (q:=9) (k:=7) (t:=28544) (by decide) FineGeometry.Nine.source eb28544k7 vb28544k7 (by decide +kernel)
private noncomputable abbrev originalhb28544k7 := coarsen b28544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28544k7 : Cache (originalhb28544k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28544k7 : Cache (originalhb28544k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28544k7 := memo originalhb28544k7 ehb28544k7 vhb28544k7
private noncomputable abbrev originalub28544k7 := coarsen hb28544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28544k7 : Cache (originalub28544k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28544k7 : Cache (originalub28544k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28544k7 := memo originalub28544k7 eub28544k7 vub28544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28672k7 : Cache ((collect FineGeometry.Nine.source 7 28672).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28672k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28672)) eb28672k7.val (endValue FineGeometry.Nine.source 7 28672)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28672k7 := input (q:=9) (k:=7) (t:=28672) (by decide) FineGeometry.Nine.source eb28672k7 vb28672k7 (by decide +kernel)
private noncomputable abbrev originalhb28672k7 := coarsen b28672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28672k7 : Cache (originalhb28672k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28672k7 : Cache (originalhb28672k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28672k7 := memo originalhb28672k7 ehb28672k7 vhb28672k7
private noncomputable abbrev originalub28672k7 := coarsen hb28672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28672k7 : Cache (originalub28672k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28672k7 : Cache (originalub28672k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28672k7 := memo originalub28672k7 eub28672k7 vub28672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28800k7 : Cache ((collect FineGeometry.Nine.source 7 28800).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28800k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28800)) eb28800k7.val (endValue FineGeometry.Nine.source 7 28800)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28800k7 := input (q:=9) (k:=7) (t:=28800) (by decide) FineGeometry.Nine.source eb28800k7 vb28800k7 (by decide +kernel)
private noncomputable abbrev originalhb28800k7 := coarsen b28800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28800k7 : Cache (originalhb28800k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28800k7 : Cache (originalhb28800k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28800k7 := memo originalhb28800k7 ehb28800k7 vhb28800k7
private noncomputable abbrev originalub28800k7 := coarsen hb28800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28800k7 : Cache (originalub28800k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28800k7 : Cache (originalub28800k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28800k7 := memo originalub28800k7 eub28800k7 vub28800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb28928k7 : Cache ((collect FineGeometry.Nine.source 7 28928).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb28928k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 28928)) eb28928k7.val (endValue FineGeometry.Nine.source 7 28928)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b28928k7 := input (q:=9) (k:=7) (t:=28928) (by decide) FineGeometry.Nine.source eb28928k7 vb28928k7 (by decide +kernel)
private noncomputable abbrev originalhb28928k7 := coarsen b28928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb28928k7 : Cache (originalhb28928k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb28928k7 : Cache (originalhb28928k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb28928k7 := memo originalhb28928k7 ehb28928k7 vhb28928k7
private noncomputable abbrev originalub28928k7 := coarsen hb28928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub28928k7 : Cache (originalub28928k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub28928k7 : Cache (originalub28928k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub28928k7 := memo originalub28928k7 eub28928k7 vub28928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29056k7 : Cache ((collect FineGeometry.Nine.source 7 29056).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29056k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29056)) eb29056k7.val (endValue FineGeometry.Nine.source 7 29056)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29056k7 := input (q:=9) (k:=7) (t:=29056) (by decide) FineGeometry.Nine.source eb29056k7 vb29056k7 (by decide +kernel)
private noncomputable abbrev originalhb29056k7 := coarsen b29056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29056k7 : Cache (originalhb29056k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29056k7 : Cache (originalhb29056k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29056k7 := memo originalhb29056k7 ehb29056k7 vhb29056k7
private noncomputable abbrev originalub29056k7 := coarsen hb29056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29056k7 : Cache (originalub29056k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29056k7 : Cache (originalub29056k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29056k7 := memo originalub29056k7 eub29056k7 vub29056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29184k7 : Cache ((collect FineGeometry.Nine.source 7 29184).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29184k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29184)) eb29184k7.val (endValue FineGeometry.Nine.source 7 29184)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29184k7 := input (q:=9) (k:=7) (t:=29184) (by decide) FineGeometry.Nine.source eb29184k7 vb29184k7 (by decide +kernel)
private noncomputable abbrev originalhb29184k7 := coarsen b29184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29184k7 : Cache (originalhb29184k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29184k7 : Cache (originalhb29184k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29184k7 := memo originalhb29184k7 ehb29184k7 vhb29184k7
private noncomputable abbrev originalub29184k7 := coarsen hb29184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29184k7 : Cache (originalub29184k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29184k7 : Cache (originalub29184k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29184k7 := memo originalub29184k7 eub29184k7 vub29184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29312k7 : Cache ((collect FineGeometry.Nine.source 7 29312).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29312k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29312)) eb29312k7.val (endValue FineGeometry.Nine.source 7 29312)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29312k7 := input (q:=9) (k:=7) (t:=29312) (by decide) FineGeometry.Nine.source eb29312k7 vb29312k7 (by decide +kernel)
private noncomputable abbrev originalhb29312k7 := coarsen b29312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29312k7 : Cache (originalhb29312k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29312k7 : Cache (originalhb29312k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29312k7 := memo originalhb29312k7 ehb29312k7 vhb29312k7
private noncomputable abbrev originalub29312k7 := coarsen hb29312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29312k7 : Cache (originalub29312k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29312k7 : Cache (originalub29312k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29312k7 := memo originalub29312k7 eub29312k7 vub29312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29440k7 : Cache ((collect FineGeometry.Nine.source 7 29440).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29440k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29440)) eb29440k7.val (endValue FineGeometry.Nine.source 7 29440)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29440k7 := input (q:=9) (k:=7) (t:=29440) (by decide) FineGeometry.Nine.source eb29440k7 vb29440k7 (by decide +kernel)
private noncomputable abbrev originalhb29440k7 := coarsen b29440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29440k7 : Cache (originalhb29440k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29440k7 : Cache (originalhb29440k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29440k7 := memo originalhb29440k7 ehb29440k7 vhb29440k7
private noncomputable abbrev originalub29440k7 := coarsen hb29440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29440k7 : Cache (originalub29440k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29440k7 : Cache (originalub29440k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29440k7 := memo originalub29440k7 eub29440k7 vub29440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29568k7 : Cache ((collect FineGeometry.Nine.source 7 29568).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29568k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29568)) eb29568k7.val (endValue FineGeometry.Nine.source 7 29568)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29568k7 := input (q:=9) (k:=7) (t:=29568) (by decide) FineGeometry.Nine.source eb29568k7 vb29568k7 (by decide +kernel)
private noncomputable abbrev originalhb29568k7 := coarsen b29568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29568k7 : Cache (originalhb29568k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29568k7 : Cache (originalhb29568k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29568k7 := memo originalhb29568k7 ehb29568k7 vhb29568k7
private noncomputable abbrev originalub29568k7 := coarsen hb29568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29568k7 : Cache (originalub29568k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29568k7 : Cache (originalub29568k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29568k7 := memo originalub29568k7 eub29568k7 vub29568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29696k7 : Cache ((collect FineGeometry.Nine.source 7 29696).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29696k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29696)) eb29696k7.val (endValue FineGeometry.Nine.source 7 29696)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29696k7 := input (q:=9) (k:=7) (t:=29696) (by decide) FineGeometry.Nine.source eb29696k7 vb29696k7 (by decide +kernel)
private noncomputable abbrev originalhb29696k7 := coarsen b29696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29696k7 : Cache (originalhb29696k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29696k7 : Cache (originalhb29696k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29696k7 := memo originalhb29696k7 ehb29696k7 vhb29696k7
private noncomputable abbrev originalub29696k7 := coarsen hb29696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29696k7 : Cache (originalub29696k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29696k7 : Cache (originalub29696k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29696k7 := memo originalub29696k7 eub29696k7 vub29696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29824k7 : Cache ((collect FineGeometry.Nine.source 7 29824).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29824k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29824)) eb29824k7.val (endValue FineGeometry.Nine.source 7 29824)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29824k7 := input (q:=9) (k:=7) (t:=29824) (by decide) FineGeometry.Nine.source eb29824k7 vb29824k7 (by decide +kernel)
private noncomputable abbrev originalhb29824k7 := coarsen b29824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29824k7 : Cache (originalhb29824k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29824k7 : Cache (originalhb29824k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29824k7 := memo originalhb29824k7 ehb29824k7 vhb29824k7
private noncomputable abbrev originalub29824k7 := coarsen hb29824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29824k7 : Cache (originalub29824k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29824k7 : Cache (originalub29824k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29824k7 := memo originalub29824k7 eub29824k7 vub29824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb29952k7 : Cache ((collect FineGeometry.Nine.source 7 29952).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb29952k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 29952)) eb29952k7.val (endValue FineGeometry.Nine.source 7 29952)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b29952k7 := input (q:=9) (k:=7) (t:=29952) (by decide) FineGeometry.Nine.source eb29952k7 vb29952k7 (by decide +kernel)
private noncomputable abbrev originalhb29952k7 := coarsen b29952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb29952k7 : Cache (originalhb29952k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb29952k7 : Cache (originalhb29952k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb29952k7 := memo originalhb29952k7 ehb29952k7 vhb29952k7
private noncomputable abbrev originalub29952k7 := coarsen hb29952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub29952k7 : Cache (originalub29952k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub29952k7 : Cache (originalub29952k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub29952k7 := memo originalub29952k7 eub29952k7 vub29952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30080k7 : Cache ((collect FineGeometry.Nine.source 7 30080).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30080k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30080)) eb30080k7.val (endValue FineGeometry.Nine.source 7 30080)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30080k7 := input (q:=9) (k:=7) (t:=30080) (by decide) FineGeometry.Nine.source eb30080k7 vb30080k7 (by decide +kernel)
private noncomputable abbrev originalhb30080k7 := coarsen b30080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30080k7 : Cache (originalhb30080k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30080k7 : Cache (originalhb30080k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30080k7 := memo originalhb30080k7 ehb30080k7 vhb30080k7
private noncomputable abbrev originalub30080k7 := coarsen hb30080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30080k7 : Cache (originalub30080k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30080k7 : Cache (originalub30080k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30080k7 := memo originalub30080k7 eub30080k7 vub30080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30208k7 : Cache ((collect FineGeometry.Nine.source 7 30208).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30208k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30208)) eb30208k7.val (endValue FineGeometry.Nine.source 7 30208)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30208k7 := input (q:=9) (k:=7) (t:=30208) (by decide) FineGeometry.Nine.source eb30208k7 vb30208k7 (by decide +kernel)
private noncomputable abbrev originalhb30208k7 := coarsen b30208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30208k7 : Cache (originalhb30208k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30208k7 : Cache (originalhb30208k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30208k7 := memo originalhb30208k7 ehb30208k7 vhb30208k7
private noncomputable abbrev originalub30208k7 := coarsen hb30208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30208k7 : Cache (originalub30208k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30208k7 : Cache (originalub30208k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30208k7 := memo originalub30208k7 eub30208k7 vub30208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30336k7 : Cache ((collect FineGeometry.Nine.source 7 30336).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30336k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30336)) eb30336k7.val (endValue FineGeometry.Nine.source 7 30336)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30336k7 := input (q:=9) (k:=7) (t:=30336) (by decide) FineGeometry.Nine.source eb30336k7 vb30336k7 (by decide +kernel)
private noncomputable abbrev originalhb30336k7 := coarsen b30336k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30336k7 : Cache (originalhb30336k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30336k7 : Cache (originalhb30336k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30336k7 := memo originalhb30336k7 ehb30336k7 vhb30336k7
private noncomputable abbrev originalub30336k7 := coarsen hb30336k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30336k7 : Cache (originalub30336k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30336k7 : Cache (originalub30336k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30336k7 := memo originalub30336k7 eub30336k7 vub30336k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30464k7 : Cache ((collect FineGeometry.Nine.source 7 30464).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30464k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30464)) eb30464k7.val (endValue FineGeometry.Nine.source 7 30464)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30464k7 := input (q:=9) (k:=7) (t:=30464) (by decide) FineGeometry.Nine.source eb30464k7 vb30464k7 (by decide +kernel)
private noncomputable abbrev originalhb30464k7 := coarsen b30464k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30464k7 : Cache (originalhb30464k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30464k7 : Cache (originalhb30464k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30464k7 := memo originalhb30464k7 ehb30464k7 vhb30464k7
private noncomputable abbrev originalub30464k7 := coarsen hb30464k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30464k7 : Cache (originalub30464k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30464k7 : Cache (originalub30464k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30464k7 := memo originalub30464k7 eub30464k7 vub30464k7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30592k7 : Cache ((collect FineGeometry.Nine.source 7 30592).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30592k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30592)) eb30592k7.val (endValue FineGeometry.Nine.source 7 30592)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30592k7 := input (q:=9) (k:=7) (t:=30592) (by decide) FineGeometry.Nine.source eb30592k7 vb30592k7 (by decide +kernel)
private noncomputable abbrev originalhb30592k7 := coarsen b30592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30592k7 : Cache (originalhb30592k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30592k7 : Cache (originalhb30592k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30592k7 := memo originalhb30592k7 ehb30592k7 vhb30592k7
private noncomputable abbrev originalub30592k7 := coarsen hb30592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30592k7 : Cache (originalub30592k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30592k7 : Cache (originalub30592k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30592k7 := memo originalub30592k7 eub30592k7 vub30592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30720k7 : Cache ((collect FineGeometry.Nine.source 7 30720).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30720k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30720)) eb30720k7.val (endValue FineGeometry.Nine.source 7 30720)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30720k7 := input (q:=9) (k:=7) (t:=30720) (by decide) FineGeometry.Nine.source eb30720k7 vb30720k7 (by decide +kernel)
private noncomputable abbrev originalhb30720k7 := coarsen b30720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30720k7 : Cache (originalhb30720k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30720k7 : Cache (originalhb30720k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30720k7 := memo originalhb30720k7 ehb30720k7 vhb30720k7
private noncomputable abbrev originalub30720k7 := coarsen hb30720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30720k7 : Cache (originalub30720k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30720k7 : Cache (originalub30720k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30720k7 := memo originalub30720k7 eub30720k7 vub30720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30848k7 : Cache ((collect FineGeometry.Nine.source 7 30848).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30848k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30848)) eb30848k7.val (endValue FineGeometry.Nine.source 7 30848)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30848k7 := input (q:=9) (k:=7) (t:=30848) (by decide) FineGeometry.Nine.source eb30848k7 vb30848k7 (by decide +kernel)
private noncomputable abbrev originalhb30848k7 := coarsen b30848k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30848k7 : Cache (originalhb30848k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30848k7 : Cache (originalhb30848k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30848k7 := memo originalhb30848k7 ehb30848k7 vhb30848k7
private noncomputable abbrev originalub30848k7 := coarsen hb30848k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30848k7 : Cache (originalub30848k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30848k7 : Cache (originalub30848k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30848k7 := memo originalub30848k7 eub30848k7 vub30848k7
end PrimePowerAP.CommonBands
