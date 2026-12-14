import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.PrimeCounting

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- RampPrimeTest.lean
section
namespace Erdos708.ElementaryRamp
def factorial500 : ℕ := 1220136825991110068701238785423046926253574342803192842192413588385845373153881997605496447502203281863013616477148203584163378722078177200480785205159329285477907571939330603772960859086270429174547882424912726344305670173270769461062802310452644218878789465754777149863494367781037644274033827365397471386477878495438489595537537990423241061271326984327745715546309977202781014561081188373709531016356324432987029563896628911658974769572087926928871281780070265174507768410719624390394322536422605234945850129918571501248706961568141625359056693423813008856249246891564126775654481886506593847951775360894005745238940335798476363944905313062323749066445048824665075946735862074637925184200459369692981022263971952597190945217823331756934581508552332820762820023402626907898342451712006207714640979456116127629145951237229913340169552363850942885592018727433795173014586357570828355780158735432768888680120399882384702151467605445407663535984174430480128938313896881639487469658817504506926365338175055478128640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem factorial500_eq : factorial500 = (500:ℕ).factorial := by decide +kernel
def divisorKey (n : ℕ) := if n ≤ 501 then (n-1).factorial else factorial500
def fastPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ Nat.gcd n (divisorKey n) = 1)
private theorem divisorKey_eq (n : ℕ) : divisorKey n = (min 500 (n-1)).factorial := by
  unfold divisorKey
  split_ifs with hn
  · rw [min_eq_right (by omega)]
  · rw [min_eq_left (by omega),factorial500_eq]
private theorem not_dvd_fact_of_lt {p : ℕ} (hp : p.Prime) (m : ℕ) (h : m<p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hm
    rcases hp.dvd_mul.mp hm with hd | hd
    · exact (Nat.not_le.mpr h) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    · exact ih (by omega) hd
theorem fastPrime_iff {n : ℕ} (hn : n ≤ 250000) : fastPrime n = true ↔ n.Prime := by
  rw [fastPrime, decide_eq_true_eq, divisorKey_eq]
  constructor
  · rintro ⟨h2,hg⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h2,?_⟩
    intro d hd hsq hdv
    have h0 : 0 < d := by omega
    have h1 : d ≤ n-1 := by
      have hh := Nat.sqrt_lt_self h2
      omega
    have hs : Nat.sqrt 250000 < 501 := Nat.sqrt_lt.mpr (by decide +kernel)
    have hh : d ≤ 500 := by
      have := hsq.trans (Nat.sqrt_le_sqrt hn)
      omega
    have hdf : d ∣ (min 500 (n-1)).factorial := Nat.dvd_factorial h0 (le_min hh h1)
    have hz := Nat.dvd_gcd hdv hdf
    rw [hg] at hz
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hz
    omega
  · intro h
    have hmin : min 500 (n-1) < n := by
      have := min_le_right 500 (n-1)
      have := h.two_le
      omega
    exact ⟨h.two_le,h.coprime_iff_not_dvd.mpr (not_dvd_fact_of_lt h _ hmin)⟩
end Erdos708.ElementaryRamp
end

-- SlimBase.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def S : Nat := 10000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def up (a b : Nat) : Nat := (a+b-1)/b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ball (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && ball p n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def span (a b : Nat) (p : Nat → Bool) : Bool := ball (fun i => p (a+i)) (b-a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nsum (p : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => nsum p n + p n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logTerm (v : Nat) : Nat → Nat
| 0 => v
| n+1 => logTerm v n * v * v / (S*S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lowLog (x y : Nat) : Nat :=
  let v := (x-y)*S/(x+y)
  nsum (fun i => 2*logTerm v i/(2*i+1)) 20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lg (x : Nat) : Nat :=
  nsum (fun i => if 2^(i+1) ≤ x then 1 else 0) 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def loLog (x : Nat) := lowLog x (2^(lg x)) + lg x * lowLog 2 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hiLog (x : Nat) := loLog x + 10000*(lg x+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def prime600 (x : Nat) : Bool :=
  decide (2 ≤ x ∧ x ≤ 600) && span 2 25 (fun j => decide (x ≤ j ∨ x % j ≠ 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oddPrimes : List Nat :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,
   193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,
   293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,
   409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,
   521,523,541,547,557,563,569,571,577,587,593,599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fac : Nat → Nat
| 0 => 1
| n+1 => fac n * (n+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def harm := nsum (fun i => S/(i+1)) 1000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def eLo := harm - hiLog 1000 - S / 2000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def eHi := harm + 1000 - loLog 1000 - S / 2000 + S / 1000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tayNum (x : Nat) :=
  nsum (fun i => x^i * S^(19-i) * (fac 20 / fac i)) 20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kl := 5614589688958881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kh := 5614595303608086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def basic : Bool :=
  decide (oddPrimes = ((List.range 601).drop 3).filter prime600) &&
  decide (oddPrimes.length = 108) &&
  span 1 1001 (fun x => decide (2^(lg x) ≤ x ∧ x ≤ 2*2^(lg x))) &&
  decide (loLog 600 * 100 > 639*S) &&
  decide (0 < eLo ∧ eLo < eHi ∧ eHi < S) &&
  decide (S^20*fac 20/(tayNum eHi+2*S^19) = kl) &&
  decide (up (S^20*fac 20) (tayNum eLo) = kh) &&
  decide (56*S < 100*kl ∧ kl < kh ∧ 100*kh < 57*S) &&
  decide (100000 * nsum (fun i => 4^(8-i)*(fac 8 / fac i)) 9 > 128402 * 4^8 * fac 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basic_pass : basic = true := by decide +kernel
end Erdos708.Slim
end

-- RampRawData.lean
section
namespace Erdos708.ElementaryRamp
set_option maxRecDepth 50000 in
def scale := Erdos708.Slim.S
set_option maxRecDepth 50000 in
def limit : ℕ := 250000
set_option maxRecDepth 50000 in
def logLo (p : ℕ) :=
  Erdos708.Slim.lowLog p (2^p.log2) + p.log2 * Erdos708.Slim.lowLog 2 1
set_option maxRecDepth 50000 in
def logHi (p : ℕ) := logLo p + 10000*(p.log2+1)
set_option maxRecDepth 50000 in
def ceilD (a b : ℕ) := (a+b-1)/b
set_option maxRecDepth 50000 in
structure RawState where
  vlo : ℕ
  vhi : ℕ
  klo : ℕ
  khi : ℕ
  rlo : ℕ
  rhi : ℕ
  dlo : ℕ
  dhi : ℕ
deriving DecidableEq, Repr
set_option maxRecDepth 50000 in
def initial : RawState := ⟨scale,scale,0,0,0,0,0,0⟩
set_option maxRecDepth 50000 in
def addPowers (p l h : ℕ) : ℕ → ℕ → ℕ → RawState → RawState
  | 0, _, _, s => s
  | k+1, a, q, s =>
    if q > limit then s else
      addPowers p l h k (a+1) (q*p)
        ⟨s.vlo, s.vhi, s.klo, s.khi, s.rlo+l/q, s.rhi+ceilD h q,
         s.dlo+l*(logLo limit-a*h)/(q*scale), s.dhi+ceilD (h*(logHi limit-a*l)) (q*scale)⟩
set_option maxRecDepth 50000 in
def rawStep (s : RawState) (p : ℕ) : RawState × Bool :=
  let l := logLo p
  let h := logHi p
  let vl := s.vlo*(p-1)/p
  let vh := ceilD (s.vhi*(p-1)) p
  let t := 64*scale
  let klo := s.klo+(if 600 < p then t/(1000*p) else 0)
  let khi := s.khi+(if 600 < p then ceilD t (1000*p) else 0)
  let good := decide (600 < p →
    h*s.vhi ≤ 5614589688958881*scale ∧
    5614595303608086*scale ≤ (l+6*scale/100)*vl)
  (addPowers p l h 18 1 p {s with vlo := vl,vhi := vh,klo := klo,khi := khi},good)
set_option maxRecDepth 50000 in
def noPrime (a b : ℕ) : Bool :=
  (List.range (b-a)).all fun j ↦ !(fastPrime (a+j))
set_option maxRecDepth 50000 in
def numericalPage : RawState → List ℕ → RawState × Bool
  | s, [] => (s,true)
  | s, p::ps =>
    let t := rawStep s p
    let r := numericalPage t.1 ps
    (r.1,t.2 && r.2)
set_option maxRecDepth 50000 in
def enumerationPage : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p::ps =>
    decide (a < p ∧ p ≤ limit) && fastPrime p && noPrime (a+1) p && enumerationPage p ps
set_option maxRecDepth 50000 in
structure Batch where
  prev : ℕ
  start : RawState
  primes : List ℕ
  last : ℕ
  finish : RawState
set_option maxRecDepth 50000 in
def Batch.checked (b : Batch) : Prop :=
  numericalPage b.start b.primes = (b.finish,true) ∧
    enumerationPage b.prev b.primes = true ∧
    b.primes.getLast? = some b.last
set_option maxRecDepth 50000 in
instance (b : Batch) : Decidable b.checked := by
  unfold Batch.checked
  infer_instance
set_option maxRecDepth 50000 in
theorem final_gap : noPrime 249990 250001 = true := by decide +kernel
set_option maxRecDepth 50000 in
theorem max_power_endpoint : (2:ℕ)^18 > limit := by decide +kernel
end Erdos708.ElementaryRamp
end
