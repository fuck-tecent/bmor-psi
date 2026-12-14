import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale

noncomputable section
open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.High

def aux (E : ℕ) : Finset ℕ :=
  if E = 1 then {1} else (Ioc E (2*E)).filter Nat.Prime

def outer (Q e : ℕ) : Finset ℕ := (qWindow Q).filter (fun q => q.Coprime e)

def inner (T : Finset ℕ) (e : ℕ) : Finset ℕ := T.filter (fun t => t.Coprime e)

def row (N e v : ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter (fun n => n.Coprime e ∧ n % e = v)

def link (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e i : ℕ) : ℂ :=
  ∑ t ∈ inner T e, β t / (t:ℂ) * (if i.Coprime t then (F i:ℂ) else 0)

def count (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v m : ℕ) : ℂ :=
  ∑ i ∈ row N e v, ∑ t ∈ inner T e,
    if q*t ∣ m*i+2 then (F i:ℂ)*β t else 0

def expected (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v : ℕ) : ℂ :=
  (∑ i ∈ (row N e v).filter (fun i => i.Coprime q), link T β F e i) / (q.totient:ℂ)

def center (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v m : ℕ) : ℂ :=
  if m.Coprime q then expected N T β F e q v else 0

def smooth (M Q e : ℕ) (f g : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ∑ v ∈ range e,
    ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) * (f q v m * conj (g q v m))

def mean (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ∑ v ∈ range e,
    ((M:ℂ) / q * bumpHat 0) * (q.totient:ℂ) *
      (expected N T β F e q v * conj (expected N T β F e q v))

def fullZero (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ((M:ℂ) / q * bumpHat 0) *
    ∑ i ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*e)),
    ∑ j ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*e)),
      if i % e = j % e ∧ i % q = j % q then
        link T β F e i * conj (link T β F e j) else 0

def pairCount (M q t u i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => q*t ∣ m*i+2 ∧ q*u ∣ m*j+2),
    bumpC ((m:ℝ)/M)

def weightedPairs (N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) *
    ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      if i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j then
        (F i:ℂ)*(F j:ℂ)*∑ t ∈ inner T e, ∑ u ∈ inner T e,
          if modCond i j t u then β t * conj (β u) * g q t u i j else 0
      else 0

end Chen1715.High
end
