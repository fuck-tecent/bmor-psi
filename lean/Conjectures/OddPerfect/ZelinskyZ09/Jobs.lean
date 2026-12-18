import Conjectures.OddPerfect.ZelinskyZ09.Interface
import Conjectures.OddPerfect.ZelinskyZ09.Pair
namespace Zed09

def Job (P T m r d lo hi : ℕ) : Prop :=
  Odd P → Even T → 2 ≤ T → P < T → 2 ≤ m → 2 ≤ r → 0 < d → d < m+6 →
  ∀ (x : ℕ) (xs : List ℕ), lo ≤ x → x < hi →
    (x::xs).Pairwise (· < ·) → (∀ z ∈ x::xs, Nat.Prime z ∧ Odd z ∧ m < z) →
    (x::xs).length = r → P*(x::xs).prod = T*mProd (x::xs) + d →
    Listed (P*(x::xs).prod)

def bot (P T m lo : ℕ) : ℕ := max lo (max (m+1) (T/(T-P)+1))
def topB (P T r hi : ℕ) : ℕ := min hi ((r*T-1)/(T-P)+1)

def runB (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel+1, P,T,m,r,d,lo,hi =>
    let l := bot P T m lo
    let u := topB P T r hi
    if u ≤ l then true else
    if d % Nat.gcd P T ≠ 0 then true else
    if r = 2 then pairB P T m d (C (P*T-(T-P)*d)) else
    if l+1 < u then
      let v := (l+u)/2
      runB C fuel P T m r d l v && runB C fuel P T m r d v u
    else if couldPrime l then
      runB C fuel (P*l) (T*(l-1)) l (r-1) d 0 ((r-1)*(T*(l-1))+1)
    else true

end Zed09

namespace Zed09

def noneC (_ : ℕ) : ℕ := 0
def cc (c _ : ℕ) : ℕ := c
def br (n : ℕ) (l r : ℕ → ℕ) (x : ℕ) : ℕ := if x ≤ n then l x else r x

end Zed09
