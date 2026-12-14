import Conjectures.Goldbach.PcSingleStepFourierMoments.DirectCalc

namespace PCMom

def centerF (a A l u : ℕ) := scl (md pl (md a l)) (mu pu (mu A u))
def sideF (a A l u : ℕ) := dd (sLo (md a l) (mu A u)) (mu pu (mu A u))

def otherG (a A M l u : ℕ) :=
  mu 10300000000 (sHi (md a l + 5000000000) (mu A u + 5000000000) / M + 1)

def slopeL (q : ℕ) := 7*D^2/(8*q)
def slopeU (q : ℕ) := slopeL q + 1
def capU (q : ℕ) := q^7/(8*D^6)+1
def param (q k F : ℕ) := max q (root (md k F))
def benefit (q k F : ℕ) :=
  md (slopeL q - slopeU (param q k F)) (md F F)
def fee (q k F : ℕ) := capU (param q k F)
def charge (q k F G : ℕ) :=
  fee q k F + mu 10110000000 (mu (slopeU q - slopeL (param q k F)) (mu F G))

def both (J l u : ℕ) (f : ℕ → ℕ → ℕ) :=
  total (fun i => f ((i+1)*D+l) ((i+1)*D+u)) J +
  total (fun i => f ((i+1)*D-u) ((i+1)*D-l)) J

def gainN (a A q k J l u : ℕ) :=
  benefit q k (centerF a A l u) +
  both J l u (fun i j => benefit q k (sideF a A i j))
def feeN (a A q J l u : ℕ) :=
  fee q D (centerF a A l u) +
  both J l u (fun i j => fee q D (sideF a A i j))
def payN (a A M q k J l u : ℕ) :=
  charge q k (centerF a A l u) (otherG a A M l u) +
  both J l u (fun i j => charge q k (sideF a A i j) (otherG a A M i j))

def tCost (q J r d : ℕ) :=
  2*(r^2+1-J)*capU q + (d*q/(1000*r)+1)
def sCost (b B a q J r : ℕ) :=
  du (slopeU q) a + (b*powU (du D (b*a))/5+1) +
    (if r = 0 then (B-(2*J+1))*capU q else tCost q J r 431)
def vCost (B a q J r : ℕ) :=
  du (slopeU q) a +
    (if r = 0 then (B-2*(2*J+1))*capU q else 2*tCost q J r 1320)

def scalarTest (a A q J R Z l u : ℕ) : Bool :=
  decide (Z + feeN a A q J l u ≤ target R l + gainN a A q D J l u)

def vecTest (a A M q J Y Z l u k k' : ℕ) : Bool :=
  let l' := 5000000000-u
  let u' := 5000000000-l
  let L := min (gainN a A q k J l u) (gainN a A q k' J l' u')
  decide (Z + payN a A M q k J l u + payN a A M q k' J l' u' ≤ Y + M*L/(M+1))

def net (f : ℕ → ℕ → ℕ → ℕ → Bool) (stop : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool
  | l, [] => decide (stop < l)
  | l, (u,k,k')::us => f l u k k' && (decide (stop ≤ u) || net f stop u us)

theorem net_ok {f : ℕ → ℕ → ℕ → ℕ → Bool} {l stop : ℕ}
    {us : List (ℕ × ℕ × ℕ)} {p : ℝ → Prop}
    (hc : net f stop l us = true)
    (step : ∀ i j k k', f i j k k' = true → ∀ x : ℝ, val i ≤ x → x ≤ val j → p x)
    (x : ℝ) (hl : val l ≤ x) (hu : x ≤ val stop) : p x := by
  induction us generalizing l with
  | nil =>
    rw [net,decide_eq_true_eq] at hc
    have := vp (show 0 < l-stop by omega)
    rw [vs hc.le] at this
    linarith
  | cons t us ih =>
    obtain ⟨u,k,k'⟩ := t
    rw [net,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases le_total x (val u) with h|h
    · exact step _ _ _ _ hc.1 x hl h
    rcases hc.2 with hh|hh
    · exact step _ _ _ _ hc.1 x hl (hu.trans (vle hh))
    · exact ih hh h

end PCMom
