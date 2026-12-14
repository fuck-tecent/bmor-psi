import Conjectures.Goldbach.PcSingleStepFourierMoments.Sin

namespace PCMom

def target (R l : ℕ) := md R (D + powL (sinL l)/5)
def topN (b m l u : ℕ) := sHi (m*l/b) (m*u/b+1)
def directTerm (b m l u : ℕ) :=
  let y := topN b m l u
  let f := quotU y (m * sinL (l/b))
  powU f + powU (y/m+1)/5+1
def centerN (b m l u : ℕ) :=
  let f := quotU (scu (md pl (m*l/b)) (mu pu (m*u/b+1))) (scl 0 (mu pu (u/b+1)))
  powU f + powU (topN b m l u/m+1)/5+1
def direct (b m l u : ℕ) :=
  centerN b m l u +
    total (fun i => directTerm b m ((i+1)*D+l) ((i+1)*D+u)) ((b-1)/2) +
    total (fun i => directTerm b m ((i+1)*D-u) ((i+1)*D-l)) (b/2)
def directOK (b m R l u : ℕ) : Bool := decide (direct b m l u ≤ target R l)

def mesh (f : ℕ → ℕ → Bool) (stop : ℕ) : ℕ → List ℕ → Bool
  | l, [] => f l stop
  | l, u::us => f l u && mesh f stop u us

theorem mesh_ok {f : ℕ → ℕ → Bool} {l stop : ℕ} {us : List ℕ} {p : ℝ → Prop}
    (hc : mesh f stop l us = true)
    (step : ∀ i j, f i j = true → ∀ x : ℝ, val i ≤ x → x ≤ val j → p x)
    (x : ℝ) (hl : val l ≤ x) (hu : x ≤ val stop) : p x := by
  induction us generalizing l with
  | nil => exact step _ _ hc x hl hu
  | cons u us ih =>
    rw [mesh,Bool.and_eq_true] at hc
    rcases le_total x (val u) with h|h
    · exact step _ _ hc.1 x hl h
    · exact ih hc.2 h

end PCMom
