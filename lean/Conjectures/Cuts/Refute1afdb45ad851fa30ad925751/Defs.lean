import Mathlib

namespace PCP4Refute

/-- Advance instruction index modulo `p`. -/
def ctNext {p : ℕ} (hp : 0 < p) (i : Fin p) : Fin p :=
  ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩

/-- One step of a cyclic tag system over `Fin p`. Halts (returns `none`) on empty word. -/
def ctStep {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) :
    Fin p × List Bool → Option (Fin p × List Bool)
  | (_, []) => none
  | (i, false :: v) => some (ctNext hp i, v)
  | (i, true :: v) => some (ctNext hp i, v ++ α i)

/-- Iterate cyclic tag step `n` times. -/
def ctStepN {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) :
    ℕ → Fin p × List Bool → Option (Fin p × List Bool)
  | 0, cfg => some cfg
  | n + 1, cfg => (ctStepN hp α n cfg).bind (ctStep hp α)

/-- Instruction `h` fires at step `t` from `(0, w0)` with remaining suffix `v`. -/
def CTFiresAt {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) (h : Fin p)
    (w0 : List Bool) (t : ℕ) (v : List Bool) : Prop :=
  ctStepN hp α t (⟨0, hp⟩, w0) = some (h, true :: v)

/-- Instruction `h` eventually fires from `(0, w0)`. -/
def CTReachesH {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) (h : Fin p)
    (w0 : List Bool) : Prop :=
  ∃ t v, CTFiresAt hp α h w0 t v

/-- Step `t` is the earliest firing of `h` from `(0, w0)`, with remaining suffix `v`. -/
def IsFirstFiring {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) (h : Fin p)
    (w0 : List Bool) (t : ℕ) (v : List Bool) : Prop :=
  CTFiresAt hp α h w0 t v ∧ ∀ t' < t, ∀ v', ¬ CTFiresAt hp α h w0 t' v'

/-- Bundled undecidable cyclic tag source (Halava-Salo Lemma 1 interface). -/
structure CyclicTagSource where
  p : ℕ
  hp : 2 ≤ p
  α : Fin p → List Bool
  h : Fin p
  hh : 0 < h.val
  w0 : ℕ → List Bool
  hw0_prim : Primrec w0
  hw0_ne : ∀ n, w0 n ≠ []
  undec : ¬ ComputablePred (fun n : ℕ => CTReachesH (by omega : 0 < p) α h (w0 n))
  nonhalt_inf : ∀ n, ¬ CTReachesH (by omega : 0 < p) α h (w0 n) →
    ∀ t, ∃ cfg, ctStepN (by omega : 0 < p) α t (⟨0, by omega⟩, w0 n) = some cfg ∧ cfg.2 ≠ []
  no_refire : ∀ n t v,
    IsFirstFiring (by omega : 0 < p) α h (w0 n) t v →
    ∀ k (hk : k < v.length), v[k] = true → (h.val + 1 + k) % p ≠ h.val

/-- Binary tag step (`false` = `b`, `true` = `c`): rules `R(b) = [b]`, `R(c) = P`. -/
def tagStep (d : ℕ) (P : List Bool) (W : List Bool) : Option (List Bool) :=
  if W.length < d then none
  else some (W.drop d ++ match W with | true :: _ => P | _ => [false])

/-- Iterate binary tag step `n` times. -/
def tagStepN (d : ℕ) (P : List Bool) : ℕ → List Bool → Option (List Bool)
  | 0, W => some W
  | n + 1, W => (tagStepN d P n W).bind (tagStep d P)

/-- Binary tag computation from `W` halts in finitely many steps. -/
def TagHalts (d : ℕ) (P : List Bool) (W : List Bool) : Prop :=
  ∃ t W', tagStepN d P t W = some W' ∧ W'.length < d

/-- Guard condition (1) from Halava-Salo (arXiv:2612.09469):
    `P = U ++ [false]`, `|P| = 1 + q * (d - 1)` (`q ≥ 2`),
    `P[d - 2] = true`, and `P[j * (d - 1) - 1] = false` for `2 ≤ j ≤ q`. -/
structure GuardedTagProp (d : ℕ) (P : List Bool) : Prop where
  hd : 2 ≤ d
  hlen : ∃ q, 2 ≤ q ∧ P.length = 1 + q * (d - 1)
  hlast : P[P.length - 1]? = some false
  hfirst : P[d - 2]? = some true
  hrest : ∀ j, 2 ≤ j → j * (d - 1) < P.length → P[j * (d - 1) - 1]? = some false

/-- Target 4-pair binary PCP predicate. -/
def HasPCP4Sol (P : List (List Bool × List Bool)) : Prop :=
  P.length = 4 ∧ ∃ I : List ℕ, I ≠ [] ∧
    (∀ i ∈ I, i < P.length) ∧
    (I.flatMap fun i => (P.getD i ([], [])).1) = (I.flatMap fun i => (P.getD i ([], [])).2)

end PCP4Refute
