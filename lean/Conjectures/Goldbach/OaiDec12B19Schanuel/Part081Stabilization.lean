import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part059Readout
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry
section

/-!
# Isomorphism of pairs

The ordered pair (x,y) determines an arrow-like invariant under
simultaneous addition of a spectator and application of a gate.
We can compare pairs modulo these transformations (`IsoPair`);
distance is invariant under the `IsometricGates` laws.

The `dist_circuit` tactic proves isomorphism of pairs or equality
of distances using circuit coherence (as in `circuit`). Roughly:

* For two state expressions x,y on the same register, draw the circuit
  of y forwards and the circuit of x backwards, connecting the common
  register. This is a circuit from the pure inputs of y to those of x.
  Reduce it (cancel inverse gates, commuting disjoint gates as needed).
* For x',y' do likewise. Test that the two circuits, as graphs with
  labeled vertices & ports (including input state expressions, outputs),
  are isomorphic. (We add spectators to account for mismatched
  irrelevant parts.) Then certify: there is a permutation/reassociation
  connecting the two circuits, with the outputs identified.
* This means we have related the following two pairs by a common gate:
  (a) running x in reverse on both x (which returns x's inputs) and y;
  (b) running x' in reverse on x' and y'.

The tactic is not complete (e.g. complications around 0-wire registers).

-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v
section
variable {R : Type u} [GateSystem R] {A B C D E F : R}
variable {X : R → Type v} [Wires X]

/-- Stable isomorphism of ordered pairs of states. -/
inductive IsoPair : {A B : R} → X A → X A → X B → X B → Prop
  | gate {A B : R} (g : (GateSystem.Gate A B)) (x y : X A) : IsoPair x y (run g x) (run g y)
  | stabilize {A B : R} (x y : X A) (z : X B) : IsoPair x y ((Wiring.pack x z)) ((Wiring.pack y z))
  | symm {A B : R} {x y : X A} {x' y' : X B} :
      IsoPair x y x' y' → IsoPair x' y' x y
  | trans {A B C : R} {x y : X A} {x' y' : X B} {x'' y'' : X C} :
      IsoPair x y x' y' → IsoPair x' y' x'' y'' → IsoPair x y x'' y''

namespace IsoPair

variable {x y : X A} {s t : X B}

theorem refl (x y : X A) : IsoPair x y x y := by
  simpa only [run_id] using gate idG x y

theorem dist_eq [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y s t) :
    dist x y = dist s t := by
  induction h with
  | gate => rw [dist_run]
  | stabilize => rw [dist_pack_right]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem dist_rev [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y t s) :
    dist x y = dist s t :=
  h.dist_eq.trans (dist_comm _ _)

theorem eq_if (h : IsoPair x y s t) [∀ A, MetricSpace (X A)] [IsometricGates X] :
    (x = y) ↔ s = t := by
  rw [← dist_eq_zero, h.dist_eq, dist_eq_zero]

theorem start (x : X A) (y : X B) (u v : X C) (z : X D)
    (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B C)) (k : (GateSystem.Gate (GateSystem.pair B D) (GateSystem.pair A D)))
    (pu : run g x = u) (pv : run h y = v)
    (e : (GateSystem.par (((GateSystem.seq h (invG g)))) idG) = k) :
    IsoPair u v ((Wiring.pack x z)) (run k ((Wiring.pack y z))) := by
  rw [← e, run_par, run_seq, run_id, pv]
  refine (gate (invG g) u v).trans ?_
  rw [← pu, run_inv]
  exact stabilize ..

theorem out
    (u v : X A) (u' v' : X B)
    (x : X C) (y : X D) (x' : X E) (y' : X F)
    (g : (GateSystem.Gate D C)) (h : (GateSystem.Gate F E))
    (p : (GateSystem.Gate C E)) (q : (GateSystem.Gate D F))
    (l : IsoPair u v x (run g y))
    (r : IsoPair u' v' x' (run h y'))
    (ip : run p x = x') (iq : run q y = y')
    (eq : (GateSystem.seq g p) = (GateSystem.seq q h)) :
    IsoPair u v u' v' := by
  refine l.trans ((gate p ..).trans ?_)
  rw [ip, ← run_seq, eq, run_seq, iq]
  exact r.symm

end IsoPair
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
section

/-!
# Particle calculus

A particle is like an approximate state
except that it's defined only after tensoring with a background.
Discrepancy of particles is measured by a *fresh* test, their
background registers always separate. The test gives a triangle
inequality and also measures impurity (testing against oneself).
CAT geometry lets us purify particles iteratively.

This file proves:
* saturation for core states (given saturation on ambient),
* exact splitting from a two-copy test in a nice saturated rig.

Particles are also for our stabilization construction.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open Checks

open CAT Filter
open scoped Topology

variable {R : Type*} [GateSystem R]
variable {A B C D : R}

/-- Swap last two wires of three. -/
abbrev wakeG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A B))) C) (GateSystem.pair (((GateSystem.pair A C))) B)) :=
  (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG swapG) (invG assocG)))

/-- Swap wires 2 and 3 of four. -/
abbrev weaveG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A B))) (GateSystem.pair C D)) (GateSystem.pair (((GateSystem.pair A C))) (GateSystem.pair B D))) :=
  (GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par wakeG idG) assocG))

/-- Swap wires 2 and 4 of four. -/
abbrev crossG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A B))) (GateSystem.pair C D)) (GateSystem.pair (((GateSystem.pair A D))) (GateSystem.pair C B))) :=
  (GateSystem.seq (GateSystem.par idG swapG) (GateSystem.seq weaveG (GateSystem.par idG swapG)))

variable (X : R → Type*)

structure Particle (A : R) where
  bath : R
  bg : X bath
  body : X ((GateSystem.pair A bath))

namespace Particle

variable {X} [Wires X]

abbrev atom (x : X A) : Particle X A :=
  ⟨unitR, vac, (Wiring.pack x vac)⟩

abbrev act (g : (GateSystem.Gate A B)) (p : Particle X A) : Particle X B :=
  ⟨p.bath, p.bg, run ((GateSystem.par g idG)) p.body⟩

abbrev tens (p : Particle X A) (q : Particle X B) : Particle X ((GateSystem.pair A B)) :=
  ⟨(GateSystem.pair p.bath q.bath), (Wiring.pack p.bg q.bg), run weaveG ((Wiring.pack p.body q.body))⟩

abbrev pad (p : Particle X A) (x : X B) : Particle X A :=
  ⟨(GateSystem.pair p.bath B), (Wiring.pack p.bg x), run assocG ((Wiring.pack p.body x))⟩

variable [∀ A, MetricSpace (X A)]

/-- Discrepancy, fresh test. -/
def delta (p q : Particle X A) : ℝ :=
  dist ((Wiring.pack p.body q.bg)) (run wakeG ((Wiring.pack q.body p.bg)))

theorem delta_nonneg (p q : Particle X A) : 0 ≤ delta p q := dist_nonneg

variable [Coherent R] [IsometricGates X]

theorem delta_comm (p q : Particle X A) : delta p q = delta q p := by
  unfold delta wakeG; exact IsoPair.dist_rev (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _
      _ (ev_par (run_id _) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _ _ rfl (ev_par
      (run_id _) (run_id _)) rfl) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
      (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk
      (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq
      (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _
      _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)) (run_id _)) (ev_inv (ev_par (ev_seq (ev_par
      (run_id _) (run_id _)) (ev_inv (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _))
      (ev_inv (run_assoc _ _ _)))))) (run_id _)))) (Eq.symm (run_id _))))))) (run_id _)) (Eq.symm (Eq.trans
      (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))

theorem delta_triangle (p q r : Particle X A) :
    delta p r ≤ delta p q + delta q r := by
  rw [delta, ← dist_pack_right _ _ q.bg]
  let middle := run ((GateSystem.seq (GateSystem.par wakeG idG) wakeG)) ((Wiring.pack (((Wiring.pack q.body p.bg))) r.bg))
  refine (dist_triangle _ middle _).trans_eq ?_
  unfold middle delta wakeG
  exact congrArg₂ _ (by
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _ _
      (ev_par (ev_par (run_id _) (run_id _)) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack p.body
      r.bg) q.bg) _ _ _ (ev_par (run_id _) (run_id _)) rfl rfl) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq
      (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _
      _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))) (ev_via
      _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk
      (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk (richLeaf tk
      _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (ev_par
      (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id
      _)) (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))
      (ev_inv (ev_par (ev_par (run_id _) (run_id _)) (run_id _)))) (run_id _)) (ev_seq (ev_seq (ev_par (ev_seq
      (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _))
      (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id
      _)))))) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _))
      (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (ev_seq
      (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id
      _))))))))))) (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
      (run_swap _ _) (run_id _)))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self
      _))) (seq_id _))))) (by
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack q.body r.bg) _ _ _
      rfl (ev_par rfl (run_id _)) rfl) (IsoPair.start _ _ _ _ (pack (pack q.body p.bg) r.bg) _ _ _ (ev_par
      (run_id _) (run_id _)) rfl rfl) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id
      _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk
      => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _))
      (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk
      _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
      (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (ev_inv (ev_seq (ev_par (ev_seq
      (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))
      (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))))
      (run_id _)) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _)))
      (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _
      _ _)) (ev_par (run_swap _ _) (run_id _)))))) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq
      (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _))))
      (run_id _)))) (Eq.symm (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _)
      (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))))))))) (ev_seq (ev_seq (ev_par (ev_seq
      (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _))
      (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id
      _)))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _)))))

theorem delta_atom (x : X A) (p : Particle X A) :
    delta (atom x) p = dist ((Wiring.pack x p.bg)) p.body := by
  dsimp +instances only [delta, atom, wakeG]
  exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack x p.bg) _ _ _
      (ev_par (ev_par (run_id _) (run_id _)) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack x vac)
      p.bg) _ _ _ (ev_par (run_id _) (run_id _)) (run_id _) rfl) (ev_par (ev_par (run_right _) (run_id _))
      (ev_par (ev_inv (run_right _)) (run_id _))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
      (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richVac tk)) (richPair tk
      (richLeaf tk _) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _
      _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_par
      (run_id _) (run_id _)) (run_id _)))) (run_id _)) (ev_par (ev_par (run_right _) (run_id _)) (ev_par (ev_inv
      (run_right _)) (run_id _)))) (ev_inv (ev_par (ev_seq (run_id _) (ev_inv (ev_par (run_id _) (run_id _))))
      (run_id _)))) (Eq.symm (ev_par (run_right _) (ev_par (ev_inv (run_right _)) (run_id _))))))))) (ev_par
      (run_right _) (ev_par (ev_inv (run_right _)) (run_id _)))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _)
      (seqcongr rfl (inv_seq_self _))) (seq_id _))))

@[simp] theorem delta_atom_atom (x y : X A) :
    delta (atom x) (atom y) = dist x y := by
  rw [delta_atom]
  exact dist_pack_right ..

theorem delta_act (g : (GateSystem.Gate A B)) (p q : Particle X A) :
    delta (p.act g) (q.act g) = delta p q := by
  dsimp +instances only [delta, act, wakeG]
  exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _ _
      (ev_par rfl (run_id _)) (ev_compile _ (ev_par rfl (run_id _))) (Eq.trans (Eq.trans (parcongr (seqcongr rfl
      (Eq.trans (invG_par _ _) (parcongr (invG_par _ _) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl
      (sewseq _ _ _ _ _ (sewseq _ _ _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm
      (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _) (seq_assoc _ _ _)
      (seq_assoc _ _ _)) (seq_assoc _ _ _)) (sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _) (sewpar _ _ _ _ _ _ _ _
      (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _
      _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))
      (seq_assoc _ _ _))) (cancelStep _ _ _ _ _ _ _ rfl (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair
      tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richPair tk
      (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk))))) (fun _ => (Eq.trans
      (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv
      (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _)
      (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv
      (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _)
      (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_par (ev_seq
      (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)))
      (run_assoc _ _ _)) (run_assoc _ _ _)) (Eq.symm (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _))
      (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))))))))) rfl))) (IsoPair.start _ _ _ _ (pack
      p.body q.bg) _ _ _ (ev_par (run_id _) (run_id _)) rfl rfl) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _
      _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf
      tk _)) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans
      (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (run_assoc _ _
      _)) (run_assoc _ _ _)) (ev_seq (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
      (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq
      (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _
      _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _
      _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _))
      (ev_par (run_swap _ _) (run_id _)))) (run_right _)))) (run_id _)) (ev_inv (ev_par (ev_seq (ev_seq
      (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par
      (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (run_id _))))))) (run_id _)) (Eq.symm (Eq.trans (Eq.trans
      (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))

theorem delta_pad (p q : Particle X A) (x : X B) :
    delta (p.pad x) q = delta p q := by
  dsimp +instances only [delta, pad, wakeG]
  exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _ _
      (ev_par rfl (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack p.body x) q.bg) _ _ _ (ev_par (run_id
      _) (run_id _)) rfl rfl) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _)
      (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk
      => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk
      (richLeaf tk _) (richLeaf tk _))) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk
      _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id
      _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (run_assoc _ _ _) (run_id _)))) (run_id
      _)) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv
      (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _))
      (ev_par (run_swap _ _) (run_id _)))))) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
      (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id
      _)))) (Eq.symm (ev_seq (ev_seq (ev_par (ev_inv (run_assoc _ _ _)) (run_id _)) (run_assoc _ _ _)) (ev_par
      (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))))))))) (ev_seq (ev_seq
      (ev_par (ev_inv (run_assoc _ _ _)) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv
      (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _)
      (seqcongr rfl (inv_seq_self _))) (seq_id _))))

theorem delta_pad_right (p q : Particle X A) (x : X B) :
    delta p (q.pad x) = delta p q := by rw [delta_comm, delta_pad, delta_comm]

theorem delta_tens_atom (p q : Particle X A) :
    delta (p.tens (atom q.bg)) (atom q.body) = delta p q := by
  dsimp +instances only [delta, tens, atom, weaveG, wakeG]
  exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack p.body q.bg) _ _ _
      (ev_par rfl (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack p.body (pack q.bg vac)) vac) _ _ _
      (ev_par (run_id _) (run_id _)) rfl rfl) (ev_par (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq
      (ev_par (run_right _) (run_id _)) (run_right _)))) (ev_seq (ev_inv (run_right _)) (ev_par (ev_par (run_id
      _) (ev_inv (run_right _))) (run_id _)))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
      (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richVac tk))
      (richPair tk (richLeaf tk _) (richVac tk))) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _))
      (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq
      (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_inv (run_assoc
      _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
      (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (run_id _)))) (run_id _)) (ev_par (ev_seq (run_assoc
      _ _ _) (ev_par (run_id _) (ev_seq (ev_par (run_right _) (run_id _)) (run_right _)))) (ev_seq (ev_inv
      (run_right _)) (ev_par (ev_par (run_id _) (ev_inv (run_right _))) (run_id _))))) (ev_inv (ev_par (ev_seq
      (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv
      (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (ev_par (ev_par (run_right _) (run_right _))
      (ev_seq (ev_inv (run_right _)) (ev_par (ev_par (run_id _) (ev_inv (run_right _))) (run_id _))))))))))
      (ev_par (ev_par (run_right _) (run_right _)) (ev_seq (ev_inv (run_right _)) (ev_par (ev_par (run_id _)
      (ev_inv (run_right _))) (run_id _))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl
      (inv_seq_self _))) (seq_id _))))

private theorem delta_tens_eq (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') =
      dist ((Wiring.pack (((Wiring.pack p.body p'.bg))) (Wiring.pack q.body q'.bg)))
        ((Wiring.pack (run wakeG ((Wiring.pack p'.body p.bg))) (run wakeG ((Wiring.pack q'.body q.bg))))) := by
  dsimp +instances only [delta, tens, weaveG, wakeG]
  exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack p.body
      p'.bg) (pack q.body q'.bg)) _ _ _ (ev_par rfl (ev_par (run_id _) (run_id _))) (ev_compile _ (ev_par rfl
      (ev_par (run_id _) (run_id _)))) rfl) (IsoPair.start _ _ _ _ (pack (pack p.body q.body) (pack p'.bg
      q'.bg)) _ _ _ (ev_par (ev_par (run_id _) (run_id _)) (ev_par (run_id _) (run_id _))) (ev_par rfl rfl) rfl)
      (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))) (ev_seq (ev_seq
      (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _)))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk
      => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _))
      (richPair tk (richLeaf tk _) (richLeaf tk _))) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richPair tk
      (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk
      (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq
      (ev_seq (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq
      (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par
      (run_id _) (run_id _))) (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
      (run_assoc _ _ _))))) (ev_inv (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq
      (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))
      (run_assoc _ _ _))) (ev_par (run_id _) (run_id _))))) (run_id _)) (ev_par (ev_seq (ev_seq (run_assoc _ _
      _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
      (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _)
      (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))))
      (ev_inv (run_assoc _ _ _))))) (ev_inv (ev_par (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
      (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id
      _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))))) (ev_inv (ev_par (ev_par (run_id _) (run_id _)) (ev_par
      (run_id _) (run_id _))))) (run_id _)))) (Eq.symm (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id
      _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))))
      (ev_inv (run_assoc _ _ _))) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv
      (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _
      _)))))))))) (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _
      _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))) (ev_seq
      (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap
      _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))))) (Eq.symm (Eq.trans (Eq.trans
      (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))

theorem delta_tens_le (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') ≤ delta p p' + delta q q' := by
  rw [delta_tens_eq]
  exact dist_pack_le ..

theorem le_delta_tens (p p' : Particle X A) (q q' : Particle X B) :
    delta p p' ≤ delta (p.tens q) (p'.tens q') + delta q q' := by
  rw [delta_tens_eq, delta, ← dist_pack_right _ _ ((Wiring.pack q.body q'.bg))]
  exact (dist_triangle_right ..).trans_eq (congrArg (_ + ·) (dist_pack_left ..))

omit [Coherent R] in
/-- The test varies continuously under errors in the reference and body. -/
theorem delta_error (b b' : X B) (x x' : X ((GateSystem.pair A B))) (p : Particle X A) :
    delta ⟨B,b,x⟩ p ≤ delta ⟨B,b',x'⟩ p + dist b b' + dist x x' := by
  dsimp +instances only [delta]
  rw [add_comm _ (dist x x'), ← add_assoc]
  refine (dist_triangle4 _ ((Wiring.pack x' p.bg)) (run wakeG ((Wiring.pack p.body b'))) _).trans_eq ?_
  rw [dist_pack_right, dist_run, dist_pack_left, dist_comm b' b]

theorem saturated_iff :
    Saturated X ↔ ∀ {A} (p : Particle X A), ∃ x, delta (atom x) p ≤ delta p p := by
  simp_rw [delta_atom, dist_comm ((Wiring.pack _ _)) (body _)]
  constructor
  · exact fun _ _ _ => Saturated.split ..
  · exact fun h => ⟨fun x y => h ⟨_, y, x⟩⟩

/-! ## Purification -/

variable [∀ A, Space (X A)]

abbrev step (p : Particle X A) : Particle X A :=
  ⟨(GateSystem.pair p.bath p.bath), (Wiring.pack p.bg p.bg),
    run assocG (chord ((Wiring.pack p.body p.bg)) (run wakeG ((Wiring.pack p.body p.bg))) halfTime)⟩

theorem delta_step_sq (p q : Particle X A) :
    delta p.step q ^ 2 ≤ delta p q ^ 2 - delta p p ^ 2 / 4 := by
  rw [delta]
  dsimp +instances only [step]
  rw [(isometry_run _).map_chord, pack_chord_right, dist_comm]
  refine (cn ..).trans_eq ?_
  rw [dist_pack_right, dist_run]
  let z := run wakeG ((Wiring.pack q.body (Wiring.pack p.bg p.bg)))
  have e₁ : dist z ((Wiring.pack (run assocG ((Wiring.pack p.body p.bg))) q.bg)) = delta p q := by
    unfold z delta wakeG; exact IsoPair.dist_rev (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack q.body p.bg) _
        _ _ rfl (ev_par rfl (run_id _)) rfl) (IsoPair.start _ _ _ _ (pack q.body (pack p.bg p.bg)) _ _ _ rfl
        (ev_par (run_id _) (run_id _)) rfl) (ev_seq (ev_seq (ev_par (ev_inv (run_assoc _ _ _)) (run_id _))
        (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
        (run_id _)) (run_assoc _ _ _))))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair
        tk (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richLeaf tk
        _)) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans
        (ev_seq (ev_seq (ev_par (ev_seq (ev_par (run_assoc _ _ _) (run_id _)) (ev_inv (ev_seq (run_assoc _ _ _)
        (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))) (run_id _)) (ev_seq (ev_seq
        (ev_par (ev_inv (run_assoc _ _ _)) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))))) (ev_inv (ev_par
        (ev_seq (ev_par (run_id _) (run_id _)) (ev_inv (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _)
        (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))) (run_id _)))) (Eq.symm (ev_seq (ev_seq (ev_par (ev_seq
        (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _))
        (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
        (run_id _)) (run_assoc _ _ _))))))))))) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _)
        (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par
        (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _
        _)))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))
  have e₂ : dist z ((Wiring.pack (run assocG (run wakeG ((Wiring.pack p.body p.bg)))) q.bg)) = delta p q := by
    unfold z delta wakeG; exact IsoPair.dist_rev (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack q.body p.bg) _
        _ _ rfl (ev_par (ev_compile _ rfl) (run_id _)) rfl) (IsoPair.start _ _ _ _ (pack q.body (pack p.bg
        p.bg)) _ _ _ rfl (ev_par (run_id _) (run_id _)) rfl) (ev_seq (ev_seq (ev_par (ev_seq (ev_par (run_id _)
        (run_swap _ _)) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_via _ _
        _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk
        (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk (richLeaf
        tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_par
        (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _
        _)))) (run_assoc _ _ _)) (run_id _)) (ev_inv (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _)
        (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))) (run_id _)) (ev_seq (ev_seq (ev_par (ev_seq (ev_par
        (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _)
        (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))))
        (ev_inv (ev_par (ev_seq (ev_par (run_id _) (run_id _)) (ev_inv (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
        (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))))) (run_id _)))) (Eq.symm (ev_seq (ev_seq (ev_par
        (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _)))
        (run_id _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _))))))))))) (ev_seq (ev_seq (ev_par (ev_seq (ev_seq
        (run_assoc _ _ _) (ev_par (run_id _) (run_swap _ _))) (ev_inv (run_assoc _ _ _))) (run_id _)) (run_assoc
        _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _)))
        (seq_id _))))
  rw [e₁, e₂, coe_halfTime]
  unfold delta
  ring

theorem delta_step_le (p q : Particle X A) :
    delta p.step q ≤ delta p q := by
  refine le_of_sq_le_sq ((delta_step_sq ..).trans (sub_le_self _ ?_)) (delta_nonneg ..)
  positivity

theorem imp_step (p : Particle X A) :
    delta p.step p.step ^ 2 ≤ (1 / 2) * delta p p ^ 2 := by
  refine (delta_step_sq ..).trans ?_
  rw [delta_comm p p.step]
  linear_combination delta_step_sq p p

def series (p : Particle X A) : ℕ → Particle X A
  | 0 => p
  | n+1 => (series p n).step

theorem delta_series_anti (p q : Particle X A) :
    Antitone (fun n => delta (p.series n) q) :=
  antitone_nat_of_succ_le (fun _ => delta_step_le ..)

theorem delta_series_le (p q : Particle X A) (n : ℕ) :
    delta (p.series n) q ≤ delta p q :=
  delta_series_anti p q (Nat.zero_le n)

/-- Mutual discrepancies controlled by the sum of impurities. -/
theorem delta_series (p : Particle X A) (m n : ℕ) :
    delta (p.series m) (p.series n) ≤
      delta (p.series m) (p.series m) + delta (p.series n) (p.series n) := by
  rcases le_total m n with h | h
  · rw [delta_comm]
    exact le_add_of_le_of_nonneg (delta_series_anti _ _ h) (delta_nonneg ..)
  · exact le_add_of_nonneg_of_le (delta_nonneg ..) (delta_series_anti _ _ h)

theorem tendsto_imp (p : Particle X A) :
    Tendsto (fun n => delta (p.series n) (p.series n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (delta p p ^ 2) |>.sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => delta_nonneg ..) ?_ h
  intro n
  apply Real.le_sqrt_of_sq_le
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series, pow_succ' _ n, mul_assoc]
    exact (imp_step ..).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- A state locally shadowing all the purification steps. -/
def Resolves (p : Particle X A) (x : X A) : Prop :=
  ∀ n, delta (atom x) (p.series n) ≤ delta (p.series n) (p.series n)

theorem Resolves.tendsto {p : Particle X A} {x : X A} (h : Resolves p x) :
    Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => delta_nonneg ..) h p.tendsto_imp

variable [CompleteSpace (X A)]

theorem resolves_of_approx
    (hs : ∀ (p : Particle X A), ∀ {ε : ℝ}, 0 < ε → ∃ x, delta (atom x) p ≤ delta p p + ε)
    (p : Particle X A) : ∃ x, Resolves p x := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose y hy using fun n => hs (p.series n) (hr n)
  have hi := p.tendsto_imp
  have ht : Tendsto (fun n => delta (atom (y n)) (p.series n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => delta_nonneg ..) hy (by simpa only [add_zero] using hi.add hr')
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hlim := ht.add hi
    rw [add_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← delta_atom_atom]
    refine (delta_triangle _ (p.series m) _).trans_lt ?_
    rw [delta_comm (p.series m)]
    have h₁ : _ < ε / 2 := hN m hm
    have h₂ : _ < ε / 2 := hN n hn
    linear_combination h₁ + h₂ + delta_triangle (atom (y n)) (p.series n) (p.series m) +
      delta_series p n m
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => delta_nonneg ..) (fun n => delta_triangle _ (atom (y n)) _) ?_
    simp_rw [delta_atom_atom, dist_comm x]
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).add ht
  refine ⟨x, fun n => ?_⟩
  rw [← zero_add (delta (p.series n) (p.series n))]
  refine ge_of_tendsto (hz.add_const _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (delta_triangle ..).trans (add_le_add le_rfl (delta_series_anti _ _ hm))

theorem exists_resolves [Saturated X] (p : Particle X A) : ∃ x, Resolves p x := by
  apply resolves_of_approx _ p
  intro q ε hε
  obtain ⟨x,hx⟩ := saturated_iff.mp (inferInstance : Saturated X) q
  exact ⟨x, le_add_of_le_of_nonneg hx hε.le⟩

end Particle

/-! ## Saturation is inherited by the core -/

variable {X} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, Space (X A)]

theorem tendsto_amp_pairing (x y : X A) :
    Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 √(pairing x y x y)) :=
  (tendsto_sq_amp x y).sqrt.congr (fun _ => Real.sqrt_sq (by positivity))

theorem pairing_triangle (x y z : X A) :
    √(pairing x z x z) ≤ √(pairing x y x y) + √(pairing y z y z) := by
  refine le_of_tendsto_of_tendsto' (tendsto_amp_pairing ..)
    ((tendsto_amp_pairing ..).add (tendsto_amp_pairing ..)) ?_
  intro n
  rw [← add_div]
  gcongr
  exact dist_triangle ..

theorem pairing_spectator (x y : X A) (b : X B) :
    pairing ((Wiring.pack x b)) ((Wiring.pack y b)) ((Wiring.pack x b)) ((Wiring.pack y b)) = pairing x y x y := by
  rw [pairing_pack, (Balanced.refl b).pairing_zero, pairing_pack', pairing_symm _ _ b,
    (Balanced.refl b).pairing_zero, add_zero, add_zero]

namespace Particle

variable [Anchor X]

def Centered (p : Particle X A) : Prop :=
  Balanced (basePt p.bath) p.bg ∧ Balanced (basePt _) p.body

private theorem via_gate {y : X A} (h : Balanced (basePt _) y) (g : (GateSystem.Gate A B)) :
    Balanced (basePt _) (run g y) :=
  (Anchor.run_balanced g).trans (h.run g)

theorem Centered.step {p : Particle X A} (h : p.Centered) : p.step.Centered := by
  have hp : Balanced (basePt _) ((Wiring.pack p.body p.bg)) := by
    rw [Anchor.base_pair]; exact h.2.pack h.1
  dsimp +instances only [Centered, Particle.step]
  constructor
  · rw [Anchor.base_pair]; exact h.1.pack h.1
  · apply via_gate
    simpa only [chord_same] using hp.chord (via_gate hp wakeG) halfTime

theorem Centered.series {p : Particle X A} (h : p.Centered) (n : ℕ) : (p.series n).Centered := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

variable [Coherent R]

theorem Centered.pairing {p : Particle X A} (h : p.Centered) (x : X A) :
    √(pairing (basePt A) x (basePt A) x) ≤ delta (atom x) p := by
  have hb : Balanced ((Wiring.pack (basePt A) p.bg)) p.body := by
    refine Balanced.trans ?_ h.2
    rw [Anchor.base_pair]
    exact (Balanced.refl _).pack h.1.symm
  rw [← pairing_spectator _ _ p.bg, delta_atom]
  refine (pairing_triangle _ p.body _).trans ?_
  rw [(balanced_iff ..).mp hb, Real.sqrt_zero, zero_add, dist_comm]
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨dist_nonneg, pairing_le ..⟩

theorem Centered.balanced {p : Particle X A} (h : p.Centered) {x : X A} (hx : Resolves p x) :
    Balanced (basePt _) x := by
  rw [balanced_iff]
  have hz := ge_of_tendsto' hx.tendsto (fun n => (h.series n).pairing x)
  exact le_antisymm (by simpa using (Real.sqrt_le_iff.mp hz).2) (pairing_nonneg ..)

end Particle

variable [Coherent R]

instance [Anchor X] [∀ A, CompleteSpace (X A)] [Saturated X] :
    Saturated (CoreState X) where
  split {A B} y b := by
    let p : Particle X A := ⟨B,b.val,y.val⟩
    have hp : p.Centered := ⟨b.balanced,y.balanced⟩
    obtain ⟨x,hx⟩ := p.exists_resolves
    refine ⟨⟨x, hp.balanced hx⟩, ?_⟩
    have hi : Particle.delta (Particle.atom x) p ≤ p.delta p := hx 0
    rw [Particle.delta_atom, dist_comm] at hi
    exact hi

/-! ## Splitting -/

namespace Particle

def Extracts (p : Particle X A) (x : X A) : Prop :=
  ∃ b, p.body = (Wiring.pack x b)

omit [Coherent R] in
theorem Extracts.step {p : Particle X A} {x : X A}
    (h : p.Extracts x) : p.step.Extracts x := by
  obtain ⟨b,hb⟩ := h
  dsimp +instances only [Extracts, Particle.step]
  rw [hb, (isometry_run _).map_chord]
  refine ⟨chord ((Wiring.pack b p.bg)) ((Wiring.pack p.bg b)) halfTime, ?_⟩
  rw [pack_chord_left]
  simp [wakeG, run_seq]

theorem step_tens (p : Particle X A) (q : Particle X B) :
    (p.step.tens q.step).body = run ((GateSystem.par idG weaveG)) (p.tens q).step.body := by
  dsimp +instances only [step, tens, weaveG, wakeG]
  simp only [(isometry_run _).map_chord, ← chord_pack']
  exact congrArg₂ (fun x y => chord x y halfTime) (by
    exact finished_state _ _ _ _ _ _ _ (ev_compile _ (ev_par rfl rfl)) (ev_compile _ (ev_compile _ (ev_par rfl
      (ev_par (run_id _) (run_id _))))) (abraid _ _ _ (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr
      rfl (inv_seq_self _))) (seq_id _)))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
      (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk
      (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq
      (ev_seq (ev_par (run_assoc _ _ _) (run_assoc _ _ _)) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
      (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id
      _)) (run_assoc _ _ _)))) (run_id _)) (ev_inv (ev_seq (ev_seq (ev_par (ev_seq (ev_inv (run_assoc _ _ _))
      (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _
      _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par (run_id _) (run_id _))) (run_assoc _ _ _)) (ev_par (run_id
      _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _)
      (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))))))) (Eq.symm (ev_seq (ev_seq
      (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))))))))) (ev_seq (ev_seq (run_assoc _ _ _)
      (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
      (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))))) (by
    exact finished_state _ _ _ _ _ _ _ (ev_compile _ (ev_par (ev_compile _ rfl) (ev_compile _ rfl)))
      (ev_compile _ (ev_compile _ (ev_compile _ (ev_par rfl (ev_par (run_id _) (run_id _)))))) (abraid _ _ _
      (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _)))) (ev_via _ _
      _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _)
      (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk
      _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
      (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_assoc _ _ _)) (ev_seq (ev_seq (run_assoc _ _
      _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_assoc _ _ _))) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap
      _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _)))) (run_id _)) (ev_inv (ev_seq (ev_seq
      (ev_seq (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq
      (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par
      (run_id _) (run_id _))) (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
      (run_assoc _ _ _))))) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))))
      (run_id _)) (run_assoc _ _ _))))))) (Eq.symm (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv
      (run_assoc _ _ _))))))))) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc
      _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _)))))

theorem Extracts.series_tens {p : Particle X A} {q : Particle X B} {x : X ((GateSystem.pair A B))}
    (h : (p.tens q).Extracts x) (n : ℕ) : ((p.series n).tens (q.series n)).Extracts x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih.step
    rw [series, series, Extracts, step_tens, hb, run_par, run_id]
    exact ⟨_,rfl⟩

omit [∀ A, Space (X A)] in
theorem Extracts.bound [Nice X] {p : Particle X A} {q : Particle X B}
    {x : X ((GateSystem.pair A B))} (h : (p.tens q).Extracts x) (a : X A) (b : X B) :
    dist ((Wiring.pack a b)) x ≤ delta (atom a) p + delta (atom b) q := by
  obtain ⟨c,hc⟩ := h
  calc
    _ ≤ dist ((Wiring.pack (((Wiring.pack a b))) (Wiring.pack p.bg q.bg))) ((Wiring.pack x c)) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = dist ((Wiring.pack (((Wiring.pack a p.bg))) (Wiring.pack b q.bg))) ((Wiring.pack p.body q.body)) := by
      rw [← hc]
      dsimp +instances only [tens, weaveG, wakeG]
      exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack a p.bg)
          (pack b q.bg)) _ _ _ (ev_par (ev_par (run_id _) (run_id _)) (ev_par (run_id _) (run_id _))) rfl rfl)
          (IsoPair.start _ _ _ _ (pack (pack a b) (pack p.bg q.bg)) _ _ _ (ev_par (ev_par (run_id _) (run_id _))
          (ev_par (run_id _) (run_id _))) (ev_par (run_id _) (run_id _)) rfl) (ev_par (ev_seq (ev_seq (run_assoc
          _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id
          _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _))) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par
          (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _
          _ _))))) (ev_inv (run_assoc _ _ _)))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
          (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richLeaf tk _)
          (richLeaf tk _))) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richLeaf tk
          _) (richLeaf tk _)))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (ev_inv (run_assoc _
          _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
          (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_inv (ev_par (ev_par (run_id _) (run_id _))
          (ev_par (run_id _) (run_id _))))) (run_id _)) (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_par
          (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _
          _ _))))) (ev_inv (run_assoc _ _ _))) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq
          (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv
          (run_assoc _ _ _))))) (ev_inv (ev_par (ev_seq (ev_par (run_id _) (run_id _)) (ev_inv (ev_par (ev_par
          (run_id _) (run_id _)) (ev_par (run_id _) (run_id _))))) (run_id _)))) (Eq.symm (ev_par (run_id _)
          (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
          (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _)))))))))) (ev_par
          (run_id _) (ev_seq (ev_seq (run_assoc _ _ _) (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _))
          (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (ev_inv (run_assoc _ _ _)))))
          (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))
    _ ≤ _ := by rw [delta_atom, delta_atom]; exact dist_pack_le ..

end Particle

variable [Nice X] [Saturated X] [CompleteSpace (X A)] [CompleteSpace (X B)]

theorem Saturated.split_of_extracts (p : Particle X A) (q : Particle X B)
    (x : X ((GateSystem.pair A B))) (h : (p.tens q).Extracts x) :
    ∃ a b, x = (Wiring.pack a b) := by
  obtain ⟨a,ha⟩ := p.exists_resolves
  obtain ⟨b,hb⟩ := q.exists_resolves
  have hm := ge_of_tendsto' (ha.tendsto.add hb.tendsto)
    (fun n => (h.series_tens n).bound a b)
  rw [add_zero, dist_le_zero] at hm
  exact ⟨a,b,hm.symm⟩

/-- Two-copy criterion for exact splitting. -/
theorem Saturated.split_of_cross (x : X ((GateSystem.pair A B))) [Nonempty (X A)] [Nonempty (X B)]
    (h : run crossG ((Wiring.pack x x)) = (Wiring.pack x x)) :
    ∃ a b, x = (Wiring.pack a b) := by
  refine split_of_extracts ⟨B, Classical.ofNonempty, x⟩
    ⟨A, Classical.ofNonempty, run swapG x⟩ x ⟨run swapG x, ?_⟩
  change run weaveG ((Wiring.pack x (run swapG x))) = (Wiring.pack x (run swapG x))
  calc
    _ = run ((GateSystem.par idG swapG)) (run crossG ((Wiring.pack x x))) := by unfold crossG weaveG wakeG; exact finished_state _ _ _ _ _ _ _ (ev_compile _ (ev_par (run_id _) rfl)) (ev_compile _ rfl) (abraid _ _
        _ (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _)))) (ev_via
        _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richLeaf tk _) (richLeaf
        tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_seq
        (ev_par (run_id _) (run_swap _ _)) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc
        _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _
        _ _)))) (run_id _)) (ev_inv (ev_seq (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_seq (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _))
        (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par (run_id _) (run_swap _ _))))
        (ev_par (run_id _) (run_swap _ _))))) (Eq.symm (run_id _))))))) (run_id _))
    _ = _ := by rw [h, run_par, run_id]

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Profile
section

/-!
# Particle profiles

Stabilization construction at the level of rigs.
Think of a profile state as something that
could be approached by a sequence of particles in the fresh test.
We encode it via a distance function on particles. No completeness
assumed on the input.

The saturation result uses also the CAT assumptions and in its final
step will take as input CAT geometry of profiles (to be proved later).

Envelopes and contexts will let us extend key Lipschitz operations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

open Checks

open CAT Filter
open scoped Topology

variable {R : Type*} [GateSystem R] (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)]

structure Profile (A : R) where
  test : Particle X A → ℝ
  approx {ε : ℝ} (hε : 0 < ε) : ∃ p, test p < ε
  upper (p q) : test p ≤ test q + delta q p
  lower (p q) : delta p q ≤ test p + test q

namespace Profile

variable {X} {A B : R}

theorem ext {f g : Profile X A} (h : ∀ p, f.test p = g.test p) : f = g := by
  cases f; cases g; congr; exact funext h

theorem nonneg (f : Profile X A) (p) : 0 ≤ f.test p := by
  linear_combination (delta_nonneg p p + f.lower p p) / 2

instance : Dist (Profile X A) :=
  ⟨fun f g => ⨅ p, f.test p + g.test p⟩

theorem dist_via (f g : Profile X A) (p) : dist f g ≤ f.test p + g.test p :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (fun q => add_nonneg (f.nonneg q) (g.nonneg q))⟩ p

theorem sub_le (f g : Profile X A) (p) : f.test p - g.test p ≤ dist f g := by
  let : Nonempty (Particle X A) := ⟨p⟩
  refine le_ciInf (f := fun q => f.test q + g.test q) fun q => ?_
  linear_combination f.upper p q + g.lower q p

theorem dist_le {f g : Profile X A} {r : ℝ}
    (h : ∀ p, f.test p - g.test p ≤ r) : dist f g ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp⟩ := g.approx (half_pos hε)
  linear_combination f.dist_via g p + h p + 2 * hp

theorem symmetry (f g : Profile X A) : dist f g = dist g f :=
  iInf_congr (fun p => add_comm (f.test p) (g.test p))

instance : MetricSpace (Profile X A) where
  dist_comm := symmetry
  dist_self f := by
    obtain ⟨p,-⟩ := f.approx zero_lt_one
    refine le_antisymm (dist_le (by simp)) ?_
    simpa only [sub_self] using f.sub_le f p
  dist_triangle f g h := dist_le fun p => by
    linear_combination f.sub_le g p + g.sub_le h p
  eq_of_dist_eq_zero {f g} h := ext fun p =>
    le_antisymm
      (sub_nonpos.mp ((f.sub_le g p).trans_eq h))
      (sub_nonpos.mp ((g.sub_le f p).trans_eq ((symmetry ..).trans h)))

theorem dist_test_le (p) (f g : Profile X A) :
    dist (f.test p) (g.test p) ≤ dist f g := by
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨f.sub_le g p, (g.sub_le f p).trans_eq (dist_comm ..)⟩

instance : CompleteSpace (Profile X A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hu : UniformCauchySeqOn (fun n => (f n).test) atTop Set.univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N, fun m hm n hn _ _ => (dist_test_le ..).trans_lt (hN m hm n hn)⟩
  choose φ hφ using fun p => cauchySeq_tendsto_of_complete (hu.cauchySeq (Set.mem_univ p))
  have ht := Metric.tendstoUniformlyOn_iff.mp
    (hu.tendstoUniformlyOn_of_tendsto (f := φ) (fun p _ => hφ p))
  let g : Profile X A := {
    test := φ
    approx := by
      intro ε hε
      obtain ⟨n,hn⟩ := (ht _ (half_pos hε)).exists
      obtain ⟨p,hp⟩ := (f n).approx (half_pos hε)
      refine ⟨p, ?_⟩
      have hd := hn p trivial
      rw [Real.dist_eq] at hd
      linear_combination hp + (abs_lt.mp hd).2
    upper := fun p q =>
      le_of_tendsto_of_tendsto' (hφ p) ((hφ q).add_const _) fun _ => upper ..
    lower := fun p q => ge_of_tendsto' ((hφ p).add (hφ q)) fun _ => lower ..
  }
  refine ⟨g, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [ht _ (half_pos hε)] with n hn
  rw [dist_comm]
  refine (dist_le ?_).trans_lt (half_lt_self hε)
  intro p
  have hd := hn p trivial
  rw [Real.dist_eq] at hd
  exact (abs_lt.mp hd).2.le

/-- Real interval envelope trick. -/
theorem scalar_envelope {ι : Type*} [Nonempty ι] (x c : ι → ℝ)
    (h : ∀ i j, x i - x j ≤ c i + c j) :
    ∃ r : ℝ, ∀ i, |r - x i| ≤ c i := by
  have k : ∀ a ∈ Set.range (fun i => x i - c i), ∀ b ∈ Set.range (fun i => x i + c i), a ≤ b := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    linear_combination h i j
  obtain ⟨r,h₁,h₂⟩ := exists_between_of_forall_le (Set.range_nonempty _) (Set.range_nonempty _) k
  exact ⟨r, fun i => abs_sub_le_iff.mpr
    ⟨by linear_combination h₂ (Set.mem_range_self i),
     by linear_combination h₁ (Set.mem_range_self i)⟩⟩

variable [Coherent R] [IsometricGates X]

theorem envelope {ι : Type*} (p : ι → Particle X A) (c : ι → ℝ)
    (h : ∀ i j, delta (p i) (p j) ≤ c i + c j)
    (ha : ∀ {ε : ℝ}, 0 < ε → ∃ i, c i < ε) :
    ∃ f : Profile X A, ∀ i, f.test (p i) ≤ c i := by
  have : Nonempty ι := (ha zero_lt_one).nonempty
  choose φ hφ using fun q => scalar_envelope (fun i => delta (p i) q) c
    (fun i j => by linear_combination delta_triangle (p i) (p j) q + h i j)
  simp_rw [abs_sub_le_iff] at hφ
  have hc (i) : φ (p i) ≤ c i := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j,hj⟩ := ha (half_pos hε)
    linear_combination (hφ (p i) j).1 + h j i + 2 * hj
  exact ⟨{
    test := φ
    approx := by
      intro ε hε
      obtain ⟨i,hi⟩ := ha hε
      exact ⟨_, (hc i).trans_lt hi⟩
    upper := fun r s => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨i,hi⟩ := ha (half_pos hε)
      linear_combination delta_triangle (p i) s r + (hφ r i).1 + (hφ s i).2 + 2 * hi
    lower := fun r s => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨i,hi⟩ := ha (half_pos hε)
      linear_combination delta_triangle r (p i) s + delta_comm r (p i)
        + (hφ r i).2 + (hφ s i).2 + 2 * hi
  }, hc⟩

/-! ## Representative sequences -/

def Rep (f : Profile X A) (p : ℕ → Particle X A) : Prop :=
  Tendsto (fun n => f.test (p n)) atTop (𝓝 0)

section

omit [Coherent R] [IsometricGates X]

theorem has_rep (f : Profile X A) : ∃ p, f.Rep p := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p hp using fun n => f.approx (hr n)
  exact ⟨p, squeeze_zero (fun _ => f.nonneg _) (fun n => (hp n).le) hr'⟩

theorem Rep.tendsto_test {f : Profile X A} {p : ℕ → Particle X A} (h : f.Rep p)
    (q) : Tendsto (fun n => delta (p n) q) atTop (𝓝 (f.test q)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro n
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linear_combination f.lower (p n) q, by linear_combination f.upper q (p n)⟩

theorem Rep.eq_of_delta {f g : Profile X A} {p q : ℕ → Particle X A}
    (hf : f.Rep p) (hg : g.Rep q)
    (h : ∀ n r, delta (p n) r = delta (q n) r) : f = g :=
  ext fun r => tendsto_nhds_unique ((hf.tendsto_test r).congr (fun n => h n r)) (hg.tendsto_test r)

theorem Rep.tendsto_dist {f g : Profile X A} {p q : ℕ → Particle X A}
    (hf : f.Rep p) (hg : g.Rep q) :
    Tendsto (fun n => delta (p n) (q n)) atTop (𝓝 (dist f g)) := by
  unfold Rep at hf hg
  have ht := hf.add hg
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro n
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linear_combination f.lower (p n) (q n) + f.sub_le g (q n)
  · linear_combination f.dist_via g (q n) + f.upper (q n) (p n)

end

/-! ## Wire structure -/

def send (x : X A) : Profile X A where
  test := delta (atom x)
  approx hε := ⟨atom x, by rwa [delta_atom_atom, dist_self]⟩
  upper _ _ := delta_triangle ..
  lower p q := by rw [delta_comm _ p]; exact delta_triangle ..

theorem rep_send (x : X A) : (send x).Rep (fun _ => atom x) := by
  simp only [Rep, send, delta_atom_atom, dist_self]
  exact tendsto_const_nhds

theorem has_act (g : (GateSystem.Gate A B)) (f : Profile X A) :
    ∃ y : Profile X B, ∀ p, y.test (act g p) ≤ f.test p :=
  envelope _ _ (fun _ _ => by rw [delta_act]; exact f.lower ..) (@f.approx)

theorem has_tens (f : Profile X A) (g : Profile X B) :
    ∃ y : Profile X ((GateSystem.pair A B)), ∀ p q, y.test (tens p q) ≤ f.test p + g.test q := by
  have hh (i j : Particle X A × Particle X B) :
      delta (tens i.1 i.2) (tens j.1 j.2) ≤
        (f.test i.1 + g.test i.2) + (f.test j.1 + g.test j.2) := by
    rw [add_add_add_comm]
    exact (delta_tens_le ..).trans (add_le_add (f.lower ..) (g.lower ..))
  obtain ⟨y,hy⟩ := envelope (ι := Particle X A × Particle X B)
    (fun i => tens i.1 i.2) (fun i => f.test i.1 + g.test i.2) hh
    (fun hε => by
      obtain ⟨p,hp⟩ := f.approx (half_pos hε)
      obtain ⟨q,hq⟩ := g.approx (half_pos hε)
      exact ⟨(p,q), (add_lt_add hp hq).trans_eq (add_halves _)⟩)
  exact ⟨y, fun p q => hy (p,q)⟩

section

local instance : Wiring (Profile X) where
  run g f := (has_act g f).choose
  pack f g := (has_tens f g).choose
  vac := send vac

theorem test_run (g : (GateSystem.Gate A B)) (f : Profile X A) (p) :
    (run g f).test (act g p) ≤ f.test p := (has_act g f).choose_spec p

theorem test_pack (f : Profile X A) (g : Profile X B) (p q) :
    ((Wiring.pack f g)).test (tens p q) ≤ f.test p + g.test q :=
  (has_tens f g).choose_spec p q

theorem Rep.run {f : Profile X A} {p} (hf : f.Rep p) (g : (GateSystem.Gate A B)) :
    (run g f).Rep (fun n => act g (p n)) :=
  squeeze_zero (fun _ => nonneg ..) (fun _ => test_run ..) hf

theorem Rep.pack {f : Profile X A} {g : Profile X B} {p q}
    (hf : f.Rep p) (hg : g.Rep q) :
    ((Wiring.pack f g)).Rep (fun n => tens (p n) (q n)) := by
  unfold Rep at hf hg
  exact squeeze_zero (fun _ => nonneg ..) (fun _ => test_pack ..)
    (by simpa only [zero_add] using hf.add hg)

theorem rep_vac : (vac (X := Profile X)).Rep (fun _ => atom vac) := rep_send _

/-! To prove coherence of the profile operations, we can test resulting
representative particles against any other particle. This reduces the
calculation to diagram equivalence *in the original rig*. -/

instance : Wires (Profile X) where
  run_id x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine (hx.run idG).eq_of_delta hx (fun cn cp => ?_)
    dsimp +instances only [delta, act, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par rfl (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (cpx cn).body cp.bg) _ _ _
        (ev_par (run_id _) (run_id _)) rfl rfl) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun
        tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))
        (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq
        (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
        (run_assoc _ _ _)))) (ev_inv (ev_par (ev_par (run_id _) (run_id _)) (run_id _)))) (run_id _)) (run_id
        _)) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
        (run_assoc _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (run_id _)))))))
        (run_id _)) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id
        _))))
  run_inv g x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine ((hx.run g).run (invG g)).eq_of_delta hx (fun cn cp => ?_)
    dsimp +instances only [delta, act, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl (Eq.trans (Eq.trans (parcongr (seqcongr rfl
        (Eq.trans (invG_par _ _) (parcongr (Eq.trans (invG_seq _ _) (seqcongr (Eq.trans (invG_par _ _) (parcongr
        (invG_invG _) rfl)) (invG_par _ _))) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _
        _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _))
        (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _)
        (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _)
        (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc
        _ _ _))) (cancelStep _ _ _ _ _ _ _ rfl (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk
        (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richPair tk
        (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk))))) (fun _ => (Eq.trans
        (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap
        _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_assoc _ _ _)) (Eq.symm (ev_par (run_id _)
        (run_id _)))))))) rfl))) (IsoPair.start _ _ _ _ (pack (cpx cn).body cp.bg) _ _ _ (ev_par (run_id _)
        (run_id _)) rfl rfl) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair
        tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk
        (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq (run_assoc _ _ _)
        (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _ _))
        (run_assoc _ _ _)) (ev_seq (ev_par (run_id _) (run_id _)) (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
        (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _))
        (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_right _)))) (run_id _)) (ev_inv
        (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc
        _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (run_id _))))))) (run_id _))
        (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))
  run_inv' g x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine ((hx.run (invG g)).run g).eq_of_delta hx (fun cn cp => ?_)
    dsimp +instances only [delta, act, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl (Eq.trans (Eq.trans (parcongr (seqcongr rfl
        (Eq.trans (invG_par _ _) (parcongr (Eq.trans (invG_seq _ _) (seqcongr (invG_par _ _) (Eq.trans (invG_par
        _ _) (parcongr (invG_invG _) rfl)))) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _
        _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _))
        (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _)
        (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _)
        (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc
        _ _ _))) (cancelStep _ _ _ _ _ _ _ (Eq.symm (invG_invG _)) (Coherent.ext (fun _ _ tk => (richRun tk _ _
        (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk
        (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk))))) (fun _ =>
        (Eq.trans (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_assoc _ _ _)) (Eq.symm (ev_par (run_id _)
        (run_id _)))))))) rfl))) (IsoPair.start _ _ _ _ (pack (cpx cn).body cp.bg) _ _ _ (ev_par (run_id _)
        (run_id _)) rfl rfl) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair
        tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richPair tk
        (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq (run_assoc _ _ _)
        (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _ _))
        (run_assoc _ _ _)) (ev_seq (ev_par (run_id _) (run_id _)) (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
        (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _))
        (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_right _)))) (run_id _)) (ev_inv
        (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc
        _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (run_id _))))))) (run_id _))
        (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))
  run_seq g h x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine (hx.run ((GateSystem.seq g h))).eq_of_delta ((hx.run g).run h) (fun cn cp => ?_)
    dsimp +instances only [delta, act, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par rfl (run_id _)) rfl (Eq.trans (parcongr (seqcongr rfl (Eq.trans (invG_par _ _)
        (parcongr (Eq.trans (invG_par _ _) (parcongr (invG_seq _ _) rfl)) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _
        _ _ _ _ _ rfl (sewseq _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _
        _ _ _ (Eq.symm (seq_id _)) (Eq.symm (seq_id _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))
        (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _
        _ _)) (seq_assoc _ _ _)))) (IsoPair.start _ _ _ _ (pack (cpx cn).body cp.bg) _ _ _ (ev_par (ev_compile _
        rfl) (run_id _)) rfl (Eq.trans (parcongr (seqcongr rfl (Eq.trans (invG_par _ _) (parcongr (Eq.trans
        (invG_seq _ _) (seqcongr (invG_par _ _) (invG_par _ _))) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _
        rfl (sewseq _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl
        (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (sewpar _ _ _ _ _ _ _ _
        (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)))
        (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _
        _ _)) (seq_assoc _ _ _)))) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _
        (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richPair tk
        (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq (run_assoc _ _
        _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _
        _)) (run_assoc _ _ _)) (ev_par (run_id _) (run_id _))) (ev_inv (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv
        (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap
        _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _ _)) (run_assoc _ _ _)))) (Eq.symm (run_id
        _))))))) (run_id _)) (compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk
        (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richPair tk
        (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk))))) (fun _ => (Eq.trans
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _)
        (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
        (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _)
        (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _
        _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _
        _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
        (run_swap _ _) (run_id _)))) (run_right _)) (run_id _)) (Eq.symm (ev_seq (ev_par (run_id _) (run_id _))
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par
        (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))
        (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
        (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _)
        (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _
        _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _)
        (run_id _)))) (run_right _))))))))) (compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _
        _ (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk
        (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk))))) (fun _ =>
        (Eq.trans (ev_seq (run_id _) (ev_par (run_id _) (run_id _))) (Eq.symm (ev_seq (ev_par (run_id _) (run_id
        _)) (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_assoc _ _ _))))))))) (Eq.symm (Eq.trans
        (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))))
  run_par g h x y := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    obtain ⟨cpy,hy⟩ := y.has_rep
    refine ((hx.pack hy).run ((GateSystem.par g h))).eq_of_delta ((hx.run g).pack (hy.run h)) (fun cn cp => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack (cpx
        cn).body (cpy cn).body) cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl (Eq.trans (parcongr
        (seqcongr rfl (Eq.trans (invG_par _ _) (parcongr (Eq.trans (invG_seq _ _) (seqcongr (Eq.trans (invG_par
        _ _) (parcongr (invG_par _ _) rfl)) rfl)) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _
        _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _
        _ _ _ rfl (Eq.symm (seq_id _)) (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _)) (seq_assoc _ _
        _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _)) (seq_assoc _ _ _) (seq_assoc _ _ _)
        (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _))))
        (IsoPair.start _ _ _ _ (pack (pack (cpx cn).body (cpy cn).body) cp.bg) _ _ _ (ev_par (ev_compile _
        (ev_par rfl rfl)) (run_id _)) rfl (Eq.trans (parcongr (seqcongr rfl (Eq.trans (invG_par _ _) (parcongr
        (Eq.trans (invG_seq _ _) (seqcongr rfl (Eq.trans (invG_par _ _) (parcongr (invG_par _ _) (invG_par _
        _))))) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _
        rfl (sewseq _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _))
        (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _) (sewpar _ _ _ _ _ _ _ _
        (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc
        _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _ _ _)
        (seq_assoc _ _ _)) (seq_assoc _ _ _)))) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun
        tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk
        _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richPair tk (richPair tk (richPair tk (richLeaf tk
        _) (richLeaf tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richLeaf tk _))) (fun _ => (Eq.trans
        (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _))
        (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _
        _)))) (run_id _))) (run_assoc _ _ _)) (run_assoc _ _ _)) (run_assoc _ _ _)) (ev_par (run_id _) (ev_seq
        (ev_seq (ev_par (run_id _) (run_assoc _ _ _)) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (ev_inv (run_assoc _ _ _))))))
        (ev_inv (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _))
        (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _
        _)))) (run_id _))) (run_assoc _ _ _)) (ev_par (ev_inv (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par
        (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))))
        (run_id _)) (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _ _)) (run_assoc _ _ _)))) (Eq.symm (run_id
        _))))))) (run_id _)) (compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk
        (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _))
        (richPair tk (richLeaf tk _) (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _)
        (richLeaf tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richLeaf tk _)) (richVac tk)))))) (fun
        _ => (Eq.trans (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))
        (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
        (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _)
        (run_id _)))) (ev_par (ev_inv (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _
        _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _
        _)))) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
        (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id
        _)) (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
        (run_swap _ _) (run_id _)))) (run_right _)) (run_id _)) (Eq.symm (ev_seq (ev_par (run_id _) (ev_seq
        (ev_seq (ev_par (run_id _) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par
        (run_id _) (ev_inv (run_assoc _ _ _))))) (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _)
        (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _
        _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _)
        (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _
        _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _
        _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
        (run_swap _ _) (run_id _)))) (run_right _))))))))) (compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk =>
        (richRun tk _ _ (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richPair tk (richPair tk
        (richLeaf tk _) (richLeaf tk _)) (richPair tk (richLeaf tk _) (richPair tk (richPair tk (richPair tk
        (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richLeaf
        tk _)) (richVac tk)))))) (fun _ => (Eq.trans (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _
        _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (ev_seq (ev_seq
        (ev_par (run_id _) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))) (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _)
        (ev_inv (run_assoc _ _ _)))))) (Eq.symm (ev_seq (ev_par (run_id _) (ev_seq (ev_seq (ev_par (run_id _)
        (run_assoc _ _ _)) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))) (ev_par (run_id _) (ev_inv (run_assoc _ _ _))))) (ev_seq (ev_seq (ev_seq (ev_seq
        (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _))
        (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par
        (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id
        _)) (run_assoc _ _ _)))) (run_assoc _ _ _))))))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _)
        (seqcongr rfl (inv_seq_self _))) (seq_id _))))))
  run_swap x y := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    obtain ⟨cpy,hy⟩ := y.has_rep
    refine ((hx.pack hy).run swapG).eq_of_delta (hy.pack hx) (fun cn cp => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack (cpy
        cn).body (cpx cn).body) cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl rfl) (IsoPair.start _ _
        _ _ (pack (pack (cpx cn).body (cpy cn).body) cp.bg) _ _ _ (ev_par rfl (run_id _)) rfl rfl) (ev_par
        (ev_par (run_swap _ _) (run_id _)) (ev_par (run_swap _ _) (run_id _))) (ev_via _ _ _ _ (Coherent.ext
        (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk (richLeaf tk _)
        (richLeaf tk _)) (richLeaf tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richPair tk (richPair
        tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richLeaf tk _) (richLeaf tk _)))
        (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq
        (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _))
        (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par (run_swap _ _) (run_id _))) (run_id
        _)))) (run_id _)) (ev_par (ev_par (run_swap _ _) (run_id _)) (ev_par (run_swap _ _) (run_id _))))
        (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv
        (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq
        (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))
        (run_assoc _ _ _))) (run_id _)))) (run_id _)))) (Eq.symm (ev_par (ev_par (run_id _) (run_swap _ _))
        (ev_par (run_swap _ _) (run_id _))))))))) (ev_par (ev_par (run_id _) (run_swap _ _)) (ev_par (run_swap _
        _) (run_id _)))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id
        _))))
  run_assoc x y z := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    obtain ⟨cpy,hy⟩ := y.has_rep
    obtain ⟨cpz,hz⟩ := z.has_rep
    refine (((hx.pack hy).pack hz).run assocG).eq_of_delta (hx.pack (hy.pack hz)) (fun cn cp => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack (cpy
        cn).body (pack (cpx cn).body (cpz cn).body)) cp.bg) _ _ _ (ev_par (ev_compile _ (ev_compile _ (ev_par
        rfl (run_id _)))) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack (pack (cpy cn).body (cpx
        cn).body) (cpz cn).body) cp.bg) _ _ _ (ev_par (ev_compile _ (ev_par (run_id _) rfl)) (run_id _)) rfl
        rfl) (ev_par (ev_par (run_assoc _ _ _) (run_id _)) (ev_par (ev_inv (run_assoc _ _ _)) (run_id _)))
        (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk
        (richPair tk (richLeaf tk _) (richPair tk (richLeaf tk _) (richLeaf tk _))) (richLeaf tk _)) (richPair
        tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (richPair tk (richPair tk (richPair
        tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair
        tk (richLeaf tk _) (richLeaf tk _)))) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par
        (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _
        _)))) (ev_inv (ev_par (ev_seq (ev_seq (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq
        (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))
        (run_assoc _ _ _))) (run_id _)) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _
        _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _
        _)))) (ev_par (run_assoc _ _ _) (run_id _))) (run_id _)))) (run_id _)) (ev_par (ev_par (run_assoc _ _ _)
        (run_id _)) (ev_par (ev_inv (run_assoc _ _ _)) (run_id _)))) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc
        _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq
        (ev_par (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq
        (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _)))) (ev_seq
        (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _)
        (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _)))) (run_id _)))) (run_id
        _)))) (Eq.symm (ev_par (ev_par (run_id _) (run_assoc _ _ _)) (ev_par (ev_inv (run_assoc _ _ _)) (run_id
        _))))))))) (ev_par (ev_par (run_id _) (run_assoc _ _ _)) (ev_par (ev_inv (run_assoc _ _ _)) (run_id
        _)))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))
  run_left x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine ((rep_vac.pack hx).run leftG).eq_of_delta hx (fun cn cp => ?_)
    dsimp +instances only [delta, act, atom, tens, weaveG, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack (pack
        vac vac) (cpx cn).body) cp.bg) _ _ _ (ev_par (run_id _) (run_id _)) rfl rfl) (ev_par (ev_par (ev_seq
        (ev_par (run_left _) (run_id _)) (run_left _)) (run_id _)) (ev_par (ev_seq (ev_inv (run_left _)) (ev_par
        (ev_inv (run_right _)) (run_id _))) (run_id _))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun
        tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk (richVac tk)
        (richLeaf tk _))) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _))) (fun _ =>
        (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap
        _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
        (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _
        _)))) (run_id _)) (run_assoc _ _ _))) (ev_par (run_left _) (run_id _))) (run_id _)))) (run_id _))
        (ev_par (ev_par (ev_seq (ev_par (run_left _) (run_id _)) (run_left _)) (run_id _)) (ev_par (ev_seq
        (ev_inv (run_left _)) (ev_par (ev_inv (run_right _)) (run_id _))) (run_id _)))) (ev_inv (ev_par (ev_seq
        (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))))
        (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (ev_par (ev_par (run_id _) (run_left _))
        (ev_par (ev_seq (ev_inv (run_left _)) (ev_par (ev_inv (run_right _)) (run_id _))) (run_id _)))))))))
        (ev_par (ev_par (run_id _) (run_left _)) (ev_par (ev_seq (ev_inv (run_left _)) (ev_par (ev_inv
        (run_right _)) (run_id _))) (run_id _)))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (seqcongr rfl
        (inv_seq_self _))) (seq_id _))))
  run_right x := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    refine ((hx.pack rep_vac).run rightG).eq_of_delta hx (fun cn cp => ?_)
    dsimp +instances only [delta, act, atom, tens, weaveG, wakeG]
    exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (cpx cn).body
        cp.bg) _ _ _ (ev_par (ev_compile _ rfl) (run_id _)) rfl rfl) (IsoPair.start _ _ _ _ (pack (pack (cpx
        cn).body (pack vac vac)) cp.bg) _ _ _ (ev_par (run_id _) (run_id _)) rfl rfl) (ev_par (ev_par (ev_seq
        (ev_par (run_id _) (run_left _)) (run_right _)) (run_id _)) (ev_par (ev_seq (ev_inv (run_right _))
        (ev_par (run_id _) (ev_inv (run_right _)))) (run_id _))) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk =>
        (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richPair tk
        (richLeaf tk _) (richVac tk))) (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richLeaf tk
        _))) (fun _ => (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
        (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_seq (ev_inv
        (run_assoc _ _ _)) (ev_seq (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _))
        (ev_inv (run_assoc _ _ _)))) (run_id _)) (run_assoc _ _ _))) (ev_par (run_right _) (run_id _))) (run_id
        _)))) (run_id _)) (ev_par (ev_par (ev_seq (ev_par (run_id _) (run_left _)) (run_right _)) (run_id _))
        (ev_par (ev_seq (ev_inv (run_right _)) (ev_par (run_id _) (ev_inv (run_right _)))) (run_id _)))) (ev_inv
        (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc
        _ _ _)))) (ev_inv (ev_par (run_id _) (run_id _)))) (run_id _)))) (Eq.symm (ev_par (ev_par (run_id _)
        (run_right _)) (ev_par (ev_seq (ev_inv (run_right _)) (ev_par (run_id _) (ev_inv (run_right _))))
        (run_id _))))))))) (ev_par (ev_par (run_id _) (run_right _)) (ev_par (ev_seq (ev_inv (run_right _))
        (ev_par (run_id _) (ev_inv (run_right _)))) (run_id _)))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _)
        (seqcongr rfl (inv_seq_self _))) (seq_id _))))

end

instance : IsometricGates (Profile X) where
  dist_run g x y := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    obtain ⟨cpy,hy⟩ := y.has_rep
    have t := (hx.run g).tendsto_dist (hy.run g)
    simp_rw [delta_act] at t
    exact tendsto_nhds_unique t (hx.tendsto_dist hy)
  dist_pack_right x y z := by
    obtain ⟨cpx,hx⟩ := x.has_rep
    obtain ⟨cpy,hy⟩ := y.has_rep
    obtain ⟨cpz,hz⟩ := z.has_rep
    have t := (hx.pack hz).tendsto_dist (hy.pack hz)
    have t₀ := hz.tendsto_dist hz
    rw [dist_self] at t₀
    apply le_antisymm
    · rw [← add_zero (dist x y)]
      exact le_of_tendsto_of_tendsto' t ((hx.tendsto_dist hy).add t₀) fun _ => delta_tens_le ..
    · rw [← add_zero (dist ((Wiring.pack x z)) ((Wiring.pack y z)))]
      exact le_of_tendsto_of_tendsto' (hx.tendsto_dist hy) (t.add t₀) fun _ => le_delta_tens ..

/-- A particle approximates a profile according to their distance
when evaluated in the common context of the particle's background. -/
theorem test_eq (f : Profile X A) (p : Particle X A) :
    f.test p = dist ((Wiring.pack f (send p.bg))) (send p.body) := by
  obtain ⟨_,hf⟩ := f.has_rep
  have t := (hf.pack (rep_send p.bg)).tendsto_dist (rep_send p.body)
  simp_rw [delta_tens_atom] at t
  exact tendsto_nhds_unique (hf.tendsto_test p) t

theorem dist_send (x y : X A) : dist (send x) (send y) = dist x y := by
  have t := (rep_send x).tendsto_dist (rep_send y)
  simp only [delta_atom_atom] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem send_run (g : (GateSystem.Gate A B)) (x : X A) : send (run g x) = run g (send x) := by
  refine (rep_send _).eq_of_delta ((rep_send x).run _) fun cn cp => ?_
  dsimp +instances only [delta, atom, act, wakeG]; exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack x vac)
      cp.bg) _ _ _ (ev_par (ev_par rfl (run_id _)) (run_id _)) rfl (Eq.trans (parcongr (seqcongr rfl (Eq.trans
      (invG_par _ _) (parcongr (invG_par _ _) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _
      _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _)) (seq_assoc _ _ _)
      (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _
      _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _)))) (IsoPair.start _ _ _ _ (pack (pack x vac)
      cp.bg) _ _ _ (ev_par rfl (run_id _)) rfl (Eq.trans (parcongr (seqcongr rfl (Eq.trans (invG_par _ _)
      (parcongr (invG_par _ _) rfl))) rfl) (sewn _ _ _ (sewpar _ _ _ _ _ _ _ _ rfl (sewseq _ _ _ _ _ rfl (sewpar
      _ _ _ _ _ _ _ _ rfl (sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _)
      (seq_assoc _ _ _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _) (seq_assoc _
      _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _)))) (run_id _) (ev_via _ _ _ _ (Coherent.ext (fun _ _ tk =>
      (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richLeaf tk _) (richLeaf tk _)) (richVac tk))
      (richPair tk (richPair tk (richLeaf tk _) (richVac tk)) (richLeaf tk _))) (fun _ => (Eq.trans (ev_seq
      (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq
      (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _)))
      (run_assoc _ _ _)) (run_assoc _ _ _)) (ev_par (run_id _) (run_id _))) (ev_inv (ev_seq (ev_seq (ev_seq
      (ev_seq (ev_inv (run_right _)) (run_assoc _ _ _)) (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par
      (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (run_id _))) (run_assoc _ _ _)) (run_assoc _ _
      _)))) (Eq.symm (run_id _))))))) (run_id _)) (compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (richRun
      tk _ _ (richPair tk (richLeaf tk _) (richPair tk (richVac tk) (richPair tk (richLeaf tk _) (richPair tk
      (richPair tk (richPair tk (richLeaf tk _) (richVac tk)) (richLeaf tk _)) (richVac tk))))) (fun _ =>
      (Eq.trans (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id
      _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
      (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id
      _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
      (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id
      _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
      (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _))))
      (run_right _)) (run_id _)) (Eq.symm (ev_seq (ev_par (run_id _) (run_id _)) (ev_seq (ev_seq (ev_seq (ev_seq
      (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (ev_seq (run_id _) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (ev_inv (run_id _)) (run_id _))) (ev_seq
      (ev_inv (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (ev_par (run_id _) (run_id _))) (ev_seq (ev_inv
      (run_assoc _ _ _)) (ev_par (run_swap _ _) (run_id _)))) (run_right _))))))))) (Eq.symm (Eq.trans (Eq.trans
      (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _)))))

theorem send_pack (x : X A) (y : X B) : send ((Wiring.pack x y)) = (Wiring.pack (send x) (send y)) := by
  refine (rep_send _).eq_of_delta ((rep_send x).pack (rep_send y)) fun cn cp => ?_
  dsimp +instances only [delta, atom, tens, weaveG, wakeG]; exact IsoPair.dist_eq (IsoPair.out _ _ _ _ _ _ _ _ _ _ _ _ (IsoPair.start _ _ _ _ (pack (pack (pack x vac)
      (pack y vac)) cp.bg) _ _ _ (ev_par (ev_par (ev_par (run_id _) (run_id _)) (run_id _)) (run_id _)) rfl rfl)
      (IsoPair.start _ _ _ _ (pack (pack (pack x y) vac) cp.bg) _ _ _ (ev_par rfl (run_id _)) rfl rfl) (ev_par
      (ev_par (ev_seq (run_assoc _ _ _) (ev_par (ev_inv (run_right _)) (run_id _))) (run_id _)) (ev_par (ev_seq
      (ev_inv (run_right _)) (ev_par (ev_par (run_right _) (run_right _)) (run_id _))) (run_id _))) (ev_via _ _
      _ _ (Coherent.ext (fun _ _ tk => (richRun tk _ _ (richPair tk (richPair tk (richPair tk (richPair tk
      (richLeaf tk _) (richLeaf tk _)) (richLeaf tk _)) (richVac tk)) (richPair tk (richPair tk (richPair tk
      (richLeaf tk _) (richVac tk)) (richPair tk (richLeaf tk _) (richVac tk))) (richLeaf tk _))) (fun _ =>
      (Eq.trans (ev_seq (ev_seq (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _
      _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_par (ev_par (run_id _) (run_id _)) (run_id _))
      (run_id _)))) (run_id _)) (ev_par (ev_par (ev_seq (run_assoc _ _ _) (ev_par (ev_inv (run_right _)) (run_id
      _))) (run_id _)) (ev_par (ev_seq (ev_inv (run_right _)) (ev_par (ev_par (run_right _) (run_right _))
      (run_id _))) (run_id _)))) (ev_inv (ev_par (ev_seq (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _)
      (run_swap _ _)) (ev_inv (run_assoc _ _ _)))) (ev_inv (ev_par (ev_seq (ev_inv (run_assoc _ _ _)) (ev_seq
      (ev_par (ev_seq (run_assoc _ _ _) (ev_seq (ev_par (run_id _) (run_swap _ _)) (ev_inv (run_assoc _ _ _))))
      (run_id _)) (run_assoc _ _ _))) (run_id _)))) (run_id _)))) (Eq.symm (ev_par (ev_par (run_id _) (ev_inv
      (run_right _))) (ev_par (ev_seq (ev_inv (run_right _)) (ev_par (ev_par (run_right _) (run_right _))
      (run_id _))) (run_id _))))))))) (ev_par (ev_par (run_id _) (ev_inv (run_right _))) (ev_par (ev_seq (ev_inv
      (run_right _)) (ev_par (ev_par (run_right _) (run_right _)) (run_id _))) (run_id _)))) (Eq.symm (Eq.trans
      (Eq.trans (seq_assoc _ _ _) (seqcongr rfl (inv_seq_self _))) (seq_id _))))

variable (X) in
def enlargement : Enlargement X (Profile X) where
  send := send
  send_vac := rfl
  send_run := send_run
  send_pack := send_pack
  dist_send := dist_send
  dense f _ hε := by
    obtain ⟨p,hp⟩ := f.approx hε
    rw [test_eq] at hp
    exact ⟨_, _, _, hp⟩

/-! ## Saturation -/

def sent (p : Particle X A) : Particle (Profile X) A :=
  ⟨p.bath, send p.bg, send p.body⟩

theorem delta_sent (p q : Particle X A) :
    delta (sent p) (sent q) = delta p q := by
  dsimp +instances only [delta, sent]
  rw [← send_pack, ← send_pack, ← send_run, dist_send]

variable [∀ A, Space (X A)]

theorem sat_sent (p : Particle X A) :
    ∃ f, delta (atom f) (sent p) ≤ delta (sent p) (sent p) := by
  obtain ⟨f,hf⟩ := envelope p.series (fun n => delta (p.series n) (p.series n))
    p.delta_series (fun hε => (p.tendsto_imp.eventually (gt_mem_nhds hε)).exists)
  refine ⟨f, ?_⟩
  rw [delta_sent, delta_atom]
  dsimp +instances only [sent]
  rw [← test_eq]
  exact hf 0

omit [∀ A, Space (X A)] in
theorem approx_sent (p : Particle (Profile X) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, ∀ r, |delta p r - delta (sent q) r| < ε := by
  obtain ⟨B,c,b,x,hb,hx⟩ := (enlargement X).dense_two p.bg p.body (half_pos hε)
  change dist ((Wiring.pack p.bg (send c))) (send b) < ε / 2 at hb
  change dist ((Wiring.pack p.body (send c))) (send x) < ε / 2 at hx
  have hy : dist (run assocG ((Wiring.pack p.body (send c)))) (send (run assocG x)) < ε / 2 := by
    rwa [send_run, dist_run]
  refine ⟨⟨_,b,run assocG x⟩, fun r => ?_⟩
  rw [← delta_pad _ _ (send c), abs_sub_lt_iff]
  dsimp +instances only [sent, pad]
  constructor
  · linear_combination hb + hy +
      delta_error ((Wiring.pack p.bg (send c))) (send b) (run assocG ((Wiring.pack p.body (send c))))
        (send (run assocG x)) r
  · rw [dist_comm] at hb hy
    linear_combination hb + hy +
      delta_error (send b) ((Wiring.pack p.bg (send c))) (send (run assocG x))
        (run assocG ((Wiring.pack p.body (send c)))) r

theorem approximate_sat (p : Particle (Profile X) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, delta (atom f) p ≤ delta p p + ε := by
  obtain ⟨q,hq⟩ := approx_sent p (show 0 < ε / 3 by positivity)
  obtain ⟨f,hf⟩ := sat_sent q
  simp_rw [abs_sub_lt_iff] at hq
  refine ⟨f, ?_⟩
  rw [delta_comm] at hf ⊢
  linear_combination hf + (hq (atom f)).1 + (hq (sent q)).2 + (hq p).2 +
    delta_comm p (sent q)

theorem saturated [∀ A, Space (Profile X A)] : Saturated (Profile X) := by
  rw [saturated_iff]
  intro _ p
  obtain ⟨f,hf⟩ := resolves_of_approx approximate_sat p
  exact ⟨f,hf 0⟩

end Profile

/-! ## Common background approximations

We now develop our transfer tools. Working with approximations of a
tuple in a common context (facet) supports sequences of states
displaying these profiles. One should think of passing to the limit
in all calculations on these states that are compatible with spectators.

Here and below our binary operations have the same register in both
slots. -/

namespace Profile

structure Facet (X : R → Type*) where
  bath : ℕ → R
  bg : ∀ n, X (bath n)

variable {X} {A B : R}

def Displays (F : Facet X) (x : ∀ n, X ((GateSystem.pair A (F.bath n)))) (f : Profile X A) : Prop :=
  f.Rep (fun n => ⟨_, F.bg n, x n⟩)

variable {F : Facet X} {x y : ∀ n, X ((GateSystem.pair A (F.bath n)))} {f g : Profile X A}

theorem Displays.eq (hx : Displays F x f) (hy : Displays F y g)
    (h : ∀ n, x n = y n) : f = g :=
  Rep.eq_of_delta hx hy fun n _ => by rw [h]

variable [Coherent R] [IsometricGates X]

theorem displays_send (F : Facet X) (x : X A) :
    Displays F (fun n => (Wiring.pack x (F.bg n))) (send x) := by
  unfold Displays Rep
  simp only [send, delta_atom, dist_self]
  exact tendsto_const_nhds

theorem Displays.for_run (hx : Displays F x f) (g : (GateSystem.Gate A B)) :
    Displays F (fun n => run ((GateSystem.par g idG)) (x n)) (run g f) :=
  Rep.run hx g

abbrev Facet.prod (F G : Facet X) : Facet X :=
  ⟨fun n => (GateSystem.pair (F.bath n) (G.bath n)), fun n => (Wiring.pack (F.bg n) (G.bg n))⟩

theorem Displays.for_pack (hx : Displays F x f) {G : Facet X}
    {z : ∀ n, X ((GateSystem.pair B (G.bath n)))} {k : Profile X B} (hz : Displays G z k) :
    Displays (F.prod G) (fun n => run weaveG ((Wiring.pack (x n) (z n)))) ((Wiring.pack f k)) :=
  Rep.pack hx hz

theorem Displays.tendsto_dist (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist f g)) := by
  unfold Displays Rep at hx hy
  have ht := hx.add hy
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro n
  rw [test_eq, test_eq]
  dsimp +instances only
  rw [dist_comm, ← dist_send (x n), ← dist_pack_right f g (send (F.bg n))]
  exact dist_dist_dist_le ..

theorem displays_many {ι : Type*} [Finite ι] (u : ι → Profile X A) :
    ∃ (F : Facet X) (x : ι → ∀ n, X ((GateSystem.pair A (F.bath n)))), ∀ i, Displays F (x i) (u i) := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose B b x hx using fun n => (enlargement X).dense_many u (hr n)
  refine ⟨⟨B,b⟩, fun i n => x n i, fun i => ?_⟩
  unfold Displays Rep
  refine squeeze_zero (fun _ => nonneg ..) (fun n => ?_) hr'
  rw [test_eq]
  exact (hx n i).le

theorem displays_three (f g h : Profile X A) :
    ∃ F x y z, Displays F x f ∧ Displays F y g ∧ Displays F z h := by
  let u : Option Bool → Profile X A
    | none => f
    | some true => g
    | some false => h
  obtain ⟨F,x,hx⟩ := displays_many u
  exact ⟨F, _, _, _, hx none, hx (some true), hx (some false)⟩

theorem displays_two (f g : Profile X A) :
    ∃ F x y, Displays F x f ∧ Displays F y g := by
  obtain ⟨F,x,y,_,hx,hy,-⟩ := displays_three f g f
  exact ⟨F,x,y,hx,hy⟩

theorem displays_one (f : Profile X A) : ∃ F x, Displays F x f := by
  obtain ⟨F,x,_,hx,-⟩ := displays_two f f
  exact ⟨F,x,hx⟩

/-! ## Lifting operations -/

/-- A pair of particles with the same background. -/
structure Twin (X : R → Type*) (A : R) where
  bath : R
  bg : X bath
  fst : X ((GateSystem.pair A bath))
  snd : X ((GateSystem.pair A bath))

def Twin.cost (f g : Profile X A) (p : Twin X A) : ℝ :=
  f.test ⟨_,p.bg,p.fst⟩ + g.test ⟨_,p.bg,p.snd⟩

omit [Coherent R] [IsometricGates X] in
theorem Displays.tendsto_cost (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => Twin.cost f g ⟨_, F.bg n, x n, y n⟩) atTop (𝓝 0) := by
  unfold Displays Rep at hx hy
  have h := hx.add hy
  rw [zero_add] at h
  exact h

theorem Twin.approx (f g : Profile X A) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, Twin.cost f g p < ε := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  obtain ⟨_,hn⟩ := ((hx.tendsto_cost hy).eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hn⟩

omit [Coherent R] [IsometricGates X] in
theorem Twin.bound (f g : Profile X A) (p q : Twin X A) :
    dist ((Wiring.pack p.fst q.bg)) (run wakeG ((Wiring.pack q.fst p.bg))) +
      dist ((Wiring.pack p.snd q.bg)) (run wakeG ((Wiring.pack q.snd p.bg))) ≤
        p.cost f g + q.cost f g := by
  unfold Twin.cost
  rw [add_add_add_comm]
  exact add_le_add (f.lower ⟨_,p.bg,p.fst⟩ ⟨_,q.bg,q.fst⟩)
    (g.lower ⟨_,p.bg,p.snd⟩ ⟨_,q.bg,q.snd⟩)

variable (X) in
structure Operation where
  op {A : R} : X A → X A → X A
  cost {A : R} (x y z w : X A) :
    dist (op x y) (op z w) ≤ dist x z + dist y w
  spectator {A B : R} (x y : X A) (z : X B) :
    (Wiring.pack (op x y) z) = op ((Wiring.pack x z)) ((Wiring.pack y z))
  gate {A B : R} (g : (GateSystem.Gate A B)) (x y : X A) :
    run g (op x y) = op (run g x) (run g y)

theorem Operation.has_lift (s : Operation X) (f g : Profile X A) :
    ∃ u : Profile X A, ∀ p : Twin X A, u.test ⟨_,p.bg,s.op p.fst p.snd⟩ ≤ p.cost f g := by
  refine envelope (fun p : Twin X A => ⟨_,p.bg,s.op p.fst p.snd⟩)
    (Twin.cost f g) (fun p q => ?_) (Twin.approx f g)
  dsimp +instances only [delta]
  rw [s.spectator, s.spectator, s.gate]
  exact (s.cost ..).trans (Twin.bound ..)

def Operation.lift (s : Operation X) (f g : Profile X A) : Profile X A :=
  (s.has_lift f g).choose

theorem Displays.lift (hx : Displays F x f) (hy : Displays F y g) (s : Operation X) :
    Displays F (fun n => s.op (x n) (y n)) (s.lift f g) :=
  squeeze_zero (fun _ => nonneg ..)
    (fun n => (s.has_lift f g).choose_spec ⟨_, F.bg n, x n, y n⟩)
    (hx.tendsto_cost hy)

theorem Operation.send_op (s : Operation X) (x y : X A) :
    send (s.op x y) = s.lift (send x) (send y) := by
  let F : Facet X := ⟨fun _ => unitR, fun _ => vac⟩
  exact (displays_send F _).eq ((displays_send F x).lift (displays_send F y) s)
    fun _ => s.spectator ..

theorem Operation.run_lift (s : Operation X) (u : (GateSystem.Gate A B)) (f g : Profile X A) :
    run u (s.lift f g) = s.lift (run u f) (run u g) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact ((hx.lift hy s).for_run u).eq ((hx.for_run u).lift (hy.for_run u) s)
    fun _ => s.gate ..

theorem Operation.pack_lift (s : Operation X) (f g : Profile X A) (k : Profile X B) :
    (Wiring.pack (s.lift f g) k) = s.lift ((Wiring.pack f k)) ((Wiring.pack g k)) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  obtain ⟨G,z,hz⟩ := displays_one k
  refine ((hx.lift hy s).for_pack hz).eq ((hx.for_pack hz).lift (hy.for_pack hz) s)
    fun n => ?_
  rw [s.spectator, s.gate]

variable (X) in
structure Scalar where
  op {A : R} : X A → X A → ℝ
  cost {A : R} (x y z w : X A) :
    dist (op x y) (op z w) ≤ dist x z + dist y w
  spectator {A B : R} (x y : X A) (z : X B) :
    op ((Wiring.pack x z)) ((Wiring.pack y z)) = op x y
  gate {A B : R} (g : (GateSystem.Gate A B)) (x y : X A) :
    op (run g x) (run g y) = op x y

theorem Scalar.has_lift (s : Scalar X) (f g : Profile X A) :
    ∃ r : ℝ, ∀ p : Twin X A, |r - s.op p.fst p.snd| ≤ p.cost f g := by
  have := (Twin.approx f g zero_lt_one).nonempty
  refine scalar_envelope (fun p : Twin X A => s.op p.fst p.snd) (Twin.cost f g) fun p q => ?_
  have h := s.cost ((Wiring.pack p.fst q.bg)) ((Wiring.pack p.snd q.bg))
    (run wakeG ((Wiring.pack q.fst p.bg))) (run wakeG ((Wiring.pack q.snd p.bg)))
  rw [s.gate, s.spectator, s.spectator, Real.dist_eq] at h
  exact (le_abs_self _).trans (h.trans (Twin.bound ..))

def Scalar.lift (s : Scalar X) (f g : Profile X A) : ℝ :=
  (s.has_lift f g).choose

/-- For a parameterized family of operations, the convergence is uniform. -/
theorem Displays.uniform {ι : Type*} (hx : Displays F x f) (hy : Displays F y g)
    (s : ι → Scalar X) :
    TendstoUniformly (fun n i => (s i).op (x n) (y n)) (fun i => (s i).lift f g) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(hx.tendsto_cost hy).eventually (gt_mem_nhds hε)] with n hn i
  rw [Real.dist_eq]
  exact (((s i).has_lift f g).choose_spec ⟨_, F.bg n, x n, y n⟩).trans_lt hn

end Profile

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilization
section

/-!
# Stabilization of markets

Final stage of the stabilization construction: lattice, calls and
pricing, proved by transfer / common-background approximations.

We also lift calls and tails as independent Lipschitz scalar
operations (<-- uniform estimates, allowing us also to control
decay at infinity). This is to establish the pricing law *and*
separation: strict monotonicity of volume.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open ShiftedLattice CAT Filter
open scoped Topology

namespace Particle.Profile

variable {R : Type*} [GateSystem R] [Coherent R]
variable (X : R → Type*) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Priced (X A)] [LatticeAction X]

local instance fieldsch19618p0 : OAI.schProjectionType (@LatticeAction.rig) := @LatticeAction.rig

def joinOp : Operation X where
  op x y := x ⊔ y
  cost := dist_sup_le
  spectator := LatticeAction.sup_pack
  gate := LatticeAction.run_sup

def meetOp : Operation X where
  op x y := x ⊓ y
  cost := dist_inf_le
  spectator := LatticeAction.inf_pack
  gate := LatticeAction.run_inf

def shiftOp (s : ℝ) : Operation X where
  op x _ := shift x s
  cost x y z w := by
    rw [dist_shift]; exact le_add_of_nonneg_right dist_nonneg
  spectator x _ := LatticeAction.shift_pack x s
  gate g x _ := LatticeAction.run_shift g x s

variable {X} {A B : R}
variable {F : Facet X} {x y : ∀ n, X ((GateSystem.pair A (F.bath n)))} {f g : Profile X A}

section

local instance : Max (Profile X A) := ⟨(joinOp X).lift⟩
local instance : Min (Profile X A) := ⟨(meetOp X).lift⟩

theorem Displays.sup (hx : Displays F x f) (hy : Displays F y g) :
    Displays F (fun n => x n ⊔ y n) (f ⊔ g) :=
  hx.lift hy (joinOp X)

theorem Displays.inf (hx : Displays F x f) (hy : Displays F y g) :
    Displays F (fun n => x n ⊓ y n) (f ⊓ g) :=
  hx.lift hy (meetOp X)

abbrev lat : Lattice (Profile X A) :=
  Lattice.mk'
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.sup hy).eq (hy.sup hx) fun _ => sup_comm ..)
    (fun f g h => by
      obtain ⟨F,x,y,z,hx,hy,hz⟩ := displays_three f g h
      exact ((hx.sup hy).sup hz).eq (hx.sup (hy.sup hz)) fun _ => sup_assoc ..)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.inf hy).eq (hy.inf hx) fun _ => inf_comm ..)
    (fun f g h => by
      obtain ⟨F,x,y,z,hx,hy,hz⟩ := displays_three f g h
      exact ((hx.inf hy).inf hz).eq (hx.inf (hy.inf hz)) fun _ => inf_assoc ..)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.sup (hx.inf hy)).eq hx fun _ => sup_eq_left.mpr inf_le_left)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.inf (hx.sup hy)).eq hx fun _ => inf_eq_left.mpr le_sup_left)

end

local instance fieldsch19618p1 : OAI.schProjectionType (@lat) := @lat

def drift (f : Profile X A) (s : ℝ) : Profile X A :=
  (shiftOp X s).lift f f

theorem Displays.slide (hx : Displays F x f) (s : ℝ) :
    Displays F (fun n => shift (x n) s) (drift f s) :=
  hx.lift hx (shiftOp X s)

/-! ## Volume -/

section
omit [Coherent R]

theorem has_mass (f : Profile X A) : ∃ r, ∀ p : Particle X A,
    |r - (vol p.body - vol p.bg)| ≤ f.test p := by
  have := (f.approx zero_lt_one).nonempty
  refine scalar_envelope (fun p : Particle X A => vol p.body - vol p.bg) f.test fun p q => ?_
  refine le_trans ?_ (f.lower p q)
  unfold delta
  refine le_trans ?_ ((le_abs_self _).trans (abs_vol_sub_vol ..))
  rw [LatticeAction.vol_run, LatticeAction.vol_pack, LatticeAction.vol_pack]
  exact le_of_eq (by ring)

def mass (f : Profile X A) : ℝ := (has_mass f).choose

theorem Displays.volume (hx : Displays F x f) :
    Tendsto (fun n => vol (x n) - vol (F.bg n)) atTop (𝓝 (mass f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hx
  intro n
  rw [dist_comm, Real.dist_eq]
  exact (has_mass f).choose_spec ⟨_, F.bg n, x n⟩

theorem Displays.volume_sub (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => vol (x n) - vol (y n)) atTop (𝓝 (mass f - mass g)) := by
  simpa only [sub_sub_sub_cancel_right] using hx.volume.sub hy.volume

end

theorem mass_drift (f : Profile X A) (s : ℝ) :
    mass (drift f s) = mass f + s := by
  obtain ⟨F,x,hx⟩ := displays_one f
  refine tendsto_nhds_unique (hx.slide s).volume ?_
  refine (hx.volume.add_const s).congr fun n => ?_
  rw [vol_shift]
  ring

theorem mass_send (x : X A) : mass (send x) = vol x := by
  let F : Facet X := ⟨fun _ => unitR, fun _ => vac⟩
  refine tendsto_nhds_unique (displays_send F x).volume ?_
  simp only [LatticeAction.vol_pack, add_sub_cancel_right]
  exact tendsto_const_nhds

theorem mass_run (u : (GateSystem.Gate A B)) (f : Profile X A) :
    mass (run u f) = mass f := by
  obtain ⟨F,x,hx⟩ := displays_one f
  refine tendsto_nhds_unique (hx.for_run u).volume ?_
  simp only [LatticeAction.vol_run]
  exact hx.volume

theorem mass_pack (f : Profile X A) (g : Profile X B) :
    mass ((Wiring.pack f g)) = mass f + mass g := by
  obtain ⟨F,x,hx⟩ := displays_one f
  obtain ⟨G,y,hy⟩ := displays_one g
  refine tendsto_nhds_unique (hx.for_pack hy).volume ?_
  refine (hx.volume.add hy.volume).congr fun n => ?_
  dsimp +instances only [Facet.prod]
  rw [LatticeAction.vol_run, LatticeAction.vol_pack, LatticeAction.vol_pack]
  ring

/-! ## Calls and tails -/

variable (X) in
def callOp (s : ℝ) : Scalar X where
  op x y := call x y s
  cost x y z w := by
    simpa only [dist_self, add_zero] using dist_call_le x y z w s s
  spectator x y z := congrFun (LatticeAction.call_pack_right x y z) s
  gate u x y := congrFun (LatticeAction.call_run u x y) s

variable (X) in
def tailOp (s : ℝ) : Scalar X where
  op x y := tail x y s
  cost x y z w := by
    simpa only [dist_self, add_zero] using dist_tail_le x y z w s s
  spectator x y z := congrFun (LatticeAction.tail_pack_right x y z) s
  gate u x y := congrFun (LatticeAction.tail_run u x y) s

def cprice (f g : Profile X A) (s : ℝ) : ℝ := (callOp X s).lift f g
def tprice (f g : Profile X A) (s : ℝ) : ℝ := (tailOp X s).lift f g

theorem Displays.cprice_lim (hx : Displays F x f) (hy : Displays F y g) :
    TendstoUniformly (fun n => call (x n) (y n)) (cprice f g) atTop :=
  hx.uniform hy (callOp X)

theorem Displays.tprice_lim (hx : Displays F x f) (hy : Displays F y g) :
    TendstoUniformly (fun n => tail (x n) (y n)) (tprice f g) atTop :=
  hx.uniform hy (tailOp X)

theorem cprice_eq (f g : Profile X A) (s : ℝ) :
    cprice f g s = mass (g ⊔ drift f s) - mass (drift f s) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  have hs := hx.slide s
  exact tendsto_nhds_unique ((hx.cprice_lim hy).tendsto_at _)
    ((hy.sup hs).volume_sub hs)

theorem tprice_decay (f g : Profile X A) : Tendsto (tprice f g) atTop (𝓝 0) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact (hx.tprice_lim hy).tendsto_of_eventually_tendsto
    (Eventually.of_forall fun _ => tendsto_tail ..) tendsto_const_nhds

theorem dist_price (f g : Profile X A) :
    dist f g ^ 2 = tprice f g 0 ^ 2 + tprice g f 0 ^ 2 := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact tendsto_nhds_unique (((hx.tendsto_dist hy).pow 2).congr fun _ => dist_sq_tail ..)
    ((((hx.tprice_lim hy).tendsto_at 0).pow 2).add (((hy.tprice_lim hx).tendsto_at 0).pow 2))

theorem tprice_sub (f g : Profile X A) (s t : ℝ) :
    tprice f g s ^ 2 - tprice f g t ^ 2 = 2 * ∫ u in s..t, cprice f g u := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  have ht u := ((hx.tprice_lim hy).tendsto_at u).pow 2
  exact tendsto_nhds_unique (((ht s).sub (ht t)).congr fun _ => tail_sq_sub ..)
    (((hx.cprice_lim hy).tendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun _ => (continuous_call ..).continuousOn)).const_mul 2)

theorem tprice_zero (f g : Profile X A) (h : cprice f g 0 ≤ 0) :
    tprice f g 0 ^ 2 = 0 := by
  have hc (s : ℝ) (hs : 0 ≤ s) : cprice f g s = 0 := by
    obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
    have hl := (hx.cprice_lim hy).tendsto_at
    exact le_antisymm
      ((le_of_tendsto_of_tendsto' (hl s) (hl 0) fun _ => call_anti _ _ hs).trans h)
      (ge_of_tendsto' (hl s) fun _ => call_nonneg ..)
  have hl := (tprice_decay f g).pow 2
  rw [zero_pow (by decide)] at hl
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  have he : Set.EqOn (cprice f g) (fun _ => 0) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    exact fun _ h => hc _ h.1
  symm
  rw [← sub_eq_zero, tprice_sub, intervalIntegral.integral_congr he,
    intervalIntegral.integral_zero, mul_zero]

theorem drift_zero (f : Profile X A) : drift f 0 = f := by
  obtain ⟨F,x,hx⟩ := displays_one f
  exact (hx.slide 0).eq hx fun _ => shift_zero _

theorem mass_strictMono : StrictMono (mass : Profile X A → ℝ) := by
  intro f g hfg
  by_contra! h
  have h₁ := tprice_zero f g (by
    rw [cprice_eq, drift_zero, sup_eq_left.mpr hfg.le]
    exact sub_nonpos.mpr h)
  have h₂ := tprice_zero g f (by
    rw [cprice_eq, drift_zero, sup_eq_right.mpr hfg.le, sub_self])
  apply hfg.ne
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_price, h₁, h₂, add_zero]

theorem mass_modular (f g : Profile X A) :
    mass (f ⊔ g) + mass (f ⊓ g) = mass f + mass g := by
  rw [← sub_eq_sub_iff_add_eq_add]
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  refine tendsto_nhds_unique (((hx.sup hy).volume_sub hy).congr ?_) (hx.volume_sub (hx.inf hy))
  intro n
  rw [sub_eq_sub_iff_add_eq_add]
  exact vol_sup_add_vol_inf ..

theorem drift_sup (f g : Profile X A) (s : ℝ) :
    drift (f ⊔ g) s = drift f s ⊔ drift g s := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact ((hx.sup hy).slide s).eq ((hx.slide s).sup (hy.slide s)) fun _ => shift_sup ..

local instance : Book (Profile X A) where
  vol := mass
  shift := drift
  vol_strictMono := mass_strictMono
  vol_sup_add_vol_inf := mass_modular
  shift_zero := drift_zero
  shift_shift f s t := by
    obtain ⟨F,x,hx⟩ := displays_one f
    exact ((hx.slide s).slide t).eq (hx.slide (s+t)) fun _ => shift_shift ..
  shift_mono_left s f g h := by
    change drift f s ≤ drift g s
    rw [← sup_eq_right, ← drift_sup, sup_eq_right.mpr h]
  shift_mono_right f s t h := by
    rw [← sup_eq_right]
    obtain ⟨F,x,hx⟩ := displays_one f
    exact ((hx.slide s).sup (hx.slide t)).eq (hx.slide t)
      fun _ => sup_eq_right.mpr (shift_mono_right _ h)
  vol_shift_sub _ _ _ := by rw [mass_drift, mass_drift, add_sub_add_right_eq_sub]
  vol_shift := mass_drift

local instance : Priced (Profile X A) :=
  Priced.mk' tprice
    (fun f g s t => by
      change _ = 2 * ∫ u in s..t, mass (g ⊔ drift f u) - mass (drift f u)
      simp_rw [← cprice_eq]
      exact tprice_sub ..)
    tprice_decay dist_price

local instance : LatticeAction (Profile X) where
  vol_run := mass_run
  run_sup := (joinOp X).run_lift
  run_inf := (meetOp X).run_lift
  run_shift u f s := (shiftOp X s).run_lift u f f
  vol_pack := mass_pack
  sup_pack := (joinOp X).pack_lift
  inf_pack := (meetOp X).pack_lift
  shift_pack f s := (shiftOp X s).pack_lift f f

local instance : Space (Profile X A) := ShiftedLattice.isCAT

variable (X) in
theorem exists_station [∀ A, Space (X A)] : Nonempty (Station X) :=
  ⟨{
    Y := Profile X
    saturated := saturated
    e := enlargement X
    vol_send := mass_send
    send_shift x s := (shiftOp X s).send_op x x
    send_sup := (joinOp X).send_op
    send_inf := (meetOp X).send_op
  }⟩

end Particle.Profile

theorem Stabilize.of_estimates.{u,v} : Stabilize.{u,v} where
  exists_station X := Particle.Profile.exists_station X

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end
