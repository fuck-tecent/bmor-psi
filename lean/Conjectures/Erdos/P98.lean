import Mathlib
import Conjectures.Erdos.P98.Part11
/-
Erdős 98, ported to the Goldbach desk (toolchain v4.36.0).
Source: lefttosolve2/open-math-agents pull request 300299, author ThVerg,
file proofs/Erdos98.erdos_98.lean at commit 744b4f09e7bead2e67f76ea9688349be612e2a9a.
https://github.com/lefttosolve2/open-math-agents/pull/300299
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The definitions h, InGeneralPosition, NonTrilinear, NoFourConcyclic, distanceSet,
distinctDistances and Set.Triplewise (with three lemmas) are copied from
google-deepmind/formal-conjectures (Apache License 2.0).
Changes: root-level renamings are expanded to full names, the plane symbol is
written out, private modifiers are dropped, add_mem fields share a line with the
previous field, and the file is split into modules.
-/

theorem Conjectures.Erdos.P98 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let noThree (S : Finset Plane) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
  a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a,b,c} : Set Plane);
let noFour (S : Finset Plane) := ∀ Q : Finset Plane, Q ⊆ S → Q.card = 4 →
  ¬ EuclideanGeometry.Cospherical (Q : Set Plane);
let distances (S : Finset Plane) := (S.offDiag.image (fun p => dist p.1 p.2)).card;
∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ S : Finset Plane, S.card = n →
  noThree S → noFour S → C * n ≤ (distances S : ℝ)
)) := by
  intro Plane noThree noFour distances C
  have key : Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop
      Filter.atTop := NY.Lnd.spr
  filter_upwards [key.eventually_ge_atTop C, Filter.eventually_gt_atTop 0] with n hn hpos
  intro S hS h3 h4
  have hgp : EuclideanGeometry.InGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy z hz hxy hyz hxz
      exact h3 x hx y hy z hz hxy hxz hyz
    · intro T hT hc
      have hfin : T.Finite := S.finite_toSet.subset hT
      have hQ := h4 hfin.toFinset (fun p hp => hT (hfin.mem_toFinset.1 hp))
        (by rw [← Set.ncard_eq_toFinset_card T hfin, hc])
      rwa [Set.Finite.coe_toFinset] at hQ
  have hle : Erdos98.h n ≤ distinctDistances S := Nat.sInf_le ⟨S, hS, hgp, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have h1 : C * n ≤ (Erdos98.h n : ℝ) := (le_div_iff₀ hn').1 hn
  have h2 : distinctDistances S = distances S := by
    show (distanceSet S).card = (S.offDiag.image (fun p => dist p.1 p.2)).card
    unfold distanceSet
    congr 1
  have h3 : (Erdos98.h n : ℝ) ≤ (distances S : ℝ) := by
    rw [← h2]
    exact_mod_cast hle
  exact h1.trans h3
