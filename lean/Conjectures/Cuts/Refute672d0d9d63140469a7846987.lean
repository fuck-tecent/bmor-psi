import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs

namespace SixClock

abbrev N : ℕ := 18446744073709551616

def r (x : ℕ) := (x+1) % 6
def s (x : ℕ) := if x < 2 then 1-x else x

def walk (t x : ℕ) : ℕ :=
  (List.range t).foldl
    (fun (z i : ℕ) => if Nat.Prime (2*i+1) ∧ Nat.Prime (N-(2*i+1))
      then (if z < 2 then 1-z else z) else (z+1) % 6) x

abbrev M := Finset (Finset ℕ)

def track (f : ℕ → ℕ) : M :=
  {{f 0, f 1}, {f 2, f 5}, {f 3, f 4}}

def act (f : ℕ → ℕ) (m : M) : M :=
  m.image (fun e => e.image f)

def orbits : ℕ → Finset M
| 0 => {
    {{0,4},{1,5},{2,3}},
    {{0,3},{1,2},{4,5}},
    {{0,2},{1,4},{3,5}},
    {{0,1},{2,5},{3,4}},
    {{0,5},{1,3},{2,4}} }
| 1 => {
    {{0,2},{1,5},{3,4}},
    {{0,5},{1,4},{2,3}},
    {{0,3},{1,2},{4,5}},
    {{0,1},{2,4},{3,5}},
    {{0,4},{1,3},{2,5}} }
| _ => {
    {{0,2},{1,3},{4,5}},
    {{0,3},{1,5},{2,4}},
    {{0,5},{1,4},{2,3}},
    {{0,4},{1,2},{3,5}},
    {{0,1},{2,5},{3,4}} }

theorem action_track (f g : ℕ → ℕ) : track (f ∘ g) = act f (track g) := by
  simp [track, act]

theorem rotate_ok : ∀ i : Fin 3, ∀ m ∈ orbits i.val,
    act r m ∈ orbits ((i.val+1) % 3) := by
  decide +kernel

theorem switch_ok : ∀ m ∈ orbits 2, act s m ∈ orbits 0 := by
  decide +kernel

theorem forbidden : ∀ i : Fin 3, ({{0,1},{2,3},{4,5}} : M) ∉ orbits i.val := by
  decide +kernel

theorem d_six : Nat.log 2 (Nat.log 2 N) = 6 := by
  decide +kernel

theorem hit_mod (t : ℕ) (ht : t < (N+2)/4)
    (hp : Nat.Prime (2*t+1)) (hq : Nat.Prime (N-(2*t+1))) : t % 3 = 2 := by
  unfold N at *
  have hm : ¬ (3 ∣ 2*t+1) := by
    intro hd
    have hx : 2*t+1 = 3 := by
      have hu := (Nat.dvd_prime hp).mp hd
      omega
    have hdq : 13 ∣ 18446744073709551616-(2*t+1) := by rw [hx]; decide
    have hu := (Nat.dvd_prime hq).mp hdq
    omega
  have hn : ¬ (3 ∣ 18446744073709551616-(2*t+1)) := by
    intro hd
    have hu := (Nat.dvd_prime hq).mp hd
    omega
  by_contra hf
  by_cases h0 : t % 3 = 0
  · apply hn
    exact ⟨6148914691236517205 - 2*(t/3), by omega⟩
  · apply hm
    exact ⟨2*(t/3)+1, by omega⟩

theorem reachable (t : ℕ) (ht : t ≤ (N+2)/4) :
    track (walk t) ∈ orbits (t % 3) := by
  induction t with
  | zero =>
    have h0 : walk 0 = id := by funext x; rfl
    rw [h0]
    decide +kernel
  | succ t ih =>
    have ht' : t < (N+2)/4 := ht
    have h := ih (Nat.le_of_lt ht')
    by_cases hp : Nat.Prime (2*t+1) ∧ Nat.Prime (N-(2*t+1))
    · have he : walk (t+1) = s ∘ (walk t) := by
        funext x
        simp [walk, List.range_succ, hp, s]
        rfl
      have hmod := hit_mod t ht' hp.1 hp.2
      have hz : (t+1) % 3 = 0 := by omega
      rw [hmod] at h
      rw [he, action_track, hz]
      exact switch_ok _ h
    · have he : walk (t+1) = r ∘ (walk t) := by
        funext x
        simp [walk, List.range_succ, hp, r]
      rw [he, action_track]
      have hh := rotate_ok ⟨t % 3, Nat.mod_lt _ (by decide)⟩ _ h
      simpa only [Nat.mod_add_mod] using hh

end SixClock

open SixClock

theorem Conjectures.Cuts.Refute672d0d9d63140469a7846987 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let W := fun i : ℕ => Nat.Prime (2*i+1) ∧ Nat.Prime (n-(2*i+1))
      let d := Nat.log 2 k
      ∀ σ : Equiv.Perm (Fin d), ∃ t : ℕ, t ≤ (n+2)/4 ∧
        ∀ x : Fin d, (List.range t).foldl
          (fun (s i : ℕ) => if W i then (if s < 2 then 1-s else s) else (s+1) % d) x.val = (σ x).val) := by
  intro h
  have hx := h N (by decide) ⟨9223372036854775808, by decide⟩
  dsimp only at hx
  rw [d_six] at hx
  obtain ⟨t,ht,hs⟩ := hx (Equiv.swap (3 : Fin 6) 5)
  change ∀ x : Fin 6, walk t x.val = (Equiv.swap (3 : Fin 6) 5 x).val at hs
  have h0 : walk t 0 = 0 := (hs 0).trans (by decide)
  have h1 : walk t 1 = 1 := (hs 1).trans (by decide)
  have h2 : walk t 2 = 2 := (hs 2).trans (by decide)
  have h3 : walk t 3 = 5 := (hs 3).trans (by decide)
  have h4 : walk t 4 = 4 := (hs 4).trans (by decide)
  have h5 : walk t 5 = 3 := (hs 5).trans (by decide)
  have hy := reachable t ht
  rw [track, h0, h1, h2, h3, h4, h5, show ({5,4} : Finset ℕ) = {4,5} by decide] at hy
  exact forbidden ⟨t % 3,Nat.mod_lt _ (by decide)⟩ hy
