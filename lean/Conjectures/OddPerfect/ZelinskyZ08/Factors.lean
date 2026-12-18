import Conjectures.OddPerfect.ZelinskyZ08.Guess
namespace Zed08

def listedB (n : ℕ) : Bool :=
  n == 195 || n == 64005 || n == 5187 || n == 1141967133868035 ||
  n == 18446744047939747845 || n == 6992962170388485 ||
  n == 202317618492499837497376768005 || n == 482093278843953165107205 ||
  n == 3658018932844533311864835

theorem listedB_ok {n : ℕ} (h : listedB n = true) : Listed n := by
  simpa only [listedB, Bool.or_eq_true, beq_iff_eq, or_assoc, Listed,
    Finset.mem_insert, Finset.mem_singleton] using h

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, c =>
    if c = 0 then [] else
    let b := 2^(9*(c % 8 + 1))
    let p := c / 8 % b
    let rest := c / 8 / b
    let width := if p ≤ 4294967296 then 0 else rest % 65536
    let z := if p ≤ 4294967296 then rest else rest / 65536
    if pc 8 p (z % (2^width)) then p :: unpack fuel (z / (2^width)) else []

theorem unpack_ok (fuel c : ℕ) : ∀ p ∈ unpack fuel c, Nat.Prime p := by
  induction fuel generalizing c with
  | zero => simp [unpack]
  | succ k ih =>
    rw [unpack]
    split
    · simp
    · dsimp only
      split <;> split
      all_goals
        first
        | exact fun _ h => (List.not_mem_nil h).elim
        | intro p hp
          rcases List.mem_cons.mp hp with h'|h'
          · rw [h']
            rename_i hpc
            exact pc_sound hpc
          · exact ih _ _ h'

def allDivs (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], z => f z
  | p::ps, z => allDivs f ps z && allDivs f ps (z*p)

theorem allDivs_ok {f : ℕ → Bool} {ps : List ℕ} (hs : ∀ p ∈ ps, Nat.Prime p)
    (z : ℕ) (h : allDivs f ps z = true) (u : ℕ) (hu : u ∣ ps.prod) :
    f (z*u) = true := by
  induction ps generalizing u z with
  | nil =>
    rw [Nat.eq_one_of_dvd_one hu, mul_one]
    exact h
  | cons p ps ih =>
    have hp := hs p List.mem_cons_self
    have ho : ∀ q ∈ ps, Nat.Prime q := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons] at hu
    rw [allDivs, Bool.and_eq_true] at h
    by_cases hpu : p ∣ u
    · obtain ⟨v,rfl⟩ := hpu
      rw [← mul_assoc]
      exact ih ho _ h.2 v (Nat.dvd_of_mul_dvd_mul_left hp.pos hu)
    · exact ih ho _ h.1 u ((hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left hu)

def testFactors (N c : ℕ) (f : ℕ → Bool) : Bool :=
  let ps := unpack 16 c
  (ps.prod == N) && allDivs f ps 1

theorem testFactors_ok {N c : ℕ} {f : ℕ → Bool}
    (h : testFactors N c f = true) (u : ℕ) (hu : u ∣ N) : f u = true := by
  unfold testFactors at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1] at hu
  simpa only [one_mul] using allDivs_ok (unpack_ok 16 c) 1 h.2 u hu

end Zed08
