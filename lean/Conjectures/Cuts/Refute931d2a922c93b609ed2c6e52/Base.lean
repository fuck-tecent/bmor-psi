import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

namespace PairedWin

def step (a e m v : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow v 64) (Nat.pow a (Nat.mod e 64))) m

def power (a e m : ℕ) : ℕ :=
  step a e m (step a (Nat.div e 64) m (Nat.mod (Nat.pow a (Nat.div (Nat.div e 64) 64)) m))

def fq (p a : ℕ) : ℕ :=
  let m := Nat.mul p p
  Nat.div (Nat.mod (Nat.add (power a (Nat.sub p 1) m) (Nat.sub m 1)) m) p

def fits (p a : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul 20 (fq p a)) 1) p &&
  Nat.ble 1 (fq p a) &&
  Nat.ble (Nat.add (Nat.mul 4 (Nat.sub p (fq p (Nat.add a 1)))) 1) p

def hit (p a : ℕ) : Bool := fits p a && fits (Nat.sub 1058878 p) a

def found (p : ℕ) : Bool :=
  [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19].any (hit p)

def scan (ps : List ℕ) : Bool := ps.any found

end PairedWin

namespace PairedWin

theorem step_spec (a e m : ℕ) : step a e m (a ^ (e / 64) % m) = a ^ e % m := by
  change ((a ^ (e / 64) % m) ^ 64 * a ^ (e % 64)) % m = _
  rw [← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← Nat.pow_mul, ← Nat.pow_add]
  rw [Nat.add_comm, Nat.mod_add_div']

theorem power_spec (a e m : ℕ) : power a e m = a ^ e % m := by
  change step a e m (step a (e / 64) m (a ^ (e / 64 / 64) % m)) = _
  rw [step_spec, step_spec]

theorem fq_spec {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    fq p a = ((a ^ (p - 1) - 1) / p) % p := by
  change (power a (p - 1) (p*p) + (p*p - 1)) % (p*p) / p = _
  rw [power_spec, Nat.mod_add_mod, ← Nat.mod_mul_right_div_self]
  have h : a ^ (p - 1) + (p*p - 1) = (a ^ (p - 1) - 1) + p*p := by
    have h₁ : 0 < a ^ (p - 1) := Nat.pow_pos ha
    have h₂ := Nat.mul_pos hp hp
    omega
  rw [h, Nat.add_mod_right]

theorem fits_spec {p a : ℕ} (hp : 0 < p) (ha : 0 < a)
    (h : 0 < ((a ^ (p-1)-1)/p) % p ∧ 20*(((a ^ (p-1)-1)/p) % p)<p ∧
      4*(p-((( (a+1) ^ (p-1)-1)/p) % p))<p) : fits p a = true := by
  unfold fits
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq,
      fq_spec hp ha, fq_spec hp (Nat.succ_pos a)]
  exact ⟨⟨h.2.1, h.1⟩, h.2.2⟩

def bases : List ℕ := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem found_spec {p a : ℕ} (hl : 2 ≤ a) (hu : a < 20) (h : hit p a = true) :
    found p = true := by
  have ha : a ∈ bases := by
    simp only [bases, List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact List.any_eq_true.mpr ⟨a, ha, h⟩

end PairedWin
