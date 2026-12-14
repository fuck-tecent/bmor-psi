import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Geometric

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Pricing.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


open SieveCertificate

def passage (i : ℕ) : ℝ := ((i:ℝ)+50)/50
def charge (n : ℕ) : ℝ := n/100000000
def costAt (i : ℕ) := (i+50)*615/100-39
def pays (P : ℕ → ℕ) (n j : ℕ) : Bool :=
  Nat.ble (10000000000000000*100000000 + 1000000000000*(100000000+n)) (P (j+1)*(100000000+n))

theorem pays_spec {n j : ℕ} (h : pays P n j = true) :
    1 ≤ probLow P j * (1+charge n) := by
  unfold pays at h
  rw [Nat.ble_eq] at h
  have he : (10000000000000000:ℝ)*100000000 + 1000000000000*(100000000+n) ≤
      (P (j+1):ℝ)*(100000000+n) := by exact_mod_cast h
  unfold probLow charge
  linarith

theorem price_good (h : Dimension f k) (v : Valid f P) {i n : ℕ} (hi : i ≤ 600)
    (hp : pays P n (costAt i) = true) : Bound f 1 (passage i) (charge n) := by
  apply base_upper h v (by unfold passage;positivity) (by unfold charge;positivity)
    (costAt i) (by unfold costAt;omega) _ (pays_spec hp)
  have he : (costAt i + 39) * 100 ≤ 615 * (i+50) := by unfold costAt;omega
  have hc : ((costAt i:ℝ)+39)*100 ≤ 615*((i:ℝ)+50) := by exact_mod_cast he
  unfold passage
  linarith

def sign (l : Bool) : ℝ := if l then -1 else 1

def Grid (f : Idl → ℝ) (l : Bool) (T : ℕ → ℕ) : Prop :=
  ∀ i ≤ 600, Bound f (sign l) (passage i) (charge (T i))

theorem start_grid (h : Dimension f k) : Grid f true (fun _ => 100000000) := by
  exact fun i _ => trivial_lower h (by unfold passage;positivity) (by norm_num [charge])

def advance (k i n m c : ℕ) :=
  Nat.ble 50 i && Nat.blt ((i+51)^k * (m+c)) ((i+50)^k * (n+c))

theorem jump {i n j q : ℕ} (hp : advance k i n j q = true) :
    ((passage i+1/50)/passage i)^k * (charge j + charge q) <
      charge n + charge q := by
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he : ((i:ℝ)+51)^k * ((j:ℝ)+q) < ((i:ℝ)+50)^k * ((n:ℝ)+q) := by
    exact_mod_cast hp.2
  have hv : (passage i+1/50)/passage i = ((i:ℝ)+51)/((i:ℝ)+50) := by
    unfold passage
    field_simp
    ring
  rw [hv,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  unfold charge
  linarith

variable {C T : ℕ → ℕ} {l : Bool}

theorem climb (h : Dimension f k) (hc : Grid f (!l) C)
    {i : ℕ} (hi : i < 600)
    (hp : advance k i (T i) (T (i+1)) (C (i-50)) = true)
    (hh : Bound f (sign l) (passage (i+1)) (charge (T (i+1)))) :
    Bound f (sign l) (passage i) (charge (T i)) := by
  have hj := jump hp
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he := hc (i-50) (by omega)
  rw [show passage (i+1) = passage i + 1/50 by unfold passage;push_cast;ring] at hh
  rw [show passage (i-50) = passage i - 1 by unfold passage;rw [Nat.cast_sub hp.1];push_cast;ring,
      show sign (!l) = -sign l by cases l <;> norm_num [sign]] at he
  exact via_step h (by cases l <;> norm_num [sign]) (by unfold passage;linarith [Nat.cast_nonneg (α:=ℝ) i])
    (by unfold charge;positivity) (by unfold charge;positivity) (by unfold charge;positivity)
    hh he hj


def plain (P : ℕ → ℕ) (l : Bool) (i n : ℕ) :=
  if l then Nat.ble 100000000 n else pays P n (costAt i)

def inspect (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) (i : ℕ) :=
  plain P l i (T i) || advance k i (T i) (T (i+1)) (C (i-50))

def passageCheck (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) : Bool :=
  (if l then pays P (T 600) 3651 else pays P (T 600) (costAt 600)) &&
    everyBelow (inspect k P l C T) 600

theorem next_grid (h : Dimension f k) (v : Valid f P)
    (hk : ((1:ℝ)/(13/15))^k < 27/20) (hc : Grid f (!l) C)
    (hp : passageCheck k P l C T = true) : Grid f l T := by
  rw [passageCheck,Bool.and_eq_true] at hp
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    cases l with
    | false => exact price_good h v le_rfl hp.1
    | true =>
      rw [show passage 600 = 13 by norm_num [passage]]
      exact top_lower h v (by unfold charge;positivity) (pays_spec hp.1) hk
  | of_succ i hi ih =>
    have he := everyBelow_spec hp.2 i hi
    rw [inspect,Bool.or_eq_true] at he
    rcases he with he | he
    · cases l with
      | false => exact price_good h v hi.le he
      | true =>
        simp only [plain,ite_true,Nat.ble_eq] at he
        refine trivial_lower h (by unfold passage;positivity) ?_
        unfold charge
        have hu : (100000000:ℝ) ≤ T i := by exact_mod_cast he
        linarith
    · exact climb h hc hi he ih

theorem Grid.result {d u : ℝ} (hg : Grid f l T) (h : Dimension f k)
    (i : ℕ) (hi : i ≤ 600) (hr : passage i ≤ d) (hu : charge (T i) ≤ u) :
    Bound f (sign l) d u := by
  filter_upwards [hg i hi,eventually_ge_atTop (2:ℝ)] with B hB hb M hm s hs y t hy ht a m
  exact (hB hm hs hy ((mul_le_mul_of_nonneg_right hr hm.le).trans ht) a m).enlarge hy
    ((h.regular hb M).sub hs) hu

end Sieve
end Irred21
