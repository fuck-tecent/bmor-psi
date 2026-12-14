import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorScript
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCodec.lean
section TensorSourceDiagonalHostCodec
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeHostCodec0 : ℕ := (((10^100)^10))
private def gradeHostCodec1 : ℕ := (((10^100)^10) + 1000000)
private def gradeHostCodec2 : ℕ := (((10^100)^10) + 100000000)
private def gradeHostCodec3 : ℕ := (((10^100)^10) + 1000000000)

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

open Codec

variable (s : Scale) {w : ℕ}

theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]

theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega

theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]

theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])

theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000,0,12⟩) _
              (R_mul s true _ _ ⟨0,1000000,0,4⟩ ⟨0,0,0,3⟩
                (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 1
                  (R_trans true _ _ _ (h)
                    (R_add s true _ _ ⟨0,1000000,0,2⟩ 2 1
                      (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_B s 1000000)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ rfl)))) (R_of_eq true _ _ (v_lit s 3)))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000000,0,12⟩) (BoundCore.v s ⟨0,100000000,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,12⟩ ⟨0,100000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 100000000)))))

theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,100000000,0,5⟩) _
              (R_add s true _ _ ⟨0,100000000,0,4⟩ 4 1
                (R_add s true _ _ ⟨0,100000000,0,1⟩ 1 3
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,1⟩ ⟨0,100000000,0,1⟩ rfl)))
                  (R_add s true _ _ ⟨0,100000000,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,100000000,0,1⟩ 1 1
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s 100000000)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,100000000,0,5⟩) (BoundCore.v s ⟨0,1000000000,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,100000000,0,5⟩ ⟨0,1000000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000000000)))))

theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by simp only [Nat.card_fin]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCodec1,0,2⟩) _
              (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,gradeHostCodec0,0,2⟩ (R_of_eq true _ _ (v_B s 1000000))
                (R_add s true _ _ ⟨0,gradeHostCodec0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCodec0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCodec0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCodec1,0,2⟩) (BoundCore.v s ⟨0,gradeHostCodec2,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCodec1,0,2⟩ ⟨0,gradeHostCodec2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCodec2)))))

theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCodec2,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostCodec2,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostCodec2,0,1⟩ 1 1
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,gradeHostCodec2,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCodec2)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCodec2,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCodec2,0,3⟩) (BoundCore.v s ⟨0,gradeHostCodec3,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCodec2,0,3⟩ ⟨0,gradeHostCodec3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCodec3)))))

theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end TensorSourceDiagonalHostCodec

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean
section TensorSourceDiagonalHostCargo
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeHostCargo0 : ℕ := (((10^61)^10))
private def gradeHostCargo1 : ℕ := (((10^61)^10 * 10^1))
private def gradeHostCargo2 : ℕ := (((10^61)^10 * 10^2))
private def gradeHostCargo3 : ℕ := (((10^61)^10 * 10^3))
private def gradeHostCargo4 : ℕ := (((10^61)^10 * 10^4))
private def gradeHostCargo5 : ℕ := (((10^61)^10 * 10^4) + 1000000)
private def gradeHostCargo6 : ℕ := (((10^61)^10 * 10^5))
private def gradeHostCargo7 : ℕ := (100001*((10^61)^10))
private def gradeHostCargo8 : ℕ := (100002*((10^61)^10))
private def gradeHostCargo9 : ℕ := (101*((10^61)^10 * 10^3))
private def gradeHostCargo10 : ℕ := (((10^62)^10))
private def gradeHostCargo11 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8))
private def gradeHostCargo12 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^61)^10 * 10^3)))
private def gradeHostCargo13 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^61)^10 * 10^3) + 2000000))
private def gradeHostCargo14 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^61)^10 * 10^4)))
private def gradeHostCargo15 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^61)^10 * 10^4) + 1000000))
private def gradeHostCargo16 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^61)^10 * 10^4) + 2000000))
private def gradeHostCargo17 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (101*((10^61)^10 * 10^3)))
private def gradeHostCargo18 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (101*((10^61)^10 * 10^3) + 2000000))
private def gradeHostCargo19 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8) + (((10^62)^10)))
private def gradeHostCargo20 : ℕ := (((10^100)^10) - 1*((((10^89)^10 * 10^9) - 1)/3))
private def gradeHostCargo21 : ℕ := (((10^102)^10))

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec
variable (s : Scale)

def span := s.B (((10^61)^10))

def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom

theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]

theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (((10^61)^10 * 10^1))) :=
  (fast_bool.prod (fast_label s w)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo0,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo0,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostCargo0,0,1⟩ 1 1
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo0)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo0,0,3⟩) (BoundCore.v s ⟨0,gradeHostCargo1,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo0,0,3⟩ ⟨0,gradeHostCargo1,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo1)))))

theorem fast_addr : (addrCodec s).Fast w (s.B (((10^61)^10 * 10^2))) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo1,0,7⟩) _
        (R_add s true _ _ ⟨0,gradeHostCargo1,0,6⟩ 6 1
          (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradeHostCargo1,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
            (R_add s true _ _ ⟨0,gradeHostCargo1,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo1))
              (R_trans true _ _ _
                (R_add s true _ _ ⟨0,1000000,0,6⟩ 6 1
                  (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                    (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1
                      (R_trans true _ _ _
                        (R_mul s true _ _ ⟨0,0,0,5⟩ ⟨0,0,0,3⟩
                          (R_add s true _ _ ⟨0,0,0,2⟩ 2 3 (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_lit s 3))) (R_of_eq true _ _ (v_lit s 3))) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,15⟩ ⟨0,1000000,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s 1000000))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,1000000,0,1⟩ rfl))))
                (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,7⟩ ⟨0,gradeHostCargo1,0,1⟩ rfl)))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradeHostCargo1,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo1,0,7⟩) (BoundCore.v s ⟨0,gradeHostCargo2,0,1⟩) _
          (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo1,0,7⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo2)))))

theorem fast_amt : (amtCodec s).Fast w (s.B (((10^61)^10 * 10^2))) :=
  (fast_signed (span s)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo0,0,8⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo0,0,7⟩ 7 1
                (R_mul s true _ _ ⟨0,0,0,7⟩ ⟨0,gradeHostCargo0,0,1⟩ (R_of_eq true _ _ (v_lit s 7)) (R_of_eq true _ _ (v_B s gradeHostCargo0)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 37))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,37⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo0,0,8⟩) (BoundCore.v s ⟨0,gradeHostCargo2,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo0,0,8⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo2)))))

theorem fast_letter : (letterCodec s).Fast w (s.B (((10^61)^10 * 10^3))) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo2,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo2,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostCargo2,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo2)) (R_of_eq true _ _ (v_B s gradeHostCargo2)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo2,0,3⟩) (BoundCore.v s ⟨0,gradeHostCargo3,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo2,0,3⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo3)))))

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (((10^61)^10 * 10^3))) :=
  (fast_signed (accBits s)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo0,0,15⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo0,0,14⟩ 14 1
                (R_mul s true _ _ ⟨0,0,0,7⟩ ⟨0,gradeHostCargo0,0,2⟩ (R_of_eq true _ _ (v_lit s 7))
                  (R_add s true _ _ ⟨0,gradeHostCargo0,0,1⟩ 1 1
                    (R_trans true _ _ _
                      (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                        (R_trans true _ _ _
                          (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo0))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 37))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,37⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo0,0,15⟩) (BoundCore.v s ⟨0,gradeHostCargo3,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostCargo0,0,15⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo3)))))

theorem fast_bundle : (bundleCodec s).Fast w (s.B (((10^61)^10 * 10^4))) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo3,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo3,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostCargo3,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo3)) (R_of_eq true _ _ (v_B s gradeHostCargo3)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo3,0,3⟩) (BoundCore.v s ⟨0,gradeHostCargo4,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo3,0,3⟩ ⟨0,gradeHostCargo4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo4)))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo15,0,13⟩) _
          (R_add s true _ _ ⟨0,gradeHostCargo15,0,12⟩ 12 1
            (R_add s true _ _ ⟨0,gradeHostCargo15,0,1⟩ 1 11
              (R_trans true _ _ _
                (R_mul s true _ _ ⟨0,2000000,0,5⟩ ⟨0,gradeHostCargo12,0,3⟩
                  (R_add s true _ _ ⟨0,2000000,0,4⟩ 4 1
                    (R_trans true _ _ _ (sort_depth s)
                      (R_pow s true _ 2 ⟨0,1000000,0,2⟩
                        (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                          (R_trans true _ _ _
                            (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,gradeHostCargo12,0,2⟩ 2 1
                    (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo3,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                      (R_add s true _ _ ⟨0,gradeHostCargo3,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo3))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl)))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo12,0,1⟩ rfl)))))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostCargo13,0,15⟩ ⟨0,gradeHostCargo15,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradeHostCargo15,0,10⟩ 10 1
                (R_add s true _ _ ⟨0,gradeHostCargo15,0,1⟩ 1 9
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo3,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                      (R_add s true _ _ ⟨0,gradeHostCargo3,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo3))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl)))))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostCargo12,0,2⟩ ⟨0,gradeHostCargo15,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,1000000,0,3⟩ ⟨0,gradeHostCargo14,0,3⟩
                    (R_add s true _ _ ⟨0,1000000,0,2⟩ 2 1
                      (R_trans true _ _ _ (sh_depth s)
                        (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                          (R_trans true _ _ _
                            (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                    (R_add s true _ _ ⟨0,gradeHostCargo14,0,2⟩ 2 1
                      (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo4,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                        (R_add s true _ _ ⟨0,gradeHostCargo4,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo4))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo4,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo14,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo15,0,1⟩ rfl)))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo15,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo15,0,13⟩) (BoundCore.v s ⟨0,gradeHostCargo20,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostCargo15,0,13⟩ ⟨0,gradeHostCargo20,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo20)))))

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (((10^61)^10 * 10^5))) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo2,0,27⟩) _
            (R_add s true _ _ ⟨0,gradeHostCargo2,0,26⟩ 26 1
              (R_add s true _ _ ⟨0,gradeHostCargo2,0,10⟩ 10 16
                (R_mul s true _ _ ⟨0,gradeHostCargo2,0,2⟩ ⟨0,0,0,5⟩
                  (R_add s true _ _ ⟨0,gradeHostCargo2,0,1⟩ 1 1
                    (R_trans true _ _ _ ((fast_addr s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo2)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,0,0,2⟩ 2 3
                    (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 3))))
                (R_add s true _ _ ⟨0,gradeHostCargo2,0,15⟩ 15 1
                  (R_add s true _ _ ⟨0,gradeHostCargo2,0,4⟩ 4 11
                    (R_mul s true _ _ ⟨0,gradeHostCargo2,0,1⟩ ⟨0,0,0,4⟩
                      (R_trans true _ _ _ ((fast_addr s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo2)))
                      (R_add s true _ _ ⟨0,0,0,2⟩ 2 2
                        (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 2))))
                    (R_add s true _ _ ⟨0,gradeHostCargo2,0,10⟩ 10 1
                      (R_mul s true _ _ ⟨0,gradeHostCargo2,0,2⟩ ⟨0,0,0,5⟩
                        (R_add s true _ _ ⟨0,gradeHostCargo2,0,1⟩ 1 1
                          (R_trans true _ _ _ ((fast_amt s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo2)))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl))))
                        (R_add s true _ _ ⟨0,0,0,2⟩ 2 3
                          (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 3))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo2,0,27⟩) (BoundCore.v s ⟨0,gradeHostCargo6,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradeHostCargo2,0,27⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo6)))))
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (((10^62)^10))) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (((10^61)^10 * 10^5))) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo2,0,7⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo2,0,6⟩ 6 1
                (R_add s true _ _ ⟨0,gradeHostCargo2,0,1⟩ 1 5
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,1000000,0,2⟩ ⟨0,0,0,3⟩
                      (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                        (R_trans true _ _ _
                          (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                      (R_add s true _ _ ⟨0,0,0,1⟩ 1 2 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 2))))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,6⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)))
                  (R_add s true _ _ ⟨0,gradeHostCargo2,0,4⟩ 4 1
                    (R_mul s true _ _ ⟨0,gradeHostCargo2,0,1⟩ ⟨0,0,0,4⟩
                      (R_trans true _ _ _ ((fast_addr s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo2)))
                      (R_add s true _ _ ⟨0,0,0,2⟩ 2 2
                        (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 2))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo2,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo2,0,7⟩) (BoundCore.v s ⟨0,gradeHostCargo6,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo2,0,7⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo6)))))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo8,0,90⟩) _
              (R_add s true _ _ ⟨0,gradeHostCargo8,0,89⟩ 89 1
                (R_add s true _ _ ⟨0,gradeHostCargo8,0,88⟩ 88 1
                  (R_mul s true _ _ ⟨0,gradeHostCargo0,0,4⟩ ⟨0,gradeHostCargo7,0,22⟩
                    (R_add s true _ _ ⟨0,gradeHostCargo0,0,3⟩ 3 1
                      (R_add s true _ 1 ⟨0,gradeHostCargo0,0,2⟩ 2 1
                        (R_add s true _ _ ⟨0,gradeHostCargo0,0,1⟩ 1 1
                          (R_trans true _ _ _
                            (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                              (R_trans true _ _ _
                                (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo0)))
                        (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                    (R_add s true _ _ ⟨0,gradeHostCargo7,0,21⟩ 21 1
                      (R_add s true _ _ ⟨0,gradeHostCargo7,0,1⟩ 1 20
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo7,0,1⟩ rfl)))
                        (R_mul s true _ _ ⟨0,gradeHostCargo0,0,4⟩ ⟨0,gradeHostCargo6,0,5⟩
                          (R_add s true _ _ ⟨0,gradeHostCargo0,0,3⟩ 3 1
                            (R_add s true _ _ ⟨0,gradeHostCargo0,0,2⟩ 2 1
                              (R_add s true _ _ ⟨0,gradeHostCargo0,0,1⟩ 1 1
                                (R_trans true _ _ _
                                  (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                                    (R_trans true _ _ _
                                      (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo0)))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                          (R_add s true _ _ ⟨0,gradeHostCargo6,0,4⟩ 4 1
                            (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 3
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)))
                              (R_add s true _ _ ⟨0,gradeHostCargo6,0,2⟩ 2 1
                                (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 1
                                  (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 0 (R_of_eq true _ _ (v_B s gradeHostCargo6))
                                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostCargo6,0,0⟩)))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl))))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl))))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostCargo7,0,1⟩ rfl)))))
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,gradeHostCargo6,0,2⟩ 2 1
                      (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo6))
                        (R_trans true _ _ _
                          (R_add s true _ _ ⟨0,gradeHostCargo0,0,18⟩ 18 1
                            (R_mul s true _ _ ⟨0,gradeHostCargo0,0,3⟩ ⟨0,0,0,6⟩
                              (R_add s true _ _ ⟨0,gradeHostCargo0,0,2⟩ 2 1
                                (R_add s true _ _ ⟨0,gradeHostCargo0,0,1⟩ 1 1
                                  (R_trans true _ _ _
                                    (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                                      (R_trans true _ _ _
                                        (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo0)))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                              (R_add s true _ _ ⟨0,0,0,3⟩ 3 3
                                (R_add s true _ _ ⟨0,0,0,1⟩ 1 2 (R_of_eq true _ _ (v_lit s 1))
                                  (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1)))) (R_of_eq true _ _ (v_lit s 3))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo0,0,1⟩ rfl))))
                          (Nat.le_of_lt
                            (lt_of_dom s ⟨0,gradeHostCargo0,0,19⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl))))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,gradeHostCargo6,0,3⟩ ⟨0,gradeHostCargo8,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo8,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo8,0,90⟩) (BoundCore.v s ⟨0,gradeHostCargo10,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostCargo8,0,90⟩ ⟨0,gradeHostCargo10,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo10)))))

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (((10^102)^10))) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostCargo19,0,6⟩) _
        (R_add s true _ _ ⟨0,gradeHostCargo19,0,5⟩ 5 1
          (R_add s true _ _ ⟨0,gradeHostCargo19,0,1⟩ 1 4
            (R_trans true _ _ _
              (R_add s true _ _ ⟨0,gradeHostCargo18,0,29⟩ 29 1
                (R_add s true _ _ ⟨0,gradeHostCargo18,0,1⟩ 1 28
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo3,0,5⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                      (R_add s true _ _ ⟨0,gradeHostCargo3,0,4⟩ 4 1
                        (R_mul s true _ _ ⟨0,gradeHostCargo3,0,1⟩ ⟨0,0,0,4⟩
                          (R_trans true _ _ _ ((fast_letter s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo3)))
                          (R_add s true _ _ ⟨0,0,0,2⟩ 2 2
                            (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 2))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo3,0,1⟩ rfl)))))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostCargo12,0,5⟩ ⟨0,gradeHostCargo18,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,2000000,0,4⟩ ⟨0,gradeHostCargo17,0,7⟩
                    (R_trans true _ _ _ (sort_depth s)
                      (R_pow s true _ 2 ⟨0,1000000,0,2⟩
                        (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                          (R_trans true _ _ _
                            (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))))
                    (R_add s true _ _ ⟨0,gradeHostCargo17,0,6⟩ 6 1
                      (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo9,0,6⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                        (R_add s true _ _ ⟨0,gradeHostCargo9,0,5⟩ 5 1
                          (R_mul s true _ _ ⟨0,gradeHostCargo3,0,1⟩ ⟨0,gradeHostCargo6,0,5⟩
                            (R_trans true _ _ _ ((fast_letter s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo3)))
                            (R_add s true _ _ ⟨0,gradeHostCargo6,0,4⟩ 4 1
                              (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 3
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)))
                                (R_add s true _ _ ⟨0,gradeHostCargo6,0,2⟩ 2 1
                                  (R_add s true _ _ ⟨0,gradeHostCargo6,0,1⟩ 1 1
                                    (R_trans true _ _ _
                                      (R_mul s true _ _ ⟨0,0,0,4⟩ ⟨0,0,0,1⟩ (R_of_eq true _ _ (v_lit s 4)) (R_of_eq true _ _ (v_lit s 1)))
                                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostCargo6)))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)))))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostCargo6,0,1⟩ rfl)))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo9,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo17,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo18,0,1⟩ rfl))))
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradeHostCargo18,0,30⟩ ⟨0,gradeHostCargo19,0,1⟩ rfl)))
            (R_add s true _ _ ⟨0,gradeHostCargo19,0,3⟩ 3 1
              (R_add s true _ _ ⟨0,gradeHostCargo19,0,1⟩ 1 2
                (R_trans true _ _ _
                  (R_add s true _ _ ⟨0,gradeHostCargo16,0,27⟩ 27 1
                    (R_add s true _ _ ⟨0,gradeHostCargo16,0,1⟩ 1 26
                      (R_trans true _ _ _
                        (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo4,0,5⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                          (R_add s true _ _ ⟨0,gradeHostCargo4,0,4⟩ 4 1
                            (R_mul s true _ _ ⟨0,gradeHostCargo4,0,1⟩ ⟨0,0,0,4⟩
                              (R_trans true _ _ _ ((fast_bundle s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo4)))
                              (R_add s true _ _ ⟨0,0,0,2⟩ 2 2
                                (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 2))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo4,0,1⟩ rfl)))))
                        (Nat.le_of_lt
                          (lt_of_dom s ⟨0,gradeHostCargo14,0,5⟩ ⟨0,gradeHostCargo16,0,1⟩ rfl)))
                      (R_mul s true _ _ ⟨0,1000000,0,2⟩ ⟨0,gradeHostCargo15,0,13⟩
                        (R_trans true _ _ _ (sh_depth s)
                          (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                            (R_trans true _ _ _
                              (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl)))))
                        (R_add s true _ _ ⟨0,gradeHostCargo15,0,12⟩ 12 1
                          (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo5,0,12⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                            (R_add s true _ _ ⟨0,gradeHostCargo5,0,11⟩ 11 1
                              (R_mul s true _ _ ⟨0,gradeHostCargo4,0,1⟩ ⟨0,1000000,0,11⟩
                                (R_trans true _ _ _ ((fast_bundle s w).len_le) (R_of_eq true _ _ (v_B s gradeHostCargo4)))
                                (R_add s true _ _ ⟨0,1000000,0,10⟩ 10 1
                                  (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 9
                                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))
                                    (R_add s true _ _ ⟨0,1000000,0,8⟩ 8 1
                                      (R_add s true _ _ ⟨0,1000000,0,7⟩ 7 1
                                        (R_add s true _ _ ⟨0,1000000,0,6⟩ 6 1
                                          (R_mul s true _ _ ⟨0,1000000,0,2⟩ ⟨0,0,0,3⟩
                                            (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                                              (R_trans true _ _ _
                                                (R_mul s true _ _ ⟨0,0,0,gradeHostCargo11⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostCargo11)) (R_of_eq true _ _ (v_T s)))
                                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostCargo11⟩ ⟨0,1000000,0,1⟩ rfl))))
                                            (R_add s true _ _ ⟨0,0,0,1⟩ 1 2 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 2))))
                                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ rfl)))))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo5,0,1⟩ rfl)))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo15,0,1⟩ rfl))))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo16,0,1⟩ rfl))))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradeHostCargo16,0,28⟩ ⟨0,gradeHostCargo19,0,1⟩ rfl)))
                (R_mul s true _ _ ⟨0,gradeHostCargo11,0,1⟩ ⟨0,gradeHostCargo10,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostCargo11))
                  (R_add s true _ _ ⟨0,gradeHostCargo10,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostCargo10))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo10,0,1⟩ rfl))))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo19,0,1⟩ rfl)))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostCargo19,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostCargo19,0,6⟩) (BoundCore.v s ⟨0,gradeHostCargo21,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostCargo19,0,6⟩ ⟨0,gradeHostCargo21,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostCargo21)))))

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end TensorSourceDiagonalHostCargo
