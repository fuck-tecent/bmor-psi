import Conjectures.Erdos.P886.Part029

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- From the 4.36.0 mathematical port, Part095HostCargo.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo
section

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition (fit) asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec
variable (s : Scale)

/-  Bit length for amounts and labels. -/
def span := s.B (((10^200)^3*10^10))

/-  Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-  Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-  Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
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

/-  Our global condition on a collection of letter blocks. -/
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

theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]

theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-  New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-  The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-  Correct accumulator value on a sorted array. -/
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

set_option maxRecDepth 5000 in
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

set_option maxRecDepth 5000 in
private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

set_option maxRecDepth 5000 in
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

/-! ## Certificate -/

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

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (((10^200)^3*10^11))) :=
  (fast_bool.prod (fast_label s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (1 + span s) 1 ⟨0,(((10^200)^3*10^10)),0,2⟩ 2 1 (BoundCore.R_add
      s true 1 (span s) ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩
      (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^10))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
      s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,3⟩ ⟨0,(((10^200)^3*10^11)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^11))) (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^11)))))))

theorem fast_addr : (addrCodec s).Fast w (s.B (((10^200)^3*10^12))) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.B (((10^200)^3*10^11)) + (3 * ((2 + 3) * 3 + s.L)
        + 5))) 5 ⟨0,(((10^200)^3*10^11)),0,6⟩ 6 1 (by
          exact BoundCore.R_mul s true 3 (s.B (((10^200)^3*10^11)) + (3 * ((2 + 3) * 3 + s.L) + 5)) ⟨0,0,0,3⟩
            ⟨0,(((10^200)^3*10^11)),0,2⟩ (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit
            s 3)) (BoundCore.R_add s true (s.B (((10^200)^3*10^11))) (3 * ((2 + 3) * 3 + s.L) + 5) ⟨0,(((10^200)^3*10^11)),0,1⟩
            1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^11))) (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^11)))) (BoundCore.R_trans true (3 * ((2 + 3) * 3 + s.L) +
            5) (BoundCore.v s ⟨0,1000000,0,7⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩) (BoundCore.R_add
            s true (3 * ((2 + 3) * 3 + s.L)) 5 ⟨0,1000000,0,6⟩ 6 1 (by
              exact BoundCore.R_mul s true 3 ((2 + 3) * 3 + s.L) ⟨0,0,0,3⟩ ⟨0,1000000,0,2⟩ (BoundCore.R_of_eq
                true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add s true ((2 +
                3) * 3) s.L ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_trans true ((2 + 3) * 3) (BoundCore.v s ⟨0,0,0,15⟩)
                (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                  exact BoundCore.R_mul s true (2 + 3) 3 ⟨0,0,0,5⟩ ⟨0,0,0,3⟩ (BoundCore.R_add s true 2
                    3 ⟨0,0,0,2⟩ 2 3 (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                    s 2)) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)))
                    (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3))) (Nat.le_of_lt
                (BoundCore.lt_of_dom s ⟨0,0,0,15⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
                true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)))) (BoundCore.R_trans
            true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 5
            (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩
            ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,7⟩
            ⟨0,(((10^200)^3*10^11)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 5 (BoundCore.v
        s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩) (BoundCore.R_of_eq true 5 (BoundCore.v
        s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩ ⟨0,(((10^200)^3*10^11)),0,1⟩
        (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^11)),0,7⟩
        ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^12)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^12)))))))

theorem fast_amt : (amtCodec s).Fast w (s.B (((10^200)^3*10^12))) :=
  (fast_signed (span s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (7 * span s) 37 ⟨0,(((10^200)^3*10^10)),0,7⟩ 7 1 (by
        exact BoundCore.R_mul s true 7 (span s) ⟨0,0,0,7⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.R_of_eq
          true 7 (BoundCore.v s ⟨0,0,0,7⟩) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (BoundCore.R_trans
      true 37 (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
      true 37 (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s
      ⟨0,0,0,37⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^10)),0,8⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^12)))))))

theorem fast_letter : (letterCodec s).Fast w (s.B (((10^200)^3*10^13))) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^3*10^12)) + s.B (((10^200)^3*10^12))) 1 ⟨0,(((10^200)^3*10^12)),0,2⟩
      2 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^12))) (s.B (((10^200)^3*10^12))) ⟨0,(((10^200)^3*10^12)),0,1⟩
      1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^12)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v
      s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_trans true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^12)),0,3⟩ ⟨0,(((10^200)^3*10^13)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^13)))))))

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (((10^200)^3*10^13))) :=
  (fast_signed (accBits s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (7 * accBits s) 37 ⟨0,(((10^200)^3*10^10)),0,14⟩ 14 1 (by
        exact BoundCore.R_mul s true 7 (accBits s) ⟨0,0,0,7⟩ ⟨0,(((10^200)^3*10^10)),0,2⟩ (BoundCore.R_of_eq
          true 7 (BoundCore.v s ⟨0,0,0,7⟩) (BoundCore.v_lit s 7)) (BoundCore.R_add s true (b s) (span
          s) ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s ⟨0,1000000,0,2⟩)
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_add s true s.L (ch s) ⟨0,1000000,0,1⟩
          1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))
          (BoundCore.R_trans true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (by
            exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
              ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
              (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
              (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
          ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩
          ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))) (BoundCore.R_trans
      true 37 (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
      true 37 (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s
      ⟨0,0,0,37⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^10)),0,15⟩ ⟨0,(((10^200)^3*10^13)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^13)))))))

theorem fast_bundle : (bundleCodec s).Fast w (s.B (((10^200)^3*10^14))) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^3*10^13)) + s.B (((10^200)^3*10^13))) 1 ⟨0,(((10^200)^3*10^13)),0,2⟩
      2 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^13))) (s.B (((10^200)^3*10^13))) ⟨0,(((10^200)^3*10^13)),0,1⟩
      1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^13)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^13))) (BoundCore.v
      s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^13))))) (BoundCore.R_trans true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^3*10^13)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^13)),0,3⟩ ⟨0,(((10^200)^3*10^14)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^3*10^14))) (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^14)))))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact (Nat.le_trans (BoundCore.R_add s true (((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^13))
          + 1) + 1) + (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^13)) + 1) + ((shiftNet s).depth +
          1) * (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^14)) + 1) + 1) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,12⟩ 12 1 (BoundCore.R_add s true (((sortNet s).depth + 1) * (s.B
          (peak - gap / 20) * (s.B (((10^200)^3*10^13)) + 1) + 1)) (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^13))
          + 1) + ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^14)) + 1) +
          1) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ 1 11 (BoundCore.R_trans true (((sortNet s).depth + 1) * (s.B
          (peak - gap / 20) * (s.B (((10^200)^3*10^13)) + 1) + 1)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^13) + 2*10^6),0,15⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩) (by
            exact BoundCore.R_mul s true ((sortNet s).depth + 1) (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^13))
              + 1) + 1) ⟨0,2000000,0,5⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^13)),0,3⟩ (BoundCore.R_add s true (sortNet s).depth 1 ⟨0,2000000,0,4⟩ 4
              1 (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v s ⟨0,2000000,0,4⟩) (sort_depth
              s) (by
                exact BoundCore.R_pow s true (b s) 2 ⟨0,1000000,0,2⟩ (BoundCore.R_add s true s.L (ch s)
                  ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
                  (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                  (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                    exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                      ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                      (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                      (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
                  (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                  ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v s ⟨0,2000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^13)) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^13)),0,2⟩ 2 1 (by
                exact BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B (((10^200)^3*10^13)) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
                  ⟨0,(((10^200)^3*10^13)),0,2⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
                  s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
                  (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                  (BoundCore.R_add s true (s.B (((10^200)^3*10^13))) 1 ⟨0,(((10^200)^3*10^13)),0,1⟩ 1
                  1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩)
                  (BoundCore.v_B s (((10^200)^3*10^13)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                  (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
                  s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^13)),0,1⟩
                  (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
              s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^13)),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^13) + 2*10^6),0,15⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.B (peak
          - gap / 20) * (s.B (((10^200)^3*10^13)) + 1) + ((shiftNet s).depth + 1) * (s.B (peak - gap /
          20) * (s.B (((10^200)^3*10^14)) + 1) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,10⟩ 10 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B
          (((10^200)^3*10^13)) + 1)) (((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^14))
          + 1) + 1)) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ 1 9 (BoundCore.R_trans true (s.B (peak - gap / 20) * (s.B
          (((10^200)^3*10^13)) + 1)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^13)),0,2⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩) (by
            exact BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B (((10^200)^3*10^13)) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
              ⟨0,(((10^200)^3*10^13)),0,2⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
              s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
              (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
              (BoundCore.R_add s true (s.B (((10^200)^3*10^13))) 1 ⟨0,(((10^200)^3*10^13)),0,1⟩ 1 1 (BoundCore.R_of_eq
              true (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B
              s (((10^200)^3*10^13)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
              s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^13)),0,1⟩ (by decide +kernel))))))
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^13)),0,2⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.R_mul s true ((shiftNet s).depth + 1) (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^14))
              + 1) + 1) ⟨0,1000000,0,3⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^14)),0,3⟩ (BoundCore.R_add s true (shiftNet s).depth 1 ⟨0,1000000,0,2⟩
              2 1 (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v s ⟨0,1000000,0,2⟩) (sh_depth
              s) (BoundCore.R_add s true s.L (ch s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000)
              (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s)
              (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
              (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                  ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                  (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                  (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
              (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
              ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B (((10^200)^3*10^14)) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^14)),0,2⟩ 2 1 (by
                exact BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B (((10^200)^3*10^14)) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
                  ⟨0,(((10^200)^3*10^14)),0,2⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
                  s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
                  (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                  (BoundCore.R_add s true (s.B (((10^200)^3*10^14))) 1 ⟨0,(((10^200)^3*10^14)),0,1⟩ 1
                  1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^14))) (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩)
                  (BoundCore.v_B s (((10^200)^3*10^14)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                  (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
                  s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^14)),0,1⟩
                  (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
              s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^14)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
              + ((10^200)^3*10^14)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
          + ((10^200)^3*10^14) + 10^6),0,13⟩ ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (peak - gap / 30)) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))))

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
    Test w S (s.B (((10^200)^3*10^15))) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (((addrCodec s).len + 3) * (1 + 1 + 3) + ((addrCodec s).len
        * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1)) 1 ⟨0,(((10^200)^3*10^12)),0,26⟩
        26 1 (BoundCore.R_add s true (((addrCodec s).len + 3) * (1 + 1 + 3)) ((addrCodec s).len * (1 +
        1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) ⟨0,(((10^200)^3*10^12)),0,10⟩ 10 16 (by
          exact BoundCore.R_mul s true ((addrCodec s).len + 3) (1 + 1 + 3) ⟨0,(((10^200)^3*10^12)),0,2⟩
            ⟨0,0,0,5⟩ (BoundCore.R_add s true (addrCodec s).len 3 ⟨0,(((10^200)^3*10^12)),0,1⟩ 1 1 (BoundCore.R_trans
            true (addrCodec s).len (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
            (by decide +kernel))))) (BoundCore.R_add s true (1 + 1) 3 ⟨0,0,0,2⟩ 2 3 (BoundCore.R_add s
            true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq
            true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)))) (BoundCore.R_add s true ((addrCodec
        s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1)) 1 ⟨0,(((10^200)^3*10^12)),0,15⟩
        15 1 (BoundCore.R_add s true ((addrCodec s).len * (1 + 1 + 2)) (((amtCodec s).len + 3) * (1 +
        1 + 3) + 1) ⟨0,(((10^200)^3*10^12)),0,4⟩ 4 11 (by
          exact BoundCore.R_mul s true (addrCodec s).len (1 + 1 + 2) ⟨0,(((10^200)^3*10^12)),0,1⟩ ⟨0,0,0,4⟩
            (BoundCore.R_trans true (addrCodec s).len (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_add s true (1 + 1) 2 ⟨0,0,0,2⟩ 2 2 (BoundCore.R_add
            s true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq
            true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_add s true (((amtCodec
        s).len + 3) * (1 + 1 + 3)) 1 ⟨0,(((10^200)^3*10^12)),0,10⟩ 10 1 (by
          exact BoundCore.R_mul s true ((amtCodec s).len + 3) (1 + 1 + 3) ⟨0,(((10^200)^3*10^12)),0,2⟩
            ⟨0,0,0,5⟩ (BoundCore.R_add s true (amtCodec s).len 3 ⟨0,(((10^200)^3*10^12)),0,1⟩ 1 1 (BoundCore.R_trans
            true (amtCodec s).len (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (fast_amt s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
            (by decide +kernel))))) (BoundCore.R_add s true (1 + 1) 3 ⟨0,0,0,2⟩ 2 3 (BoundCore.R_add s
            true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq
            true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
        (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
        (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^12)),0,27⟩
        ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^15)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^15)))))))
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
    Test w S (s.B (((10^200)^3*10^20))) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (((10^200)^3*10^15))) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact (Nat.le_trans (BoundCore.R_add s true ((s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2)
        + 1)) 1 ⟨0,(((10^200)^3*10^12)),0,6⟩ 6 1 (BoundCore.R_add s true ((s.L + ch s) * (1 + 2)) ((addrCodec
        s).len * (1 + 1 + 2) + 1) ⟨0,(((10^200)^3*10^12)),0,1⟩ 1 5 (BoundCore.R_trans true ((s.L + ch
        s) * (1 + 2)) (BoundCore.v s ⟨0,1000000,0,6⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (by
          exact BoundCore.R_mul s true (s.L + ch s) (1 + 2) ⟨0,1000000,0,2⟩ ⟨0,0,0,3⟩ (BoundCore.R_add
            s true s.L (ch s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s
            ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s
            ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
            (BoundCore.v s ⟨0,1000000,0,1⟩) (by
              exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
            (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
            ⟨0,1000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true 1 2 ⟨0,0,0,1⟩ 1 2 (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,6⟩
        ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true ((addrCodec s).len
        * (1 + 1 + 2)) 1 ⟨0,(((10^200)^3*10^12)),0,4⟩ 4 1 (by
          exact BoundCore.R_mul s true (addrCodec s).len (1 + 1 + 2) ⟨0,(((10^200)^3*10^12)),0,1⟩ ⟨0,0,0,4⟩
            (BoundCore.R_trans true (addrCodec s).len (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_add s true (1 + 1) 2 ⟨0,0,0,2⟩ 2 2 (BoundCore.R_add
            s true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq
            true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
        (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^3*10^12)),0,7⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B s
        (((10^200)^3*10^15)))))))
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
  exact (he.and (hc.imp hl)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 +
      (s.B (((10^200)^3*10^15)) + 0 + 1 + 1) + 2) + 2) + (s.B (((10^200)^3*10^15)) + ((accBits s + 3)
      * (1 + (1 + 1) + 3) + 1) + 1)) 1 ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,89⟩ 89 1 (BoundCore.R_add
      s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (((10^200)^3*10^15)) + 0 +
      1 + 1) + 2) + 2)) (s.B (((10^200)^3*10^15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) ⟨0,(((10^200)^3*10^15)
      + 2*((10^200)^3*10^10)),0,88⟩ 88 1 (by
        exact BoundCore.R_mul s true ((accBits s).succ + 2) (1 + (accBits s + 1 + 2) * (1 + (s.B (((10^200)^3*10^15))
          + 0 + 1 + 1) + 2) + 2) ⟨0,(((10^200)^3*10^10)),0,4⟩ ⟨0,(((10^200)^3*10^15) + ((10^200)^3*10^10)),0,22⟩
          (BoundCore.R_add s true (accBits s).succ 2 ⟨0,(((10^200)^3*10^10)),0,3⟩ 3 1 (BoundCore.R_add
          s true (accBits s) 1 ⟨0,(((10^200)^3*10^10)),0,2⟩ 2 1 (BoundCore.R_add s true (b s) (span s)
          ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s ⟨0,1000000,0,2⟩)
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_add s true s.L (ch s) ⟨0,1000000,0,1⟩
          1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))
          (BoundCore.R_trans true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (by
            exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
              ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
              (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
              (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
          ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩
          ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩
          (by decide +kernel))))) (BoundCore.R_add s true (1 + (accBits s + 1 + 2) * (1 + (s.B (((10^200)^3*10^15))
          + 0 + 1 + 1) + 2)) 2 ⟨0,(((10^200)^3*10^15) + ((10^200)^3*10^10)),0,21⟩ 21 1 (BoundCore.R_add
          s true 1 ((accBits s + 1 + 2) * (1 + (s.B (((10^200)^3*10^15)) + 0 + 1 + 1) + 2)) ⟨0,(((10^200)^3*10^15)
          + ((10^200)^3*10^10)),0,1⟩ 1 20 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
          s ⟨0,(((10^200)^3*10^15) + ((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)
          + ((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.R_mul s true (accBits s + 1 + 2) (1 + (s.B (((10^200)^3*10^15)) + 0 + 1 +
              1) + 2) ⟨0,(((10^200)^3*10^10)),0,4⟩ ⟨0,(((10^200)^3*10^15)),0,5⟩ (BoundCore.R_add s true
              (accBits s + 1) 2 ⟨0,(((10^200)^3*10^10)),0,3⟩ 3 1 (BoundCore.R_add s true (accBits s) 1
              ⟨0,(((10^200)^3*10^10)),0,2⟩ 2 1 (BoundCore.R_add s true (b s) (span s) ⟨0,(((10^200)^3*10^10)),0,1⟩
              1 1 (BoundCore.R_trans true (b s) (BoundCore.v s ⟨0,1000000,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
              (BoundCore.R_add s true s.L (ch s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000)
              (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s)
              (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
              (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                  ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                  (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                  (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
              (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
              ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩
              ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
              (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (BoundCore.R_trans
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true
              2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
              true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true
              (1 + (s.B (((10^200)^3*10^15)) + 0 + 1 + 1)) 2 ⟨0,(((10^200)^3*10^15)),0,4⟩ 4 1 (BoundCore.R_add
              s true 1 (s.B (((10^200)^3*10^15)) + 0 + 1 + 1) ⟨0,(((10^200)^3*10^15)),0,1⟩ 1 3 (BoundCore.R_trans
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true
              (s.B (((10^200)^3*10^15)) + 0 + 1) 1 ⟨0,(((10^200)^3*10^15)),0,2⟩ 2 1 (BoundCore.R_add s
              true (s.B (((10^200)^3*10^15)) + 0) 1 ⟨0,(((10^200)^3*10^15)),0,1⟩ 1 1 (BoundCore.R_add
              s true (s.B (((10^200)^3*10^15))) 0 ⟨0,(((10^200)^3*10^15)),0,1⟩ 1 0 (BoundCore.R_of_eq
              true (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B
              s (((10^200)^3*10^15)))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v
              s ⟨0,(((10^200)^3*10^15)),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
              s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^15)),0,0⟩))) (BoundCore.R_trans
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true
              1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true
              2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
              true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true
          2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15) + ((10^200)^3*10^10)),0,1⟩)
          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^15) + ((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
      true (s.B (((10^200)^3*10^15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,3⟩)
      (BoundCore.v s ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,1⟩) (BoundCore.R_add s true (s.B
      (((10^200)^3*10^15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1)) 1 ⟨0,(((10^200)^3*10^15)),0,2⟩
      2 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^15))) ((accBits s + 3) * (1 + (1 + 1) + 3) + 1)
      ⟨0,(((10^200)^3*10^15)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^15))) (BoundCore.v
      s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^15)))) (BoundCore.R_trans true
      ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,19⟩) (BoundCore.v
      s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_add s true ((accBits s + 3) * (1 + (1 + 1) + 3)) 1
      ⟨0,(((10^200)^3*10^10)),0,18⟩ 18 1 (by
        exact BoundCore.R_mul s true (accBits s + 3) (1 + (1 + 1) + 3) ⟨0,(((10^200)^3*10^10)),0,3⟩ ⟨0,0,0,6⟩
          (BoundCore.R_add s true (accBits s) 3 ⟨0,(((10^200)^3*10^10)),0,2⟩ 2 1 (BoundCore.R_add s true
          (b s) (span s) ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s
          ⟨0,1000000,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_add s true s.L (ch
          s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
          (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (by
            exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
              ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
              (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
              (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
          ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩
          ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (BoundCore.R_trans
          true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq
          true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (1 +
          (1 + 1)) 3 ⟨0,0,0,3⟩ 3 3 (BoundCore.R_add s true 1 (1 + 1) ⟨0,0,0,1⟩ 1 2 (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_add s true 1 1 ⟨0,0,0,1⟩
          1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 3 (BoundCore.v
          s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
      s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))))
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,19⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩
      (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
      (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^15)),0,3⟩ ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,1⟩)
      (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^15) + 2*((10^200)^3*10^10)),0,90⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^20)))))))

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (((10^200)^5*10^20))) (fun a => Check (p a) (x a) (v a)) := by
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
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2)
        + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (((10^200)^3*10^15))
        + 3) + 2) + 1) + 1) + 1 + (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet
        s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 +
        1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20) * (s.B (((10^200)^3*10^20)) + 1) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,5⟩ 5 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec
        s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len
        * (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) + 1) + 1) (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len
        * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20) * (s.B
        (((10^200)^3*10^20)) + 1) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ 1 4 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((letterCodec
        s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len
        * (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) + 1) + 1) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,30⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len
        * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 +
        (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,29⟩ 29 1 (BoundCore.R_add s true (s.B (peak - gap / 20) *
        ((letterCodec s).len * (1 + 1 + 2) + 1)) ((sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec
        s).len * (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) + 1)) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,1⟩ 1 28 (BoundCore.R_trans true (s.B (peak - gap / 20) *
        ((letterCodec s).len * (1 + 1 + 2) + 1)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^13)),0,5⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,1⟩) (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 20)) ((letterCodec s).len * (1 + 1 + 2) + 1)
            ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
            ⟨0,(((10^200)^3*10^13)),0,5⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
            s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
            (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
            (BoundCore.R_add s true ((letterCodec s).len * (1 + 1 + 2)) 1 ⟨0,(((10^200)^3*10^13)),0,4⟩
            4 1 (by
              exact BoundCore.R_mul s true (letterCodec s).len (1 + 1 + 2) ⟨0,(((10^200)^3*10^13)),0,1⟩
                ⟨0,0,0,4⟩ (BoundCore.R_trans true (letterCodec s).len (s.B (((10^200)^3*10^13))) (BoundCore.v
                s ⟨0,(((10^200)^3*10^13)),0,1⟩) (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B
                (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^13)))))
                (BoundCore.R_add s true (1 + 1) 2 ⟨0,0,0,2⟩ 2 2 (BoundCore.R_add s true 1 1 ⟨0,0,0,1⟩
                1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v
                s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^13)),0,1⟩
            (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^13)),0,5⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (sortNet s).depth (s.B (peak - gap / 20) * ((letterCodec s).len
            * (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) + 1) ⟨0,2000000,0,4⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + 101*((10^200)^3*10^13)),0,7⟩ (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v
            s ⟨0,2000000,0,4⟩) (sort_depth s) (by
              exact BoundCore.R_pow s true (b s) 2 ⟨0,1000000,0,2⟩ (BoundCore.R_add s true s.L (ch s)
                ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
                (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                  exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                    ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                    (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                    (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
                (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (BoundCore.R_add s true (s.B (peak - gap / 20)
            * ((letterCodec s).len * (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3) + 2) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + 101*((10^200)^3*10^13)),0,6⟩ 6 1 (by
              exact BoundCore.R_mul s true (s.B (peak - gap / 20)) ((letterCodec s).len * (1 + (4 * 1
                + s.B (((10^200)^3*10^15)) + 3) + 2) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
                ⟨0,(101*((10^200)^3*10^13)),0,6⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
                s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
                (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                (BoundCore.R_add s true ((letterCodec s).len * (1 + (4 * 1 + s.B (((10^200)^3*10^15))
                + 3) + 2)) 1 ⟨0,(101*((10^200)^3*10^13)),0,5⟩ 5 1 (by
                  exact BoundCore.R_mul s true (letterCodec s).len (1 + (4 * 1 + s.B (((10^200)^3*10^15))
                    + 3) + 2) ⟨0,(((10^200)^3*10^13)),0,1⟩ ⟨0,(((10^200)^3*10^15)),0,5⟩ (BoundCore.R_trans
                    true (letterCodec s).len (s.B (((10^200)^3*10^13))) (BoundCore.v s ⟨0,(((10^200)^3*10^13)),0,1⟩)
                    (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^13))) (BoundCore.v
                    s ⟨0,(((10^200)^3*10^13)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^13))))) (BoundCore.R_add
                    s true (1 + (4 * 1 + s.B (((10^200)^3*10^15)) + 3)) 2 ⟨0,(((10^200)^3*10^15)),0,4⟩
                    4 1 (BoundCore.R_add s true 1 (4 * 1 + s.B (((10^200)^3*10^15)) + 3) ⟨0,(((10^200)^3*10^15)),0,1⟩
                    1 3 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
                    (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
                    (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))))
                    (BoundCore.R_add s true (4 * 1 + s.B (((10^200)^3*10^15))) 3 ⟨0,(((10^200)^3*10^15)),0,2⟩
                    2 1 (BoundCore.R_add s true (4 * 1) (s.B (((10^200)^3*10^15))) ⟨0,(((10^200)^3*10^15)),0,1⟩
                    1 1 (BoundCore.R_trans true (4 * 1) (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
                    (by
                      exact BoundCore.R_mul s true 4 1 ⟨0,0,0,4⟩ ⟨0,0,0,1⟩ (BoundCore.R_of_eq true 4 (BoundCore.v
                        s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                        (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩
                    (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^15))) (BoundCore.v
                    s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^15))))) (BoundCore.R_trans
                    true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
                    true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                    true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_of_eq
                    true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(101*((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,1⟩ ⟨0,(101*((10^200)^3*10^13)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + 101*((10^200)^3*10^13)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + 101*((10^200)^3*10^13)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + 101*((10^200)^3*10^13) + 2*10^6),0,30⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.B (peak - gap / 20)
        * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20)
        * (s.B (((10^200)^3*10^20)) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,3⟩ 3 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len
        * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) (s.B (peak - gap / 20) * (s.B
        (((10^200)^3*10^20)) + 1)) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ 1 2 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len
        * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,28⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len
        * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 +
        ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,27⟩ 27 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + 1 + 2) + 1)) ((shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len
        * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,1⟩ 1 26 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((bundleCodec
        s).len * (1 + 1 + 2) + 1)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14)),0,5⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,1⟩) (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 20)) ((bundleCodec s).len * (1 + 1 + 2) + 1)
            ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
            ⟨0,(((10^200)^3*10^14)),0,5⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
            s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
            (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
            (BoundCore.R_add s true ((bundleCodec s).len * (1 + 1 + 2)) 1 ⟨0,(((10^200)^3*10^14)),0,4⟩
            4 1 (by
              exact BoundCore.R_mul s true (bundleCodec s).len (1 + 1 + 2) ⟨0,(((10^200)^3*10^14)),0,1⟩
                ⟨0,0,0,4⟩ (BoundCore.R_trans true (bundleCodec s).len (s.B (((10^200)^3*10^14))) (BoundCore.v
                s ⟨0,(((10^200)^3*10^14)),0,1⟩) (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B
                (((10^200)^3*10^14))) (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^14)))))
                (BoundCore.R_add s true (1 + 1) 2 ⟨0,0,0,2⟩ 2 2 (BoundCore.R_add s true 1 1 ⟨0,0,0,1⟩
                1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v
                s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^14)),0,1⟩
            (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14)),0,5⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (shiftNet s).depth (s.B (peak - gap / 20) * ((bundleCodec s).len
            * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) ⟨0,1000000,0,2⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + ((10^200)^3*10^14) + 10^6),0,13⟩ (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v
            s ⟨0,1000000,0,2⟩) (sh_depth s) (BoundCore.R_add s true s.L (ch s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans
            true (ch s) (BoundCore.v s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
            (BoundCore.v s ⟨0,1000000,0,1⟩) (by
              exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
            (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
            ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (BoundCore.R_add s true (s.B (peak - gap / 20) *
            ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1)) 1 ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + ((10^200)^3*10^14) + 10^6),0,12⟩ 12 1 (by
              exact BoundCore.R_mul s true (s.B (peak - gap / 20)) ((bundleCodec s).len * (1 + ((s.L +
                ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
                ⟨0,(((10^200)^3*10^14) + 10^6),0,12⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
                s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
                (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                (BoundCore.R_add s true ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 +
                1) + 2)) 1 ⟨0,(((10^200)^3*10^14) + 10^6),0,11⟩ 11 1 (by
                  exact BoundCore.R_mul s true (bundleCodec s).len (1 + ((s.L + ch s) * (1 + 2) + 1 +
                    1 + 1) + 2) ⟨0,(((10^200)^3*10^14)),0,1⟩ ⟨0,1000000,0,11⟩ (BoundCore.R_trans true
                    (bundleCodec s).len (s.B (((10^200)^3*10^14))) (BoundCore.v s ⟨0,(((10^200)^3*10^14)),0,1⟩)
                    (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^14))) (BoundCore.v
                    s ⟨0,(((10^200)^3*10^14)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^14))))) (BoundCore.R_add
                    s true (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1)) 2 ⟨0,1000000,0,10⟩ 10 1 (BoundCore.R_add
                    s true 1 ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) ⟨0,1000000,0,1⟩ 1 9 (BoundCore.R_trans
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true ((s.L +
                    ch s) * (1 + 2) + 1 + 1) 1 ⟨0,1000000,0,8⟩ 8 1 (BoundCore.R_add s true ((s.L + ch
                    s) * (1 + 2) + 1) 1 ⟨0,1000000,0,7⟩ 7 1 (BoundCore.R_add s true ((s.L + ch s) * (1
                    + 2)) 1 ⟨0,1000000,0,6⟩ 6 1 (by
                      exact BoundCore.R_mul s true (s.L + ch s) (1 + 2) ⟨0,1000000,0,2⟩ ⟨0,0,0,3⟩ (BoundCore.R_add
                        s true s.L (ch s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v
                        s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v
                        s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                        (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                          exact BoundCore.R_mul s true (peak - gap / 20) s.T ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                            ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s ⟨0,0,0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩)
                            (BoundCore.v_lit s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
                            (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s)))
                        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,1,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))⟩
                        ⟨0,1000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true 1 2 ⟨0,0,0,1⟩
                        1 2 (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))
                        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v
                    s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
                    s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
                    ⟨0,1000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                    (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                    (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩
                    (by decide +kernel)))))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
                    s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                    s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))
                (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^14)
                + 10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))
                (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel))))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + ((10^200)^3*10^14) + 10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
            + ((10^200)^3*10^14) + 10^6),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^14) + 2*10^6),0,28⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B (((10^200)^3*10^20)) + 1) ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
            ⟨0,(((10^200)^3*10^20)),0,2⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v
            s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
            (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))
            (BoundCore.R_add s true (s.B (((10^200)^3*10^20))) 1 ⟨0,(((10^200)^3*10^20)),0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B
            s (((10^200)^3*10^20)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
            s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)
        + ((10^200)^3*10^20)),0,6⟩ ⟨0,(((10^200)^5*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^5*10^20))) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩) (BoundCore.v_B s
        (((10^200)^5*10^20)))))))

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end
end

-- From the 4.36.0 mathematical port, Part024DSLLift.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
section

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {σ α β : Type} {w k : ℕ}

/-! ## Testing images -/

namespace Codec

variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}

theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩

/-  Decoding only needs to be correct on image points. -/
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q (fun x => x)) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩

lemma Easy.injective (h : c.Easy w (d.ofFn f) q (fun x => x)) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])

/-  The forward map need not land in a fast codec (the input promised a valid target
point). The backward task asks to recover the source given the signals `d.ofFn f`. -/
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q (fun x => x)) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩

theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q (fun x => x)) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])

theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q (fun x => x)) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _

/-! ### Wiring into a larger word -/

variable {I : Type}

/-  Zero-padded wiring. -/
def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..

theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj

theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

variable [Finite I]
variable {S : Signals σ} {x : σ → α}

theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)

theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)

end Codec

/-! ## Pairwise projections -/

/- 
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/
def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j

lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩

namespace JointPairs

/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

variable {S D : Signals σ} {q : ℕ}

abbrev Script (k q : ℕ) := Fin k → Fin q → Bool

private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y

/-  Augment the input columns (bits, viewed as repeated words) with helper columns. -/
def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y

theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx

/-! ### Short-address challenges -/

section

open Codec

abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _

def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))

theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]

def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)

private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm

private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))

private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]

variable {c : Codec σ} {n : ℕ}

/-  The tests: one short-address request per pair of columns. -/
def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)

theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _

theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩

end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end
end

