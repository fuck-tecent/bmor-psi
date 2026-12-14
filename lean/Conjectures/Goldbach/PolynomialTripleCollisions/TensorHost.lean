import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCargo
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorDisk
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorScript
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean
section TensorSourceDiagonalHostPacket
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeHostPacket0 : ℕ := (((10^60)^10))
private def gradeHostPacket1 : ℕ := (((10^61)^10))
private def gradeHostPacket2 : ℕ := (((10^61)^10 * 10^1))
private def gradeHostPacket3 : ℕ := (((10^61)^10 * 10^2))
private def gradeHostPacket4 : ℕ := (((10^61)^10 * 10^2) + (((10^60)^10)))
private def gradeHostPacket5 : ℕ := (((10^61)^10 * 10^5))
private def gradeHostPacket6 : ℕ := (((10^62)^10))
private def gradeHostPacket7 : ℕ := (((10^70)^10))
private def gradeHostPacket8 : ℕ := (((10^70)^10) + 30000)
private def gradeHostPacket9 : ℕ := (2*((10^70)^10))
private def gradeHostPacket10 : ℕ := (((10^71)^10))
private def gradeHostPacket11 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9))
private def gradeHostPacket12 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + 1)
private def gradeHostPacket13 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (((10^71)^10)))
private def gradeHostPacket14 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (((10^71)^10) + 1))
private def gradeHostPacket15 : ℕ := (((10^100)^10) - 2*((((10^89)^10 * 10^9) - 1)/3))
private def gradeHostPacket16 : ℕ := ((10^102 - 5)*((10^89)^10 * 10^8))
private def gradeHostPacket17 : ℕ := (((10^102)^10))

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

abbrev arity := s.B (((10^60)^10))
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

abbrev testBudget := s.B (((10^70)^10))

abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom
instance : LinearOrder (Packet s) := (packetCodec s).order

theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (((10^61)^10 * 10^5))) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket4,0,10⟩) _
              (R_add s true _ _ ⟨0,gradeHostPacket4,0,9⟩ 9 1
                (R_add s true _ _ ⟨0,gradeHostPacket4,0,1⟩ 1 8
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostPacket1))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostPacket1,0,1⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl)))
                  (R_add s true _ _ ⟨0,gradeHostPacket4,0,7⟩ 7 1
                    (R_add s true _ _ ⟨0,gradeHostPacket4,0,1⟩ 1 6
                      (R_trans true _ _ _
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 37
                          (R_mul s true _ _ ⟨0,0,0,7⟩ ⟨0,0,0,0⟩ (R_of_eq true _ _ (v_lit s 7)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 37)))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,37⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl)))
                      (R_add s true _ _ ⟨0,gradeHostPacket4,0,5⟩ 5 1
                        (R_add s true _ _ ⟨0,gradeHostPacket4,0,1⟩ 1 4
                          (R_trans true _ _ _
                            (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradeHostPacket3,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                              (R_add s true _ _ ⟨0,gradeHostPacket3,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostPacket3))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket3,0,1⟩ rfl)))))
                            (Nat.le_of_lt
                              (lt_of_dom s ⟨0,gradeHostPacket3,0,6⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl)))
                          (R_mul s true _ _ ⟨0,gradeHostPacket0,0,1⟩ ⟨0,gradeHostPacket3,0,4⟩ (R_of_eq true _ _ (v_B s gradeHostPacket0))
                            (R_add s true _ _ ⟨0,gradeHostPacket3,0,3⟩ 3 1
                              (R_add s true _ _ ⟨0,gradeHostPacket3,0,2⟩ 2 1
                                (R_add s true _ _ ⟨0,gradeHostPacket3,0,1⟩ 1 1
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostPacket2))
                                    (Nat.le_of_lt
                                      (lt_of_dom s ⟨0,gradeHostPacket2,0,1⟩ ⟨0,gradeHostPacket3,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostPacket3)))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket3,0,1⟩ rfl))))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket3,0,1⟩ rfl))))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl)))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket4,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket4,0,10⟩) (BoundCore.v s ⟨0,gradeHostPacket5,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostPacket4,0,10⟩ ⟨0,gradeHostPacket5,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket5)))))

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (((10^71)^10))) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket8,0,4⟩) _
              (R_add s true _ _ ⟨0,gradeHostPacket8,0,3⟩ 3 1
                (R_add s true _ _ ⟨0,gradeHostPacket8,0,1⟩ 1 2
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostPacket5))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostPacket5,0,1⟩ ⟨0,gradeHostPacket8,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,gradeHostPacket7,0,1⟩ ⟨0,30000,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostPacket7))
                    (R_add s true _ _ ⟨0,30000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 30000))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,30000,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket8,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket8,0,4⟩) (BoundCore.v s ⟨0,gradeHostPacket10,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostPacket8,0,4⟩ ⟨0,gradeHostPacket10,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket10)))))

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (((10^62)^10))) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket5,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostPacket5,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostPacket5,0,1⟩ 1 1
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,1000000000,0,3⟩ 3 1
                      (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000000,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_B s 1000000000)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ rfl))))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,4⟩ ⟨0,gradeHostPacket5,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostPacket5)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket5,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket5,0,3⟩) (BoundCore.v s ⟨0,gradeHostPacket6,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostPacket5,0,3⟩ ⟨0,gradeHostPacket6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket6)))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

theorem requests_le : requests s ≤ s.B (((10^71)^10)) := by
  rw [requests, JointPairs.count_eq]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket9,0,4⟩) _
      (R_pow s true _ 2 ⟨0,gradeHostPacket7,0,2⟩
        (R_add s true _ _ ⟨0,gradeHostPacket7,0,1⟩ 1 1
          (R_trans true _ _ _
            (R_trans true _ _ _ ((fast_data s 0).len_le) (R_of_eq true _ _ (v_B s gradeHostPacket6)))
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostPacket6,0,1⟩ ⟨0,gradeHostPacket7,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostPacket7))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket9,0,4⟩) (BoundCore.v s ⟨0,gradeHostPacket10,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradeHostPacket9,0,4⟩ ⟨0,gradeHostPacket10,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket10))))

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradeHostPacket10⟩)) _
        (R_trans true _ _ _ (requests_le s) (R_of_eq true _ _ (L_B s gradeHostPacket10)))
        (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradeHostPacket10⟩)) (2^(BoundCore.v s ⟨0,1,0,1⟩)) _
          (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,gradeHostPacket10⟩ ⟨0,1,0,1⟩ rfl)))
          (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1)))))
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,30000,0,3⟩) _
      (R_add s true _ _ ⟨0,30000,0,1⟩ 1 2
        (R_trans true _ _ _ (R_trans true _ _ _ (h) (R_of_eq true _ _ (v_B s 1))) (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,30000,0,1⟩ rfl)))
        (R_add s true _ _ ⟨0,30000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 30000)) (R_of_eq true _ _ (v_B s 30000))))
      (@Nat.le_trans (BoundCore.v s ⟨0,30000,0,3⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,30000,0,3⟩ ⟨0,1000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000000))))

def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket13,0,4⟩) _
        (R_mul s true _ _ ⟨0,gradeHostPacket11,0,2⟩ ⟨0,gradeHostPacket10,0,2⟩
          (R_add s true _ _ ⟨0,gradeHostPacket11,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostPacket11))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket11,0,1⟩ rfl))))
          (R_add s true _ _ ⟨0,gradeHostPacket10,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostPacket10))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket10,0,1⟩ rfl)))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket13,0,4⟩) (BoundCore.v s ⟨0,gradeHostPacket15,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostPacket13,0,4⟩ ⟨0,gradeHostPacket15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket15)))))

variable {s}

def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket13,0,7⟩) _
        (R_add s true _ _ ⟨0,gradeHostPacket13,0,6⟩ 6 1
          (R_mul s true _ _ ⟨0,gradeHostPacket11,0,2⟩ ⟨0,gradeHostPacket10,0,3⟩
            (R_add s true _ _ ⟨0,gradeHostPacket11,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostPacket11))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket11,0,1⟩ rfl))))
            (R_add s true _ _ ⟨0,gradeHostPacket10,0,1⟩ 1 2
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostPacket0))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostPacket0,0,1⟩ ⟨0,gradeHostPacket10,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradeHostPacket10,0,1⟩ 1 1
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostPacket10,0,1⟩ rfl)))
                (R_trans true _ _ _ (requests_le s) (R_of_eq true _ _ (v_B s gradeHostPacket10))))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket13,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket13,0,7⟩) (BoundCore.v s ⟨0,gradeHostPacket16,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostPacket13,0,7⟩ ⟨0,gradeHostPacket16,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket16))))))

def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h₁ : (∑ j : Fin (arity s), charge
        (post (tag (header x i p) a) (v p a) (.inl j)) (.inr (.inr q))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [post, charge, postAt_apply]
    have h₂ : (∑ j : Fin 3, charge
        (post (tag (header x i p) a) (v p a) (.inr (.inl j))) (.inr (.inr q))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [post, charge, postAt_apply]
    rw [h₁, h₂, zero_add, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [post, charge, postAt_apply, oneAmt, req]
    exact if_congr Iff.rfl rfl rfl

theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
      (L_mul s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (L_N s))
        (R_trans true _ _ _
          (L_mul s true _ _ ⟨0,0,1,gradeHostPacket12⟩ gradeHostPacket12 gradeHostPacket10
            (R_trans true _ _ _
              (L_add _ _ (BoundCore.v s ⟨0,0,1,gradeHostPacket11⟩) (R_of_eq true _ _ (L_B s gradeHostPacket11))
                (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
                  (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,0,1,gradeHostPacket11⟩ rfl)))))
              (R_two true ((BoundCore.v s ⟨0,0,1,gradeHostPacket11⟩) + 1) (BoundCore.v s ⟨0,0,1,gradeHostPacket12⟩)
                (R_add s true (BoundCore.v s ⟨0,0,1,gradeHostPacket11⟩) 1 ⟨0,0,1,gradeHostPacket11⟩ gradeHostPacket11 1 (@Nat.le_refl (BoundCore.v s ⟨0,0,1,gradeHostPacket11⟩))
                  (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ rfl))))))
            (R_trans true _ _ _ (requests_le s) (R_of_eq true _ _ (L_B s gradeHostPacket10))))
          (Nat.le_of_lt
            (two_lt (lt_of_dom s ⟨0,0,1,gradeHostPacket14⟩ ⟨0,1000000,0,1⟩ rfl)))))
      (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,gradeHostPacket1,0,1⟩)) _
        (Nat.le_of_lt
          (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostPacket1,0,1⟩ rfl)))
        (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradeHostPacket1,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradeHostPacket1)))))

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _

end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl

theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩

variable {h : σ → s.Header} {u : σ → Plan s}

theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)

theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (((10^102)^10))) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostPacket11,0,24⟩) _
          (R_mul s true _ _ ⟨0,gradeHostPacket11,0,2⟩ ⟨0,0,0,12⟩
            (R_add s true _ _ ⟨0,gradeHostPacket11,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostPacket11))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostPacket11,0,1⟩ rfl))))
            (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,0,0,6⟩ (R_of_eq true _ _ (v_lit s 2))
              (R_add s true _ _ ⟨0,0,0,0⟩ 0 6 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 6)))))
          (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostPacket11,0,24⟩) (BoundCore.v s ⟨0,gradeHostPacket17,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostPacket11,0,24⟩ ⟨0,gradeHostPacket17,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostPacket17)))))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end TensorSourceDiagonalHostPacket

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean
section TensorSourceDiagonalHostVerify
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeHostVerify0 : ℕ := (((10^71)^10))
private def gradeHostVerify1 : ℕ := (2*((10^71)^10))
private def gradeHostVerify2 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9))
private def gradeHostVerify3 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (((10^71)^10)))
private def gradeHostVerify4 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (((10^71)^10) + 2000000))
private def gradeHostVerify5 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (2*((10^71)^10)))
private def gradeHostVerify6 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9) + (2*((10^71)^10) + 2000000))
private def gradeHostVerify7 : ℕ := (((10^100)^10) - 2*((((10^89)^10 * 10^9) - 1)/3))
private def gradeHostVerify8 : ℕ := (((10^100)^10) - 1*((((10^89)^10 * 10^9) - 1)/3))
private def gradeHostVerify9 : ℕ := ((10^103 - 25)*((10^89)^10 * 10^7))
private def gradeHostVerify10 : ℕ := ((10^103 - 25)*((10^89)^10 * 10^7) + 1000000)
private def gradeHostVerify11 : ℕ := ((10^102 - 2)*((10^89)^10 * 10^8))
private def gradeHostVerify12 : ℕ := (((10^100)^10))
private def gradeHostVerify13 : ℕ := (((10^100)^10) + 1000000)
private def gradeHostVerify14 : ℕ := (((10^100)^10) + 1000000000)
private def gradeHostVerify15 : ℕ := (((10^102)^10))
private def gradeHostVerify16 : ℕ := (((10^103)^10))
private def gradeHostVerify17 : ℕ := (((10^110)^10))
private def gradeHostVerify18 : ℕ := (((10^120)^10))

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostVerify8,0,5⟩) _
          (R_add s true _ _ ⟨0,gradeHostVerify8,0,4⟩ 4 1
            (R_add s true _ _ ⟨0,gradeHostVerify8,0,1⟩ 1 3
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostVerify7))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostVerify7,0,1⟩ ⟨0,gradeHostVerify8,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradeHostVerify8,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostVerify8,0,1⟩ 1 1
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,2000000,0,5⟩ ⟨0,gradeHostVerify3,0,3⟩
                      (R_add s true _ _ ⟨0,2000000,0,4⟩ 4 1
                        (R_trans true _ _ _ (queue_depth s)
                          (R_pow s true _ 2 ⟨0,1000000,0,2⟩
                            (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                              (R_trans true _ _ _
                                (R_mul s true _ _ ⟨0,0,0,gradeHostVerify2⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostVerify2)) (R_of_eq true _ _ (v_T s)))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostVerify2⟩ ⟨0,1000000,0,1⟩ rfl))))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ rfl))))
                      (R_add s true _ _ ⟨0,gradeHostVerify3,0,2⟩ 2 1
                        (R_mul s true _ _ ⟨0,gradeHostVerify2,0,1⟩ ⟨0,gradeHostVerify0,0,2⟩ (R_of_eq true _ _ (v_B s gradeHostVerify2))
                          (R_add s true _ _ ⟨0,gradeHostVerify0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostVerify0))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify3,0,1⟩ rfl)))))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostVerify4,0,15⟩ ⟨0,gradeHostVerify8,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostVerify8)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify8,0,1⟩ rfl)))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify8,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostVerify8,0,5⟩) (BoundCore.v s ⟨0,gradeHostVerify9,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostVerify8,0,5⟩ ⟨0,gradeHostVerify9,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostVerify9)))))

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostVerify10,0,6⟩) _
        (R_add s true _ _ ⟨0,gradeHostVerify10,0,5⟩ 5 1
          (R_add s true _ _ ⟨0,gradeHostVerify10,0,1⟩ 1 4
            (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
              (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,gradeHostVerify10,0,1⟩ rfl)))
            (R_mul s true _ _ ⟨0,1000000,0,2⟩ ⟨0,gradeHostVerify9,0,2⟩
              (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
              (R_add s true _ _ ⟨0,gradeHostVerify9,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostVerify9))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify9,0,1⟩ rfl))))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify10,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostVerify10,0,6⟩) (BoundCore.v s ⟨0,gradeHostVerify11,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostVerify10,0,6⟩ ⟨0,gradeHostVerify11,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostVerify11)))))

theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (@Nat.lt_of_le_of_lt _ (BoundCore.v s ⟨0,gradeHostVerify9,0,2⟩) _
      (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,gradeHostVerify9,0,1⟩ (R_of_eq true _ _ (v_lit s 2))
        (R_trans true _ _ _ ((fast_state s 0).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify9))))
      (@Nat.lt_of_lt_of_le (BoundCore.v s ⟨0,gradeHostVerify9,0,2⟩) (BoundCore.v s ⟨0,gradeHostVerify12,0,1⟩) _
        (lt_of_dom s ⟨0,gradeHostVerify9,0,2⟩ ⟨0,gradeHostVerify12,0,1⟩ rfl) (R_of_eq false _ _ (v_B s gradeHostVerify12))))

theorem test_pass :
    Test w (siteCodec s).src (s.B (((10^103)^10))) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostVerify15,0,3⟩) _
        (R_add s true _ _ ⟨0,gradeHostVerify15,0,2⟩ 2 1
          (R_add s true _ _ ⟨0,gradeHostVerify15,0,1⟩ 1 1
            (R_trans true _ _ _
              (R_add s true _ _ ⟨0,gradeHostVerify6,0,47⟩ 47 1
                (R_add s true _ _ ⟨0,gradeHostVerify6,0,46⟩ 46 1
                  (R_add s true _ _ ⟨0,gradeHostVerify6,0,45⟩ 45 1
                    (R_add s true _ _ ⟨0,gradeHostVerify6,0,1⟩ 1 44
                      (R_trans true _ _ _
                        (R_mul s true _ _ ⟨0,gradeHostVerify2,0,1⟩ ⟨0,gradeHostVerify0,0,3⟩ (R_of_eq true _ _ (v_B s gradeHostVerify2))
                          (R_add s true _ _ ⟨0,gradeHostVerify0,0,2⟩ 2 1
                            (R_mul s true _ _ ⟨0,gradeHostVerify0,0,1⟩ ⟨0,0,0,2⟩
                              (R_trans true _ _ _ ((fast_packet s w).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify0)))
                              (R_add s true _ _ ⟨0,0,0,0⟩ 0 2
                                (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 2))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                        (Nat.le_of_lt
                          (lt_of_dom s ⟨0,gradeHostVerify3,0,3⟩ ⟨0,gradeHostVerify6,0,1⟩ rfl)))
                      (R_mul s true _ _ ⟨0,2000000,0,4⟩ ⟨0,gradeHostVerify5,0,11⟩
                        (R_trans true _ _ _ (sorter_depth (s.L + qh s) (Packet s))
                          (R_pow s true _ 2 ⟨0,1000000,0,2⟩
                            (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                              (R_trans true _ _ _
                                (R_mul s true _ _ ⟨0,0,0,gradeHostVerify2⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeHostVerify2)) (R_of_eq true _ _ (v_T s)))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,gradeHostVerify2⟩ ⟨0,1000000,0,1⟩ rfl))))))
                        (R_add s true _ _ ⟨0,gradeHostVerify5,0,10⟩ 10 1
                          (R_mul s true _ _ ⟨0,gradeHostVerify2,0,1⟩ ⟨0,gradeHostVerify1,0,10⟩ (R_of_eq true _ _ (v_B s gradeHostVerify2))
                            (R_add s true _ _ ⟨0,gradeHostVerify1,0,9⟩ 9 1
                              (R_mul s true _ _ ⟨0,gradeHostVerify0,0,1⟩ ⟨0,gradeHostVerify0,0,9⟩
                                (R_trans true _ _ _ ((fast_packet s w).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify0)))
                                (R_add s true _ _ ⟨0,gradeHostVerify0,0,8⟩ 8 1
                                  (R_add s true _ _ ⟨0,gradeHostVerify0,0,0⟩ 0 8
                                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostVerify0,0,0⟩))
                                    (R_add s true _ _ ⟨0,gradeHostVerify0,0,7⟩ 7 1
                                      (R_add s true _ _ ⟨0,gradeHostVerify0,0,0⟩ 0 7
                                        (R_trans true _ _ _
                                          (R_mul s true _ _ ⟨0,0,0,4⟩ ⟨0,0,0,0⟩ (R_of_eq true _ _ (v_lit s 4)) (R_of_eq true _ _ (v_lit s 0))) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostVerify0,0,0⟩))
                                        (R_add s true _ _ ⟨0,gradeHostVerify0,0,6⟩ 6 1
                                          (R_mul s true _ _ ⟨0,gradeHostVerify0,0,2⟩ ⟨0,0,0,3⟩
                                            (R_add s true _ _ ⟨0,gradeHostVerify0,0,1⟩ 1 1
                                              (R_trans true _ _ _ ((fast_packet s w).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify0)))
                                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl))))
                                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 3
                                              (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 3))))
                                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify1,0,1⟩ rfl)))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify5,0,1⟩ rfl))))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify6,0,1⟩ rfl))))
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,gradeHostVerify2,0,1⟩ ⟨0,gradeHostVerify0,0,3⟩ (R_of_eq true _ _ (v_B s gradeHostVerify2))
                      (R_add s true _ _ ⟨0,gradeHostVerify0,0,2⟩ 2 1
                        (R_mul s true _ _ ⟨0,gradeHostVerify0,0,1⟩ ⟨0,0,0,2⟩
                          (R_trans true _ _ _ ((fast_packet s w).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify0)))
                          (R_add s true _ _ ⟨0,0,0,0⟩ 0 2
                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 2))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify0,0,1⟩ rfl)))))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradeHostVerify3,0,3⟩ ⟨0,gradeHostVerify6,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify6,0,1⟩ rfl))))
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradeHostVerify6,0,48⟩ ⟨0,gradeHostVerify15,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostVerify15)))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify15,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostVerify15,0,3⟩) (BoundCore.v s ⟨0,gradeHostVerify16,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostVerify15,0,3⟩ ⟨0,gradeHostVerify16,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostVerify16)))))

theorem digits_sign :
    Digits w (siteCodec s).src (s.B (((10^110)^10))) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostVerify16,0,3⟩) _
              (R_add s true _ _ ⟨0,gradeHostVerify16,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradeHostVerify16,0,2⟩ 2 0
                  (R_add s true _ _ ⟨0,gradeHostVerify16,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostVerify16))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostVerify15))
                      (Nat.le_of_lt
                        (lt_of_dom s ⟨0,gradeHostVerify15,0,1⟩ ⟨0,gradeHostVerify16,0,1⟩ rfl))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostVerify16,0,0⟩)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify16,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostVerify16,0,3⟩) (BoundCore.v s ⟨0,gradeHostVerify17,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostVerify16,0,3⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostVerify17)))))

end

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dite_eq_right, dite_eq_right]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def hot (s : Scale) : s.Cables := fun _ _ => true

theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, ite_eq_right (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostVerify17,0,6⟩) _
          (R_add s true _ _ ⟨0,gradeHostVerify17,0,5⟩ 5 1
            (R_add s true _ _ ⟨0,gradeHostVerify17,0,1⟩ 1 4
              (R_trans true _ _ _
                (R_add s true _ _ ⟨0,gradeHostVerify13,0,2⟩ 2 1
                  (R_mul s true _ _ ⟨0,gradeHostVerify13,0,1⟩ ⟨0,0,0,2⟩
                    (R_trans true _ _ _ (s.cables_len.le)
                      (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,gradeHostVerify12,0,1⟩ (R_of_eq true _ _ (v_B s 1000000)) (R_of_eq true _ _ (v_B s gradeHostVerify12))))
                    (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,1000000,0,6⟩ 6 1
                      (R_add s true _ _ ⟨0,1000000,0,6⟩ 6 0
                        (R_add s true _ _ ⟨0,1000000,0,6⟩ 6 0
                          (R_mul s true _ _ ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩
                            (R_trans true _ _ _ (s.pin_len)
                              (R_add s true _ _ ⟨0,1000000,0,2⟩ 2 1
                                (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_B s 1000000)))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000,0,0⟩)))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000,0,0⟩)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,7⟩ ⟨0,gradeHostVerify13,0,1⟩ rfl))))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostVerify13,0,3⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradeHostVerify17,0,0⟩ 0 4
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostVerify17,0,0⟩))
                (R_add s true _ _ ⟨0,gradeHostVerify17,0,3⟩ 3 1
                  (R_add s true _ _ ⟨0,gradeHostVerify17,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,gradeHostVerify17,0,1⟩ 1 1
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostVerify11))
                        (Nat.le_of_lt
                          (lt_of_dom s ⟨0,gradeHostVerify11,0,1⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostVerify17)))
                    (R_trans true _ _ _
                      (R_mul s true _ _ ⟨0,gradeHostVerify14,0,1⟩ ⟨0,0,0,2⟩
                        (R_trans true _ _ _ ((s.fast_invocCodec (w := 0)).len_le) (R_of_eq true _ _ (v_B s gradeHostVerify14)))
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                      (Nat.le_of_lt
                        (lt_of_dom s ⟨0,gradeHostVerify14,0,2⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl))))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostVerify17,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostVerify17,0,6⟩) (BoundCore.v s ⟨0,gradeHostVerify18,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostVerify17,0,6⟩ ⟨0,gradeHostVerify18,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostVerify18)))))

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm

private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)

theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end TensorSourceDiagonalHostVerify

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean
section TensorSourceDiagonalHostSimulate
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeHostSimulate0 : ℕ := (((10^60)^10))
private def gradeHostSimulate1 : ℕ := (2*((10^60)^10))
private def gradeHostSimulate2 : ℕ := (((10^61)^10))
private def gradeHostSimulate3 : ℕ := (10000000001*((10^60)^10))
private def gradeHostSimulate4 : ℕ := (((10^62)^10))
private def gradeHostSimulate5 : ℕ := (2*((10^62)^10))
private def gradeHostSimulate6 : ℕ := (((10^63)^10))
private def gradeHostSimulate7 : ℕ := (10000000001*((10^62)^10))
private def gradeHostSimulate8 : ℕ := (((10^70)^10))
private def gradeHostSimulate9 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9))

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (((10^61)^10))) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate1,0,2⟩) _
            (R_add s true _ _ ⟨0,gradeHostSimulate1,0,1⟩ 1 1
              (R_mul s true _ _ ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate0,0,1⟩
                (R_trans true _ _ _ (S.data.coord_fast.len_le) (R_of_eq true _ _ (v_B s gradeHostSimulate0))) (R_of_eq true _ _ (v_B s gradeHostSimulate0)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate1,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate1,0,2⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradeHostSimulate1,0,2⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2)))))
    · exact ((r.dst_easy j).patch _).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2)))))
  · exact (r.amount_easy j).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2)))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
              (L_mul s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (L_N s))
                (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradeHostSimulate9))
                  (Nat.le_of_lt
                    (two_lt (lt_of_dom s ⟨0,0,1,gradeHostSimulate9⟩ ⟨0,1000000,0,1⟩ rfl)))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) _
              (R_trans true _ _ _
                (L_add _ _ (BoundCore.v s ⟨0,1000000,0,2⟩)
                  (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
                  (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
                    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ rfl)))))
                (R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩) + 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
                  (R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
                    (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) (2^(BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradeHostSimulate2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradeHostSimulate2))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (((10^62)^10))) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate4,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate4))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate3,0,4⟩) _
              (R_mul s true _ _ ⟨0,gradeHostSimulate2,0,2⟩ ⟨0,gradeHostSimulate0,0,2⟩
                (R_add s true _ _ ⟨0,gradeHostSimulate2,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostSimulate2))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostSimulate2,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,gradeHostSimulate0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostSimulate0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradeHostSimulate0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate3,0,4⟩) (BoundCore.v s ⟨0,gradeHostSimulate4,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate3,0,4⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate4))))))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (((10^62)^10))) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate0,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate4,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate4)))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeHostSimulate2))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate4,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate2,0,1⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate4)))))⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (((10^63)^10))) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate4,0,3⟩) _
          (R_add s true _ _ ⟨0,gradeHostSimulate4,0,2⟩ 2 1
            (R_add s true _ _ ⟨0,gradeHostSimulate4,0,2⟩ 2 0
              (R_add s true _ _ ⟨0,gradeHostSimulate4,0,1⟩ 1 1
                (R_trans true _ _ _
                  (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩
                    (R_trans true _ _ _ (s.pid_len.le) (R_of_eq true _ _ (v_B s 1000000)))
                    (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradeHostSimulate4)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostSimulate4,0,0⟩)))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate4,0,3⟩) (BoundCore.v s ⟨0,gradeHostSimulate6,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradeHostSimulate4,0,3⟩ ⟨0,gradeHostSimulate6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate6)))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) _
              (R_add s true _ _ ⟨0,gradeHostSimulate2,0,0⟩ 0 1
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostSimulate2,0,0⟩)) (R_of_eq true _ _ (v_B s gradeHostSimulate2)))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate2,0,1⟩) (BoundCore.v s ⟨0,gradeHostSimulate6,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeHostSimulate2,0,1⟩ ⟨0,gradeHostSimulate6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate6)))))

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeHostSimulate7,0,8⟩) _
        (R_add s true _ _ ⟨0,gradeHostSimulate7,0,7⟩ 7 1
          (R_add s true _ _ ⟨0,gradeHostSimulate7,0,1⟩ 1 6
            (R_trans true _ _ _
              (R_mul s true _ _ ⟨0,gradeHostSimulate4,0,1⟩ ⟨0,0,0,2⟩
                (R_trans true _ _ _ ((fast_data s 0).len_le) (R_of_eq true _ _ (v_B s gradeHostSimulate4)))
                (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradeHostSimulate4,0,2⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl)))
            (R_add s true _ _ ⟨0,gradeHostSimulate7,0,5⟩ 5 1
              (R_add s true _ _ ⟨0,gradeHostSimulate7,0,1⟩ 1 4
                (R_trans true _ _ _
                  (R_add s true _ _ ⟨0,gradeHostSimulate5,0,0⟩ 0 4
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostSimulate5,0,0⟩))
                    (R_add s true _ _ ⟨0,gradeHostSimulate5,0,3⟩ 3 1
                      (R_add s true _ _ ⟨0,gradeHostSimulate5,0,1⟩ 1 2
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradeHostSimulate0))
                          (Nat.le_of_lt
                            (lt_of_dom s ⟨0,gradeHostSimulate0,0,1⟩ ⟨0,gradeHostSimulate5,0,1⟩ rfl)))
                        (R_mul s true _ _ ⟨0,gradeHostSimulate4,0,1⟩ ⟨0,gradeHostSimulate4,0,2⟩
                          (R_trans true _ _ _ ((fast_data s 0).len_le) (R_of_eq true _ _ (v_B s gradeHostSimulate4)))
                          (R_add s true _ _ ⟨0,gradeHostSimulate4,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostSimulate4))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostSimulate4,0,1⟩ rfl))))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostSimulate5,0,1⟩ rfl)))))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradeHostSimulate5,0,4⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl)))
                (R_add s true _ _ ⟨0,gradeHostSimulate7,0,0⟩ 0 4
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradeHostSimulate7,0,0⟩))
                  (R_add s true _ _ ⟨0,gradeHostSimulate7,0,3⟩ 3 1
                    (R_add s true _ _ ⟨0,gradeHostSimulate7,0,1⟩ 1 2
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl)))
                      (R_mul s true _ _ ⟨0,gradeHostSimulate4,0,1⟩ ⟨0,gradeHostSimulate6,0,2⟩
                        (R_trans true _ _ _ ((fast_data s 0).len_le) (R_of_eq true _ _ (v_B s gradeHostSimulate4)))
                        (R_add s true _ _ ⟨0,gradeHostSimulate6,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradeHostSimulate6))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostSimulate6,0,1⟩ rfl))))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl))))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl)))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeHostSimulate7,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeHostSimulate7,0,8⟩) (BoundCore.v s ⟨0,gradeHostSimulate8,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeHostSimulate7,0,8⟩ ⟨0,gradeHostSimulate8,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeHostSimulate8)))))

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,4⟩) _ (R_of_eq true _ _ (v_lit s 4))
              (@Nat.le_trans (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v s ⟨0,30000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4⟩ ⟨0,30000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 30000))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end TensorSourceDiagonalHostSimulate
