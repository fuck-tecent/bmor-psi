import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSlabs
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean
section TensorSourceDiagonalPhaseBOutput
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseBOutput0 : ℕ := (10^200)
private def gradePhaseBOutput1 : ℕ := (10^210)
private def gradePhaseBOutput2 : ℕ := (10^220)
private def gradePhaseBOutput3 : ℕ := (10^225)
private def gradePhaseBOutput4 : ℕ := (10^230)
private def gradePhaseBOutput5 : ℕ := (10^240)
private def gradePhaseBOutput6 : ℕ := (10^250)
private def gradePhaseBOutput7 : ℕ := (10^250 + (10^210))
private def gradePhaseBOutput8 : ℕ := (2*10^250 + (10^210))
private def gradePhaseBOutput9 : ℕ := (3*10^250 + (10^210))
private def gradePhaseBOutput10 : ℕ := (((10^26)^10))
private def gradePhaseBOutput11 : ℕ := (2*((10^26)^10))
private def gradePhaseBOutput12 : ℕ := (((10^27)^10))
private def gradePhaseBOutput13 : ℕ := (10000000002*((10^26)^10))
private def gradePhaseBOutput14 : ℕ := (((10^30)^10))
private def gradePhaseBOutput15 : ℕ := (((10^60)^10))
private def gradePhaseBOutput16 : ℕ := (((10^96)^10))
private def gradePhaseBOutput17 : ℕ := ((10^100 - 1)*((10^90)^10))
private def gradePhaseBOutput18 : ℕ := ((10^101 - 5)*((10^89)^10 * 10^9))
private def gradePhaseBOutput19 : ℕ := ((10^101 - 5)*((10^89)^10 * 10^9) + 1)
private def gradePhaseBOutput20 : ℕ := ((10^101 - 1)*((10^89)^10 * 10^9))
private def gradePhaseBOutput21 : ℕ := (((10^100)^10) + (10^20))

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [tensorJobsTotalApply,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [tensorJobsTotalApply, Multiset.sum_tab, Finset.sum_add_distrib, Finset.mul_sum]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseBOutput19,0,1⟩) _
      (R_mul s true _ _ ⟨1,gradePhaseBOutput18,0,1⟩ ⟨0,1,0,1⟩
        (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBOutput18,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseBOutput18))) (R_of_eq true _ _ (v_B s 1)))
      (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseBOutput19,0,1⟩) (BoundCore.v s ⟨1,gradePhaseBOutput20,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨1,gradePhaseBOutput19,0,1⟩ ⟨1,gradePhaseBOutput20,0,1⟩ rfl))
        (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBOutput20,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseBOutput20)))))

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [tensorJobsTotalApply, tensorJobsFiberApply, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, tensorJobsTotalApply, tensorJobsFiberApply, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, tensorJobsTotalApply, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (((10^60)^10))

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,20000,0,6⟩) _
              (R_mul s true _ _ ⟨0,20000,0,2⟩ ⟨0,0,0,3⟩
                (R_add s true _ _ ⟨0,20000,0,1⟩ 1 1 (R_trans true _ _ _ (hlen) (R_of_eq true _ _ (v_B s 20000)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,20000,0,1⟩ rfl)))) (R_of_eq true _ _ (v_lit s 3)))
              (@Nat.le_trans (BoundCore.v s ⟨0,20000,0,6⟩) (BoundCore.v s ⟨0,21000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,20000,0,6⟩ ⟨0,21000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 21000)))))

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,10100,0,2⟩)) _
      (L_mul s true _ _ ⟨0,10100,0,1⟩ 1 1
        (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradePhaseBOutput16))
          (Nat.le_of_lt
            (two_lt (lt_of_dom s ⟨0,0,1,gradePhaseBOutput16⟩ ⟨0,10100,0,1⟩ rfl))))
        (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,10100,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s 10100))))
      (@Nat.le_trans (2^(BoundCore.v s ⟨0,10100,0,2⟩)) (2^(BoundCore.v s ⟨0,20000,0,1⟩)) _
        (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,10100,0,2⟩ ⟨0,20000,0,1⟩ rfl)))
        (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 20000)))))

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,21000,0,1⟩) _
      (R_trans true _ _ _ (E.tile_fast.len_le) (R_of_eq true _ _ (v_B s 21000)))
      (@Nat.le_trans (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v s ⟨0,30000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,30000,0,1⟩ rfl))
        (R_trans false _ _ _ (@Nat.le_max_right _ _) (R_of_eq false _ _ (v_B s 30000)))))

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1,0,2⟩) _
      (R_add s true _ _ ⟨0,1,0,1⟩ 1 1 (R_trans true _ _ _ (E.C.dim) (R_of_eq true _ _ (v_B s 1)))
        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ rfl))))
      (@Nat.le_trans (BoundCore.v s ⟨0,1,0,2⟩) (BoundCore.v s ⟨0,2,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,2⟩ ⟨0,2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 2))))

private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput4,0,2⟩) _
      (R_mul s true _ _ ⟨0,gradePhaseBOutput4,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_B s gradePhaseBOutput4)) (R_of_eq true _ _ (v_lit s 2)))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput4,0,2⟩) (BoundCore.v s ⟨0,gradePhaseBOutput5,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBOutput4,0,2⟩ ⟨0,gradePhaseBOutput5,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput5))))

private theorem widen : width s ≤ w s := by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000,0,1⟩) _ (R_of_eq true _ _ (v_B s 1000))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v s ⟨0,30000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,1000,0,1⟩ ⟨0,30000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 30000))))

private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradePhaseBOutput16⟩)) _ (R_of_eq true _ _ (L_B s gradePhaseBOutput16))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradePhaseBOutput16⟩)) (2^(BoundCore.v s ⟨0,20000,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,0,1,gradePhaseBOutput16⟩ ⟨0,20000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 20000))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,2⟩)) _ (R_trans true _ _ _ (E.small_card) (R_of_eq true _ _ (L_B s 2)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,2⟩)) (2^(BoundCore.v s ⟨0,20000,0,1⟩)) _ (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,2⟩ ⟨0,20000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 20000))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradePhaseBOutput5⟩)) _
              (R_trans true _ _ _ (query_card (s := s)) (R_of_eq true _ _ (L_B s gradePhaseBOutput5)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradePhaseBOutput5⟩)) (2^(BoundCore.v s ⟨0,20000,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,0,1,gradePhaseBOutput5⟩ ⟨0,20000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 20000))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput1,0,7⟩) _
            (R_add s true _ _ ⟨0,gradePhaseBOutput1,0,6⟩ 6 1
              (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBOutput1,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                (R_add s true _ _ ⟨0,gradePhaseBOutput1,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput1))
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,60⟩ 60 1
                      (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBOutput0,0,20⟩ (R_of_eq true _ _ (v_lit s 3))
                        (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 19
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 21000))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)))
                          (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,18⟩ 18 1
                            (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBOutput0,0,6⟩ (R_of_eq true _ _ (v_lit s 3))
                              (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 5 (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
                                (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,4⟩ 4 1
                                  (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,3⟩ 3 1
                                    (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,2⟩ 2 1
                                      (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
                                        (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 21000))
                                          (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                                    (R_trans true _ _ _
                                      (R_add s true _ _ ⟨0,21000,0,18⟩ 18 1
                                        (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,21000,0,6⟩ (R_of_eq true _ _ (v_lit s 3))
                                          (R_add s true _ _ ⟨0,21000,0,3⟩ 3 3
                                            (R_add s true _ _ ⟨0,21000,0,2⟩ 2 1
                                              (R_add s true _ _ ⟨0,21000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 21000)) (R_of_eq true _ _ (v_B s 21000)))
                                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩ rfl))))
                                            (R_add s true _ _ ⟨0,21000,0,2⟩ 2 1
                                              (R_add s true _ _ ⟨0,21000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 21000)) (R_of_eq true _ _ (v_B s 21000)))
                                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩ rfl))))))
                                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,21000,0,1⟩ rfl))))
                                      (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,19⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradePhaseBOutput0,0,61⟩ ⟨0,gradePhaseBOutput1,0,1⟩ rfl)))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseBOutput1,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput1,0,7⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBOutput1,0,7⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))

private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput0,0,4⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,3⟩ 3 1
                (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,2⟩ 2 1
                  (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 1
                    (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 0 (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput0,0,0⟩)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,0,0,1⟩ 1 1
                      (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0))
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 1
                          (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 1)))) (R_of_eq true _ _ (v_lit s 1)))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput0,0,4⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput0,0,4⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))

private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput3,0,8⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,7⟩ 7 1
                (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,3⟩ 3 4
                  (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,1⟩ 1 1
                      (R_trans true _ _ _
                        (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,2⟩ 2 1
                          (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 21000))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
                        (Nat.le_of_lt
                          (lt_of_dom s ⟨0,gradePhaseBOutput0,0,3⟩ ⟨0,gradePhaseBOutput3,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput3)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput3,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,3⟩ 3 1
                    (R_add s true _ _ ⟨0,gradePhaseBOutput3,0,1⟩ 1 2
                      (R_trans true _ _ _
                        (R_add s true _ _ ⟨0,0,0,1⟩ 1 1
                          (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 1)))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput3,0,1⟩ rfl)))
                      (R_mul s true _ _ ⟨0,gradePhaseBOutput3,0,1⟩ ⟨0,0,0,2⟩
                        (R_trans true _ _ _ (A.packet_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBOutput3)))
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2)))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput3,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput3,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput3,0,8⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput3,0,8⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15))))

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput2,0,3⟩) _
            (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,2⟩ 2 1
              (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,2⟩ 2 0
                (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,1⟩ 1 1
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput2,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput2)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput2,0,0⟩)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput2,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput2,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBOutput6,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBOutput2,0,3⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput6)))))

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (((10^30)^10))) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (((10^27)^10)) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (((10^26)^10)) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBOutput6,0,2⟩)) _
        (L_mul s true _ _ ⟨0,gradePhaseBOutput6,0,0⟩ 0 2
          (R_trans true _ _ _ (R_trans true _ _ _ (this) (L_lit_hi s 1 0 rfl))
            (R_two true (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,gradePhaseBOutput6,0,0⟩) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput6,0,0⟩)))
          (R_trans true _ _ _ (E.post_emits.bound_two r A.hot)
            (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput6,0,2⟩ (L_lit_hi s 2 1 rfl)
              (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput6)) (R_of_eq true _ _ (v_B s gradePhaseBOutput6))))))
        (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBOutput6,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩)) _
          (Nat.le_of_lt
            (two_lt
              (lt_of_dom s ⟨0,gradePhaseBOutput6,0,2⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl)))
          (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput10,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput10)))))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (((10^27)^10)) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBOutput10,0,2⟩)) _
        (R_trans true _ _ _
          (L_add _ _ (BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩)
            (R_trans true _ _ _
              (R_trans true _ _ _ (hf (E.tile r))
                (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s 1))))
              (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl))))
            (R_trans true _ _ _ (hm r)
              (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput10,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBOutput10)))))
          (R_two true ((BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩) + 1) (BoundCore.v s ⟨0,gradePhaseBOutput10,0,2⟩)
            (R_add s true (BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩) 1 ⟨0,gradePhaseBOutput10,0,1⟩ 1 1 (@Nat.le_refl (BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩))
              (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl))))))
        (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBOutput10,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput12,0,1⟩)) _
          (Nat.le_of_lt
            (two_lt
              (lt_of_dom s ⟨0,gradePhaseBOutput10,0,2⟩ ⟨0,gradePhaseBOutput12,0,1⟩ rfl)))
          (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput12,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput12)))))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput13,0,32⟩) _
      (R_mul s true _ _ ⟨0,gradePhaseBOutput12,0,2⟩ ⟨0,gradePhaseBOutput11,0,16⟩
        (R_add s true _ _ ⟨0,gradePhaseBOutput12,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput12))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput12,0,1⟩ rfl))))
        (R_add s true _ _ ⟨0,gradePhaseBOutput11,0,15⟩ 15 1
          (R_add s true _ _ ⟨0,gradePhaseBOutput11,0,1⟩ 1 14
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput11,0,1⟩ rfl)))
            (R_mul s true _ _ ⟨0,gradePhaseBOutput10,0,2⟩ ⟨0,gradePhaseBOutput10,0,7⟩
              (R_add s true _ _ ⟨0,gradePhaseBOutput10,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput10))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl))))
              (R_add s true _ _ ⟨0,gradePhaseBOutput10,0,1⟩ 1 6
                (R_trans true _ _ _
                  (R_add s true _ _ ⟨0,gradePhaseBOutput9,0,0⟩ 0 12
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput9,0,0⟩))
                    (R_mul s true _ _ ⟨0,gradePhaseBOutput6,0,1⟩ ⟨0,gradePhaseBOutput8,0,12⟩ (R_of_eq true _ _ (v_B s gradePhaseBOutput6))
                      (R_mul s true _ _ ⟨0,gradePhaseBOutput6,0,3⟩ ⟨0,gradePhaseBOutput7,0,4⟩
                        (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,2⟩ 2 1
                          (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput6)) (R_of_eq true _ _ (v_B s gradePhaseBOutput6)))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl))))
                        (R_add s true _ _ ⟨0,gradePhaseBOutput7,0,3⟩ 3 1
                          (R_add s true _ _ ⟨0,gradePhaseBOutput7,0,2⟩ 2 1
                            (R_mul s true _ _ ⟨0,gradePhaseBOutput1,0,1⟩ ⟨0,gradePhaseBOutput6,0,2⟩
                              (R_trans true _ _ _ (A.public_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBOutput1)))
                              (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,1⟩ 1 1
                                (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,0⟩ 0 1
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput6,0,0⟩)) (R_of_eq true _ _ (v_B s gradePhaseBOutput6)))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl)))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBOutput6))
                              (Nat.le_of_lt
                                (lt_of_dom s ⟨0,gradePhaseBOutput6,0,1⟩ ⟨0,gradePhaseBOutput7,0,1⟩ rfl))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBOutput7,0,1⟩ rfl)))))))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradePhaseBOutput9,0,12⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl)))
                (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBOutput10,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                  (R_add s true _ _ ⟨0,gradePhaseBOutput10,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput10))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl))))))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBOutput11,0,1⟩ rfl)))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput13,0,32⟩) (BoundCore.v s ⟨0,gradePhaseBOutput14,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBOutput13,0,32⟩ ⟨0,gradePhaseBOutput14,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput14))))

private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (((10^30)^10))) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBOutput12,0,1⟩)) _
              (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput12,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBOutput12)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBOutput12,0,1⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput14,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradePhaseBOutput12,0,1⟩ ⟨0,gradePhaseBOutput14,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput14,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput14))))))
  · rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,2,0,1⟩) _ (R_trans true _ _ _ (E.small_card) (R_of_eq true _ _ (v_B s 2)))
              (@Nat.le_trans (BoundCore.v s ⟨0,2,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput14,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,2,0,1⟩ ⟨0,gradePhaseBOutput14,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput14))))

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput5,0,1⟩) _
              (R_trans true _ _ _ (query_card (s := s)) (R_of_eq true _ _ (v_B s gradePhaseBOutput5)))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput5,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput6,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput5,0,1⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput6)))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,21000,0,2⟩) _
              (R_add s true _ _ ⟨0,21000,0,1⟩ 1 1
                (R_trans true _ _ _ (E.tile_fast.len_le) (R_of_eq true _ _ (v_B s 21000)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,21000,0,2⟩) (BoundCore.v s ⟨0,30000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,21000,0,2⟩ ⟨0,30000,0,1⟩ rfl))
                (R_trans false _ _ _ (@Nat.le_max_right _ _) (R_of_eq false _ _ (v_B s 30000)))))
    · rw [Nat.mul_zero]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,1⟩) _
              (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1)))
              (@Nat.le_trans (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput6,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput6))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (((10^26)^10))) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput6,0,2⟩) _
      (R_add s true _ _ ⟨0,gradePhaseBOutput6,0,1⟩ 1 1
        (R_trans true _ _ _
          (R_mul s true _ _ ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_lit s 4))
            (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))))
          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,8⟩ ⟨0,gradePhaseBOutput6,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput6)))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput6,0,2⟩) (BoundCore.v s ⟨0,gradePhaseBOutput10,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBOutput6,0,2⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput10))))

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (((10^26)^10))) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput14,0,3⟩) _
            (R_add s true _ _ ⟨0,gradePhaseBOutput14,0,1⟩ 1 2
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBOutput6))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput6,0,1⟩ ⟨0,gradePhaseBOutput14,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradePhaseBOutput14,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBOutput14))
                (R_trans true _ _ _
                  (R_add s true _ _ ⟨0,gradePhaseBOutput10,0,1⟩ 1 1
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput10,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput10)))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradePhaseBOutput10,0,2⟩ ⟨0,gradePhaseBOutput14,0,1⟩ rfl)))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput14,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBOutput14,0,3⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,2,0,1⟩) _ (R_trans true _ _ _ (hc) (R_of_eq true _ _ (v_B s 2)))
              (@Nat.le_trans (BoundCore.v s ⟨0,2,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,2,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput0)))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput0,0,3⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,2⟩ 2 0
                  (R_add s true _ _ ⟨0,gradePhaseBOutput0,0,1⟩ 1 1
                    (R_trans true _ _ _
                      (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_B s 1000000))
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput0)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput0,0,0⟩)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput0,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBOutput2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput0,0,3⟩ ⟨0,gradePhaseBOutput2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput2))))

private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
          (R_trans true _ _ _ (A.small.cap)
            (L_mul s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (L_N s))
              (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradePhaseBOutput21))
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,0,1,gradePhaseBOutput21⟩ ⟨0,1000000,0,1⟩ rfl))))))
          (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩)) _
            (Nat.le_of_lt
              (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)))
            (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput0)))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
          (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
          (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩)) _
            (Nat.le_of_lt
              (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)))
            (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput0)))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) _
              (L_mul s true _ _ ⟨0,1000000,0,1⟩ 1 2
                (R_trans true _ _ _ (L_lit_hi s 3 2 rfl)
                  (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ rfl))))
                (L_mul s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (L_N s))
                  (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradePhaseBOutput17))
                    (Nat.le_of_lt
                      (two_lt (lt_of_dom s ⟨0,0,1,gradePhaseBOutput17⟩ ⟨0,1000000,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput0)))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
              (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,gradePhaseBOutput0,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput0,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput0))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,3⟩) _
        (R_add s true _ _ ⟨0,0,0,2⟩ 2 1 (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_lit s 1)))
        (@Nat.le_trans (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,2,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 2))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput2,0,3⟩) _
            (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,2⟩ 2 1
              (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,1⟩ 1 1
                (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradePhaseBOutput0,0,1⟩ ⟨0,gradePhaseBOutput2,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBOutput2)))
              (R_add s true _ _ ⟨0,gradePhaseBOutput2,0,1⟩ 1 0 (R_of_eq true _ _ (v_B s gradePhaseBOutput2))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBOutput2,0,0⟩))))
            (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput2,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBOutput2,0,3⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))

theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseBOutput0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput0,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput0,0,1⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBOutput12,0,1⟩)) _
              (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput12,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBOutput12)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBOutput12,0,1⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradePhaseBOutput12,0,1⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBOutput15,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBOutput15))))))
    exp_easy := he.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBOutput14,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseBOutput14))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBOutput14,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBOutput15,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBOutput14,0,1⟩ ⟨0,gradePhaseBOutput15,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBOutput15)))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end TensorSourceDiagonalPhaseBOutput
