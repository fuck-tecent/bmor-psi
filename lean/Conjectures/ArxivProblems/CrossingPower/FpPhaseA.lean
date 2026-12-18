import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostSimulate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalSeparatorMeso

/-!
# Stage 3→4 Phase A (`FpPhaseA`)

Proves `CharPTensorPrice.compression_to_phaseA_proved`:
given `CharPTensorPrice.FpHasCompression p`, constructs for every large scale `s`
and every fast host `F : Diagonal.Host s` a soup `A : Diagonal.Soup s` satisfying:
- `A.SmallA` (all 3 fields: `cap`, `sparse`, `group`),
- `A.FastA` (all 10 fields of `FastData`),
- `CharPTensorPrice.ExpZero A` (`∀ r, A.exp r = 0`), and
- `∀ x, (F.pinCounts x 0 : ZMod p) = (A.pinCounts x 0 : ZMod p)`.

Key semantic invariants:
1. Unique `pin = 0` constraint in `loomZero.test` (`e.self.1.2.2 = 0`), forcing
   every woven configuration to correspond uniquely to a wiring at `pin = 0`
   (no `D + 1` duplicate summands over `Pin`).
2. Explicit `exp := 0` on `loomZero`, so `P.soup.exp = 0` pointwise (`ExpZero`),
   independent of `Bus.bonus` and `gate.slope`.
3. Exact finite-sum equality in `ZMod p` via `FpCompression.exact_value` (no `Near`).
-/

noncomputable section

open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace CharPTensorPrice
namespace PhaseAImpl

/-! ## 1. Scale arithmetic helpers -/

private lemma ten_pow_le {a b : ℕ} (h : a ≤ b) : (10 : ℕ) ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private lemma one_add_ten_pow_le {a b : ℕ} (h : a + 1 ≤ b) : 1 + (10 : ℕ) ^ a ≤ 10 ^ b := by
  have h1 : 1 ≤ (10 : ℕ) ^ a := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 * (10 : ℕ) ^ a ≤ 10 * 10 ^ a := Nat.mul_le_mul_right _ (by decide)
  have h3 : 10 * (10 : ℕ) ^ a = 10 ^ (a + 1) := by rw [pow_succ, mul_comm]
  calc
    1 + (10 : ℕ) ^ a ≤ 10 ^ a + 10 ^ a := Nat.add_le_add_right h1 _
    _ = 2 * 10 ^ a := (two_mul _).symm
    _ ≤ 10 ^ (a + 1) := h3 ▸ h2
    _ ≤ 10 ^ b := ten_pow_le h

private lemma le_B_one (s : Scale) {k : ℕ} (hk : k ≤ 10 ^ 4) : k ≤ s.B 1 := by
  have h1 : (10 : ℕ) ^ 4 ≤ horizon := ten_pow_le (by decide)
  have h2 : k < s.T := lt_of_le_of_lt (hk.trans h1) s.horizon_lt_T
  exact h2.le.trans (s.B_one ▸ Nat.lt_two_pow_self.le)

private lemma mul_B_le (s : Scale) {k a b : ℕ} (hk : k ≤ 10 ^ 4) (hab : 1 + a ≤ b) :
    k * s.B a ≤ s.B b := by
  calc
    k * s.B a ≤ s.B 1 * s.B a := Nat.mul_le_mul_right _ (le_B_one s hk)
    _ = s.B (1 + a) := (s.B_add 1 a).symm
    _ ≤ s.B b := s.B_mono hab

private lemma loomCap_ge (s : Scale) : s.N * s.B PhaseA.z * s.B 1 ≤ s.loomCap := by
  rw [mul_assoc, ← s.B_add]
  refine Nat.mul_le_mul_left s.N (s.B_mono ?_)
  show peak + 10 ^ 10 + 1 ≤ peak + 10 ^ 20
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (by rw [Nat.add_comm]; exact one_add_ten_pow_le (by decide)) peak

/-! ## 2. Zero-exponent, pin-0-constrained Loom on a `Bus` -/

section LoomZero

variable {s : Scale} (B : Bus s)

/-- `loomZero B` restricts `B.loom` to vertex records with `pin = 0` and sets
`exp := 0` explicitly while retaining all acceptance charge offsets. -/
abbrev loomZero : Loom s where
  R := B.Record
  test e := B.loom.test e ∧ e.self.1.2.2 = 0
  mark := B.loom.mark
  label := B.loom.label
  D := B.D
  charge := B.loom.charge
  exp _ := 0
  weight := B.loom.weight
  weight_bound := B.loom.weight_bound

lemma loomZero_exp (r : B.Record) : (loomZero B).exp r = 0 := rfl

lemma loomZero_woven_to_loom {V : Type} {G : Map V} {f : V → B.Record}
    (h : (loomZero B).Woven G f) : B.loom.Woven G f :=
  fun v => (h v).1

lemma loomZero_woven_pin {V : Type} {G : Map V} {f : V → B.Record}
    (h : (loomZero B).Woven G f) (v : V) : (f v).1.2.2 = 0 :=
  (h v).2

lemma mem_finset_sum_multiset {ι α : Type} (S : Finset ι) (g : ι → Multiset α) {a : α}
    (h : a ∈ ∑ i ∈ S, g i) : ∃ i ∈ S, a ∈ g i := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self i S, h⟩
    · obtain ⟨j, hj, haj⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, haj⟩

lemma records_pin_zero {x : s.Input} (t : B.Deal x) (ht : t.1.1 = 0)
    {r : B.Record} (hr : r ∈ B.records t) : r.1.2.2 = 0 := by
  obtain ⟨pid, _, hmem⟩ := mem_finset_sum_multiset Finset.univ _ hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hmem
  exact ht

lemma loomZero_neat (hsg : SparseGenus) {x : s.Input} (t : B.Deal x) (ht : t.1.1 = 0) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ (loomZero B).Neat G f := by
  obtain ⟨V, _, f, G, hf, hneat⟩ := (@Bus.correct _ hsg B).neat x t
  have hpin : ∀ v : V, (f v).1.2.2 = 0 := fun v => by
    apply records_pin_zero B t ht
    rw [← hf]
    exact Multiset.mem_tab.mpr ⟨v, rfl⟩
  refine ⟨V, inferInstance, f, G, hf, {
    woven := fun v => ⟨hneat.woven v, hpin v⟩
    inj := hneat.inj
    unique := fun H hH => hneat.unique H (loomZero_woven_to_loom B hH)
    preconn := hneat.preconn
    sparse := hneat.sparse
  }⟩

lemma loomZero_extract (x : s.Input) (m : Multiset B.Record)
    (hm : (loomZero B).Valid x m) :
    ∃ t : B.Deal x, t.1.1 = 0 ∧ B.records t = m := by
  obtain ⟨V, _, f, G, rfl, hw⟩ := hm.weavable
  let S : Bus.Snapshot B x := ⟨V, G, f, loomZero_woven_to_loom B hw, hm.inputs⟩
  refine ⟨S.deal, ?_, S.deal_records⟩
  exact loomZero_woven_pin B hw ((S.panel s.origin).root B.root).val

lemma loomZero_regular (hsg : SparseGenus) : (loomZero B).Regular := by
  intro x m hm
  obtain ⟨t, ht, rfl⟩ := loomZero_extract B x m hm
  exact loomZero_neat B hsg t ht

def BoundedZero (B : Bus s) : Prop :=
  ∀ x (t : B.Deal x), t.1.1 = 0 → B.Accepted t →
    (∑ pid, (t.2 pid).rows.card) ≤ s.loomCap

lemma loomZero_checks_iff (hb : BoundedZero B) {x : s.Input}
    (t : B.Deal x) (ht : t.1.1 = 0) :
    (loomZero B).Checks x (B.records t) ↔ B.Accepted t := by
  constructor
  · intro h
    exact (B.accepted_iff t).mpr h.charges
  · intro ha
    refine ⟨B.inputs t, (B.accepted_iff t).mp ha, ?_, ?_, ?_⟩
    · simpa [Bus.records, Multiset.card_sum] using hb x t ht ha
    · simp [loomZero]
    · simp [loomZero]

lemma loomZero_valid_iff (hsg : SparseGenus) (hb : BoundedZero B) {x : s.Input}
    (t : B.Deal x) (ht : t.1.1 = 0) :
    (loomZero B).Valid x (B.records t) ↔ B.Accepted t := by
  rw [← loomZero_checks_iff B hb t ht]
  obtain ⟨V, _, f, G, hf, hneat⟩ := loomZero_neat B hsg t ht
  exact ⟨Loom.Valid.toChecks, fun hc => ⟨hc, V, inferInstance, f, G, hf, hneat.woven⟩⟩

lemma loomZero_fast (h : B.Small) : (loomZero B).Fast B.recordCodec := by
  have hf : B.loom.Fast B.recordCodec := h.fast
  refine {
    dim := hf.dim
    row_fast := hf.row_fast
    test := ?_
    mark := hf.mark
    label := hf.label
    weight := hf.weight
    exp := (Digits.const 0).mono (Nat.zero_le _)
    exp_small := fun _ => Nat.zero_le _
    charge := hf.charge
    charge_small := hf.charge_small
  }
  let src := B.recordCodec.env.src
  have hr : B.recordCodec.env.Easy s.mesoWidth src 0 id := .id _
  have htest := ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).and
    (hr.self.fst.snd.snd.eq_const (0 : s.Pin))
  refine htest.mono ?_
  rw [Nat.card_fin]
  have h1 : s.B (10 ^ 9) ≤ s.B (10 ^ 10) := s.B_mono (ten_pow_le (by decide))
  have h2 : s.L ≤ s.B (10 ^ 10) := s.B_mono (by
    change (10 ^ 6 : ℕ) ≤ 10 ^ 10
    exact ten_pow_le (by decide))
  have h3 : 1 ≤ s.B (10 ^ 10) := s.B_pos _
  have hpin : s.pinCodec.len ≤ 2 * s.L + 1 := s.pin_len
  have hle :
      (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1) + 1) + s.pinCodec.len * (0 + 2) + 1 ≤
        20 * s.B (10 ^ 10) := by
    omega
  exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))

/-- Wiring-only deals (implicitly at `pin = 0`). -/
abbrev DealZero (B : Bus s) (x : s.Input) :=
  Σ w : s.Wiring, ∀ pid, B.kit.Cfg (s.query x (0, w) pid)

def toDeal {x : s.Input} (u : DealZero B x) : B.Deal x :=
  ⟨(0, u.1), u.2⟩

lemma toDeal_inj {x : s.Input} : Function.Injective (toDeal B (x := x)) := by
  rintro ⟨w, cfg⟩ ⟨w', cfg'⟩ h
  have hw : w = w' := congrArg (fun d : B.Deal x => d.1.2) h
  subst hw
  have hcfg : cfg = cfg' := eq_of_heq (Sigma.mk.inj h).2
  subst hcfg
  rfl

lemma accepted_toDeal_iff {x : s.Input} (u : DealZero B x) :
    B.Accepted (toDeal B u) ↔ B.gate.Accept 0 (∑ pid, B.kit.cost (u.2 pid).rows) := by
  simp [Bus.Accepted, Bus.cost, toDeal, Scale.shift]

lemma records_weight_prod {x : s.Input} (t : B.Deal x) :
    ((B.records t).map (loomZero B).weight).prod = ∏ pid, B.kit.weight (t.2 pid).rows := by
  have hm :
      (∑ pid : s.pid, (t.2 pid).rows.map (Prod.mk (s.header x t.1 pid))).map (loomZero B).weight =
        ∑ pid : s.pid, ((t.2 pid).rows.map (Prod.mk (s.header x t.1 pid))).map (loomZero B).weight :=
    map_sum (Multiset.mapAddMonoidHom (loomZero B).weight) _ _
  rw [Bus.records, hm]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl

lemma loomZero_weights_sum (hsg : SparseGenus) (hb : BoundedZero B) (x : s.Input) :
    (∑ᶠ m : (loomZero B).Config x, (m.val.map (loomZero B).weight).prod) =
      ∑ w : s.Wiring, ∑ cfg : (∀ pid, B.kit.Cfg (s.query x (0, w) pid)),
        if B.gate.Accept 0 (∑ pid, B.kit.cost (cfg pid).rows) then
          ∏ pid, B.kit.weight (cfg pid).rows else 0 := by
  let P (u : DealZero B x) : Prop := B.gate.Accept 0 (∑ pid, B.kit.cost (u.2 pid).rows)
  let g (u : {u : DealZero B x // P u}) : (loomZero B).Config x :=
    ⟨B.records (toDeal B u.1),
      (loomZero_valid_iff B hsg hb (toDeal B u.1) rfl).mpr ((accepted_toDeal_iff B u.1).mpr u.2)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro u v e
      exact Subtype.ext (toDeal_inj B (B.records_inj x (congrArg Subtype.val e)))
    · rintro ⟨m, hm⟩
      obtain ⟨⟨⟨pin, w⟩, cfg⟩, hpin, rfl⟩ := loomZero_extract B x m hm
      change pin = 0 at hpin
      subst hpin
      have hacc : P ⟨w, cfg⟩ :=
        (accepted_toDeal_iff B ⟨w, cfg⟩).mp
          ((loomZero_valid_iff B hsg hb (toDeal B ⟨w, cfg⟩) rfl).mp hm)
      exact ⟨⟨⟨w, cfg⟩, hacc⟩, rfl⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective g hg), finsum_eq_sum_of_fintype]
  simp only [Equiv.ofBijective_apply]
  have hstep :
      (∑ u : {u : DealZero B x // P u}, ((g u).val.map (loomZero B).weight).prod) =
        ∑ u : DealZero B x, if P u then ((B.records (toDeal B u)).map (loomZero B).weight).prod else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp)
      (fun u => ((B.records (toDeal B u)).map (loomZero B).weight).prod)).symm
  rw [hstep]
  simp_rw [records_weight_prod B]
  rw [Fintype.sum_sigma]
  rfl

end LoomZero

/-! ## 3. `CutParams.soup` FastA & exact integer `pinCounts` when `exp = 0` -/

section SoupConstruction

open Codec

variable {s : Scale} {L : Loom s} {row : Codec L.R}

private lemma fp_row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      (Codec.fin s.mesoNames).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast s.mesoWidth (s.B (10 ^ 200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy s.mesoWidth src 0 id := .id _
  have first : row.env.Easy s.mesoWidth src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : ((Codec.fin s.mesoNames).prod P.sep.codec).env.Easy s.mesoWidth src 0
      (fun e : σ => e.map fun p => (P.name p.1, p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  refine (((h.row_fast.prod P.sep.fast).env).subtype t).mono ?_
  simp only [Nat.mul_zero, Nat.zero_add]
  have h1 : s.loomBudget ≤ s.mesoBudget := s.B_mono (ten_pow_le (by decide))
  have h2 : 1 ≤ s.mesoBudget := s.B_pos _
  have hle :
      5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1) + 1 ≤
        50 * s.B (10 ^ 100) := by
    change 5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1) + 1 ≤
      50 * s.mesoBudget
    omega
  exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))

private lemma fp_ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit s.mesoWidth S s.loomBudget b)
    (ha : (Soup.inputCodec s).Easy s.mesoWidth S s.loomBudget a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (bool.prod (Soup.inputCodec s)).Emits s.mesoWidth S (s.loomBudget + 1 + (s.loomBudget + 1))
      (fun x => Loom.ticket (v (b x)) (a x)) := by
  have key (p : Bool) :
      (bool.prod (Soup.inputCodec s)).Easy s.mesoWidth S (s.loomBudget + 1) (fun x => (p, a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2 ^ (s.loomBudget + 1) :=
    (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun _ => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private lemma fp_tiny_fast (h : L.Fast row) : (tiny L.D).Fast s.mesoWidth s.loomBudget := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  have hw : (tiny L.D).len ≤ max 4 s.mesoWidth :=
    (len.trans (s.B_mono (by decide : 1 ≤ 1000))).trans (le_max_right _ _)
  refine (fast_short hw).mono ?_
  have h1 : 1 ≤ s.B 1 := s.B_pos _
  have hle : (tiny L.D).len + 1 ≤ 2 * s.B 1 := by omega
  exact hle.trans (mul_B_le s (by decide) (by decide))

/-- Direct construction of `P.soup.FastA` (all 10 fields of `FastData`). -/
private lemma fp_fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      (Codec.fin s.mesoNames).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := (bool.prod (Soup.inputCodec s)).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + s.loomBudget ≤ s.loomBudget := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : s.loomBudget ≤ s.B (10 ^ 200) := s.B_mono (ten_pow_le (by decide))
  have input : rowC.Easy s.mesoWidth rowC.src 0 id := .id _
  have self : color.env.Easy s.mesoWidth rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy s.mesoWidth rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := Codec.fin s.mesoNames
    coord := coord
    row_fast := fp_row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]
      exact s.B_mono (ten_pow_le (by decide)))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have hclog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    have h1 : 1 ≤ s.loomBudget := s.B_pos _
    refine (fast_fin _).mono ?_
    have hle : (Nat.clog 2 s.mesoNames + 3) * 3 ≤ 12 * s.B (10 ^ 20) := by
      change (Nat.clog 2 s.mesoNames + 3) * 3 ≤ 12 * s.loomBudget
      omega
    exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))
  · have hr : (bool.prod (Soup.inputCodec s)).Fast s.mesoWidth s.loomBudget := by
      refine (fast_bool.prod ((fast_word _).prod fast_bool)).mono ?_
      rw [Nat.card_fin]
      have h1 : 1 ≤ s.L := s.L_pos
      have hle : 1 + (s.L + 1 + 1) + 1 ≤ 5 * s.B (10 ^ 6) := by
        change 1 + (s.L + 1 + 1) + 1 ≤ 5 * s.L
        omega
      exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))
    have hd := (h.row_fast.prod P.sep.fast).prod fast_port
    refine (hr.sum ((fp_tiny_fast h).sum (hd.prod hd))).mono ?_
    have h1 : s.loomBudget ≤ s.mesoBudget := s.B_mono (ten_pow_le (by decide))
    have h2 : 1 ≤ s.mesoBudget := s.B_pos _
    have hle :
        3 * (s.loomBudget + (3 * (s.loomBudget +
          (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
            (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) + 5 ≤
          300 * s.B (10 ^ 100) := by
      change 3 * (s.loomBudget + (3 * (s.loomBudget +
          (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
            (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) + 5 ≤
          300 * s.mesoBudget
      omega
    exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))
  · let _ := Fintype.ofFinite L.D
    have m := fp_ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits s.mesoWidth rowC.src s.loomBudget (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun _ _ => h.charge_small _ _) (by
          rw [← Nat.card_eq_fintype_card]
          exact h.dim.trans (s.B_mono (by simp)))
    have hp (i) : (dart.prod dart).Easy s.mesoWidth rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    refine (m.sumElim (c.sumElim (emits_socketCharge hp le_rfl))).mono ?_
    have h1 : 1 ≤ s.loomBudget := s.B_pos _
    have hle :
        s.loomBudget + 1 + (s.loomBudget + 1) + (s.loomBudget + 4 * (1 + 1)) ≤
          20 * s.B (10 ^ 20) := by
      change s.loomBudget + 1 + (s.loomBudget + 1) + (s.loomBudget + 4 * (1 + 1)) ≤
        20 * s.loomBudget
      omega
    exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))
  · refine ((fp_ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono ?_
    have h1 : 1 ≤ s.loomBudget := s.B_pos _
    have hle : s.loomBudget + 1 + (s.loomBudget + 1) ≤ 4 * s.B (10 ^ 20) := by
      change s.loomBudget + 1 + (s.loomBudget + 1) ≤ 4 * s.loomBudget
      omega
    exact hle.trans (mul_B_le s (by decide) (one_add_ten_pow_le (by decide)))

lemma soup_pinCounts_zero (P : L.CutParams) (hr : L.Regular)
    (hexp : ∀ r, L.exp r = 0) (x : s.Input) :
    P.soup.pinCounts x 0 = ∑ᶠ m : L.Config x, (m.val.map L.weight).prod := by
  have hexp_soup : ∀ m : Multiset P.Row, P.soup.exponent m = 0 := fun m => by
    rw [P.soup_exponent]
    simp [hexp]
  have hwt : ∀ m : P.soup.Config x,
      (if P.soup.exponent m.val = -((0 : ℕ) : ℤ) then P.soup.weights m.val else 0) =
        ((P.flatten m).val.map L.weight).prod := fun m => by
    rw [hexp_soup m.val]
    simp [Soup.weights, Loom.CutParams.flatten, Multiset.map_map]
  simp only [Soup.pinCounts, hwt]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hr x))
    (f := fun m : L.Config x => (m.val.map L.weight).prod)

lemma exists_fpSoup (hmeso : HasMeso) (h : L.Fast row) (hr : L.Regular) (hexp : ∀ r, L.exp r = 0) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ExpZero A ∧
      ∀ x, A.pinCounts x 0 = ∑ᶠ m : L.Config x, (m.val.map L.weight).prod := by
  have hm : 2 ^ row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := hmeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fp_fastA h P ((easy_embedFin_iff hm).mpr),
    fun r => hexp (P.base r), soup_pinCounts_zero P hr hexp⟩

end SoupConstruction

/-! ## 4. From `FpCompression` on `host_slab` to `Soup` with exact mod-`p` `pinCounts` -/

section Assembly

variable {p : ℕ} [Fact p.Prime] {s : Scale}

abbrev busOf {slab : Slab s.arity}
    (c : FpCompression p s PhaseA.z 100 (fun _ : Unit => slab)) : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.gate

lemma busOf_small {slab : Slab s.arity}
    (c : FpCompression p s PhaseA.z 100 (fun _ : Unit => slab)) :
    (busOf c).Small where
  dim := c.dim
  rows := (c.tiny ()).records
  charge := (c.tiny ()).charge
  slope := fun d => by rw [c.slope_zero d]; norm_num
  limit := c.limit

lemma busOf_boundedZero {slab : Slab s.arity}
    (c : FpCompression p s PhaseA.z 100 (fun _ : Unit => slab)) :
    BoundedZero (busOf c) := by
  intro x t ht hacc
  have hacc0 : c.gate.Accept 0 (∑ pid, (c.kit ()).cost (t.2 pid).rows) := by
    simpa [Bus.Accepted, Bus.cost, busOf, ht, Scale.shift] using hacc
  exact (c.bounds (fun _ : s.pid => ()) (PhaseA.total s) (s.query x t.1) t.2 hacc0).trans
    (loomCap_ge s)

lemma exact_pinCounts_mod (hsg : SparseGenus) {F : Host s} {slab : Slab s.arity}
    (ha : PhaseA.Works slab F)
    (c : FpCompression p s PhaseA.z 100 (fun _ : Unit => slab)) (x : s.Input) :
    (F.pinCounts x 0 : ZMod p) =
      ((∑ᶠ m : (loomZero (busOf c)).Config x, (m.val.map (loomZero (busOf c)).weight).prod : ℤ) : ZMod p) := by
  rw [loomZero_weights_sum (busOf c) hsg (busOf_boundedZero c) x]
  rw [Host.pinCounts, finsum_eq_sum_of_fintype]
  simp only [Int.cast_sum, Int.cast_prod, apply_ite (Int.cast : ℤ → ZMod p), Int.cast_zero]
  apply Finset.sum_congr rfl
  intro w _
  have hval := c.exact_value (fun _ : s.pid => ()) (PhaseA.total s) (s.query x (0, w))
  have hhost :
      (∏ pid : s.pid, (F pid (x pid) 0 (w.val pid) : ZMod p)) =
        ∏ pid : s.pid, (slab.value (s.query x (0, w) pid) : ZMod p) := by
    apply Finset.prod_congr rfl
    intro pid _
    have hw := ha (s.invoke x (0, w) pid)
    change (F.run (s.invoke x (0, w) pid) : ZMod p) = _
    rw [← hw]
    rfl
  rw [hhost, hval]
  unfold bundleMod
  convert rfl

end Assembly

end PhaseAImpl

/-- Complete proof of Stage 3→4 Phase A (`compression_to_phaseA_proved`). -/
theorem compression_to_phaseA_proved {p : ℕ} [Fact p.Prime]
    (h : CharPTensorPrice.FpHasCompression p) :
    CharPTensorPrice.FpPhaseA p := by
  have hsg : Diagonal.SparseGenus := Diagonal.SparseGenus.assemblyStep
  have hnum : Diagonal.Graded.Numeric := Diagonal.Graded.Numeric.assemblyStep
  have hmeso : Diagonal.HasMeso := @Diagonal.HasMeso.assemblyStep hnum
  obtain ⟨T, hcomp⟩ := h Diagonal.PhaseA.p Diagonal.PhaseA.z 100 le_rfl
  refine ⟨T, fun s hs F hf => ?_⟩
  obtain ⟨slab, hsmall, hworks⟩ := Diagonal.PhaseA.host_slab hf
  obtain ⟨c⟩ := hcomp s hs (fun _ : Unit => slab)
    (fun _ => Diagonal.PhaseA.arity_pos s) (fun _ => hsmall)
  let B := PhaseAImpl.busOf c
  obtain ⟨A, hAs, hAf, hAz, hApin⟩ :=
    PhaseAImpl.exists_fpSoup hmeso
      (PhaseAImpl.loomZero_fast B (PhaseAImpl.busOf_small c))
      (PhaseAImpl.loomZero_regular B hsg)
      (PhaseAImpl.loomZero_exp B)
  refine ⟨A, hAs, hAf, hAz, fun x => ?_⟩
  rw [hApin x]
  exact PhaseAImpl.exact_pinCounts_mod hsg hworks c x

end CharPTensorPrice
