import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.Transfer
import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.FastArithSound

namespace Conjectures.Erdos.P1045.FastProfileSound

open FastCore FastArithSound Real

noncomputable section

def grid : ℝ := Real.pi / 324

def alpha (spec : ProfileSpec) := (spec.alpha : ℝ) / 10000
def gamma (spec : ProfileSpec) := (spec.gamma : ℝ) / 1000

theorem grid_bounds : 0 < grid ∧ grid ≤ scaled highG ∧ 2 * grid < 1 / 45 := by
  unfold grid scaled
  rw [unit_cast, show highG = 96962737 by decide]
  norm_num
  constructor
  · positivity
  constructor <;> linarith [pi_bracket.2]

theorem right_constant : (0.995 : ℝ) ^ 2 > 1 - 0.19 * Real.cos 1.3 ^ 2 := by
  have hh := (abs_lt.mp (raw_sound (num := 414) (den := 1000) (by decide) (by decide)).2).2
  have h1 : 260000000100 ≤ rawCos (414 * piG / 1000) := by decide
  have h2 : (260000000100 : ℝ) ≤ rawCos (414 * piG / 1000) := by exact_mod_cast h1
  have h3 : 1.3 ≤ angle 1000 414 := by unfold angle; norm_num; linarith [pi_bracket.1]
  have h4 : angle 1000 414 ≤ Real.pi := by unfold angle; norm_num; linarith [Real.pi_pos]
  have hc : (0.26 : ℝ) ≤ Real.cos 1.3 := by
    apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h4 h3)
    linarith
  nlinarith

theorem tail_constant {spec : ProfileSpec} (ha : spec.alpha = 3061) :
    Real.pi / 2 < alpha spec * Real.log (1 + Real.cos (2 * grid) / (2 * grid * alpha spec)) := by
  have h0 := grid_bounds.1
  have hh := (abs_lt.mp (raw_sound (num := 2) (den := 324) (by decide) (by decide)).2).2
  have h1 : 999800000100 ≤ rawCos (2 * piG / 324) := by decide
  have h2 : (999800000100 : ℝ) ≤ rawCos (2 * piG / 324) := by exact_mod_cast h1
  have h3 : angle 324 2 = 2 * grid := by unfold angle grid; push_cast; ring
  rw [h3] at hh
  have hc : (0.9998 : ℝ) ≤ Real.cos (2 * grid) := by linarith
  let den := 2 * 3061 * 96962737
  let num := den + 10000 * 9998000000
  have hlog := reduceLog_sound num den 40 (by unfold den; decide) (by unfold num den; decide)
  have hr : 15707963268 * 10000 ≤ 3061 * reduceLog num den 40 := by unfold num den; decide
  have hr' : (15707963268 : ℝ) * 10000 ≤ 3061 * (reduceLog num den 40 : ℝ) := by exact_mod_cast hr
  rw [unit_cast] at hlog
  have hu : grid ≤ 96962737 / 10000000000 := by unfold grid; linarith [pi_bracket.2]
  have hb : (num : ℝ) / den ≤ 1 + Real.cos (2 * grid) / (2 * grid * (3061 / 10000)) := by
    norm_num [num, den]
    field_simp
    linarith
  have hmono := Real.log_le_log (by unfold num den; positivity) hb
  unfold alpha
  rw [ha]
  norm_num only [Nat.cast_ofNat]
  apply lt_of_lt_of_le half_bracket.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (hlog.trans hmono) (by norm_num : (0 : ℝ) ≤ 3061 / 10000))
  change ((15707963267 : ℝ) + 1) / 10000000000 ≤
    (3061 / 10000 : ℝ) * ((reduceLog num den 40 : ℝ) / 10000000000)
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by norm_num), div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num)]
  norm_num at hr' ⊢
  exact hr'

theorem bound_le {num : ℕ} (h : num < limit) : scaled num ≤ 1 :=
  (scaled_le (show num ≤ unit from h.le.trans (by decide : limit ≤ unit))).trans_eq scaled_unit

def Between (left right first last : ℕ) : Prop :=
  0 < scaled left ∧ scaled left < scaled right ∧ scaled right < 1 ∧
  0 < Phi (scaled right) ∧ max (scaled first) (scaled last) *
    (1 + (scaled right - scaled left) ^ 2 / (8 * scaled left ^ 2 * Phi (scaled right))) ≤ 1

theorem bridge_sound {left right first last : ℕ} (hl : 0 < left) (hr : right < unit)
    (h : bridge left right first last) : Between left right first last := by
  simp only [bridge, decide_eq_true_eq] at h
  obtain ⟨hw,hphi,hcost⟩ := h
  have hu := unit_pos
  have hp : scaled (phi right) ≤ Phi (scaled right) := phi_sound (hl.trans hw) hr.le
  have hpos := scaled_pos hphi
  refine ⟨scaled_pos hl, scaled_lt hw, (scaled_lt hr).trans_eq scaled_unit, hpos.trans_le hp, ?_⟩
  have hh : max (scaled first) (scaled last) = scaled (max first last) := by
    rcases le_total first last with he | he
    · rw [max_eq_right he, max_eq_right (scaled_le he)]
    · rw [max_eq_left he, max_eq_left (scaled_le he)]
  rw [hh]
  have hv := scaled_pos hl
  have hlo : 0 ≤ scaled (max first last) := by unfold scaled; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1)
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8 * scaled left ^ 2)))) hlo)
  apply le_trans _ (bound_le hcost)
  have hc := up_bounds (max first last * (right - left) * (right - left) * unit)
    (den := 8 * left * left * phi right) (by positivity)
  unfold scaled
  rw [Nat.cast_add, add_div, mul_add, mul_one]
  apply add_le_add le_rfl
  apply le_trans _ (div_le_div_of_nonneg_right hc (Nat.cast_nonneg unit : (0 : ℝ) ≤ unit))
  simp only [Nat.cast_mul, Nat.cast_sub hw.le, Nat.cast_ofNat]
  field_simp
  exact le_of_eq (by ring)

inductive Path : ℕ → ℕ → List ℕ → List ℕ → Prop where
  | finish {cost last : ℕ} : scaled last ≤ 1 → Path 9950000000 cost [unit] [last]
  | link {prev next cost price : ℕ} {tail values : List ℕ} :
    Between prev next cost price → scaled price ≤ 1 → Path next price tail values →
      Path prev cost (next :: tail) (price :: values)

theorem path_sound (prev cost : ℕ) (points bounds : List ℕ) (hp : 0 < prev)
    (h : bridges prev cost points bounds) : Path prev cost points bounds := by
  induction points generalizing prev cost bounds with
  | nil => cases bounds <;> simp [bridges] at h
  | cons next tail ih =>
    cases bounds with
    | nil => simp [bridges] at h
    | cons price rest =>
      by_cases he : tail = [] ∧ rest = []
      · obtain ⟨rfl,rfl⟩ := he
        simp only [bridges,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        rw [h.1.1,h.1.2]
        exact .finish (bound_le h.2)
      · have hb : ((next < unit ∧ price < limit) ∧ bridge prev next cost price = true) ∧
            bridges next price tail rest = true := by
          cases tail <;> cases rest <;> simp_all only [bridges, Bool.and_eq_true, decide_eq_true_eq,
            and_self, not_true_eq_false]
        have hm := bridge_sound hp hb.1.1.1 hb.1.2
        have ht := hb.1.2
        simp only [bridge, decide_eq_true_eq] at ht
        exact .link hm (bound_le hb.1.1.2) (ih next price rest (hp.trans ht.1) hb.2)

def Chain (tags bounds : List ℕ) := ∃ low price tail values,
  tags = 0 :: 7000000 :: tail ∧ bounds = low :: price :: values ∧
  scaled low ≤ 1 ∧ scaled price ≤ 1 ∧ Path 7000000 price tail values

theorem chain_sound (tags bounds : List ℕ) (h : allBridges tags bounds) : Chain tags bounds := by
  unfold allBridges at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [h.1.1.1,h.1.1.2] at *
    exact ⟨_,_,_,_,rfl,rfl,bound_le h.1.2.1,bound_le h.1.2.2,path_sound _ _ _ _ (by decide) h.2⟩
  · contradiction

def balances (spec : ProfileSpec) := balance 0 ⟨0,0,0,0,true⟩ spec.records

def MassTestsReal (spec : ProfileSpec) := ∀ parent ∈ Finset.Icc 2 163,
  let state := balances spec
  let row := field state.diagonal (96 * parent) 96
  let arrivals := field state.incoming (96 * parent) 96
  (arrivals : ℝ) / unit + (spec.den : ℝ) * scaled (up FastCore.sq (profileAngle parent).sn) < row

theorem mass_at {state : Balance} {den count parent : ℕ} (h : massTests state den count)
    (hl : 2 ≤ parent) (hh : parent ≤ count + 1) :
    field state.diagonal (96 * parent) 96 * unit >
      field state.incoming (96 * parent) 96 + den * up FastCore.sq (profileAngle parent).sn := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [massTests,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : parent = count + 2
    · subst parent; exact h.1
    · exact ih h.2 (by omega)

theorem mass_real {spec : ProfileSpec} (h : massTests (balances spec) spec.den 162) : MassTestsReal spec := by
  intro parent hp
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hp
  have ha := mass_at h hl hh
  dsimp only [scaled]
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by exact_mod_cast unit_pos : (0 : ℝ) < unit)]
  exact_mod_cast ha

def capUnits (spec : ProfileSpec) := up (highG * highG *
  (up FastCore.sq (profileAngle 1).sn + up (2 * (balances spec).rowOne * unit) spec.den)) FastCore.sq

structure DecodedHeader (spec : ProfileSpec) : Prop where
  order : spec.order = 324
  tailFactor : spec.alpha = 3061
  capacityFactor : spec.gamma = 1605
  denominator : spec.den = 100000000
  lengths : spec.records.length = 603 ∧ spec.tags.length = 59 ∧ spec.bounds.length = 59
  verified : (balances spec).valid
  positions : (balances spec).count = 1173
  rows : MassTestsReal spec
  capacity : scaled (capUnits spec) ≤ gamma spec
  shortLag : 2 * grid < 1 / 45
  tail : Real.pi / 2 < alpha spec * Real.log (1 + Real.cos (2 * grid) / (2 * grid * alpha spec))
  right : (0.995 : ℝ) ^ 2 > 1 - 0.19 * Real.cos 1.3 ^ 2
  first : scaled (ray spec 0 0) ≤ 1
  bridges : Chain spec.tags spec.bounds

theorem decode_header {spec : ProfileSpec} (h : checkProfileHeader spec = true) : DecodedHeader spec := by
  simp only [checkProfileHeader,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho,ha⟩,hg⟩,hd⟩,hr⟩,ht⟩,hb⟩,hv⟩,hc⟩,hm⟩,hs⟩,hi⟩ := h
  refine ⟨ho,ha,hg,hd,⟨hr,ht,hb⟩,hv,hc,mass_real hm,?_,grid_bounds.2.2,tail_constant ha,
    right_constant,bound_le hs.2.2.2.2.2.2.2,chain_sound _ _ hi⟩
  have he : 1000 * capUnits spec < spec.gamma * unit := hs.1
  rw [scaled,gamma,div_le_div_iff₀ (by exact_mod_cast unit_pos : (0 : ℝ) < unit) (by norm_num),mul_comm]
  exact_mod_cast he.le

def priceInputs (spec : ProfileSpec) (idx : ℕ) (words : List ℕ) : Prices :=
  let point := spec.tags[idx]?.getD (unit + 1)
  let divisor := if point == unit then unit else phi (max 7000000 point)
  ⟨point, divisor * spec.den, unpackTrials words.tail, words.headD 0⟩

def aggregates (spec : ProfileSpec) (idx : ℕ) (words : List ℕ) : Sums :=
  sums (priceInputs spec idx words) ⟨0,0,true⟩ spec.records

def quadratic (cells cell degree : ℕ) : ℕ :=
  match degree with
  | 0 => hat cells cell 2
  | 1 => up (hat cells cell 3 + hat cells (cell + 1) 1) 2
  | 2 => hat cells (cell + 1) 2
  | _ => 0

def ceilingAt (bound cell degree : ℕ) : ℕ :=
  if cell = 0 ∧ degree = 0 then limit - 1 else bound

def raised (cell : ℕ) := (profileAngle cell).sx + up (highG * (profileAngle cell).cx) unit

def cubic (spec : ProfileSpec) (cells cell degree : ℕ) : ℝ :=
  2 / 3 * (((↑(3 - degree : ℕ)) : ℝ) * scaled (profileAngle cell).sx * scaled (quadratic cells cell degree) +
    degree * scaled (raised cell) * scaled (quadratic cells cell (degree - 1))) + scaled (ray spec cell degree)

theorem cell_at {spec : ProfileSpec} {cells bound count cell : ℕ} (h : cellTests spec cells bound count)
    (hc : cell < count) : cellTest spec cells bound cell := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [cellTests, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with he | ht
    · subst cell; exact h.1
    · exact ih h.2 ht

theorem cubic_round {num tail bound : ℕ} (h : up num (3 * unit) + tail ≤ bound) :
    (num : ℝ) / (3 * unit) / unit + scaled tail ≤ scaled bound := by
  have hu := unit_pos
  have hr := up_bounds num (den := 3 * unit) (by positivity)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hr
  apply (add_le_add (div_le_div_of_nonneg_right hr (Nat.cast_nonneg unit)) (le_refl (scaled tail))).trans
  have hi := scaled_le h
  unfold scaled at hi ⊢
  rwa [Nat.cast_add, add_div] at hi

theorem cell_real {spec : ProfileSpec} {cells bound cell degree : ℕ}
    (h : cellTest spec cells bound cell) (hd : degree < 4) :
    cubic spec cells cell degree ≤ scaled (ceilingAt bound cell degree) := by
  simp only [cellTest,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hz,ho,ht,hth⟩ := h
  interval_cases degree
  · convert cubic_round hz using 1
    · simp [cubic,quadratic,scaled]; ring
    · simp [ceilingAt]
  · convert cubic_round ho using 1
    · simp [cubic,quadratic,scaled,raised]; ring
    · simp [ceilingAt]
  · convert cubic_round ht using 1
    · simp [cubic,quadratic,scaled,raised]; ring
    · simp [ceilingAt]
  · convert cubic_round hth using 1
    · simp [cubic,quadratic,scaled,raised]; ring
    · simp [ceilingAt]

def PackedTagFacts (spec : ProfileSpec) (idx : ℕ) : Prop :=
  idx < 59 ∧ spec.tags[idx]?.getD (unit + 1) ≤ unit ∧ spec.bounds[idx]?.getD unit < limit ∧
  ∃ words : List ℕ, let state := aggregates spec idx words
    state.valid ∧ state.count = 1173 ∧ ∀ cell < 162, ∀ degree < 4,
      cubic spec state.cells cell degree ≤ scaled (ceilingAt (spec.bounds[idx]?.getD unit) cell degree)

theorem decode_tag {spec : ProfileSpec} {idx : ℕ} {words : List ℕ}
    (h : checkProfileTag spec idx words = true) : PackedTagFacts spec idx := by
  simp only [checkProfileTag,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi,hp,hb,_⟩,hv⟩,hc⟩,ht⟩ := h
  exact ⟨hi,hp,hb,words,hv,beq_iff_eq.mp hc,fun _ hcell _ hd => cell_real (cell_at ht hcell) hd⟩

open Finset

def Enc (bits data : ℕ) (digits : ℕ → ℕ) : Prop := ∀ count : ℕ, ∃ high : ℕ,
  data = (∑ slot ∈ range count, digits slot * 2 ^ (bits * slot)) + 2 ^ (bits * count) * high

theorem enc_zero (bits : ℕ) : Enc bits 0 (fun _ => 0) := by
  intro count
  exact ⟨0,by simp⟩

theorem enc_single (bits pos value : ℕ) :
    Enc bits (value <<< (bits * pos)) (fun slot => if pos = slot then value else 0) := by
  intro count
  simp only [Nat.shiftLeft_eq,ite_mul,zero_mul,sum_ite_eq,mem_range]
  split
  · exact ⟨0,by simp⟩
  · refine ⟨value * 2 ^ (bits * (pos - count)), ?_⟩
    rw [zero_add,mul_left_comm,← pow_add,← Nat.left_distrib,Nat.add_sub_of_le (by omega)]

theorem Enc.add {bits first last : ℕ} {left right : ℕ → ℕ}
    (hl : Enc bits first left) (hr : Enc bits last right) :
    Enc bits (first + last) (fun slot => left slot + right slot) := by
  intro count
  obtain ⟨high,he⟩ := hl count
  obtain ⟨more,hm⟩ := hr count
  refine ⟨high + more, ?_⟩
  simp only [he,hm,add_mul,sum_add_distrib,mul_add]
  ac_rfl

theorem Enc.read {bits data : ℕ} {digits : ℕ → ℕ} (he : Enc bits data digits)
    (hb : ∀ slot, digits slot < 2 ^ bits) (slot : ℕ) : field data (bits * slot) bits = digits slot := by
  obtain ⟨high,hh⟩ := he (slot + 1)
  rw [sum_range_succ,Nat.mul_succ,pow_add] at hh
  refine field_decode (low := ∑ idx ∈ range slot, digits idx * 2 ^ (bits * idx))
    (high := high) (by rw [hh]; ring) ?_ (hb slot)
  clear hh
  induction slot with
  | zero => simp
  | succ slot ih =>
    rw [sum_range_succ,Nat.mul_succ,pow_add]
    calc
      _ < 2 ^ (bits * slot) + digits slot * 2 ^ (bits * slot) := Nat.add_lt_add_right ih _
      _ = 2 ^ (bits * slot) * (digits slot + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hb slot)

structure Entry where
  base : ℕ
  lag : ℕ
  weight : ℕ

def Entry.flip (ent : Entry) : Entry := ⟨ent.lag,ent.base,ent.weight⟩

def Entry.good (ent : Entry) := 1 ≤ ent.base ∧ 1 ≤ ent.lag ∧ ent.base + ent.lag ≤ 163 ∧
  0 < ent.weight ∧ ent.weight < 281474976710656 ∧ (ent.lag + 2) * highG < 13000000000 ∧
  (ent.base + 2) * highG < 13000000000

def Entry.key (ent : Entry) := 256 * min ent.base ent.lag + max ent.base ent.lag

def Entry.pair (ent : Entry) := (ent.base,ent.lag)

def unpack (word : ℕ) : Entry := ⟨word % 256, field word 8 8,word >>> 16⟩

def ordered : List ℕ → List Entry
  | [] => []
  | word :: tail =>
    let ent := unpack word
    ent :: (if ent.base == ent.lag then ordered tail else ent.flip :: ordered tail)

def flow (state : Balance) (ent : Entry) := addMass ent.base ent.lag ent.weight state

structure OrderFacts (prev : ℕ) (items : List Entry) : Prop where
  regular : ∀ ent ∈ items, ent.good
  later : ∀ ent ∈ items, prev < ent.key
  distinct : (items.map Entry.pair).Nodup

theorem balance_order (prev : ℕ) (state : Balance) (words : List ℕ)
    (hv : (balance prev state words).valid) : OrderFacts prev (ordered words) ∧
    balance prev state words = (ordered words).foldl flow state := by
  induction words generalizing state prev with
  | nil => exact ⟨⟨by simp [ordered],by simp [ordered],by simp [ordered]⟩,rfl⟩
  | cons word tail ih =>
    let ent := unpack word
    let key := 256 * ent.base + ent.lag
    let next := if ent.base == ent.lag then flow state ent else flow (flow state ent) ent.flip
    rw [balance] at hv ⊢
    split at hv
    next h =>
      rw [ite_eq_left h]
      change prev < key ∧ 1 ≤ ent.base ∧ ent.base ≤ ent.lag ∧ ent.base + ent.lag ≤ 163 ∧
        0 < ent.weight ∧ ent.weight < 281474976710656 ∧ (ent.lag+2)*highG < 13000000000 at h
      obtain ⟨ho,he⟩ := ih key next hv
      have hk : ent.key = key := by simp [Entry.key,key,min_eq_left h.2.2.1,max_eq_right h.2.2.1]
      have hf : ent.flip.key = key := by simpa [Entry.key,Entry.flip,min_comm,max_comm] using hk
      have hg : ent.good := by
        exact ⟨h.2.1,by omega,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.2.2.1 2)) h.2.2.2.2.2.2⟩
      have hfg : ent.flip.good := by simp only [Entry.good,Entry.flip] at hg ⊢; omega
      have fresh (item : Entry) (hi : item.key = key) : item.pair ∉ (ordered tail).map Entry.pair := by
        intro hin
        obtain ⟨old,hm,hp⟩ := List.mem_map.mp hin
        have ht := ho.later old hm
        have hq : old.key = item.key := by
          simp only [Entry.pair,Prod.mk.injEq] at hp
          simp [Entry.key,hp.1,hp.2]
        omega
      have later := fun old hm => lt_trans h.1 (ho.later old hm)
      rw [ordered]
      change OrderFacts prev (ent :: (if ent.base == ent.lag then ordered tail else ent.flip :: ordered tail)) ∧
        balance key next tail = (ent :: (if ent.base == ent.lag then ordered tail else
          ent.flip :: ordered tail)).foldl flow state
      rw [he]
      by_cases eq : ent.base = ent.lag
      · simp only [beq_iff_eq,ite_eq_left eq,List.foldl_cons,next]
        refine ⟨⟨?_,?_,List.nodup_cons.mpr ⟨fresh ent hk,ho.distinct⟩⟩,trivial⟩
        · simpa only [List.forall_mem_cons] using And.intro hg ho.regular
        · simpa only [List.forall_mem_cons] using And.intro (h.1.trans_eq hk.symm) later
      · simp only [beq_iff_eq,ite_eq_right eq,List.foldl_cons,next]
        have hne : ent.pair ≠ ent.flip.pair := fun hi => eq (congrArg Prod.fst hi)
        refine ⟨⟨?_,?_,?_⟩,trivial⟩
        · simpa only [List.forall_mem_cons] using And.intro hg (And.intro hfg ho.regular)
        · simpa only [List.forall_mem_cons] using And.intro (h.1.trans_eq hk.symm)
            (And.intro (h.1.trans_eq hf.symm) later)
        · simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
          exact ⟨⟨hne,fresh ent hk⟩,fresh ent.flip hf,ho.distinct⟩
    next => contradiction

def massD (slot : ℕ) (ent : Entry) := if ent.base + ent.lag = slot then ent.weight else 0
def massI (slot : ℕ) (ent : Entry) :=
  if ent.base = slot then 2 * ent.weight * (profileAngle (ent.lag - 2)).cx else 0
def massOne (ent : Entry) := if ent.base = 1 then ent.weight else 0

theorem flow_acc (items : List Entry) (state : Balance) :
    let result := items.foldl flow state
    result.count = state.count + items.length ∧
    result.rowOne = state.rowOne + (items.map massOne).sum ∧
    ∃ diag inc, result.diagonal = state.diagonal + diag ∧ result.incoming = state.incoming + inc ∧
      Enc 96 diag (fun slot => (items.map (massD slot)).sum) ∧
      Enc 96 inc (fun slot => (items.map (massI slot)).sum) := by
  induction items generalizing state with
  | nil => exact ⟨rfl,rfl,0,0,rfl,rfl,enc_zero _,enc_zero _⟩
  | cons ent tail ih =>
    obtain ⟨hc,ho,diag,inc,hd,hi,he,hf⟩ := ih (flow state ent)
    simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons]
    refine ⟨?_,?_,_,_,?_,?_,(enc_single 96 (ent.base+ent.lag) ent.weight).add he,
      (enc_single 96 ent.base (2 * ent.weight * (profileAngle (ent.lag - 2)).cx)).add hf⟩
    · rw [hc]; simp only [flow,addMass]; omega
    · rw [ho]; simp only [flow,addMass,massOne,beq_iff_eq,add_assoc]
    · rw [hd]; exact add_assoc _ _ _
    · rw [hi]; exact add_assoc _ _ _

theorem cx_le (idx : ℕ) : (profileAngle idx).cx ≤ unit := by
  unfold profileAngle
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem bounded_sum {items : List Entry} {fn : Entry → ℕ} {cap : ℕ}
    (h : ∀ ent ∈ items, fn ent ≤ cap) : (items.map fn).sum ≤ items.length * cap := by
  induction items with
  | nil => simp
  | cons ent tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (tail.length * cap)]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun _ hm => h _ (.tail _ hm)))

structure BalanceFacts (spec : ProfileSpec) : Prop where
  entries : OrderFacts 0 (ordered spec.records)
  size : (ordered spec.records).length = 1173
  row : (balances spec).rowOne = ((ordered spec.records).map massOne).sum
  diagonal : ∀ slot, field (balances spec).diagonal (96 * slot) 96 =
    ((ordered spec.records).map (massD slot)).sum
  incoming : ∀ slot, field (balances spec).incoming (96 * slot) 96 =
    ((ordered spec.records).map (massI slot)).sum

theorem balance_sound {spec : ProfileSpec} (hh : checkProfileHeader spec = true) : BalanceFacts spec := by
  have dec := decode_header hh
  obtain ⟨ho,he⟩ := balance_order 0 ⟨0,0,0,0,true⟩ spec.records dec.verified
  obtain ⟨hc,hr,diag,inc,hd,hi,he1,he2⟩ := flow_acc (ordered spec.records) ⟨0,0,0,0,true⟩
  rw [← he] at hc hr hd hi
  simp only [Nat.zero_add] at hc hr hd hi
  have hl := hc.symm.trans dec.positions
  refine ⟨ho,hl,hr,?_,?_⟩
  · unfold balances
    rw [hd]
    apply he1.read
    intro slot
    refine lt_of_le_of_lt (bounded_sum (cap := 281474976710656) ?_) ?_
    · intro ent hm
      have hw := (ho.regular ent hm).2.2.2.2.1
      unfold massD
      split <;> omega
    · rw [hl]; decide
  · unfold balances
    rw [hi]
    apply he2.read
    intro slot
    refine lt_of_le_of_lt (bounded_sum (cap := 2 * 281474976710656 * unit) ?_) ?_
    · intro ent hm
      have hw := (ho.regular ent hm).2.2.2.2.1
      unfold massI
      split
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hw.le) (cx_le _)
      · exact Nat.zero_le _
    · rw [hl]; decide

def wt (items : List Entry) (base lag : ℕ) :=
  (items.map (fun ent => if ent.pair = (base,lag) then ent.weight else 0)).sum

def P (spec : ProfileSpec) (base lag : ℕ) : ℝ := (wt (ordered spec.records) base lag : ℝ) / spec.den

theorem wt_add (ent : Entry) (items : List Entry) (base lag : ℕ) :
    wt (ent :: items) base lag = (if ent.pair = (base,lag) then ent.weight else 0) + wt items base lag := by
  simp [wt]

theorem wt_symm (words : List ℕ) (base lag : ℕ) : wt (ordered words) base lag = wt (ordered words) lag base := by
  induction words with
  | nil => rfl
  | cons word tail ih =>
    rw [ordered]
    split
    next he =>
      have h := beq_iff_eq.mp he
      simp only [wt_add,Entry.pair,Prod.mk.injEq,h,and_comm,ih]
    next =>
      simp only [wt_add,Entry.pair,Prod.mk.injEq,Entry.flip,ih]
      simp only [and_comm]
      ac_rfl

theorem wt_none {items : List Entry} {base lag : ℕ} (h : (base,lag) ∉ items.map Entry.pair) :
    wt items base lag = 0 := by
  induction items with
  | nil => rfl
  | cons ent tail ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [wt_add,ite_eq_right (Ne.symm h.1),ih h.2,zero_add]

theorem wt_at {items : List Entry} {ent : Entry} (hd : (items.map Entry.pair).Nodup)
    (hm : ent ∈ items) : wt items ent.base ent.lag = ent.weight := by
  induction items with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨hf,ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [wt_add,ite_eq_left (show ent.pair = (ent.base,ent.lag) from rfl),wt_none hf,add_zero]
    · have hn : head.pair ≠ ent.pair := fun he => hf (he.symm ▸ List.mem_map_of_mem hm)
      rw [wt_add,ite_eq_right (show head.pair ≠ (ent.base,ent.lag) from hn),zero_add,ih ht hm]

theorem wt_support {spec : ProfileSpec} {base lag : ℕ} (h : P spec base lag ≠ 0) :
    ∃ ent ∈ ordered spec.records, ent.pair = (base,lag) := by
  apply List.mem_map.mp
  by_contra hn
  simp [P,wt_none hn] at h

theorem wt_row {items : List Entry} (hg : ∀ ent ∈ items, ent.good) (base : ℕ) (fn : ℕ → ℕ) :
    ∑ lag ∈ Icc 1 162, wt items base lag * fn lag =
      (items.map fun ent => if ent.base = base then ent.weight * fn ent.lag else 0).sum := by
  induction items with
  | nil => simp [wt]
  | cons ent tail ih =>
    have h := hg ent (.head _)
    have hm : ent.lag ∈ Icc 1 162 := mem_Icc.mpr ⟨h.2.1,by have := h.1; have := h.2.2.1; omega⟩
    simp only [wt_add,add_mul,sum_add_distrib,ih (fun _ hin => hg _ (.tail _ hin)),List.map_cons,List.sum_cons]
    by_cases he : ent.base = base
    · simp [Entry.pair,he,ite_mul,sum_ite_eq,hm]
    · simp [Entry.pair,he]

theorem wt_diag {items : List Entry} (hg : ∀ ent ∈ items, ent.good) (slot : ℕ) :
    ∑ base ∈ Icc 1 162, ∑ lag ∈ Icc 1 162, (if base + lag = slot then wt items base lag else 0) =
      (items.map (massD slot)).sum := by
  induction items with
  | nil => simp [wt]
  | cons ent tail ih =>
    have h := hg ent (.head _)
    have hb : ent.base ∈ Icc 1 162 := mem_Icc.mpr ⟨h.1,by have := h.2.1; have := h.2.2.1; omega⟩
    have hl : ent.lag ∈ Icc 1 162 := mem_Icc.mpr ⟨h.2.1,by have := h.1; have := h.2.2.1; omega⟩
    have distribute (cond : Prop) [Decidable cond] (num den : ℕ) :
        (if cond then num + den else 0) = (if cond then num else 0) + (if cond then den else 0) := by
      split <;> simp
    simp only [wt_add,distribute,sum_add_distrib,ih (fun _ hin => hg _ (.tail _ hin)),
      List.map_cons,List.sum_cons]
    apply congrArg (· + (tail.map (massD slot)).sum)
    rw [sum_eq_single_of_mem ent.base hb]
    · rw [sum_eq_single_of_mem ent.lag hl]
      · simp [massD,Entry.pair]
      · intro lag _ hn; simp [Entry.pair,Ne.symm hn]
    · intro base _ hn; simp [Entry.pair,Ne.symm hn]

theorem balance_row {spec : ProfileSpec} (hb : BalanceFacts spec) :
    (balances spec).rowOne = ∑ lag ∈ Icc 1 162, wt (ordered spec.records) 1 lag := by
  rw [hb.row]
  unfold massOne
  simpa using (wt_row hb.entries.regular 1 (fun _ => 1)).symm

theorem balance_incoming {spec : ProfileSpec} (hb : BalanceFacts spec) (slot : ℕ) :
    field (balances spec).incoming (96 * slot) 96 =
    ∑ lag ∈ Icc 1 162, wt (ordered spec.records) slot lag * (2 * (profileAngle (lag - 2)).cx) := by
  rw [hb.incoming,wt_row hb.entries.regular]
  unfold massI
  simp [mul_assoc,mul_comm]

theorem angle_grid (idx : ℕ) : angle 324 idx = idx * grid := by
  unfold angle grid
  push_cast
  ring

theorem grid_mono {idx top : ℕ} (h : idx ≤ top) : (idx : ℝ) * grid ≤ top * grid :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) grid_bounds.1.le

theorem grid_end : (162 : ℝ) * grid = π / 2 := by unfold grid; ring

theorem grid_trig {idx : ℕ} (hi : idx ≤ 162) :
    scaled (profileAngle idx).sn ≤ sin (idx * grid) ∧ sin (idx * grid) ≤ scaled (profileAngle idx).sx ∧
    scaled (profileAngle idx).cn ≤ cos (idx * grid) ∧ cos (idx * grid) ≤ scaled (profileAngle idx).cx := by
  by_cases hz : idx = 0
  · simp [hz,profileAngle,scaled,unit_cast]
  rw [← angle_grid,profileAngle,ite_eq_right (by simpa using hz)]
  exact atIndex_trig 324 164 idx (by decide) (by omega) (by omega)

theorem grid_min : (9 : ℝ) / 1000 < grid := by unfold grid; linarith [pi_bracket.1]

theorem grid_sine : 1 / (1000 : ℝ) < sin grid := by
  have h := (grid_trig (by decide : 1 ≤ 162)).1
  rw [Nat.cast_one,one_mul] at h
  refine lt_of_lt_of_le ?_ h
  rw [scaled,unit_cast,show (profileAngle 1).sn = 96961215 by decide +kernel]
  norm_num

theorem grid_sn {idx : ℕ} (hi : 1 ≤ idx) (hu : idx ≤ 162) : 0 < (profileAngle idx).sn := by
  have hm : grid ≤ (idx : ℝ) * grid := by simpa using grid_mono hi
  have hs := grid_sine.trans_le ((Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [grid_bounds.1,Real.pi_pos]) ((grid_mono hu).trans_eq (by simpa using grid_end)) hm).trans
    (grid_trig hu).2.1)
  rw [scaled,unit_cast] at hs
  have hf : 3 < (profileAngle idx).sx := by exact_mod_cast (show (3 : ℝ) < (profileAngle idx).sx by linarith)
  rw [profileAngle,ite_eq_right (by simp; omega)] at hf ⊢
  simp only [atIndex] at hf ⊢
  omega

theorem final_sine : scaled (profileAngle 163).sn ≤ sin ((163 : ℕ) * grid) ∧
    0 < (profileAngle 163).sn := by
  have he : (163 : ℝ) * grid = π - (161 : ℕ) * grid := by unfold grid; push_cast; ring
  have hn : (profileAngle 163).sn = (profileAngle 161).sn := by decide +kernel
  rw [hn,Nat.cast_ofNat,he,sin_pi_sub]
  exact ⟨(grid_trig (by decide : 161 ≤ 162)).1,grid_sn (by decide) (by decide)⟩

theorem recip_sin {idx : ℕ} (hl : 1 ≤ idx) (hu : idx ≤ 163) :
    1 / sin (idx * grid) ≤ scaled (up FastCore.sq (profileAngle idx).sn) := by
  have hh : scaled (profileAngle idx).sn ≤ sin (idx * grid) ∧ 0 < (profileAngle idx).sn := by
    by_cases he : idx = 163
    · subst idx; exact final_sine
    · exact ⟨(grid_trig (by omega : idx ≤ 162)).1,grid_sn hl (by omega)⟩
  apply (one_div_le_one_div_of_le (scaled_pos hh.2) hh.1).trans
  apply le_trans _ (div_le_div_of_nonneg_right (up_bounds FastCore.sq hh.2) (Nat.cast_nonneg unit))
  have hp := hh.2
  have hu := unit_pos
  simp only [scaled,FastCore.sq,Nat.cast_mul]
  field_simp
  exact le_rfl

theorem P_nonneg (spec : ProfileSpec) (base lag : ℕ) : 0 ≤ P spec base lag := by unfold P; positivity

theorem P_support {spec : ProfileSpec} (hb : BalanceFacts spec) {base lag : ℕ} (h : P spec base lag ≠ 0) :
    1 ≤ base ∧ 1 ≤ lag ∧ base + lag ≤ 163 ∧ ((lag + 2 : ℕ) : ℝ) * grid < 13 / 10 := by
  obtain ⟨ent,hm,hp⟩ := wt_support h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  have hg := hb.entries.regular ent hm
  refine ⟨hg.1,hg.2.1,hg.2.2.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left grid_bounds.2.1
    (Nat.cast_nonneg _)) ?_⟩
  rw [scaled,unit_cast,← mul_div_assoc]
  have ht : ((ent.lag + 2 : ℕ) : ℝ) * highG < 13000000000 := by exact_mod_cast hg.2.2.2.2.2.1
  linarith

theorem real_mass {spec : ProfileSpec} (dec : DecodedHeader spec) (hb : BalanceFacts spec)
    (slot : ℕ) (hs : slot ∈ Icc 2 163) :
    1 / sin (slot * grid) + 2 * ∑ lag ∈ Icc 1 162, P spec slot lag * cos (((lag - 2 : ℕ) : ℝ) * grid) ≤
      ∑ base ∈ Icc 1 162, ∑ lag ∈ Icc 1 162, if base + lag = slot then P spec base lag else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have hd : (0 : ℝ) < spec.den := by rw [dec.denominator]; norm_num
  have hr := dec.rows slot hs
  dsimp only at hr
  rw [hb.diagonal,← wt_diag hb.entries.regular,balance_incoming hb] at hr
  push_cast at hr
  apply le_trans (b := (∑ base ∈ Icc 1 162, ∑ lag ∈ Icc 1 162, if base + lag = slot then
    (wt (ordered spec.records) base lag : ℝ) else 0) / spec.den)
  · apply (le_div_iff₀ hd).mpr
    apply le_trans _ hr.le
    rw [add_mul,add_comm]
    apply add_le_add
    · rw [mul_sum,sum_mul,sum_div]
      apply sum_le_sum
      intro lag hm
      have hlag := (mem_Icc.mp hm).2
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (grid_trig (by omega : lag - 2 ≤ 162)).2.2.2 (P_nonneg _ _ _))
        (by norm_num : (0 : ℝ) ≤ 2)) hd.le)
      unfold P scaled
      field_simp
      <;> exact le_of_eq (by ring)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (recip_sin (by omega) hu) hd.le
  · simp only [sum_div,ite_div,zero_div,P,le_refl]

theorem cap_bound (first last : ℕ) : scaled highG ^ 2 * (scaled first + scaled last) ≤
    scaled (up (highG * highG * (first + last)) FastCore.sq) := by
  have hu := unit_pos
  apply le_trans _ (div_le_div_of_nonneg_right (up_bounds _ (show 0 < FastCore.sq by decide)) (Nat.cast_nonneg unit))
  simp only [scaled,FastCore.sq,Nat.cast_mul,Nat.cast_add]
  field_simp
  <;> exact le_of_eq (by ring)

theorem real_cap {spec : ProfileSpec} (dec : DecodedHeader spec) (hb : BalanceFacts spec) :
    grid ^ 2 * (1 / sin grid + 2 * ∑ lag ∈ Icc 1 162, P spec 1 lag) ≤ gamma spec := by
  have hd : 0 < spec.den := by rw [dec.denominator]; decide
  have hu := unit_pos
  have hs := recip_sin (idx := 1) le_rfl (by decide)
  rw [Nat.cast_one,one_mul] at hs
  have ht : 2 * ∑ lag ∈ Icc 1 162, P spec 1 lag ≤ scaled (up (2*(balances spec).rowOne*unit) spec.den) := by
    apply le_trans _ (div_le_div_of_nonneg_right (up_bounds _ hd) (Nat.cast_nonneg unit))
    rw [balance_row hb]
    simp only [P,← sum_div,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
    field_simp
    <;> exact le_of_eq (by ring)
  apply le_trans _ dec.capacity
  apply le_trans (mul_le_mul (pow_le_pow_left₀ grid_bounds.1.le grid_bounds.2.1 2) (add_le_add hs ht)
    (add_nonneg (by exact one_div_nonneg.mpr (by linarith [grid_sine])) (mul_nonneg (by norm_num)
      (sum_nonneg (fun _ _ => P_nonneg _ _ _)))) (sq_nonneg _))
  exact cap_bound _ _

def pt (spec : ProfileSpec) (idx : ℕ) := spec.tags[idx]?.getD (unit + 1)
def bound (spec : ProfileSpec) (idx : ℕ) := scaled (spec.bounds[idx]?.getD unit)
def tag (spec : ProfileSpec) (idx : ℕ) := scaled (pt spec (idx+1))

theorem path_end {prev cost : ℕ} {points values : List ℕ} (h : Path prev cost points values) :
    ∀ len, points.length = len + 1 → (prev :: points)[len]?.getD (unit+1) = 9950000000 ∧
      points[len]?.getD (unit+1) = unit ∧ scaled (values[len]?.getD unit) ≤ 1 := by
  induction h with
  | finish h => intro len he; simp at he; subst len; exact ⟨rfl,rfl,h⟩
  | @link prev next cost price tail values hb hc ht ih =>
    intro len he
    cases len with
    | zero =>
      have hn : tail ≠ [] := by intro hh; subst tail; cases ht
      simp at he
      contradiction
    | succ len => exact ih len (by simpa using he)

theorem path_at {prev cost : ℕ} {points values : List ℕ} (h : Path prev cost points values) :
    ∀ idx, idx + 1 < points.length →
      Between ((prev :: points)[idx]?.getD (unit+1)) (points[idx]?.getD (unit+1))
        ((cost :: values)[idx]?.getD unit) (values[idx]?.getD unit) ∧ scaled (values[idx]?.getD unit) ≤ 1 := by
  induction h with
  | finish h => intro idx hi; simp at hi
  | link hb hc ht ih =>
    intro idx hi
    cases idx with
    | zero => exact ⟨hb,hc⟩
    | succ idx => exact ih idx (by simpa using hi)

structure GridFacts (spec : ProfileSpec) : Prop where
  left : pt spec 0 = 0
  firstPoint : pt spec 1 = 7000000
  last : pt spec 57 = 9950000000
  rightPoint : pt spec 58 = unit
  costs : ∀ idx < 59, bound spec idx ≤ 1
  edges : ∀ idx, idx+1 < 57 → Between (pt spec (idx+1)) (pt spec (idx+2))
    (spec.bounds[idx+1]?.getD unit) (spec.bounds[idx+2]?.getD unit)

theorem grid_facts {spec : ProfileSpec} (dec : DecodedHeader spec) : GridFacts spec := by
  obtain ⟨low,price,tail,values,hp,hb,hl,hc,ht⟩ := dec.bridges
  have hn := dec.lengths.2.1
  rw [hp,List.length_cons,List.length_cons] at hn
  obtain ⟨he,hr,hf⟩ := path_end ht 56 (by omega)
  constructor
  · rw [pt,hp]; rfl
  · rw [pt,hp]; rfl
  · rw [pt,hp]; exact he
  · rw [pt,hp]; exact hr
  · intro idx hi
    rw [bound,hb]
    match idx with
    | 0 => exact hl
    | 1 => exact hc
    | idx+2 =>
      by_cases eq : idx = 56
      · subst idx; exact hf
      · exact (path_at ht idx (by omega)).2
  · intro idx hi
    rw [pt,pt,hp,hb]
    exact (path_at ht idx (by omega)).1

theorem GridFacts.ordinary {spec : ProfileSpec} (hf : GridFacts spec) {idx : ℕ} (hl : 0 < idx)
    (hu : idx < 58) : 7000000 ≤ pt spec idx ∧ pt spec idx < unit := by
  induction idx with
  | zero => omega
  | succ idx ih =>
    by_cases he : idx = 0
    · subst idx; rw [hf.firstPoint]; decide
    obtain ⟨prev,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    have hb := hf.edges prev (by omega)
    have ht : pt spec (prev+1) < pt spec (prev+2) := by
      by_contra! hn
      exact hb.2.1.not_ge (scaled_le hn)
    refine ⟨(ih (by omega) (by omega)).1.trans ht.le,?_⟩
    by_contra! hn
    exact hb.2.2.1.not_ge (scaled_unit.symm.trans_le (scaled_le hn))

theorem short_price {val : ℝ} (hl : 0 < val) (hu : val < 2 * grid) : M_c val ≤ 3061 / 10000 * val := by
  have hs := hu.trans grid_bounds.2.2
  have he := pow_le_pow_left₀ hl.le hs.le 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := val)
  have hc' : 0 < cos val := by linarith
  have ht := sin_nonneg_of_nonneg_of_le_pi hl.le (by linarith [pi_bracket.1])
  rw [M_c,div_le_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ ht (sin_le hl.le) 2
  have hw : 10 * val ≤ 3061 / 10000 * (9 * cos val) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hw hl.le]

theorem short_sine {val : ℝ} (hl : 0 ≤ val) (hu : val ≤ 2 * grid) : val / (1001/1000) ≤ sin val := by
  have hs := pow_le_pow_left₀ hl (hu.trans grid_bounds.2.2.le) 2
  linarith [mul_le_mul_of_nonneg_left hs hl,sin_ge_sub_cube hl]

structure RealProfileHeader (spec : ProfileSpec) : Prop extends DecodedHeader spec, GridFacts spec where
  matrix : BalanceFacts spec
  symmetric : ∀ base lag, P spec base lag = P spec lag base
  nonnegative : ∀ base lag, 0 ≤ P spec base lag
  support : ∀ base lag, P spec base lag ≠ 0 → 1 ≤ base ∧ 1 ≤ lag ∧ base + lag ≤ 163 ∧
    ((lag + 2 : ℕ) : ℝ) * grid < 13 / 10
  mass : ∀ slot ∈ Icc (2 : ℕ) 163, 1 / sin (slot * grid) +
    2 * ∑ lag ∈ Icc 1 162, P spec slot lag * cos (((lag - 2 : ℕ) : ℝ) * grid) ≤
      ∑ base ∈ Icc 1 162, ∑ lag ∈ Icc 1 162, if base + lag = slot then P spec base lag else 0
  cap : grid ^ 2 * (1 / sin grid + 2 * ∑ lag ∈ Icc 1 162, P spec 1 lag) ≤ 1605 / 1000
  small : ∀ val, 0 < val → val < 2 * grid → M_c val ≤ 3061 / 10000 * val
  sine : ∀ val, 0 ≤ val → val ≤ 2 * grid → val / (1001/1000) ≤ sin val
  total : 2 * (3061/10000) * (1605/1000 + (1001/1000)*grid*2) ≤ 1
  tagFirst : tag spec 0 = 7/10000
  tagLast : tag spec 56 = 995/1000
  intervals : ∀ idx, idx+1 < 57 → tag spec idx < tag spec (idx+1) ∧
    max (bound spec (idx+1)) (bound spec (idx+2)) *
      (1 + (tag spec (idx+1) - tag spec idx)^2 / (8 * tag spec idx ^ 2 * Phi (tag spec (idx+1)))) ≤ 1

theorem checkProfileHeader_sound {spec : ProfileSpec} (h : checkProfileHeader spec = true) : RealProfileHeader spec := by
  have dec := decode_header h
  have hf := grid_facts dec
  have hb := balance_sound h
  refine ⟨dec,hf,hb,?_,P_nonneg spec,fun _ _ => P_support hb,real_mass dec hb,?_,
    fun _ => short_price,fun _ => short_sine,?_,?_,?_,?_⟩
  · intro base lag; rw [P,P,wt_symm]
  · simpa only [gamma,dec.capacityFactor,Nat.cast_ofNat] using real_cap dec hb
  · linarith [grid_bounds.2.2]
  · norm_num [tag,hf.firstPoint,scaled,unit_cast]
  · norm_num [tag,hf.last,scaled,unit_cast]
  · intro idx hi
    have he := hf.edges idx hi
    exact ⟨he.2.1,he.2.2.2.2⟩

theorem scale_nn (num : ℕ) : 0 ≤ scaled num := by unfold scaled; positivity

theorem scale_add (num den : ℕ) : scaled (num + den) = scaled num + scaled den := by
  rw [scaled,scaled,scaled,Nat.cast_add,add_div]

theorem scale_sub (num den : ℕ) : scaled num - scaled den ≤ scaled (num - den) := by
  have he := scaled_le (show num ≤ num - den + den by omega)
  rw [scale_add] at he
  linarith

theorem scale_sub_le {num den : ℕ} {val : ℝ} (hp : 0 ≤ val) (he : scaled num - scaled den ≤ val) :
    scaled (num - den) ≤ val := by
  rcases le_total num den with hl | hl
  · simpa [Nat.sub_eq_zero_of_le hl,scaled] using (show (0 : ℝ) / unit ≤ val by simpa using hp)
  · rw [scaled,Nat.cast_sub hl,sub_div]; exact he

theorem scale_up (num : ℕ) {den : ℕ} (hd : 0 < den) : (num : ℝ) / den / unit ≤ scaled (up num den) :=
  div_le_div_of_nonneg_right (up_bounds num hd) (Nat.cast_nonneg unit)

theorem unit_real : (0 : ℝ) < unit := by exact_mod_cast unit_pos

theorem scale_ratio {den : ℕ} (hd : 0 < den) (num : ℕ) :
    scaled (num * unit / den) ≤ scaled num / scaled den ∧ scaled num / scaled den ≤ scaled (up (num * unit) den) := by
  have hu := unit_pos
  have he : scaled num / scaled den = (↑(num * unit : ℕ) : ℝ) / den / unit := by
    simp only [scaled,Nat.cast_mul]
    field_simp
  rw [he]
  exact ⟨div_le_div_of_nonneg_right (div_bounds _ hd).1 unit_real.le,scale_up _ hd⟩

def dbl (num : ℕ) := scaled num / unit

theorem dbl_mul (num den : ℕ) : dbl (num * den) = scaled num * scaled den := by
  rw [dbl,scaled,scaled,scaled,Nat.cast_mul]; ring

theorem dbl_add (num den : ℕ) : dbl (num + den) = dbl num + dbl den := by
  rw [dbl,scale_add,add_div]; rfl

theorem dbl_mono {num den : ℕ} (h : num ≤ den) : dbl num ≤ dbl den :=
  div_le_div_of_nonneg_right (scaled_le h) unit_real.le

theorem dbl_sub (num den : ℕ) : dbl num - dbl den ≤ dbl (num-den) := by
  simp only [dbl,← sub_div]
  exact div_le_div_of_nonneg_right (scale_sub num den) unit_real.le

theorem dbl_ratio {num den : ℕ} (hd : 0 < den) :
    dbl (num * FastCore.sq / den) ≤ dbl num / dbl den ∧
    dbl num / dbl den ≤ dbl (up (num * FastCore.sq) den) := by
  have hu := unit_pos
  have he : dbl num / dbl den = (↑(num * FastCore.sq : ℕ) : ℝ) / den / unit / unit := by
    simp only [dbl,scaled,Nat.cast_mul,FastCore.sq]
    field_simp
  rw [he]
  exact ⟨div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (div_bounds _ hd).1 unit_real.le)
    unit_real.le,div_le_div_of_nonneg_right (scale_up _ hd) unit_real.le⟩

theorem grid_good {idx : ℕ} (hl : 0 < idx) (hh : idx < 162) : InteriorAngle (idx * grid) := by
  have hg := grid_bounds.1
  refine ⟨by positivity,?_⟩
  rw [← grid_end]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hh) hg

theorem grid_cn {idx : ℕ} (hi : idx < 162) : 0 < (profileAngle idx).cn := by
  by_cases hz : idx = 0
  · subst idx; exact unit_pos
  have he : cos (idx * grid) = sin (((162 - idx : ℕ) : ℝ) * grid) := by
    rw [Nat.cast_sub hi.le,Nat.cast_ofNat,sub_mul,grid_end,sin_pi_div_two_sub]
  have hm : grid ≤ ((162 - idx : ℕ) : ℝ) * grid := by simpa using grid_mono (by omega : 1 ≤ 162-idx)
  have hs := (grid_trig hi.le).2.2.2
  rw [he,scaled,unit_cast] at hs
  have ht := grid_sine.trans_le ((sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [grid_bounds.1,pi_pos]) ((grid_mono (by omega : 162-idx ≤ 162)).trans_eq
      (by simpa using grid_end)) hm).trans hs)
  have hf : 3 < (profileAngle idx).cx := by exact_mod_cast (show (3 : ℝ) < (profileAngle idx).cx by linarith)
  rw [profileAngle,ite_eq_right (by simpa using hz)] at hf ⊢
  simp only [atIndex] at hf ⊢
  omega

theorem grid_price {idx : ℕ} (hl : 0 < idx) (hh : idx < 162) :
    scaled (profileAngle idx).mn ≤ M_c (idx * grid) ∧ M_c (idx * grid) ≤ scaled (profileAngle idx).mx := by
  have hc := grid_cn hh
  rw [profileAngle,ite_eq_right (by simp; omega)] at hc ⊢
  rw [← angle_grid]
  exact atIndex_price (count := 164) (by decide) (by omega) (by omega) hl hc

theorem grid_lo (idx : ℕ) : scaled (profileAngle idx).lo ≤ idx * grid ∧
    idx * grid ≤ scaled (up (idx * (piG+1)) 32400) := by
  have hb : (piG : ℝ) / 1000000000000 ≤ π ∧ π ≤ ((piG : ℝ)+1) / 1000000000000 := by
    norm_num [piG]; constructor <;> linarith [pi_bracket.1,pi_bracket.2]
  unfold grid
  constructor
  · by_cases hz : idx = 0
    · simp [profileAngle,hz,scaled]
    rw [profileAngle,ite_eq_right (by simpa using hz)]
    change scaled (idx * piG / 32400) ≤ _
    apply (div_le_div_of_nonneg_right (div_bounds _ (by decide : 0 < 32400)).1 unit_real.le).trans
    rw [unit_cast,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg idx)]
  · apply le_trans _ (scale_up _ (by decide : 0 < 32400))
    rw [unit_cast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg idx)]

theorem half_bound : π / 2 ≤ scaled (half+1) := by
  norm_num [scaled,half,unit_cast]; linarith [pi_bracket.2]

def trialArg (code : ℕ) := angle 32768 code

theorem trial_range {code : ℕ} (hh : code ≤ 16384) : trialArg code ∈ Set.Icc (0 : ℝ) (π/2) := by
  unfold trialArg angle
  push_cast
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right (show (code : ℝ) ≤ 16384 by exact_mod_cast hh) pi_pos.le]⟩

theorem active_iff {code : ℕ} (hh : code ≤ 16384) (other : ℕ) :
    (16384-code) * 324 < 32768 * other ↔ π/2 - trialArg code < other * grid := by
  have he : π/2 - trialArg code = ((16384-code : ℕ) : ℝ) * π / 32768 := by
    unfold trialArg angle
    rw [Nat.cast_sub hh]
    push_cast
    ring
  rw [he,grid,← mul_div_assoc,div_lt_div_iff₀ (by norm_num) (by norm_num)]
  rw [show ((16384-code : ℕ) : ℝ) * π * 324 = ((16384-code : ℕ) : ℝ) * 324 * π by ring,
    show (other : ℝ) * π * 32768 = 32768 * other * π by ring,mul_lt_mul_iff_left₀ pi_pos]
  exact_mod_cast Iff.rfl

def ratioLo (other code : ℕ) := ((snapped code).sn - (profileAngle other).cx) * unit / (profileAngle other).mx
def ratioHi (other code : ℕ) := up (((snapped code).sx - (profileAngle other).cn) * unit) (profileAngle other).mn
def penaltyRatio (other code : ℕ) := (sin (trialArg code) - cos (other * grid)) / M_c (other * grid)

theorem ratio_le {aa bb cc dd : ℝ} (hab : aa ≤ bb) (hb : 0 ≤ bb) (hdc : dd ≤ cc) (hd : 0 < dd) :
    aa / cc ≤ bb / dd := (div_le_div_of_nonneg_right hab (hd.le.trans hdc)).trans
      (div_le_div_of_nonneg_left hb hd hdc)

theorem ratio_bounds {other code : ℕ} (ho : other < 162) (hh : code ≤ 16384)
    (ha : π/2 - trialArg code < other * grid) :
    0 < other ∧ 0 ≤ penaltyRatio other code ∧ penaltyRatio other code < 1 ∧
    scaled (ratioLo other code) ≤ penaltyRatio other code ∧
    (0 < (profileAngle other).mn → penaltyRatio other code ≤ scaled (ratioHi other code)) := by
  have ht := trial_range hh
  have hp : 0 < other := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero,zero_mul] at ha; linarith [ht.2])
  have hg := grid_good hp ho
  have hs : cos (other * grid) ≤ sin (trialArg code) := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [hg.2,pi_pos]) ha.le
  have hm : 0 < M_c (other * grid) := Transfer.Good.mpos hg
  have hpr := grid_price hp ho
  have hsn := snapped_sound hh
  have htr := grid_trig ho.le
  have hmx : 0 < (profileAngle other).mx := Nat.pos_of_ne_zero (by
    intro hn; have := hm.trans_le hpr.2; simp [hn,scaled] at this)
  have hd := sub_nonneg.mpr hs
  refine ⟨hp,div_nonneg hd hm.le,?_,(scale_ratio hmx _).1.trans ?_,fun hmn => le_trans ?_ (scale_ratio hmn _).2⟩
  · rw [penaltyRatio,div_lt_iff₀ hm,one_mul]
    have hc := hg.cosine
    rw [M_c,lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (sin_le_one (trialArg code)) hc.le,
      sin_sq_add_cos_sq (other*grid),cos_le_one (other*grid),sq_pos_of_pos hg.sine]
  · exact ratio_le (scale_sub_le hd (sub_le_sub hsn.1 htr.2.2.2)) hd hpr.2 hm
  · exact ratio_le ((sub_le_sub hsn.2.1 htr.2.2.1).trans (scale_sub _ _))
      (scale_nn _) hpr.1 (scaled_pos hmn)

theorem grid_mn {idx : ℕ} (hl : 0 < idx) (hh : idx < 162) : 0 < (profileAngle idx).mn := by
  have hm : grid ≤ (idx : ℝ) * grid := by simpa using grid_mono hl
  have hs := grid_sine.trans_le ((sin_le_sin_of_le_of_le_pi_div_two (by linarith [grid_bounds.1,pi_pos])
    (grid_good hl hh).2.le hm).trans (grid_trig hh.le).2.1)
  rw [scaled,unit_cast] at hs
  have hf : 10000000 < (profileAngle idx).sx := by
    exact_mod_cast (show (10000000 : ℝ) < (profileAngle idx).sx by linarith)
  have hx := cx_le idx
  have hc := grid_cn hh
  have hc' : 0 < (profileAngle idx).cx := by
    rw [profileAngle,ite_eq_right (by simp; omega)] at hc ⊢
    simp only [atIndex,unit] at hc ⊢
    omega
  have hn : 100000 ≤ (profileAngle idx).sn := by
    rw [profileAngle,ite_eq_right (by simp; omega)] at hf ⊢
    simp only [atIndex] at hf ⊢
    omega
  have he : (profileAngle idx).mn = 10 * (profileAngle idx).sn * (profileAngle idx).sn /
      (9 * (profileAngle idx).cx) := by rw [profileAngle,ite_eq_right (by simp; omega)]; rfl
  rw [he]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left 9 hx)).trans
    ((by decide : 1*(9*unit) ≤ 10*100000*100000).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn))

def lowAt (idx other code : ℕ) := if (16384-code)*324 < 32768*other then
  (profileAngle idx).sn*(snapped code).cn*FastCore.sq/((profileAngle other).sx*(unit-ratioLo other code))
  else (profileAngle idx).sn*unit

def highAt (idx other code : ℕ) := if (16384-code)*324 < 32768*other then
  up ((profileAngle idx).sx*(snapped code).cx*FastCore.sq) ((profileAngle other).sn*(unit-ratioHi other code))
  else (profileAngle idx).sx*unit

def slope (idx other point code : ℕ) := slopeH (idx*grid) (other*grid) (scaled point) (trialArg code)

theorem active_slope {idx other point code : ℕ} (ho : other < 162) (hh : code ≤ 16384)
    (ha : π/2 - trialArg code < other * grid) : slope idx other point code =
    sin (idx*grid) * cos (trialArg code) / (sin (other*grid)*(1-penaltyRatio other code)) -
      scaled point * sin (trialArg code) := by
  have hr := ratio_bounds ho hh ha
  have hs := (grid_good hr.1 ho).sine
  have ht := sub_pos.mpr hr.2.2.1
  rw [slope,slopeH,slopeQ,ite_eq_left ha.le,sin_pi_div_two_sub,priceArg,cos_pi_div_two_sub]
  change _ + _ * (cos (trialArg code) / (1-penaltyRatio other code) - _) = _
  rw [mul_sub,div_mul_cancel₀ _ hs.ne',div_mul_div_comm]
  ring

theorem idle_slope {idx other point code : ℕ} (ha : ¬ π/2 - trialArg code < other * grid) :
    slope idx other point code = sin (idx*grid) - scaled point * sin (trialArg code) := by
  rw [slope,slopeH,slopeQ]
  split
  next he => simp [he.antisymm (le_of_not_gt ha),priceArg]
  next => simp

theorem slope_low {idx other code : ℕ} (hi : idx ≤ 162) (ho : other < 162) (hh : code ≤ 16384)
    (point : ℕ) : dbl (lowAt idx other code) - dbl (point * (snapped code).sx) ≤ slope idx other point code := by
  have hs := snapped_sound hh
  have ht := grid_trig hi
  rw [dbl_mul,lowAt]
  split
  next active =>
    have ha := (active_iff hh other).mp active
    rw [active_slope ho hh ha]
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hs.2.1 (scale_nn _))
    obtain ⟨hp,_,hu,hlo,_⟩ := ratio_bounds ho hh ha
    have hsn := (grid_good hp ho).sine
    have hx := (grid_trig ho.le).2.1
    have hxp : 0 < (profileAngle other).sx := Nat.pos_of_ne_zero (by
      intro he; have := hsn.trans_le hx; simp [he,scaled] at this)
    have hd : 0 < unit - ratioLo other code := Nat.sub_pos_of_lt (by
      by_contra! hn; exact hu.not_ge (scaled_unit.symm.trans_le ((scaled_le hn).trans hlo)))
    apply (dbl_ratio (Nat.mul_pos hxp hd)).1.trans
    rw [dbl_mul,dbl_mul]
    have hco := (scale_nn _).trans hs.2.2.1
    have hsub : 1 - penaltyRatio other code ≤ scaled (unit - ratioLo other code) := by
      apply le_trans _ (scale_sub _ _); rw [scaled_unit]; exact sub_le_sub_left hlo _
    exact ratio_le (mul_le_mul ht.1 hs.2.2.1 (scale_nn _) ((scale_nn _).trans ht.1))
      (mul_nonneg ((scale_nn _).trans ht.1) hco) (mul_le_mul hx hsub (sub_nonneg.mpr hu.le) (scale_nn _))
      (mul_pos hsn (sub_pos.mpr hu))
  next ha =>
    rw [idle_slope (mt (active_iff hh other).mpr ha),dbl_mul,scaled_unit,mul_one]
    exact sub_le_sub ht.1 (mul_le_mul_of_nonneg_left hs.2.1 (scale_nn _))

theorem slope_high {idx other code : ℕ} (hi : idx ≤ 162) (ho : other < 162) (hh : code ≤ 16384)
    (hu : (16384-code)*324 < 32768*other → ratioHi other code ≤ unit/2) (point : ℕ) :
    slope idx other point code ≤ dbl (highAt idx other code) - dbl (point * (snapped code).sn) := by
  have hs := snapped_sound hh
  have ht := grid_trig hi
  rw [dbl_mul,highAt]
  split
  next ha =>
    have he := (active_iff hh other).mp ha
    rw [active_slope ho hh he]
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hs.1 (scale_nn _))
    obtain ⟨hp,_,_,_,hhi⟩ := ratio_bounds ho hh he
    have hn := grid_sn hp ho.le
    have hd : 0 < unit - ratioHi other code := by have := hu ha; have := unit_pos; omega
    apply le_trans _ (dbl_ratio (Nat.mul_pos hn hd)).2
    rw [dbl_mul,dbl_mul]
    have hsub := scale_sub_le (sub_nonneg.mpr (show penaltyRatio other code ≤ 1 by
      exact (ratio_bounds ho hh he).2.2.1.le)) (show scaled unit - scaled (ratioHi other code) ≤ _ by
        rw [scaled_unit]; exact sub_le_sub_left (hhi (grid_mn hp ho)) _)
    exact ratio_le (mul_le_mul ht.2.1 hs.2.2.2 ((scale_nn _).trans hs.2.2.1) (scale_nn _))
      (mul_nonneg (scale_nn _) (scale_nn _)) (mul_le_mul (grid_trig ho.le).1 hsub (scale_nn _)
        (grid_good hp ho).sine.le) (mul_pos (scaled_pos hn) (scaled_pos hd))
  next ha =>
    rw [idle_slope (mt (active_iff hh other).mpr ha),dbl_mul,scaled_unit,mul_one]
    exact sub_le_sub ht.2.1 (mul_le_mul_of_nonneg_left hs.1 (scale_nn _))

theorem free_neighbors {lag point arg before after : ℝ} (hl : InteriorAngle lag) (hp : 0 ≤ point)
    (ha : arg ∈ Set.Icc (0 : ℝ) (π/2)) (hb : 0 ≤ before) (ht : 0 ≤ after)
    (hprev : arg - before ≤ lag ∨ 0 ≤ slopeH lag 0 point (arg - before))
    (hnext : π/2 ≤ arg + after ∨ slopeH lag 0 point (arg + after) ≤ 0) :
    F_cd lag 0 point ≤ priceH lag 0 point arg +
      max (before * max 0 (-slopeH lag 0 point arg)) (after * max 0 (slopeH lag 0 point arg)) := by
  have hline (val ref : ℝ) (hv : val ∈ Set.Icc (0 : ℝ) (π/2)) (hr : ref ∈ Set.Icc (0 : ℝ) (π/2)) :
      priceH lag 0 point val ≤ priceH lag 0 point ref + slopeH lag 0 point ref * (val-ref) := by
    have he := Transfer.concave_tangent (fun arg _ => Transfer.corrected_deriv (.inl rfl) lag point arg)
      (Transfer.slopePrice_anti hl.sine.le (.inl rfl) hp) hr hv
    simpa [corrected,D_c,priceH,slopeH,Transfer.slopePrice] using he
  apply Transfer.F_le hl
  intro val hv
  have hv' : val ∈ Set.Icc (0 : ℝ) (π/2) := ⟨hl.1.le.trans hv.1,hv.2⟩
  have he : corrected lag 0 point val = priceH lag 0 point val := by simp [corrected,D_c,priceH]
  rw [he]
  rcases le_total val arg with hw | hw
  · apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    have bound (pos : ℝ) (hr : arg-before ≤ pos) (hs : pos ≤ arg) (hp : 0 ≤ pos) :
        priceH lag 0 point pos ≤ priceH lag 0 point arg + before * max 0 (-slopeH lag 0 point arg) := by
      apply (hline pos arg ⟨hp,hs.trans ha.2⟩ ha).trans
      apply add_le_add le_rfl
      rw [show slopeH lag 0 point arg * (pos-arg) = (arg-pos)*(-slopeH lag 0 point arg) by ring]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hs) |>.trans
        (mul_le_mul_of_nonneg_right (by linarith : arg-pos ≤ before) (le_max_left _ _))
    rcases le_total (arg-before) val with hh | hh
    · exact bound val hh hw hv'.1
    apply le_trans _ (bound _ le_rfl (by linarith) (hv'.1.trans hh))
    rcases hprev with hd | hd
    · rw [show arg-before = val by linarith [hv.1]]
    · exact (hline val _ hv' ⟨hv'.1.trans hh,by linarith [ha.2]⟩).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hh)))
  · apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    have bound (pos : ℝ) (hr : pos ≤ arg+after) (hs : arg ≤ pos) (hp : pos ≤ π/2) :
        priceH lag 0 point pos ≤ priceH lag 0 point arg + after * max 0 (slopeH lag 0 point arg) := by
      apply (hline pos arg ⟨ha.1.trans hs,hp⟩ ha).trans
      apply add_le_add le_rfl
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hs)).trans
        (mul_le_mul_of_nonneg_right (by linarith : pos-arg ≤ after) (le_max_left _ _))
    rcases le_total val (arg+after) with hh | hh
    · exact bound val hh hw hv'.2
    apply le_trans _ (bound _ le_rfl (by linarith) (hh.trans hv'.2))
    rcases hnext with hd | hd
    · rw [show arg+after = val by linarith [hv.2]]
    · exact (hline val _ hv' ⟨by linarith [ha.1],hh.trans hv'.2⟩).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hh)))

def prevSpan (idx point other code : ℕ) :=
  let dist := (snapped code).hi - (profileAngle idx).lo
  if 1 < code ∧ point*(snapped code).sx > lowAt idx other code ∧
      lowAt idx other (code-1) ≥ point*(snapped (code-1)).sx then
    min dist ((snapped code).hi-(snapped (code-1)).hi+2) else dist

def nextSpan (idx point other code : ℕ) :=
  let dist := half+3-(snapped code).hi
  if code < 16384 ∧ highAt idx other code > point*(snapped code).sn ∧
      ((16384-(code+1))*324 < 32768*other → ratioHi other (code+1) ≤ unit/2) ∧
      highAt idx other (code+1) ≤ point*(snapped (code+1)).sn then
    min dist ((snapped (code+1)).hi-(snapped code).hi+2) else dist

theorem trial_gap {first last : ℕ} (hf : first ≤ 16384) (hl : last ≤ 16384) :
    trialArg last - trialArg first ≤ scaled ((snapped last).hi - (snapped first).hi + 2) := by
  have ht := (snapped_height hf).2
  have he := (snapped_height hl).1
  rw [scale_add,show scaled 2 = 2/unit by rw [scaled,Nat.cast_ofNat]]
  unfold trialArg
  linarith only [ht,he,scale_sub (snapped last).hi (snapped first).hi]

theorem spans {idx point other code : ℕ} (hi : idx ≤ 162) (ho : other < 162) (hh : code ≤ 16384) :
    (∃ dist, 0 ≤ dist ∧ dist ≤ scaled (prevSpan idx point other code) ∧
      (trialArg code - dist ≤ idx*grid ∨ 0 ≤ slopeH (idx*grid) (other*grid) (scaled point) (trialArg code - dist))) ∧
    (∃ dist, 0 ≤ dist ∧ dist ≤ scaled (nextSpan idx point other code) ∧
      (π/2 ≤ trialArg code + dist ∨ slopeH (idx*grid) (other*grid) (scaled point) (trialArg code + dist) ≤ 0)) := by
  have hp := (snapped_height hh).1
  have ht := (snapped_height hh).2
  constructor
  · have whole : trialArg code - scaled ((snapped code).hi-(profileAngle idx).lo) ≤ idx*grid := by
      unfold trialArg
      linarith only [hp,(grid_lo idx).1,scale_sub (snapped code).hi (profileAngle idx).lo]
    unfold prevSpan
    dsimp only
    split
    next he =>
      rcases le_total ((snapped code).hi-(profileAngle idx).lo) ((snapped code).hi-(snapped (code-1)).hi+2) with hd | hd
      · rw [min_eq_left hd]; exact ⟨_,scale_nn _,le_rfl,.inl whole⟩
      rw [min_eq_right hd]
      have hprev : code - 1 ≤ 16384 := by omega
      refine ⟨trialArg code - trialArg (code-1),?_,trial_gap hprev hh,.inr ?_⟩
      · unfold trialArg angle
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le code 1) pi_pos.le) (Nat.cast_nonneg _))
      · rw [sub_sub_cancel]
        exact (sub_nonneg.mpr (dbl_mono he.2.2)).trans (slope_low hi ho hprev point)
    next => exact ⟨_,scale_nn _,le_rfl,.inl whole⟩
  · have whole : π/2 ≤ trialArg code + scaled (half+3-(snapped code).hi) := by
      have he := scale_sub (half+3) (snapped code).hi
      rw [show half+3 = half+1+2 by rfl,scale_add,show scaled 2 = 2/unit by rw [scaled,Nat.cast_ofNat]] at he
      unfold trialArg
      linarith only [ht,he,half_bound]
    unfold nextSpan
    dsimp only
    split
    next he =>
      rcases le_total (half+3-(snapped code).hi) ((snapped (code+1)).hi-(snapped code).hi+2) with hd | hd
      · rw [min_eq_left hd]; exact ⟨_,scale_nn _,le_rfl,.inl whole⟩
      rw [min_eq_right hd]
      have hnext : code+1 ≤ 16384 := he.1
      refine ⟨trialArg (code+1) - trialArg code,?_,trial_gap hh hnext,.inr ?_⟩
      · unfold trialArg angle
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_succ code) pi_pos.le) (Nat.cast_nonneg _))
      · rw [add_sub_cancel]
        exact (slope_high hi ho hnext he.2.2.1 point).trans (sub_nonpos.mpr (dbl_mono he.2.2.2))
    next => exact ⟨_,scale_nn _,le_rfl,.inl whole⟩

theorem log_round {amount : ℕ} {val : ℝ} (hu : amount ≤ unit/2) (ht : val ≤ scaled amount) :
    -log (1-val) ≤ scaled (core (unit-amount) unit+6) := by
  have hp := unit_pos
  have hd : 0 < unit-amount := by omega
  have he : 1-scaled amount = ((unit-amount : ℕ) : ℝ) / unit := by
    rw [Nat.cast_sub (by omega),sub_div,div_self unit_real.ne']; rfl
  have hb := (core_sound hd (Nat.sub_le _ _) (by omega)).2
  rw [← log_inv,scaled,Nat.cast_add,Nat.cast_ofNat]
  apply le_trans _ hb
  have hs := sub_le_sub_left ht 1
  rw [he] at hs
  have hlo := scaled_pos hd
  apply Real.log_le_log (inv_pos.mpr (hlo.trans_le hs))
  simpa only [one_div,scaled,inv_div] using one_div_le_one_div_of_le hlo hs

def extraAt (idx other code : ℕ) := if (16384-code)*324 < 32768*other then
    (profileAngle idx).sx * (half+1-(profileAngle other).lo-(profileAngle idx).lo) +
    up ((profileAngle idx).sx * (profileAngle other).mx * (core (unit-ratioHi other code) unit+6)) (profileAngle other).sn
  else (profileAngle idx).sx * ((snapped code).hi-(profileAngle idx).lo)

theorem dbl_extra {num den value : ℕ} (hd : 0 < den) :
    dbl num * scaled value / scaled den ≤ dbl (up (num * value) den) := by
  have hu := unit_pos
  apply le_trans _ (div_le_div_of_nonneg_right (scale_up _ hd) unit_real.le)
  simp only [dbl,scaled,Nat.cast_mul]
  field_simp
  exact le_rfl

theorem extra_bound {idx other code : ℕ} (hi : idx ≤ 162) (ho : other < 162) (hh : code ≤ 16384)
    (hu : (16384-code)*324 < 32768*other → ratioHi other code ≤ unit/2) :
    sin (idx*grid) * (trialArg code-idx*grid) - sin (idx*grid) / sin (other*grid) * priceQ (other*grid) (π/2-trialArg code)
      ≤ dbl (extraAt idx other code) := by
  have ht := grid_trig hi
  have hs := (scale_nn _).trans ht.1
  unfold extraAt
  split
  next active =>
    have ha := (active_iff hh other).mp active
    obtain ⟨hp,_,_,_,hr⟩ := ratio_bounds ho hh ha
    have hg := grid_good hp ho
    have hsn := grid_sn hp ho.le
    have hm := Transfer.Good.mpos hg
    rw [priceQ,ite_eq_left ha.le,priceArg,cos_pi_div_two_sub,dbl_add,dbl_mul]
    change _ - _ * (_ + M_c (other*grid) * log (1 - penaltyRatio other code)) ≤ _
    have he : ∀ a b c d m q z : ℝ, b ≠ 0 → a*(z-c)-a/b*(b*(d-(π/2-z))+m*q) =
        a*(π/2-d-c)+a*m*(-q)/b := by intros; field_simp; ring
    rw [he _ _ _ _ _ _ _ hg.sine.ne']
    apply add_le_add
    · have hd : π/2-other*grid-idx*grid ≤ scaled (half+1-(profileAngle other).lo-(profileAngle idx).lo) := by
        linarith only [half_bound,(grid_lo idx).1,(grid_lo other).1,scale_sub (half+1) (profileAngle other).lo,
          scale_sub (half+1-(profileAngle other).lo) (profileAngle idx).lo]
      exact (mul_le_mul_of_nonneg_left hd hs).trans (mul_le_mul_of_nonneg_right ht.2.1 (scale_nn _))
    · apply le_trans _ (dbl_extra hsn)
      rw [dbl_mul]
      have hlog := log_round (hu active) (hr (grid_mn hp ho))
      have hmul := mul_le_mul ht.2.1 (grid_price hp ho).2 hm.le (scale_nn _)
      exact ratio_le ((mul_le_mul_of_nonneg_left hlog (mul_nonneg hs hm.le)).trans
        (mul_le_mul_of_nonneg_right hmul (scale_nn _))) (mul_nonneg (mul_nonneg (scale_nn _) (scale_nn _))
          (scale_nn _)) (grid_trig ho.le).1 (scaled_pos hsn)
  next active =>
    have ha := le_of_not_gt (mt (active_iff hh other).mpr active)
    have hz : priceQ (other*grid) (π/2-trialArg code) = 0 := by
      rw [priceQ]; split
      next he => simp [he.antisymm ha,priceArg]
      next => rfl
    rw [hz,mul_zero,sub_zero,dbl_mul]
    exact (mul_le_mul_of_nonneg_left ((sub_le_sub (snapped_height hh).1 (grid_lo idx).1).trans
      (scale_sub _ _)) hs).trans (mul_le_mul_of_nonneg_right ht.2.1 (scale_nn _))

def lossAt (idx point other code : ℕ) := max
  ((point*(snapped code).sx-lowAt idx other code)*prevSpan idx point other code)
  ((highAt idx other code-point*(snapped code).sn)*nextSpan idx point other code)

theorem loss_part {dist val : ℝ} {amount span loss : ℕ} (hd : 0 ≤ dist) (hu : dist ≤ scaled span)
    (hv : val ≤ dbl amount) (hl : amount*span ≤ loss) : dist * max 0 val ≤ dbl loss / unit := by
  apply le_trans (mul_le_mul hu (max_le (div_nonneg (scale_nn _) unit_real.le) hv) (le_max_left _ _) (scale_nn _))
  apply le_trans _ (div_le_div_of_nonneg_right (dbl_mono hl) unit_real.le)
  rw [dbl_mul]; exact le_of_eq (by ring)

theorem tangent_real {idx other code : ℕ} (hl : 0 < idx) (hi : idx < 162) (ho : other < 162) (hh : code ≤ 16384)
    (hu : (16384-code)*324 < 32768*other → ratioHi other code ≤ unit/2) (point : ℕ) :
    F_cd (idx*grid) (other*grid) (scaled point) ≤
    dbl (point*(snapped code).cx + extraAt idx other code) - dbl (point*(profileAngle idx).cn) +
      dbl (lossAt idx point other code) / unit := by
  obtain ⟨⟨before,hb,hbl,hp⟩,⟨after,ha,hal,hn⟩⟩ := spans (point := point) hi.le ho hh
  have ht : F_cd (idx*grid) (other*grid) (scaled point) ≤ priceH (idx*grid) (other*grid) (scaled point) (trialArg code) +
      max (before * max 0 (-slope idx other point code)) (after * max 0 (slope idx other point code)) := by
    rcases Nat.eq_zero_or_pos other with he | he
    · subst other
      simp only [slope,Nat.cast_zero,zero_mul] at hp hn ⊢
      exact free_neighbors (grid_good hl hi) (scale_nn _) (trial_range hh) hb ha hp hn
    · exact H_neighbors (grid_good hl hi) (grid_good he ho) (scale_nn _) (trial_range hh) hb ha hp hn
  apply ht.trans
  apply add_le_add
  · rw [priceH,dbl_add,dbl_mul,dbl_mul,mul_sub]
    have hcos := sub_le_sub (mul_le_mul_of_nonneg_left (snapped_sound hh).2.2.2 (scale_nn point))
      (mul_le_mul_of_nonneg_left (grid_trig hi.le).2.2.1 (scale_nn point))
    change scaled point * cos (trialArg code) - _ ≤ _ at hcos
    linarith only [hcos,extra_bound hi.le ho hh hu]
  · apply max_le
    · apply loss_part hb hbl _ (le_max_left _ _)
      exact (neg_le_neg (slope_low hi.le ho hh point)).trans (by rw [neg_sub]; exact dbl_sub _ _)
    · exact loss_part ha hal ((slope_high hi.le ho hh hu point).trans (dbl_sub _ _)) (le_max_right _ _)

theorem final_round (first loss last : ℕ) : dbl first - dbl last + dbl loss / unit ≤
    scaled (up (first*unit+loss-last*unit) FastCore.sq) := by
  apply le_trans _ (scale_up _ (by decide : 0 < FastCore.sq))
  have hu := unit_pos
  have he : ((first:ℝ)*unit+loss-last*unit) ≤ (↑(first*unit+loss-last*unit : ℕ) : ℝ) := by
    have ht : first*unit+loss ≤ first*unit+loss-last*unit+last*unit := by omega
    rw [sub_le_iff_le_add]; exact_mod_cast ht
  simp only [dbl,scaled,FastCore.sq,Nat.cast_mul]
  field_simp
  <;> linarith only [he]

theorem next_test (idx other point code : ℕ) (hp : point ≤ unit) (hh : code < 16384) :
    ((if (16383-code)*324 < 32768*other then if ratioHi other (code+1) > unit/2 then FastCore.sq+1 else
      up ((profileAngle idx).sx*(snapped (code+1)).cx*FastCore.sq) ((profileAngle other).sn*(unit-ratioHi other (code+1)))
      else (profileAngle idx).sx*unit) ≤ point*(snapped (code+1)).sn) ↔
      ((16384-(code+1))*324 < 32768*other → ratioHi other (code+1) ≤ unit/2) ∧
      highAt idx other (code+1) ≤ point*(snapped (code+1)).sn := by
  have ht : (snapped (code+1)).sn ≤ unit := by
    have he := (snapped_sound (by omega : code+1 ≤ 16384)).1.trans (sin_le_one _)
    by_contra! hn; exact he.not_gt (scaled_unit.symm.trans_lt (scaled_lt hn))
  have hs : point*(snapped (code+1)).sn < FastCore.sq+1 := Nat.lt_succ_of_le (Nat.mul_le_mul hp ht)
  rw [highAt,show 16383-code = 16384-(code+1) by omega]
  split
  next he => split <;> simp_all only [true_implies,he,not_le.mpr hs,false_iff,not_and,gt_iff_lt] <;> omega
  next he => simp only [he,false_implies,true_and]

theorem tangent_eval {idx other point code : ℕ} (hp : point ≤ unit)
    (hu : (16384-code)*324 < 32768*other → ¬ ((profileAngle other).mn = 0 ∨ ratioHi other code > unit/2)) :
    tangentWith true 324 other point code (profileAngle idx) (profileAngle other) =
    up (((point*(snapped code).cx+extraAt idx other code)*unit + lossAt idx point other code) -
      point*(profileAngle idx).cn*unit) FastCore.sq := by
  have hs : ¬ ((16384-code)*324 < 32768*other ∧ ((profileAngle other).mn = 0 ∨ ratioHi other code > unit/2)) :=
    fun hh => hu hh.1 hh.2
  unfold tangentWith
  dsimp only
  unfold ratioHi at hs
  rw [ite_eq_right hs]
  have he : ∀ a b c : Prop, (a ∧ b) ∧ c ↔ a ∧ b ∧ c := fun _ _ _ => and_assoc
  by_cases hc : 1 < code
  · have hsub : 16385-code = 16384-(code-1) := by omega
    by_cases hh : code < 16384
    · have hn := next_test idx other point code hp hh
      simp only [highAt,ratioHi,gt_iff_lt] at hn
      simp only [lossAt,extraAt,prevSpan,nextSpan,lowAt,highAt,ratioHi,ratioLo,hsub,hn,true_and,
        hc,hh,gt_iff_lt,← ite_and,he] <;> rfl
    · simp only [lossAt,extraAt,prevSpan,nextSpan,lowAt,highAt,ratioHi,ratioLo,hsub,true_and,
        hc,hh,false_and,ite_false,gt_iff_lt,← ite_and,he] <;> rfl
  · have hh : code < 16384 := by omega
    have hn := next_test idx other point code hp hh
    simp only [highAt,ratioHi,gt_iff_lt] at hn
    simp only [lossAt,extraAt,prevSpan,nextSpan,lowAt,highAt,ratioHi,ratioLo,hn,true_and,
      show ¬ code > 1 from hc,hc,hh,false_and,ite_false,gt_iff_lt,← ite_and,he] <;> rfl

theorem tangentWith_true_sound {idx other point code : ℕ} (hl : 0 < idx) (hi : idx < 162)
    (ho : other < 162) (hs : idx + other ≤ 162) (hp : point ≤ unit) (hh : code ≤ 16384) :
    F_cd (angle 324 idx) (angle 324 other) (scaled point) ≤
      scaled (tangentWith true 324 other point code (profileAngle idx) (profileAngle other)) := by
  rw [angle_grid,angle_grid]
  by_cases hu : (16384-code)*324 < 32768*other ∧ ((profileAngle other).mn = 0 ∨ ratioHi other code > unit/2)
  · unfold tangentWith
    dsimp only
    unfold ratioHi at hu
    rw [ite_eq_left hu]
    have he : (other:ℝ)*grid = 0 ∨ Transfer.Good (other*grid) := by
      rcases Nat.eq_zero_or_pos other with he | he
      · left; simp [he]
      · exact .inr (grid_good he ho)
    have hsum : idx*grid + other*grid ≤ π/2 := by
      rw [← add_mul,← Nat.cast_add]; exact (grid_mono hs).trans_eq (by simpa using grid_end)
    have hb := Transfer.price_bounds (grid_good hl hi) he hsum (scale_nn point)
    apply (hb.2.1.trans hb.2.2).trans
    have ht := grid_good hl hi
    apply (mul_le_mul_of_nonneg_right (sin_le_one _) (sub_nonneg.mpr ht.2.le)).trans
    rw [scaled,FastCore.sq,Nat.cast_mul,mul_div_cancel_right₀ _ unit_real.ne',unit_cast]
    linarith [pi_bracket.2,ht.1]
  · rw [tangent_eval hp (fun he ht => hu ⟨he,ht⟩)]
    exact (tangent_real hl hi ho hh (fun he => le_of_not_gt (fun ht => hu ⟨he,.inr ht⟩)) point).trans
      (final_round _ _ _)

def costAt (point : ℕ) (arg param : ℝ) := if point = unit then M_c arg else
  if point = 0 then sin arg * (π/2-arg) else F_cd arg param (scaled point)

theorem profilePrice_sound {idx other point code : ℕ} (hi : idx < 162)
    (ho : other < 162) (hs : idx + other ≤ 162) (hp : point ≤ unit) (hh : code ≤ 16384) :
    costAt point (idx*grid) (other*grid) ≤ scaled (profilePrice point idx other code) := by
  simp only [profilePrice,beq_iff_eq,costAt]
  by_cases hz : idx = 0
  · simp only [hz,Nat.cast_zero,zero_mul,M_c,sin_zero,cos_zero,Transfer.F_zero (scale_nn _)]
    simp [scaled]
  rw [ite_eq_right hz]
  split
  · exact (grid_price (Nat.pos_of_ne_zero hz) hi).2
  split
  · apply le_trans _ (scale_up _ unit_pos)
    apply le_trans _ (dbl_mul (profileAngle idx).sx (half+1-(profileAngle idx).lo)).symm.le
    exact mul_le_mul (grid_trig hi.le).2.1 ((sub_le_sub half_bound (grid_lo idx).1).trans (scale_sub _ _))
      (sub_nonneg.mpr (grid_good (Nat.pos_of_ne_zero hz) hi).2.le) (scale_nn _)
  · rw [← angle_grid,← angle_grid]
    exact tangentWith_true_sound (Nat.pos_of_ne_zero hz) hi ho hs hp hh

open Transfer

def freeGrad (val arg : ℝ) := (val-1)*sin arg + cos arg*(freeArg arg val-arg)

theorem arg_grad {val arg : ℝ} (hl : 0 < sin arg/val) (hh : sin arg/val < 1) :
    HasDerivAt (fun pos => freeArg pos val) (cos arg/(val*cos (freeArg arg val))) arg := by
  have ht := Real.hasDerivAt_arcsin (show sin arg/val ≠ -1 by linarith only [hl]) hh.ne
  have hd : HasDerivAt (fun pos => sin pos / val) (cos arg / val) arg := (Real.hasDerivAt_sin arg).div_const val
  have ha := HasDerivAt.comp (h := fun pos => sin pos / val) arg ht hd
  convert ha using 1
  · rfl
  · rw [freeArg,cos_arcsin]; ring

theorem free_grad {val arg : ℝ} (hg : Good arg) (hs : sin arg < val) (hu : val ≤ 1) :
    HasDerivAt (fun pos => freeVal pos val) (freeGrad val arg) arg ∧
    ∃ rate, HasDerivAt (freeGrad val) rate arg ∧ 0 ≤ rate := by
  have hp := hg.spos.trans hs
  have hl := div_pos hg.spos hp
  have hh := (div_lt_one hp).mpr hs
  have he : sin (freeArg arg val) = sin arg / val := sin_arcsin (by linarith) hh.le
  have ht : arg ≤ freeArg arg val := by
    have ha : sin arg ≤ sin arg / val := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hg.spos.le hu)
    simpa only [freeArg,arcsin_sin (by linarith [hg.1,pi_pos] : -(π/2) ≤ arg) hg.2.le] using arcsin_le_arcsin ha
  have hb : freeArg arg val ≤ π/2 := arcsin_le_pi_div_two _
  have hc : 0 < cos (freeArg arg val) := by
    rw [freeArg,cos_arcsin]; apply Real.sqrt_pos.mpr; nlinarith
  have hd := arg_grad hl hh
  constructor
  · have ha := (((hd.cos.sub (Real.hasDerivAt_cos arg)).const_mul val).add
      ((Real.hasDerivAt_sin arg).mul (hd.sub (hasDerivAt_id' arg))))
    convert ha using 1
    · rfl
    · simp only [freeGrad,Pi.sub_apply]
      have hm : val*sin (freeArg arg val) = sin arg := by rw [he,mul_div_cancel₀ _ hp.ne']
      linear_combination (cos arg / (val*cos (freeArg arg val))) * hm
  · have ha := ((Real.hasDerivAt_sin arg).const_mul (val-1)).add
      ((Real.hasDerivAt_cos arg).mul (hd.sub (hasDerivAt_id' arg)))
    refine ⟨_,ha,?_⟩
    have htang := cos_tangent hg (show freeArg arg val ∈ Set.Icc arg (π/2) from ⟨ht,hb⟩)
    unfold D_c at htang
    have hm : cos (freeArg arg val) ≤ cos arg := cos_le_cos_of_nonneg_of_le_pi hg.1.le (by linarith [pi_pos]) ht
    have hpos : 0 ≤ (1-val)*cos arg + sin arg*(freeArg arg val-arg) := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hg.cpos.le) (mul_nonneg hg.spos.le (sub_nonneg.mpr ht))
    have h2 : (1-val)*cos arg + sin arg*(freeArg arg val-arg) ≤ (cos arg - val*cos (freeArg arg val))/val := by
      rw [le_div_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left (show sin arg*(freeArg arg val-arg) ≤ cos arg-cos (freeArg arg val) by
        linarith) hp.le,mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hu) hg.cpos.le) hu]
    have h3 := mul_le_mul_of_nonneg_right h2 hc.le
    have h4 := mul_le_mul_of_nonneg_right hm (hpos.trans h2)
    simp only [Pi.sub_apply]
    field_simp at h3 h4 ⊢
    linarith only [mul_le_mul_of_nonneg_left h3 hc.le,h4]

theorem free_convex {top val : ℝ} (ht : top < π/2) (hp : 0 < val) (hs : sin top ≤ val) (hu : val ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 top) (fun pos => F_cd pos 0 val) := by
  have he : Set.EqOn (fun pos => freeVal pos val) (fun pos => F_cd pos 0 val) (Set.Icc 0 top) := by
    intro pos hh
    rcases hh.1.eq_or_lt with hz | hz
    · simp [← hz,F_zero hp.le,freeVal,freeArg,D_c]
    · exact (free_max ⟨hz,hh.2.trans_lt ht⟩ ((sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) ht.le hh.2).trans hs) hu).symm
  have hgrad (pos : ℝ) (hh : pos ∈ Set.Ioo 0 top) := free_grad (show Good pos from ⟨hh.1,hh.2.trans ht⟩)
    ((Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hh.1,pi_pos]) ht.le hh.2).trans_le hs) hu
  have hd (pos : ℝ) (hh : pos ∈ Set.Ioo 0 top) : ∃ rate,
      HasDerivAt (deriv fun arg => freeVal arg val) rate pos ∧ 0 ≤ rate := by
    obtain ⟨rate,hr,hn⟩ := (hgrad pos hh).2
    refine ⟨rate,hr.congr_of_eventuallyEq ?_,hn⟩
    filter_upwards [isOpen_Ioo.mem_nhds hh] with arg ha using (hgrad arg ha).1.deriv
  apply ConvexOn.congr _ he
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · unfold freeVal D_c freeArg; fun_prop
  · rw [interior_Icc]; exact fun pos hh => (hgrad pos hh).1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro pos hh; obtain ⟨_,hr,_⟩ := hd pos hh; exact hr.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro pos hh; obtain ⟨_,hr,hn⟩ := hd pos hh; exact hn.trans_eq hr.deriv.symm

theorem right_convex {low top mix : ℝ} (hl : 0 ≤ low) (hle : low ≤ top) (ht : top < π/2)
    (hr : mix ∈ Set.Icc (0 : ℝ) 1) :
    M_c ((1-mix)*low+mix*top) ≤ (1-mix)*M_c low + mix*M_c top := by
  have hs := sub_nonneg.mpr hr.2
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 (show low ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hle.trans ht.le⟩)
    (show top ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht.le⟩) hs hr.1 (by ring)
  simp only [smul_eq_mul] at hc
  have hp := cos_pos_of_mem_Ioo (show low ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hle.trans_lt ht⟩)
  have hq := cos_pos_of_mem_Ioo (show top ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht⟩)
  have hmin : 0 < (1-mix)*cos low + mix*cos top := by
    rcases hr.1.eq_or_lt with hz | hz
    · simpa [← hz] using hp
    · positivity
  have inv : 1/cos ((1-mix)*low+mix*top) ≤ (1-mix)/cos low + mix/cos top := by
    apply (one_div_le_one_div_of_le hmin hc).trans
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hs hr.1) (sq_nonneg (cos low-cos top))]
  have ident (arg : ℝ) : M_c arg = 10/9*(1/cos arg - cos arg) := by
    rw [M_c,show sin arg ^ 2 = 1-cos arg ^ 2 by linarith [sin_sq_add_cos_sq arg]]
    by_cases hz : cos arg = 0
    · simp [hz]
    · field_simp
  rw [ident,ident,ident]
  rw [div_eq_mul_one_div (1-mix),div_eq_mul_one_div mix] at inv
  linarith only [hc,inv]

theorem cost_zero {point : ℕ} (arg : ℝ) : costAt point 0 arg = 0 := by
  simp [costAt,M_c,F_zero (scale_nn _)]

theorem price_left {arg : ℝ} (hl : 0 ≤ arg) (ht : arg < π/2) : F_cd arg 0 0 = sin arg*(π/2-arg) := by
  rcases hl.eq_or_lt with hz | hz
  · simp [← hz,F_zero le_rfl]
  have hg : Good arg := ⟨hz,ht⟩
  apply le_antisymm (price_bounds hg (.inl rfl) (by linarith) le_rfl).2.2
  simpa [corrected,D_c] using corrected_le_F hg (Or.inl rfl) (le_refl (0:ℝ))
    (show π/2 ∈ Set.Icc arg (π/2) from ⟨ht.le,le_rfl⟩)

theorem cost_shift {point : ℕ} {low top mix par arg other : ℝ} (hl : 0 ≤ low) (hle : low ≤ top) (ht : top < π/2)
    (hr : mix ∈ Set.Icc (0 : ℝ) 1) (he : arg = (1-mix)*low+mix*top) (ho : 0 ≤ other)
    (hs : top+other ≤ π/2) (hd : other ≤ par) (hb : arg+par ≤ π/2) (hp : scaled point ≤ 1) (htop0 : 0 < top) :
    0 ≤ costAt point arg par ∧ costAt point arg par ≤ (1-mix)*costAt point low other + mix*costAt point top other +
      (if point = unit then 0 else 0.45*(top-low)^2) ∧
    (sin top ≤ scaled point → point ≠ unit → costAt point arg par ≤
      (1-mix)*costAt point low 0 + mix*costAt point top 0) := by
  have ha : low ≤ arg := by nlinarith [hr.1]
  have hc : arg ≤ top := by nlinarith [hr.2]
  have hg := hl.trans ha
  have hx := scale_nn point
  have hn (val : ℝ) (hv : 0 ≤ val) (hu : val < π/2) : 0 ≤ M_c val := by
    have : 0 < cos val := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hu⟩
    unfold M_c; positivity
  by_cases hu : point = unit
  · simp only [costAt,hu,ite_true,add_zero,ne_eq,not_true_eq_false,false_implies,implies_true,and_true]
    exact ⟨hn _ hg (hc.trans_lt ht),he.symm ▸ right_convex hl hle ht hr⟩
  have hd' : other = 0 ∨ Good other := ho.eq_or_lt.imp Eq.symm (fun hh => ⟨hh,by linarith⟩)
  have hm' : 0 ≤ costAt point arg par ∧ costAt point arg par ≤ costAt point arg other := by
    rcases hg.eq_or_lt with hz | hz
    · simp [← hz,cost_zero]
    have harg : Good arg := ⟨hz,hc.trans_lt ht⟩
    rw [costAt,costAt,ite_eq_right hu,ite_eq_right hu]
    split
    · exact ⟨mul_nonneg harg.spos.le (sub_nonneg.mpr harg.2.le),le_rfl⟩
    rcases (ho.trans hd).eq_or_lt with hz | hz
    · have : other = par := by linarith
      subst other
      exact ⟨F_nonneg harg hd' hb hx,le_rfl⟩
    · have hpar : Good par := ⟨hz,by linarith⟩
      exact ⟨F_nonneg harg (.inr hpar) hb hx,F_parameter harg hpar hd' hd hx⟩
  refine ⟨hm'.1,hm'.2.trans ?_,?_⟩
  · simp only [costAt,ite_eq_right hu]
    split
    · rw [← price_left hg (hc.trans_lt ht),← price_left hl (hle.trans_lt ht),← price_left (hl.trans hle) ht,he]
      exact F_cd_affine_shift hl hle ht (.inl rfl) (by linarith) ⟨le_rfl,by norm_num⟩ hr
    · rw [he]; exact F_cd_affine_shift hl hle ht hd' hs ⟨hx,hp⟩ hr
  · intro htop _
    rcases hg.eq_or_lt with hz | hz
    · have hz' : low = 0 := by linarith
      rw [← hz,hz',cost_zero,cost_zero,mul_zero,zero_add]
      rcases hr.1.eq_or_lt with hm | hm
      · rw [← hm,zero_mul]
      · have : top = 0 := by nlinarith [hr.1]
        rw [this,cost_zero,mul_zero]
    have hpos := (Good.spos (c := top) ⟨hz.trans_le hc,ht⟩).trans_le htop
    have hne : point ≠ 0 := by intro hz; simp [hz,scaled] at hpos
    simp only [costAt,ite_eq_right hu,ite_eq_right hne]
    have hpar : par = 0 ∨ Good par := (ho.trans hd).eq_or_lt.imp Eq.symm (fun hh => ⟨hh,by linarith⟩)
    apply (price_bounds ⟨hz,hc.trans_lt ht⟩ hpar hb hx).2.1.trans
    rw [he]
    exact (free_convex ht hpos htop hp).2 ⟨hl,hle⟩ ⟨hl.trans hle,le_rfl⟩ (sub_nonneg.mpr hr.2) hr.1 (by ring)

def denomAt (point : ℕ) := if point = unit then (1:ℝ) else if point = 0 then Phi (7/10000) else Phi (scaled point)
def slopeAt (line : Line) (den : ℝ) := ((line.stop:ℝ)-line.start) / ((unit:ℝ)*line.width*den)
def intercept (line : Line) (den : ℝ) := ((line.start:ℝ)+line.shift) / ((unit:ℝ)*den) + line.diff*slopeAt line den
def near (base lag : ℕ) := min (base-2) (162-(lag+2))
def off (lag : ℕ) := up ((lag+2)*(piG+1)) 32400 - (profileAngle (lag-2)).lo
def bump (lag : ℕ) := up (45*off lag*off lag) (100*unit)

theorem code_ok (bits pos : ℕ) : field bits pos 14 + 1 ≤ 16384 :=
  Nat.mod_lt _ (by decide : 0 < 1 <<< 14)

theorem bump_bound (lag : ℕ) :
    0.45*(((lag+2:ℕ):ℝ)*grid-((lag-2:ℕ):ℝ)*grid)^2 ≤ scaled (bump lag) := by
  have hd := (sub_le_sub (grid_lo (lag+2)).2 (grid_lo (lag-2)).1).trans (scale_sub _ _)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr
    (grid_mono (by omega : lag-2 ≤ lag+2))) hd 2) (by norm_num : (0:ℝ) ≤ 0.45))
  apply le_trans _ (scale_up _ (by decide : 0 < 100*unit))
  change 0.45 * scaled (off lag) ^ 2 ≤ _
  simp only [scaled,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem interpolate {first last extra start stop val err mix : ℝ}
    (hr : mix ∈ Set.Icc (0:ℝ) 1) (hf : first ≤ start) (hl : last ≤ stop) (he : err ≤ extra)
    (hv : val ≤ (1-mix)*first + mix*last + err) : val ≤ (1-mix)*start+mix*stop+extra :=
  hv.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hl hr.1)) he)

theorem shift_bound (prices : Prices) (base lag seq : ℕ) (ht : lag+2 < 162) (hp : prices.point ≤ unit)
    {arg par mix : ℝ} (hr : mix ∈ Set.Icc (0:ℝ) 1)
    (he : arg = (1-mix)*(((lag-2:ℕ):ℝ)*grid)+mix*(((lag+2:ℕ):ℝ)*grid))
    (hd : near base lag * grid ≤ par) (hb : arg+par ≤ π/2) :
    let line := makeLine prices base lag seq
    0 ≤ costAt prices.point arg par ∧ costAt prices.point arg par ≤
      (1-mix)*scaled line.start + mix*scaled line.stop + scaled line.shift := by
  let line := makeLine prices base lag seq
  have hn : near base lag ≤ 162-(lag+2) := min_le_right _ _
  have ho : near base lag < 162 := by omega
  have hs : lag+2 + near base lag ≤ 162 := by omega
  have hh : ((lag+2:ℕ):ℝ)*grid + near base lag*grid ≤ π/2 := by
    rw [← add_mul,← Nat.cast_add]; exact (grid_mono hs).trans_eq (by simpa using grid_end)
  have hg := grid_bounds.1
  have ht' := grid_good (by omega) ht
  obtain ⟨hz,hc,hf⟩ := cost_shift (point := prices.point) (by positivity)
    (grid_mono (by omega : lag-2 ≤ lag+2)) ht'.2 hr he (by positivity) hh hd hb
    ((scaled_le hp).trans_eq scaled_unit) ht'.1
  have hu : costAt prices.point (((lag-2:ℕ):ℝ)*grid) (near base lag*grid) ≤ scaled line.start :=
    profilePrice_sound (by omega) ho (by omega) hp (code_ok prices.codes (28*seq))
  have hv : costAt prices.point (((lag+2:ℕ):ℝ)*grid) (near base lag*grid) ≤ scaled line.stop :=
    profilePrice_sound ht ho hs hp (code_ok prices.codes (28*seq+14))
  refine ⟨hz,?_⟩
  change _ ≤ (1-mix)*scaled line.start + mix*scaled line.stop + scaled line.shift
  by_cases eq : prices.point = unit
  · rw [ite_eq_left eq] at hc
    exact interpolate hr hu hv (scale_nn _) hc
  rw [ite_eq_right eq] at hc
  by_cases hl : bump lag ≤ line.shift
  · exact interpolate hr hu hv ((bump_bound lag).trans (scaled_le hl)) hc
  have ha : prices.point ≥ (profileAngle (lag+2)).sx ∧
      max (freePrice prices (lag-2)-line.start) (freePrice prices (lag+2)-line.stop) ≤ line.shift := by
    have heq : line.shift = (if prices.point ≥ (profileAngle (lag+2)).sx then
        min (bump lag) (max (freePrice prices (lag-2)-line.start) (freePrice prices (lag+2)-line.stop))
        else bump lag) := by
      change (if prices.point == unit then 0 else _) = _
      rw [ite_eq_right (by simpa using eq)]; rfl
    split at heq
    next he' => exact ⟨he',by omega⟩
    next => omega
  have hf' (idx : ℕ) (hi : idx < 162) : costAt prices.point (idx*grid) 0 ≤ scaled (freePrice prices idx) := by
    simpa only [Nat.cast_zero,zero_mul,freePrice] using profilePrice_sound (other := 0) hi
      (by decide) (by omega) hp (code_ok prices.freeCodes (14*idx))
  have h1 := (sub_le_iff_le_add.mp ((scale_sub _ _).trans (scaled_le ((le_max_left _ _).trans ha.2))))
  have h2 := (sub_le_iff_le_add.mp ((scale_sub _ _).trans (scaled_le ((le_max_right _ _).trans ha.2))))
  have h3 := (hf ((grid_trig ht.le).2.1.trans (scaled_le ha.1)) eq).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hf' (lag-2) (by omega)).trans h1) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left ((hf' (lag+2) ht).trans h2) hr.1))
  exact h3.trans_eq (by ring)

def Dominates (point base lag : ℕ) (aa bb : ℝ) : Prop :=
  (∀ arg par : ℝ, ((lag-2:ℕ):ℝ)*grid ≤ arg → arg ≤ ((lag+2:ℕ):ℝ)*grid →
    near base lag * grid ≤ par → arg+par ≤ π/2 → costAt point arg par / denomAt point ≤ aa+bb*(arg/grid-lag)) ∧
  ∀ pos : ℝ, ((lag-2:ℕ):ℝ)-lag ≤ pos → pos ≤ 2 → 0 ≤ aa+bb*pos

theorem makeLine_sound (prices : Prices) (base lag seq : ℕ) (ht : lag+2 < 162) (hp : prices.point ≤ unit)
    (hd : 0 < denomAt prices.point) : let line := makeLine prices base lag seq
    Dominates prices.point base lag (intercept line (denomAt prices.point)) (slopeAt line (denomAt prices.point)) := by
  let line := makeLine prices base lag seq
  let den := denomAt prices.point
  let low : ℝ := (lag-2:ℕ)
  let top : ℝ := (lag+2:ℕ)
  have hw : low < top := by unfold low top; exact_mod_cast (by omega : lag-2 < lag+2)
  have hwidth : (line.width:ℝ) = top-low := Nat.cast_sub (by omega : lag-2 ≤ lag+2)
  have hdiff : (line.diff:ℝ) = (lag:ℝ)-low := Nat.cast_sub (Nat.sub_le _ _)
  have hu := unit_pos
  have hg := grid_bounds.1
  have hd' : 0 < den := hd
  have hi (pos mix : ℝ) (he : pos+lag = low+mix*(top-low)) :
      ((1-mix)*scaled line.start+mix*scaled line.stop+scaled line.shift)/den = intercept line den + slopeAt line den * pos := by
    rw [show pos = low+mix*(top-low)-lag by linarith only [he]]
    unfold intercept slopeAt scaled
    rw [hwidth,hdiff]
    have := sub_pos.mpr hw
    field_simp
    ring
  have hm (pos : ℝ) (hl : low ≤ pos+lag) (hh : pos+lag ≤ top) :
      ∃ mix ∈ Set.Icc (0:ℝ) 1, pos+lag = low+mix*(top-low) := by
    have ht := sub_pos.mpr hw
    exact ⟨(pos+lag-low)/(top-low),⟨div_nonneg (by linarith) ht.le,(div_le_one ht).mpr (by linarith)⟩,
      by rw [div_mul_cancel₀ _ ht.ne']; ring⟩
  constructor
  · intro arg par hl hh ho hs
    obtain ⟨mix,hr,he⟩ := hm (arg/grid-lag) (by rw [sub_add_cancel]; exact (le_div_iff₀ hg).mpr hl)
      (by rw [sub_add_cancel]; exact (div_le_iff₀ hg).mpr hh)
    rw [← hi _ _ he]
    have ha : arg = (1-mix)*(low*grid)+mix*(top*grid) := by
      rw [sub_add_cancel,div_eq_iff hg.ne'] at he; rw [he]; ring
    exact div_le_div_of_nonneg_right (shift_bound prices base lag seq ht hp hr ha ho hs).2 hd.le
  · intro pos hl hh
    obtain ⟨mix,hr,he⟩ := hm pos (by unfold low; linarith) (by unfold top; push_cast; linarith)
    rw [← hi _ _ he]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (scale_nn _))
      (mul_nonneg hr.1 (scale_nn _))) (scale_nn _)) hd.le

def coeff (aa bb delta : ℝ) := aa + |bb|/16 + delta/2*bb

theorem coeff_bound (line : Line) (offset : ℕ) {den : ℝ} (hd : 0 < den) (hw : 0 < line.width)
    (hf : 8*offset ≤ 16*line.diff+16) :
    let rise := line.stop-line.start
    let fall := line.start-line.stop
    let factor := 16*line.diff+16-8*offset
    let num := 16*(line.start+line.shift)*line.width+factor*rise+rise+fall-factor*fall
    coeff (intercept line den) (slopeAt line den) (2-offset) ≤ (num:ℝ)/(16*line.width*unit*den) := by
  intro rise fall factor num
  have hu := unit_pos
  have he : (line.stop:ℝ)-line.start = (rise:ℝ)-fall := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact_mod_cast (show line.stop+fall = rise+line.start by unfold rise fall; omega)
  have ha : |(line.stop:ℝ)-line.start| = (rise:ℝ)+fall := by
    rcases le_total line.stop line.start with hi|hi
    · simp [rise,fall,Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hi))]
    · simp [rise,fall,Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
  have hnum : (16:ℝ)*(line.start+(line.shift:ℝ))*line.width+factor*rise+rise+fall-factor*fall ≤ (num:ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 16*(line.start+line.shift)*line.width+factor*rise+rise+fall ≤ num+factor*fall by
      unfold num; omega)
  have hfactor : (factor:ℝ) = 16*line.diff+16-8*offset := by unfold factor; rw [Nat.cast_sub hf]; push_cast; rfl
  rw [hfactor] at hnum
  rw [coeff,intercept,slopeAt,abs_div,abs_of_pos (by positivity : (0:ℝ) < unit * (line.width:ℝ) * den),ha,he]
  field_simp
  linarith only [hnum]

theorem contribution_bound (line : Line) {offset weight divisor dnom : ℕ} {den : ℝ} (hd : 0 < den)
    (hw : 0 < line.width) (hf : 8*offset ≤ 16*line.diff+16) (hp : 0 < divisor) (hq : 0 < dnom)
    (he : (divisor:ℝ) ≤ unit * den * (dnom:ℝ)) :
    weight / (dnom:ℝ) * coeff (intercept line den) (slopeAt line den) (2-offset) ≤
      scaled (contribution line weight divisor offset) := by
  have hu := unit_pos
  apply le_trans (mul_le_mul_of_nonneg_left (coeff_bound line offset hd hw hf) (by positivity : (0:ℝ) ≤ weight / (dnom:ℝ)))
  unfold contribution
  dsimp only
  generalize 16*(line.start+line.shift)*line.width + _ + _ + _ - _ = num
  apply le_trans _ (scale_up _ (by positivity : 0 < 16*line.width*divisor))
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  <;> nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (num:ℝ)*weight)]

def addr (base offset : ℕ) := 5*(base+1)+offset
def digit (ent : Entry) (line : Line) (divisor slot : ℕ) :=
  if slot / 5 = ent.base+1 then contribution line ent.weight divisor (slot % 5) else 0

theorem digit_enc (prices : Prices) (ent : Entry) (state : Sums) :
    let line := makeLine prices ent.base ent.lag state.count
    let next := addLine prices ent.base ent.lag ent.weight state
    ∃ data, next.cells = state.cells + data ∧ Enc 64 data (digit ent line prices.divisor) ∧
      (next.valid → state.valid ∧ ∀ slot, digit ent line prices.divisor slot < 2^52) := by
  intro line next
  let val := contribution line ent.weight prices.divisor
  let pos := 5*(ent.base+1)
  have henc := ((((enc_single 64 pos (val 0)).add (enc_single 64 (pos+1) (val 1))).add
    (enc_single 64 (pos+2) (val 2))).add (enc_single 64 (pos+3) (val 3))).add (enc_single 64 (pos+4) (val 4))
  refine ⟨(val 0 <<< (64*pos))+(val 1 <<< (64*(pos+1)))+(val 2 <<< (64*(pos+2)))+
    (val 3 <<< (64*(pos+3)))+(val 4 <<< (64*(pos+4))),?_,?_,?_⟩
  · change state.cells + ((val 0+(val 1 <<< 64)+(val 2 <<< 128)+(val 3 <<< 192)+(val 4 <<< 256)) <<<
      (320*(ent.base+1))) = state.cells + ((val 0 <<< (64*pos))+(val 1 <<< (64*(pos+1)))+
      (val 2 <<< (64*(pos+2)))+(val 3 <<< (64*(pos+3)))+(val 4 <<< (64*(pos+4))))
    simp only [Nat.shiftLeft_eq,mul_add 64,show 64*pos=320*(ent.base+1) by unfold pos; ring,pow_add]
    ring
  · have he (slot : ℕ) : digit ent line prices.divisor slot =
        (if pos = slot then val 0 else 0)+(if pos+1 = slot then val 1 else 0)+
        (if pos+2 = slot then val 2 else 0)+(if pos+3 = slot then val 3 else 0)+(if pos+4 = slot then val 4 else 0) := by
      change (if slot/5 = ent.base+1 then val (slot % 5) else 0) = _
      split
      next hh =>
        have hm : slot % 5 < 5 := Nat.mod_lt _ (by decide)
        have hp : pos = 5*(ent.base+1) := rfl
        interval_cases he : slot % 5 <;> split_ifs <;> omega
      next hh => unfold pos; split_ifs <;> omega
    rw [funext he]; exact henc
  · intro hv
    change (state.valid && decide (max (max (val 0) (val 1)) (max (val 2) (max (val 3) (val 4))) < 4503599627370496)) = true at hv
    simp only [Bool.and_eq_true,decide_eq_true_eq,max_lt_iff] at hv
    refine ⟨hv.1,fun slot => ?_⟩
    change (if slot/5 = ent.base+1 then val (slot % 5) else 0) < 4503599627370496
    split
    · have hm : slot % 5 < 5 := Nat.mod_lt _ (by decide)
      interval_cases he : slot % 5 <;> omega
    · decide

abbrev Lines := ℕ → ℕ → Line
def putLine (prices : Prices) (state : Sums) (ent : Entry) := addLine prices ent.base ent.lag ent.weight state
def readDigit (prices : Prices) (lines : Lines) (slot : ℕ) (ent : Entry) :=
  digit ent (lines ent.base ent.lag) prices.divisor slot

theorem sums_order (prices : Prices) (state : Sums) (words : List ℕ) :
    sums prices state words = (ordered words).foldl (putLine prices) state := by
  induction words generalizing state with
  | nil => rfl
  | cons word tail ih =>
    rw [sums,ordered]
    dsimp only [unpack]
    rw [ih]
    by_cases he : word % 256 = field word 8 8 <;> simp [he,putLine,Entry.flip]

theorem sums_acc (prices : Prices) (state : Sums) (items : List Entry) (hd : (items.map Entry.pair).Nodup)
    (hv : (items.foldl (putLine prices) state).valid) : state.valid ∧ ∃ (data : ℕ) (lines : Lines),
    (items.foldl (putLine prices) state).cells = state.cells + data ∧
    Enc 64 data (fun slot => (items.map (readDigit prices lines slot)).sum) ∧
    ∀ ent ∈ items, (∃ seq, lines ent.base ent.lag = makeLine prices ent.base ent.lag seq) ∧
      ∀ slot, readDigit prices lines slot ent < 2^52 := by
  induction items generalizing state with
  | nil => exact ⟨hv,0,fun _ _ => ⟨0,0,0,0,0⟩,rfl,enc_zero _,by simp⟩
  | cons ent tail ih =>
    obtain ⟨hn,hds⟩ := List.nodup_cons.mp hd
    obtain ⟨hv',data,lines,he,hen,hg⟩ := ih (putLine prices state ent) hds hv
    obtain ⟨num,hm,hem,hb⟩ := digit_enc prices ent state
    let line := makeLine prices ent.base ent.lag state.count
    let more : Lines := fun base lag => if (base,lag) = ent.pair then line else lines base lag
    have head : more ent.base ent.lag = line := by simp [more,Entry.pair]
    have rest (item : Entry) (hi : item ∈ tail) : more item.base item.lag = lines item.base item.lag := by
      have hne : (item.base,item.lag) ≠ ent.pair := fun he => hn (he ▸ List.mem_map_of_mem (f := Entry.pair) hi)
      simp [more,hne]
    refine ⟨(hb hv').1,num+data,more,?_,?_,?_⟩
    · rw [List.foldl_cons,he,putLine,hm,add_assoc]
    · have heq (slot : ℕ) : (tail.map (readDigit prices more slot)) = tail.map (readDigit prices lines slot) := by
        apply List.map_congr_left; intro item hi; rw [readDigit,rest item hi]; rfl
      simp only [List.map_cons,List.sum_cons,heq]
      have hh (slot : ℕ) : readDigit prices more slot ent = digit ent line prices.divisor slot := by rw [readDigit,head]
      simp only [hh]; exact hem.add hen
    · intro item hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨⟨_,head⟩,fun slot => by rw [readDigit,head]; exact (hb hv').2 slot⟩
      · simp only [readDigit,rest item hi]; exact hg item hi

def rowDigit (base offset : ℕ) (prices : Prices) (lines : Lines) (ent : Entry) :=
  if ent.base = base then contribution (lines ent.base ent.lag) ent.weight prices.divisor offset else 0

theorem sums_fields {spec : ProfileSpec} (hb : BalanceFacts spec) (prices : Prices)
    (hv : (sums prices ⟨0,0,true⟩ spec.records).valid) : ∃ lines : Lines,
    (∀ ent ∈ ordered spec.records, ∃ seq, lines ent.base ent.lag = makeLine prices ent.base ent.lag seq) ∧
    ∀ base offset, offset < 5 → field (sums prices ⟨0,0,true⟩ spec.records).cells (320*(base+1)+64*offset) 64 =
      ((ordered spec.records).map (rowDigit base offset prices lines)).sum := by
  rw [sums_order] at hv ⊢
  obtain ⟨_,data,lines,he,hen,hg⟩ := sums_acc prices ⟨0,0,true⟩ _ hb.entries.distinct hv
  refine ⟨lines,fun ent hm => (hg ent hm).1,fun base offset ho => ?_⟩
  have hbound (slot : ℕ) : ((ordered spec.records).map (readDigit prices lines slot)).sum < 2^64 := by
    apply lt_of_le_of_lt (bounded_sum (cap := 2^52) (fun ent hm => ((hg ent hm).2 slot).le))
    rw [hb.size]; decide
  rw [he,zero_add,show 320*(base+1)+64*offset = 64*addr base offset by unfold addr; ring,hen.read hbound]
  have h1 : addr base offset / 5 = base+1 := by unfold addr; omega
  have h2 : addr base offset % 5 = offset := by unfold addr; omega
  unfold readDigit rowDigit; simp [digit,h1,h2,eq_comm]

abbrev MatrixR := ℕ → ℕ → ℝ
def panel (spec : ProfileSpec) (aa bb : MatrixR) (base : ℕ) (pos : ℝ) :=
  ∑ lag ∈ Icc 1 162, P spec base lag * coeff (aa base lag) (bb base lag) (base-pos)
def slotAt (cells base offset : ℕ) := field cells (320*(base+1)+64*offset) 64

theorem row_sum {items : List Entry} (hg : ∀ ent ∈ items, ent.good) (hd : (items.map Entry.pair).Nodup)
    (base offset : ℕ) (prices : Prices) (lines : Lines) :
    (items.map (rowDigit base offset prices lines)).sum = ∑ lag ∈ Icc 1 162,
      contribution (lines base lag) (wt items base lag) prices.divisor offset := by
  have hz (line : Line) : contribution line 0 prices.divisor offset = 0 := by
    simp only [contribution,mul_zero,zero_mul,up,zero_add]
    generalize 16*line.width*prices.divisor = num
    cases num with
    | zero => rfl
    | succ num => exact Nat.div_eq_of_lt (by omega)
  induction items with
  | nil => simp [wt,hz]
  | cons ent tail ih =>
    obtain ⟨hf,ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.sum_cons,ih (fun item hi => hg _ (.tail _ hi)) ht]
    by_cases he : ent.base = base
    · subst base
      have hm := hg ent (.head _)
      have hl : ent.lag ∈ Icc 1 162 := mem_Icc.mpr ⟨hm.2.1,by have := hm.1; have := hm.2.2.1; omega⟩
      rw [← add_sum_erase _ _ hl,← add_sum_erase _ (fun lag => contribution (lines ent.base lag)
        (wt (ent::tail) ent.base lag) prices.divisor offset) hl,wt_none hf,hz,zero_add,wt_at hd (.head _)]
      rw [rowDigit,ite_eq_left rfl]
      apply congrArg (contribution (lines ent.base ent.lag) ent.weight prices.divisor offset + ·)
      apply sum_congr rfl
      intro lag hh
      simp [wt_add,Entry.pair,Ne.symm (mem_erase.mp hh).1]
    · simp [rowDigit,he,wt_add,Entry.pair]

structure Rows (spec : ProfileSpec) (point cells : ℕ) (aa bb : MatrixR) : Prop where
  lines : ∀ base lag, P spec base lag ≠ 0 → Dominates point base lag (aa base lag) (bb base lag)
  slots : ∀ base offset : ℕ, offset < 5 → panel spec aa bb base (base + (offset:ℝ) - 2) ≤ scaled (slotAt cells base offset)
  empty : ∀ base offset, base = 0 ∨ base = 163 → offset < 5 → slotAt cells base offset = 0

theorem sums_sound {spec : ProfileSpec} (hh : RealProfileHeader spec) (prices : Prices)
    (hp : prices.point ≤ unit) (hd : 0 < denomAt prices.point) (hq : 0 < prices.divisor)
    (he : (prices.divisor:ℝ) ≤ unit * denomAt prices.point * (spec.den:ℝ))
    (hv : (sums prices ⟨0,0,true⟩ spec.records).valid) :
    ∃ aa bb, Rows spec prices.point (sums prices ⟨0,0,true⟩ spec.records).cells aa bb := by
  obtain ⟨lines,hl,hf⟩ := sums_fields hh.matrix prices hv
  have hg := hh.matrix.entries.regular
  have ha (base lag : ℕ) (hn : P spec base lag ≠ 0) : lag+2 < 162 ∧
      ∃ seq, lines base lag = makeLine prices base lag seq := by
    obtain ⟨ent,hm,hei⟩ := wt_support hn
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hei
    have ht := (hg ent hm).2.2.2.2.2.1
    rw [show highG = 96962737 by decide] at ht
    exact ⟨by omega,hl ent hm⟩
  have hd' : 0 < spec.den := by rw [hh.denominator]; decide
  refine ⟨fun base lag => intercept (lines base lag) (denomAt prices.point),
    fun base lag => slopeAt (lines base lag) (denomAt prices.point),?_,?_,?_⟩
  · intro base lag hn
    obtain ⟨ht,seq,heq⟩ := ha base lag hn
    rw [heq]; exact makeLine_sound prices base lag seq ht hp hd
  · intro base offset ho
    rw [panel,slotAt,hf base offset ho,row_sum hg hh.matrix.entries.distinct,scaled,Nat.cast_sum,sum_div]
    apply sum_le_sum
    intro lag hm
    rw [show (base:ℝ)-(base+(offset:ℝ)-2) = 2-offset by ring]
    by_cases hn : P spec base lag = 0
    · rw [hn,zero_mul]; positivity
    obtain ⟨_,seq,heq⟩ := ha base lag hn
    have hj := (mem_Icc.mp hm).1
    rw [heq]
    exact contribution_bound _ (by exact hd) (show 0 < (lag+2)-(lag-2) by omega)
      (show 8*offset ≤ 16*(lag-(lag-2))+16 by omega) hq hd' he
  · intro base offset hb ho
    rw [slotAt,hf base offset ho]
    apply List.sum_eq_zero
    intro num hm
    obtain ⟨ent,hin,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1,h2,h3,_⟩ := hg ent hin
    rw [rowDigit,ite_eq_right (by omega)]

def W (spec : ProfileSpec) (aa bb : MatrixR) (base : ℕ) (pos : ℝ) :=
  max (panel spec aa bb base pos) ((panel spec aa bb (base-1) pos + 4 * panel spec aa bb base pos +
    panel spec aa bb (base+1) pos)/6)

theorem zero_panel (spec : ProfileSpec) (aa bb : MatrixR) (pos : ℝ) (hh : RealProfileHeader spec) :
    panel spec aa bb 0 pos = 0 := by
  apply sum_eq_zero
  intro lag _
  rw [show P spec 0 lag = 0 by by_contra hn; have := (hh.support _ _ hn).1; omega,zero_mul]

theorem mean_six {left center right : ℝ} {first middle last : ℕ}
    (hl : left ≤ scaled first) (hc : center ≤ scaled middle) (hr : right ≤ scaled last) :
    (left + 4*center + right)/6 ≤ scaled (up (first+4*middle+last) 6) := by
  apply le_trans _ (scale_up _ (by decide : 0 < 6))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add (add_le_add hl (mul_le_mul_of_nonneg_left hc
    (by norm_num : (0:ℝ) ≤ 4))) hr) (by norm_num : (0:ℝ) ≤ 6))
  unfold scaled
  exact le_of_eq (by ring)

theorem hat_sound {spec : ProfileSpec} {point cells : ℕ} {aa bb : MatrixR} (hh : RealProfileHeader spec)
    (rows : Rows spec point cells aa bb) (base offset : ℕ) (hl : 1 ≤ offset) (hu : offset ≤ 3) :
    let pos := (base:ℝ)+offset-2
    0 ≤ W spec aa bb base pos ∧ W spec aa bb base pos ≤ scaled (hat cells base offset) := by
  intro pos
  have hc := rows.slots base offset (by omega)
  have hp : panel spec aa bb (base-1) pos ≤ scaled (field cells (320*(base+1)+64*offset-256) 64) := by
    by_cases hz : base = 0
    · rw [hz,Nat.zero_sub,zero_panel _ _ _ _ hh]; exact scale_nn _
    have he : pos = ((base-1:ℕ):ℝ)+((offset+1:ℕ):ℝ)-2 := by
      unfold pos; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he,show 320*(base+1)+64*offset-256 = 320*(base-1+1)+64*(offset+1) by omega]
    exact rows.slots _ _ (by omega)
  have hn : panel spec aa bb (base+1) pos ≤ scaled (field cells (320*(base+1)+64*offset+256) 64) := by
    have he : pos = ((base+1:ℕ):ℝ)+((offset-1:ℕ):ℝ)-2 := by
      unfold pos; rw [Nat.cast_sub hl]; push_cast; ring
    rw [he,show 320*(base+1)+64*offset+256 = 320*(base+1+1)+64*(offset-1) by omega]
    exact rows.slots _ _ (by omega)
  constructor
  · apply le_trans _ (le_max_left _ _)
    apply sum_nonneg
    intro lag hm
    by_cases hz : P spec base lag = 0
    · rw [hz,zero_mul]
    have hj := (mem_Icc.mp hm).1
    have hlo : ((lag-2:ℕ):ℝ)+1 ≤ lag := by exact_mod_cast (by omega : lag-2+1 ≤ lag)
    have hs := (rows.lines base lag hz).2 ((base-pos)/2) (by unfold pos; linarith [show (offset:ℝ) ≤ 3 by exact_mod_cast hu])
      (by unfold pos; linarith [Nat.cast_nonneg (α := ℝ) offset])
    apply mul_nonneg (P_nonneg _ _ _)
    unfold coeff
    linarith only [hs,abs_nonneg (bb base lag)]
  · apply max_le
    · exact hc.trans (scaled_le (le_max_left _ _))
    · exact (mean_six hp hc hn).trans (scaled_le (le_max_right _ _))

def poly (spec : ProfileSpec) (aa bb : MatrixR) (cell degree : ℕ) : ℝ :=
  match degree with
  | 0 => W spec aa bb cell cell
  | 1 => (W spec aa bb cell (cell+1) + W spec aa bb (cell+1) cell)/2
  | 2 => W spec aa bb (cell+1) (cell+1)
  | _ => 0

theorem poly_bound {spec : ProfileSpec} {point cells : ℕ} {aa bb : MatrixR} (hh : RealProfileHeader spec)
    (rows : Rows spec point cells aa bb) (cell degree : ℕ) :
    0 ≤ poly spec aa bb cell degree ∧ poly spec aa bb cell degree ≤ scaled (quadratic cells cell degree) := by
  have center (idx : ℕ) := hat_sound hh rows idx 2 (by decide) (by decide)
  simp only [Nat.cast_ofNat,add_sub_cancel_right] at center
  match degree with
  | 0 => exact center cell
  | 1 =>
    have hl := hat_sound hh rows cell 3 (by decide) (by decide)
    have hr := hat_sound hh rows (cell+1) 1 (by decide) (by decide)
    dsimp only at hl hr
    rw [Nat.cast_ofNat,show (cell:ℝ)+3-2 = cell+1 by ring] at hl
    rw [Nat.cast_add,Nat.cast_one,show (cell:ℝ)+1+1-2 = cell by ring] at hr
    rw [poly,quadratic]
    refine ⟨by have := hl.1; have := hr.1; positivity,?_⟩
    apply le_trans (div_le_div_of_nonneg_right (add_le_add hl.2 hr.2) (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans _ (scale_up _ (by decide : 0 < 2))
    rw [← scale_add,scaled,Nat.cast_ofNat,div_right_comm]
  | 2 => simpa only [poly,quadratic,Nat.cast_add,Nat.cast_one] using center (cell+1)
  | _+3 => simp [poly,quadratic,scaled]

def tailWeight (cell degree : ℕ) : ℕ :=
  if cell == 0 then (if degree == 0 then 6 else if degree == 1 then 4 else if degree == 2 then 2 else 1)
  else if cell == 1 && degree == 0 then 1 else 0

def t_tail (cell degree : ℕ) : ℝ := 2*(3061/10000)*((1605/1000)*tailWeight cell degree/6 +
  (1001/1000)*grid*((6-3*cell-degree:ℕ):ℝ)/3)

def P_bern (spec : ProfileSpec) (aa bb : MatrixR) (cell degree : ℕ) : ℝ :=
  2/3 * (((3-degree:ℕ):ℝ)*sin (cell*grid)*poly spec aa bb cell degree +
    degree*(sin (cell*grid)+grid*cos (cell*grid))*poly spec aa bb cell (degree-1))

theorem ray_bound {spec : ProfileSpec} (hh : RealProfileHeader spec) (cell degree : ℕ) :
    t_tail cell degree ≤ scaled (ray spec cell degree) := by
  apply le_trans _ (scale_up (2*spec.alpha*(spec.gamma*unit*tailWeight cell degree+2002*highG*(6-3*cell-degree)))
    (by decide : 0 < 60000000))
  rw [t_tail,hh.tailFactor,hh.capacityFactor]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,unit_cast]
  have hg := grid_bounds.2.1
  rw [scaled,unit_cast] at hg
  linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (6-3*cell-degree))]

theorem bern_bound {spec : ProfileSpec} {point cells : ℕ} {aa bb : MatrixR} (hh : RealProfileHeader spec)
    (rows : Rows spec point cells aa bb) (cell degree : ℕ) (hc : cell < 162) :
    P_bern spec aa bb cell degree + t_tail cell degree ≤ cubic spec cells cell degree := by
  have ht := grid_trig hc.le
  have hs := (scale_nn _).trans ht.1
  have hco := (scale_nn _).trans ht.2.2.1
  have ha : sin (cell*grid) + grid*cos (cell*grid) ≤ scaled (raised cell) := by
    rw [raised,scale_add]
    apply add_le_add ht.2.1
    apply le_trans (mul_le_mul grid_bounds.2.1 ht.2.2.2 hco (scale_nn _))
    rw [← dbl_mul]
    exact scale_up _ unit_pos
  have hn := add_nonneg hs (mul_nonneg grid_bounds.1.le hco)
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num : (0:ℝ) ≤ 2/3)) (ray_bound hh _ _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2.1 (Nat.cast_nonneg _))
      (poly_bound hh rows _ _).2 (poly_bound hh rows _ _).1 (mul_nonneg (Nat.cast_nonneg _) (scale_nn _))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
      (poly_bound hh rows _ _).2 (poly_bound hh rows _ _).1 (mul_nonneg (Nat.cast_nonneg _) (scale_nn _))

structure RealProfileTag (spec : ProfileSpec) (tagIdx : ℕ) : Prop where
  index : tagIdx < 59
  header : RealProfileHeader spec
  positive : 0 < denomAt (pt spec tagIdx)
  coefficients : ∃ aa bb : MatrixR,
    (∀ base lag, P spec base lag ≠ 0 → Dominates (pt spec tagIdx) base lag (aa base lag) (bb base lag)) ∧
    (∀ cell < 162, ∀ degree < 4, ¬ (cell = 0 ∧ degree = 0) →
      P_bern spec aa bb cell degree + t_tail cell degree ≤ bound spec tagIdx) ∧
    P_bern spec aa bb 0 0 + t_tail 0 0 ≤ scaled (limit-1)

theorem divisor_sound {spec : ProfileSpec} (hh : RealProfileHeader spec) {idx : ℕ} (hi : idx < 59)
    (hpos : 0 < (if pt spec idx == unit then unit else phi (max 7000000 (pt spec idx)))) :
    0 < denomAt (pt spec idx) ∧
      scaled (if pt spec idx == unit then unit else phi (max 7000000 (pt spec idx))) ≤ denomAt (pt spec idx) := by
  suffices he : scaled (if pt spec idx == unit then unit else phi (max 7000000 (pt spec idx))) ≤ denomAt (pt spec idx) from
    ⟨(scaled_pos hpos).trans_le he,he⟩
  by_cases hz : idx = 0
  · simp only [hz,hh.left,denomAt,beq_iff_eq,ite_eq_right (by decide : 0 ≠ unit),ite_true,
      max_eq_left (Nat.zero_le _)]
    rw [← show scaled 7000000 = 7/10000 by norm_num [scaled,unit_cast]]
    exact phi_sound (by decide) (by decide)
  by_cases hr : idx = 58
  · simp [hr,hh.rightPoint,denomAt,scaled_unit]
  obtain ⟨hl,hu⟩ := hh.toGridFacts.ordinary (idx := idx) (by omega) (by omega)
  simp only [denomAt,beq_iff_eq,ite_eq_right hu.ne,ite_eq_right (by omega : pt spec idx ≠ 0),max_eq_right hl]
  exact phi_sound (by omega) hu.le

theorem checkProfileTag_sound {spec : ProfileSpec} {idx : ℕ} {words : List ℕ}
    (hh : checkProfileHeader spec = true) (h : checkProfileTag spec idx words = true) : RealProfileTag spec idx := by
  have head := checkProfileHeader_sound hh
  simp only [checkProfileTag,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi,hp,hb,hpos⟩,hv⟩,_⟩,ht⟩ := h
  obtain ⟨hd,he⟩ := divisor_sound head hi hpos
  let prices := priceInputs spec idx words
  have hden : 0 < spec.den := by rw [head.denominator]; decide
  have hr : (prices.divisor:ℝ) ≤ unit*denomAt prices.point*(spec.den:ℝ) := by
    rw [scaled,div_le_iff₀ unit_real,mul_comm] at he
    dsimp only [prices,priceInputs]
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  obtain ⟨aa,bb,hs⟩ := sums_sound head prices hp hd (Nat.mul_pos hpos hden) hr hv
  refine ⟨hi,head,hd,aa,bb,hs.lines,?_,?_⟩
  · intro cell hc degree hg hn
    have hv := (bern_bound head hs cell degree hc).trans (cell_real (cell_at ht hc) hg)
    rw [ceilingAt,ite_eq_right hn] at hv
    exact hv
  · exact (bern_bound head hs 0 0 (by decide)).trans (cell_real (cell_at ht (by decide : 0 < 162)) (by decide))

end

end Conjectures.Erdos.P1045.FastProfileSound
