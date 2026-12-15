import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.FastArithSound
import Conjectures.Erdos.P1045.Transfer

namespace Conjectures.Erdos.P1045.FastSmallSound

open FastCore FastArithSound Finset

def tickets (parent packed base : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if packed == 0 then 0 else
    let child := packed % 256
    let amount := field packed 8 17
    (if base = child then amount else 0) + (if base = parent - child then amount else 0) +
      tickets parent (packed >>> 25) base fuel

theorem insert_valid {order data base lag weight : ℕ} {state : Flow}
    (h : (FastCore.insert order data base lag weight state).valid) : state.valid := by
  simp only [FastCore.insert, Bool.and_eq_true] at h
  exact h.1

theorem split_valid (order data parent amount packed remaining : ℕ) (state : Flow) (fuel : ℕ)
    (h : (FastCore.split order data parent amount packed remaining state fuel).valid) :
    state.valid ∧ (∑ base ∈ Ico 1 parent, tickets parent packed base fuel) = 2 * remaining ∧
    ∀ base ∈ Ico 1 parent, tickets parent packed base fuel = tickets parent packed (parent - base) fuel := by
  induction fuel generalizing packed remaining state with
  | zero => simp [FastCore.split] at h
  | succ fuel ih =>
    rw [FastCore.split] at h
    split at h
    · rename_i hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1, by simp [tickets,hz,h.2], fun base _ => by simp [tickets,hz]⟩
    · rename_i hz
      dsimp only at h
      split at h
      · rename_i hgood
        obtain ⟨hv,hs,he⟩ := ih _ _ _ h
        refine ⟨?_,?_,?_⟩
        · split at hv
          · exact insert_valid hv
          · exact insert_valid (insert_valid hv)
        · have hl : packed % 256 ∈ Ico 1 parent := by rw [mem_Ico]; omega
          have hr : parent - packed % 256 ∈ Ico 1 parent := by rw [mem_Ico]; omega
          simp only [tickets, ite_eq_right hz, sum_add_distrib, sum_ite_eq', hl, hr, ite_true, hs]
          omega
        · intro base hb
          have hh := he base hb
          have hb' := mem_Ico.mp hb
          have h1 : (parent - base = packed % 256) ↔ (base = parent - packed % 256) := by omega
          have h2 : (parent - base = parent - packed % 256) ↔ (base = packed % 256) := by omega
          simp only [tickets, ite_eq_right hz, h1, h2, hh, Nat.add_comm]
      · contradiction

def packedFor (law : List ℕ) (count parent : ℕ) := law[count - parent]?.getD 0

def Normal (law : List ℕ) (count : ℕ) : Prop :=
  ∀ parent ∈ Icc 2 count, let word := packedFor law count parent
    (∑ base ∈ Ico 1 parent, tickets parent word base 130) = 200000 ∧
    ∀ base ∈ Ico 1 parent, tickets parent word base 130 = tickets parent word (parent - base) 130

theorem descend_valid (order data count : ℕ) (state : Flow) (law : List ℕ)
    (h : (descend order data count state law).valid) : state.valid ∧ Normal law count := by
  induction law generalizing count state with
  | nil =>
    simp only [descend, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1, ?_⟩
    intro parent hp
    have := mem_Icc.mp hp
    omega
  | cons word rest ih =>
    rw [descend] at h
    obtain ⟨hv,hn⟩ := ih _ _ h
    obtain ⟨ho,hs,he⟩ := split_valid _ _ _ _ _ _ _ _ hv
    refine ⟨ho,?_⟩
    intro parent hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp hp
    rcases hu.eq_or_lt with rfl | ht
    · simp only [packedFor, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact ⟨hs,he⟩
    · have hf : packedFor (word :: rest) count parent = packedFor rest (count - 1) parent := by
        unfold packedFor
        rw [show count - parent = count - 1 - parent + 1 by omega, List.getElem?_cons_succ]
      rw [hf]
      exact hn parent (mem_Icc.mpr ⟨hl, by omega⟩)

noncomputable def probability (law : List ℕ) (count base lag : ℕ) : ℝ :=
  if 1 ≤ base ∧ 1 ≤ lag ∧ base + lag ≤ count then
    (tickets (base + lag) (packedFor law count (base + lag)) base 130 : ℝ) / 200000
  else 0

theorem law_sound {order count : ℕ} {law : List ℕ} (he : order = 2 * count + 1) (hv : Normal law count) :
    SymmetricSplittingLaw order count (probability law count) := by
  refine ⟨he,?_,?_,?_,?_⟩
  · intro base lag
    unfold probability
    split <;> positivity
  · intro base lag
    unfold probability
    by_cases h : 1 ≤ base ∧ 1 ≤ lag ∧ base + lag ≤ count
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_comm lag base]
      have hh := (hv (base + lag) (by rw [mem_Icc]; omega)).2 base (by rw [mem_Ico]; omega)
      rw [Nat.add_sub_cancel_left] at hh
      rw [hh]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · intro base lag hn
    by_contra hb
    exact hn (by simp [probability,hb])
  · intro parent hp
    have hs := (hv parent hp).1
    have hu := mem_Icc.mp hp
    calc
      _ = ∑ base ∈ Ico 1 parent,
          (tickets parent (packedFor law count parent) base 130 : ℝ) / 200000 := by
        apply sum_congr rfl
        intro base hb
        have ht := mem_Ico.mp hb
        rw [probability, ite_eq_left (by omega), Nat.add_sub_of_le ht.2.le]
      _ = 1 := by rw [← sum_div, ← Nat.cast_sum, hs]; norm_num

theorem packed_lag_overflow :
    let state := FastCore.insert 515 0 1 256 1 ⟨0,0,0,0,true⟩
    state.valid = true ∧ field (edge state.items 1) 16 8 ≠ 256 := by decide

noncomputable section

def receive (order : ℕ) (prob : ℕ → ℕ → ℝ) (prev : ℕ → ℝ) (base lag : ℕ) :=
  2 * Real.sin (angle order base) * (prev (base + lag) / Real.sin (angle order (base + lag))) * prob base lag

def stage (order count : ℕ) (prob : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | num + 1 =>
    let prev := stage order count prob num
    let row := count - num
    fun idx => if idx = row then 1 + ∑ lag ∈ Icc 1 count,
      receive order prob prev row lag * Real.cos (angle order lag) else prev idx

def flow (order count : ℕ) (prob : ℕ → ℕ → ℝ) := receive order prob (stage order count prob count)

variable {order count : ℕ} {prob : ℕ → ℕ → ℝ}

theorem receive_nonneg (hp : SymmetricSplittingLaw order count prob) {prev : ℕ → ℝ}
    (hv : ∀ idx ∈ Icc 1 count, 0 < prev idx) (base lag : ℕ) : 0 ≤ receive order prob prev base lag := by
  unfold receive
  by_cases hz : prob base lag = 0
  · rw [hz,mul_zero]
  obtain ⟨hb,hl,ht⟩ := hp.2.2.2.1 base lag hz
  have hm := mem_Icc.mpr (show 1 ≤ base + lag ∧ base + lag ≤ count by omega)
  have hs := (good_grid hp.1 (idx := base) (by rw [mem_Icc]; omega)).sine
  have hd := (good_grid hp.1 hm).sine
  have hprev := hv _ hm
  exact mul_nonneg (by positivity) (hp.2.1 _ _)

theorem stage_pos (hp : SymmetricSplittingLaw order count prob) (num : ℕ) :
    ∀ idx ∈ Icc 1 count, 0 < stage order count prob num idx := by
  induction num with
  | zero => exact fun _ _ => zero_lt_one
  | succ num ih =>
    intro idx hi
    simp only [stage]
    split
    · exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun lag hl =>
        mul_nonneg (receive_nonneg hp ih _ lag) (good_grid hp.1 hl).cosine.le)
    · exact ih idx hi

theorem stage_fixed (order count : ℕ) (prob : ℕ → ℕ → ℝ) (num idx : ℕ)
    (hlo : count < idx + num) (hhi : num ≤ count) :
    stage order count prob num idx = stage order count prob count idx := by
  suffices ∀ extra : ℕ, stage order count prob (num + extra) idx = stage order count prob num idx by
    simpa [Nat.add_sub_of_le hhi] using (this (count - num)).symm
  intro extra
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [← Nat.add_assoc, stage]
    simp only [ite_eq_right (by omega : idx ≠ count - (num + extra))]
    exact ih

private theorem stage_balance (order count : ℕ) (prob : ℕ → ℕ → ℝ) (idx : ℕ) (hi : idx ∈ Icc 1 count) :
    stage order count prob count idx = 1 + ∑ lag ∈ Icc 1 count,
      flow order count prob idx lag * Real.cos (angle order lag) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  rw [← stage_fixed order count prob (count - idx + 1) idx (by omega) (by omega), stage]
  simp only [show count - (count - idx) = idx by omega, ite_true]
  congr 1
  apply sum_congr rfl
  intro lag hlag
  have hpos := (mem_Icc.mp hlag).1
  unfold flow receive
  rw [stage_fixed order count prob (count - idx) (idx + lag) (by omega) (by omega)]

theorem exact_masses (hp : SymmetricSplittingLaw order count prob) :
    RowMasses order count prob (flow order count prob) :=
  ⟨stage order count prob count, stage_pos hp count, stage_balance order count prob, fun _ _ => rfl⟩

theorem checkSmall_masses (order : ℕ) (law : List ℕ) (plans : List (List ℕ))
    (hodd : Odd order) (h : checkSmall order law plans = true) :
    let count := (order - 1) / 2
    let prob := probability law count
    SymmetricSplittingLaw order count prob ∧ RowMasses order count prob (flow order count prob) := by
  obtain ⟨count,hcount⟩ := hodd
  simp only [checkSmall, Bool.and_eq_true] at h
  have hnorm := (descend_valid _ _ _ _ _ h.1.2).2
  have hsize : order / 2 = (order - 1) / 2 := by omega
  rw [hsize] at hnorm
  have hp := law_sound (order := order) (by omega) hnorm
  exact ⟨hp,exact_masses hp⟩

private theorem unitR : (0 : ℝ) < unit := by exact_mod_cast unit_pos

private theorem sc_nn (num : ℕ) : 0 ≤ scaled num := by unfold scaled; positivity

private theorem sc_add (num den : ℕ) : scaled (num + den) = scaled num + scaled den := by
  simp [scaled, add_div]

private theorem sc_sub (num den : ℕ) : scaled (num - den) = max 0 (scaled num - scaled den) := by
  rcases le_total num den with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.mpr (scaled_le h))]
    simp [scaled]
  · rw [max_eq_right (sub_nonneg.mpr (scaled_le h))]
    simp [scaled, Nat.cast_sub h, sub_div]

private theorem sc_diff (num den : ℕ) : scaled num - scaled den ≤ scaled (num - den) := by
  rw [sc_sub]; exact le_max_right _ _

private def squareVal (num : ℕ) : ℝ := (num : ℝ) / (unit : ℝ) ^ 2
private def cubeVal (num : ℕ) : ℝ := (num : ℝ) / (unit : ℝ) ^ 3

private theorem sqMul (num den : ℕ) : squareVal (num*den) = scaled num * scaled den := by
  simp [squareVal, scaled, div_mul_div_comm, pow_two]

private theorem sqAdd (num den : ℕ) : squareVal (num+den) = squareVal num + squareVal den := by
  simp [squareVal, add_div]

private theorem sqSub (num den : ℕ) : squareVal (num-den) = max 0 (squareVal num - squareVal den) := by
  rcases le_total num den with h | h
  · have hs : squareVal num ≤ squareVal den := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.mpr hs)]
    simp [squareVal]
  · have hs : squareVal den ≤ squareVal num := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    rw [max_eq_right (sub_nonneg.mpr hs)]
    simp [squareVal, Nat.cast_sub h, sub_div]

private theorem cubeMul (num den : ℕ) : cubeVal (num*den) = squareVal num * scaled den := by
  simp [cubeVal, squareVal, scaled, div_mul_div_comm, pow_succ]

private theorem cubeAdd (num den : ℕ) : cubeVal (num+den) = cubeVal num + cubeVal den := by
  simp [cubeVal, add_div]

private theorem sqUp (num : ℕ) : squareVal num ≤ scaled (up num unit) := by
  rw [squareVal, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right (up_bounds _ unit_pos) unitR.le

private theorem scUp (num den : ℕ) : scaled num * scaled den ≤ scaled (up (num*den) unit) := by
  rw [← sqMul]; exact sqUp _

private theorem cubeUp (num : ℕ) : cubeVal num ≤ scaled (up num sq) := by
  have hs : 0 < sq := by decide
  simpa only [FastCore.sq, scaled, cubeVal, Nat.cast_mul, div_div, pow_succ, pow_zero, one_mul] using
    div_le_div_of_nonneg_right (up_bounds num hs) unitR.le

private theorem scDivDown (num : ℕ) {den : ℕ} (hd : 0 < den) :
    scaled (num*unit/den) ≤ scaled num / scaled den := by
  have hu := unitR
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  refine (div_le_div_of_nonneg_right (div_bounds _ hd).1 hu.le).trans_eq ?_
  unfold scaled
  push_cast
  field_simp

private theorem scDivUp (num : ℕ) {den : ℕ} (hd : 0 < den) :
    scaled num / scaled den ≤ scaled (up (num*unit) den) := by
  have hu := unitR
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (up_bounds _ hd) hu.le)
  unfold scaled
  push_cast
  field_simp

private theorem sqDivDown (num den : ℕ) (hd : 0 < den) :
    squareVal (num*sq/den) ≤ squareVal num / squareVal den := by
  have hu := unitR
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  refine (div_le_div_of_nonneg_right (div_bounds _ hd).1 (sq_nonneg (unit:ℝ))).trans_eq ?_
  unfold squareVal FastCore.sq
  push_cast
  field_simp

private theorem sqDivUp (num den : ℕ) (hd : 0 < den) :
    squareVal num / squareVal den ≤ squareVal (up (num*sq) den) := by
  have hu := unitR
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (up_bounds _ hd) (sq_nonneg (unit:ℝ)))
  unfold squareVal FastCore.sq
  push_cast
  field_simp

private theorem tripleUp (first second third : ℕ) {den : ℕ} (hd : 0 < den) :
    scaled first * scaled second * scaled third / scaled den ≤ squareVal (up (first*second*third) den) := by
  have hu := unitR
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (up_bounds _ hd) (sq_nonneg (unit:ℝ)))
  unfold scaled
  push_cast
  field_simp

private def cell (order count idx : ℕ) := atIndex order (table order (count+1)) idx

private theorem grid_low {idx : ℕ} (he : order = 2*count+1) (hi : idx ∈ Icc 1 count) :
    scaled (cell order count idx).lo ≤ angle order idx := by
  have hd : 0 < order := by omega
  have hb := mem_Icc.mp hi
  refine le_trans ?_ (raw_argument (num := idx) hd (by omega)).2.1
  change scaled (idx*piG/(100*order)) ≤ atGuard (idx*piG/order)
  rw [Nat.mul_comm 100, ← Nat.div_div_eq_div_mul]
  have hh := div_le_div_of_nonneg_right (div_bounds (idx*piG/order) (by decide : 0 < 100)).1 unitR.le
  unfold scaled at *
  simpa only [atGuard, div_div, unit_cast, guard_cast, Nat.cast_ofNat, show (100:ℝ)*10000000000 = 1000000000000 by norm_num] using hh

private theorem grid_pos {idx : ℕ} (he : order = 2*count+1) (hle : order ≤ 323)
    (hi : idx ∈ Icc 1 count) : 0 < (cell order count idx).sn ∧ 0 < (cell order count idx).cn := by
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  have hd : 0 < order := by omega
  have ht := good_grid he hi
  have hd' : (0:ℝ) < order := by exact_mod_cast hd
  have hb : (order:ℝ) ≤ 323 := by exact_mod_cast hle
  have hl : (1:ℝ) ≤ idx := by exact_mod_cast hi1
  have hh : (2:ℝ)*idx + 1 ≤ order := by exact_mod_cast (show 2*idx+1 ≤ order by omega)
  have hs := Real.mul_le_sin ht.1.le ht.2.le
  have hc := Real.mul_le_sin (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1.le)
  rw [Real.sin_pi_div_two_sub] at hc
  rw [show 2 / Real.pi * angle order idx = 2*idx/order by unfold angle; field_simp] at hs
  rw [show 2 / Real.pi * (Real.pi / 2-angle order idx) = ((order:ℝ)-2*idx)/order by
    unfold angle; field_simp] at hc
  obtain ⟨_,hu,_,hv⟩ := atIndex_trig order (count+1) idx hd (by omega) (by omega)
  change Real.sin _ ≤ scaled (cell order count idx).sx at hu
  change Real.cos _ ≤ scaled (cell order count idx).cx at hv
  have bound : ∀ num : ℕ, (1:ℝ)/order ≤ scaled (min unit (num+2)) → 0 < num-1 := by
    intro num hn
    by_contra hn'
    have h3 := hn.trans (scaled_le (show min unit (num+2) ≤ 3 by omega))
    simp only [scaled, unit_cast, Nat.cast_ofNat] at h3
    have := (div_le_iff₀ hd').mp h3
    linarith
  constructor
  · apply bound
    exact (div_le_div_of_nonneg_right (by linarith : (1:ℝ) ≤ 2*idx) hd'.le).trans (hs.trans hu)
  · apply bound
    exact (div_le_div_of_nonneg_right (by linarith : (1:ℝ) ≤ order-2*(idx:ℝ)) hd'.le).trans (hc.trans hv)

private theorem grid_trig {idx : ℕ} (he : order = 2*count+1) (hi : idx ∈ Icc 1 count) :
    let val := cell order count idx
    scaled val.sn ≤ Real.sin (angle order idx) ∧ Real.sin (angle order idx) ≤ scaled val.sx ∧
      scaled val.cn ≤ Real.cos (angle order idx) ∧ Real.cos (angle order idx) ≤ scaled val.cx := by
  have hb := mem_Icc.mp hi
  exact atIndex_trig order (count+1) idx (by omega) (by omega) (by omega)

private theorem grid_price {idx : ℕ} (he : order = 2*count+1) (hle : order ≤ 323)
    (hi : idx ∈ Icc 1 count) :
    let val := cell order count idx
    scaled val.mn ≤ M_c (angle order idx) ∧ M_c (angle order idx) ≤ scaled val.mx := by
  have hb := mem_Icc.mp hi
  exact atIndex_price (by omega) (by omega) (by omega) hb.1 (grid_pos he hle hi).2

private theorem halfHi : Real.pi / 2 ≤ scaled (half+1) := by
  norm_num [scaled, half, unit]
  linarith [half_bracket.2]

private theorem angleRange {code : ℕ} (hc : code ≤ 16384) :
    angle 32768 code ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  obtain ⟨hl,hm,hu,_⟩ := raw_argument (num := code) (by decide : 0 < 32768) (by omega)
  exact ⟨hl.trans hm,hu⟩

private theorem activeIff {base code : ℕ} (hd : 0 < order) (hc : code ≤ 16384) :
    (16384-code)*order < 32768*base ↔ Real.pi/2-angle 32768 code < angle order base := by
  have hd' : (0:ℝ) < order := by exact_mod_cast hd
  have hp := Real.pi_pos
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast [Nat.cast_sub hc]
  unfold angle
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

private theorem divideMono {first last left right : ℝ} (h : first ≤ last) (hn : 0 ≤ last)
    (hd : right ≤ left) (hp : 0 < right) : first/left ≤ last/right :=
  div_le_div₀ hn h hp hd

private theorem denomBounds {other : Ang} {trial : Trial} {base arg : ℝ}
    (hb : InteriorAngle base) (hz : arg ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (ha : Real.pi/2-arg < base) (ht : InTrig trial arg)
    (hc : scaled other.cn ≤ Real.cos base) (hd : Real.cos base ≤ scaled other.cx)
    (hm : scaled other.mn ≤ priceM base) (hn : priceM base ≤ scaled other.mx)
    (hp : 0 < other.mn) :
    let under := (trial.sn-other.cx)*unit/other.mx
    let upperQ := up ((trial.sx-other.cn)*unit) other.mn
    scaled under ≤ (Real.sin arg-Real.cos base)/priceM base ∧
    (Real.sin arg-Real.cos base)/priceM base ≤ scaled upperQ := by
  have hmx : 0 < other.mx := by
    by_contra! hnz
    have hh := hb.price_pos.trans_le hn
    simp [scaled, Nat.eq_zero_of_le_zero hnz] at hh
  have hs : Real.cos base ≤ Real.sin arg := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hz.2) (by linarith [hb.2,Real.pi_pos]) ha.le
  refine ⟨(scDivDown _ hmx).trans ?_,le_trans ?_ (scDivUp _ hp)⟩
  · apply divideMono _ (sub_nonneg.mpr hs) hn hb.price_pos
    rw [sc_sub]
    exact max_le (sub_nonneg.mpr hs) (sub_le_sub ht.1 hd)
  · exact divideMono ((sub_le_sub ht.2.1 hc).trans (sc_diff _ _)) (sc_nn _) hm (scaled_pos hp)

private theorem argBounds {under upperQ : ℕ} {base arg : ℝ}
    (hlo : scaled under ≤ (Real.sin arg-Real.cos base)/priceM base)
    (hhi : (Real.sin arg-Real.cos base)/priceM base ≤ scaled upperQ)
    (hok : upperQ ≤ unit / 2) :
    let ref := priceArg base (Real.pi / 2 - arg)
    scaled (unit-upperQ) ≤ ref ∧ ref ≤ scaled (unit-under) ∧
      Real.log (ref⁻¹) ≤ scaled (core (unit-upperQ) unit+6) := by
  have hu := unit_pos
  have hs : scaled (unit-upperQ) ≤ priceArg base (Real.pi / 2 - arg) := by
    rw [priceArg,Real.cos_pi_div_two_sub,sc_sub,scaled_unit]
    refine max_le ?_ (by linarith)
    have := hhi.trans (scaled_le (show upperQ ≤ unit by omega))
    rw [scaled_unit] at this
    linarith
  refine ⟨hs,?_,?_⟩
  · rw [priceArg,Real.cos_pi_div_two_sub,sc_sub,scaled_unit]
    exact le_max_of_le_right (by linarith)
  · have hp : 0 < unit-upperQ := by omega
    have hv := core_sound hp (show unit-upperQ ≤ unit by omega) (by omega)
    refine le_trans (b := Real.log ((unit:ℝ)/(unit-upperQ:ℕ))) (Real.log_le_log (inv_pos.mpr ((scaled_pos hp).trans_le hs)) ?_) ?_
    · have hh := one_div_le_one_div_of_le (scaled_pos hp) hs
      simpa only [one_div, scaled, inv_div] using hh
    · simpa [scaled] using hv.2

private theorem slopeBounds {angle other : Ang} {trial : Trial} {base lag arg : ℝ}
    (hl : InteriorAngle lag) (hb : InteriorAngle base) (ht : InTrig trial arg)
    (hs : scaled angle.sn ≤ Real.sin lag) (hx : Real.sin lag ≤ scaled angle.sx)
    (hd : scaled other.sn ≤ Real.sin base) (he : Real.sin base ≤ scaled other.sx)
    (hp : 0 < other.sn) {under upperQ : ℕ}
    (hlo : scaled (unit-upperQ) ≤ priceArg base (Real.pi/2-arg))
    (hhi : priceArg base (Real.pi/2-arg) ≤ scaled (unit-under)) (hok : upperQ ≤ unit/2) :
    let mid := Real.sin lag * Real.cos arg / (Real.sin base * priceArg base (Real.pi/2-arg))
    squareVal (angle.sn*trial.cn*FastCore.sq/(other.sx*(unit-under))) ≤ mid ∧
    mid ≤ squareVal (up (angle.sx*trial.cx*FastCore.sq) (other.sn*(unit-upperQ))) := by
  have hu := unit_pos
  have hv : 0 < unit-upperQ := by omega
  have harg := (scaled_pos hv).trans_le hlo
  have hnum := (sc_nn trial.cn).trans ht.2.2.1
  have hd1 := mul_pos hb.sine harg
  have hd2 := mul_le_mul he hhi harg.le (sc_nn _)
  have hpos : 0 < other.sx*(unit-under) := by
    by_contra! hbad
    have hh := hd1.trans_le hd2
    rw [← sqMul, Nat.eq_zero_of_le_zero hbad] at hh
    simp [squareVal] at hh
  have hlo' := sqDivDown (angle.sn*trial.cn) _ hpos
  have hhi' := sqDivUp (angle.sx*trial.cx) _ (Nat.mul_pos hp hv)
  rw [sqMul,sqMul] at hlo' hhi'
  constructor
  · exact hlo'.trans (divideMono (mul_le_mul hs ht.2.2.1 (sc_nn _) hl.sine.le)
      (mul_nonneg hl.sine.le hnum) hd2 hd1)
  · exact le_trans (divideMono (mul_le_mul hx ht.2.2.2 hnum (sc_nn _))
      (mul_nonneg (sc_nn _) (sc_nn _)) (mul_le_mul hd hlo (sc_nn _) hb.sine.le)
      (mul_pos (scaled_pos hp) (scaled_pos hv))) hhi'

private theorem activeForm {base lag arg point : ℝ} (hb : InteriorAngle base)
    (ha : Real.pi/2-arg < base) :
    priceH lag base point arg = point * (Real.cos arg - Real.cos lag) +
      (Real.sin lag * (Real.pi/2-base-lag) + Real.sin lag * priceM base *
      Real.log ((priceArg base (Real.pi/2-arg))⁻¹) / Real.sin base) ∧
    slopeH lag base point arg = Real.sin lag * Real.cos arg /
      (Real.sin base * priceArg base (Real.pi/2-arg)) - point * Real.sin arg := by
  have hd := hb.sine.ne'
  have he := (hb.arg_pos (Real.pi/2-arg)).ne'
  unfold priceH slopeH priceQ slopeQ
  rw [ite_eq_left ha.le,ite_eq_left ha.le,Real.sin_pi_div_two_sub,Real.log_inv]
  constructor <;> field_simp <;> ring

private theorem freeForm {base lag arg point : ℝ}
    (ha : ¬ Real.pi/2-arg < base) :
    priceH lag base point arg = point * (Real.cos arg - Real.cos lag) + Real.sin lag * (arg-lag) ∧
    slopeH lag base point arg = Real.sin lag - point * Real.sin arg := by
  unfold priceH slopeH priceQ slopeQ
  rcases (le_of_not_gt ha).eq_or_lt with he|ht
  · rw [← he]
    simp [priceArg]
  · simp [not_le.mpr ht]

private theorem beforeBound {angle : Ang} {trial : Trial} {lag arg : ℝ}
    (hl : scaled angle.lo ≤ lag) (hz : arg ≤ scaled trial.hi) :
    arg-lag ≤ scaled (trial.hi-angle.lo) := (sub_le_sub hz hl).trans (sc_diff _ _)

private theorem afterBound {trial : Trial} {arg : ℝ}
    (hz : scaled trial.hi ≤ arg+2/unit) : Real.pi/2-arg ≤ scaled (half+3-trial.hi) := by
  refine le_trans ?_ (sc_diff _ _)
  have he : scaled (half+3) = scaled (half+1) + 2/unit := by
    rw [show half+3 = half+1+2 by rfl, sc_add]
    simp [scaled]
  rw [he]
  linarith [halfHi]

private theorem activeCost {ang other : Ang} {trial : Trial} {base lag arg : ℝ}
    (hl : InteriorAngle lag) (hb : InteriorAngle base) (hz : arg ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (ha : Real.pi/2-arg < base) (ht : InTrig trial arg)
    (hlow : scaled ang.lo ≤ lag) (hbase : scaled other.lo ≤ base)
    (hs : scaled ang.sn ≤ Real.sin lag) (hx : Real.sin lag ≤ scaled ang.sx)
    (hd : scaled other.sn ≤ Real.sin base) (he : Real.sin base ≤ scaled other.sx)
    (hc : scaled other.cn ≤ Real.cos base) (hh : Real.cos base ≤ scaled other.cx)
    (hm : scaled other.mn ≤ priceM base) (hn : priceM base ≤ scaled other.mx)
    (hp : 0 < other.mn) (hsn : 0 < other.sn)
    (hok : up ((trial.sx-other.cn)*unit) other.mn ≤ unit/2) :
    let lowerQ := (trial.sn-other.cx)*unit/other.mx
    let upperQ := up ((trial.sx-other.cn)*unit) other.mn
    let mid := Real.sin lag * Real.cos arg / (Real.sin base * priceArg base (Real.pi/2-arg))
    squareVal (ang.sn*trial.cn*FastCore.sq/(other.sx*(unit-lowerQ))) ≤ mid ∧
    mid ≤ squareVal (up (ang.sx*trial.cx*FastCore.sq) (other.sn*(unit-upperQ))) ∧
    Real.sin lag * (Real.pi/2-base-lag) + Real.sin lag * priceM base *
      Real.log ((priceArg base (Real.pi/2-arg))⁻¹) / Real.sin base ≤
    squareVal (ang.sx*(half+1-other.lo-ang.lo) +
      up (ang.sx*other.mx*(core (unit-upperQ) unit+6)) other.sn) := by
  obtain ⟨hlo,hhi⟩ := denomBounds hb hz ha ht hc hh hm hn hp
  obtain ⟨hr,hr',hlog⟩ := argBounds hlo hhi hok
  obtain ⟨h1,h2⟩ := slopeBounds hl hb ht hs hx hd he hsn hr hr' hok
  refine ⟨h1,h2,?_⟩
  rw [sqAdd,sqMul]
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left _ hl.sine.le) (mul_le_mul_of_nonneg_right hx (sc_nn _))
    exact (sub_le_sub ((sub_le_sub halfHi hbase).trans (sc_diff _ _)) hlow).trans (sc_diff _ _)
  · refine le_trans ?_ (tripleUp _ _ _ hsn)
    apply divideMono _ (mul_nonneg (mul_nonneg (sc_nn _) (sc_nn _)) (sc_nn _)) hd (scaled_pos hsn)
    exact (mul_le_mul_of_nonneg_left hlog (mul_nonneg hl.sine.le hb.price_pos.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hx hn hb.price_pos.le (sc_nn _)) (sc_nn _))

private theorem cubeDiff (num den : ℕ) : cubeVal num - cubeVal den ≤ cubeVal (num-den) := by
  unfold cubeVal
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total num den with h|h
  · exact (sub_nonpos.mpr (by exact_mod_cast h : (num:ℝ) ≤ den)).trans (by positivity)
  · rw [Nat.cast_sub h]

private theorem tangentRound {lag base arg : ℝ} {point low high extra : ℕ} {ang : Ang} {trial : Trial}
    (hl : InteriorAngle lag) (hb : InteriorAngle base) (hz : arg ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (ht : InTrig trial arg) (hc : scaled ang.cn ≤ Real.cos lag)
    (hprev : arg-lag ≤ scaled (trial.hi-ang.lo)) (hnext : Real.pi/2-arg ≤ scaled (half+3-trial.hi))
    (hval : priceH lag base (scaled point) arg ≤ scaled point * (Real.cos arg-Real.cos lag) + squareVal extra)
    (hlow : squareVal low - scaled point * Real.sin arg ≤ slopeH lag base (scaled point) arg)
    (hhigh : slopeH lag base (scaled point) arg ≤ squareVal high - scaled point * Real.sin arg) :
    F_cd lag base (scaled point) ≤ scaled (up (((point*trial.cx+extra)*unit+
       max ((point*trial.sx-low)*(trial.hi-ang.lo)) ((high-point*trial.sn)*(half+3-trial.hi))) -
       point*ang.cn*unit) FastCore.sq) := by
  have hp := sc_nn point
  have htan := H_neighbors hl hb hp hz (sc_nn (trial.hi-ang.lo)) (sc_nn (half+3-trial.hi))
    (Or.inl (by linarith)) (Or.inl (by linarith))
  have hm : max 0 (-slopeH lag base (scaled point) arg) ≤ squareVal (point*trial.sx-low) := by
    rw [sqSub,sqMul]
    exact max_le_max le_rfl (by linarith [mul_le_mul_of_nonneg_left ht.2.1 hp])
  have hn : max 0 (slopeH lag base (scaled point) arg) ≤ squareVal (high-point*trial.sn) := by
    rw [sqSub,sqMul]
    exact max_le_max le_rfl (by linarith [mul_le_mul_of_nonneg_left ht.1 hp])
  refine htan.trans (le_trans ?_ ((cubeDiff _ _).trans (cubeUp _)))
  rw [cubeAdd,cubeMul,cubeMul,scaled_unit,mul_one,mul_one,sqAdd,sqMul,sqMul,add_sub_right_comm]
  apply add_le_add
  · exact hval.trans (by linarith [mul_le_mul_of_nonneg_left ht.2.2.2 hp,mul_le_mul_of_nonneg_left hc hp])
  · have mono : Monotone cubeVal := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [mono.map_max,cubeMul,cubeMul,mul_comm _ (max 0 (-_)),mul_comm _ (max 0 (slopeH _ _ _ _))]
    exact max_le_max (mul_le_mul_of_nonneg_right hm (sc_nn _)) (mul_le_mul_of_nonneg_right hn (sc_nn _))

set_option maxHeartbeats 1400000 in
theorem tangent_small_sound {base lag point code : ℕ}
    (_h5 : 5 ≤ order) (hle : order ≤ 323) (he : order = 2*count+1)
    (hb : base ∈ Ico 1 count) (hl : lag ∈ Icc 1 count) (_hs : base+lag ≤ count)
    (_hp : 0 < point) (_hu : point < unit) (_hc : 1 ≤ code) (hd : code ≤ 16384) :
    F_cd (angle order lag) (angle order base) (scaled point) ≤
      scaled (FastCore.tangent order base point code (cell order count lag) (cell order count base)) := by
  have hbi := mem_Ico.mp hb
  have hbc : base ∈ Icc 1 count := mem_Icc.mpr ⟨hbi.1,hbi.2.le⟩
  have hlag := good_grid he hl
  have hbase := good_grid he hbc
  have hz := angleRange hd
  have ht := snapped_sound hd
  have hei := snapped_height hd
  have hbefore := beforeBound (grid_low he hl) hei.1
  have hafter := afterBound hei.2
  obtain ⟨hs,hx,hcn,_⟩ := grid_trig he hl
  obtain ⟨hsn,hsx,hco,hcx⟩ := grid_trig he hbc
  obtain ⟨hpp,hcp⟩ := grid_pos he hle hbc
  obtain ⟨hml,hmu⟩ := grid_price he hle hbc
  have branch := activeIff (order := order) (base := base) (by omega) hd
  by_cases ha : (16384-code)*order < 32768*base
  · have haa := branch.mp ha
    by_cases bad : (cell order count base).mn = 0 ∨
        up (((snapped code).sx-(cell order count base).cn)*unit) (cell order count base).mn > unit/2
    · simp only [FastCore.tangent,tangentWith,ha,bad,true_and,ite_true]
      refine (left_ray hlag hbase (sc_nn point)).trans ?_
      have small := mul_le_mul_of_nonneg_right (Real.sin_le_one (angle order lag)) (sub_nonneg.mpr hlag.2.le)
      have pos := hlag.1
      norm_num [scaled, FastCore.sq, unit]
      linarith [half_bracket.2]
    · obtain ⟨hm,hok⟩ := not_or.mp bad
      obtain ⟨hlo,hhi,hcost⟩ := activeCost hlag hbase hz haa ht (grid_low he hl) (grid_low he hbc)
        hs hx hsn hsx hco hcx hml hmu (Nat.pos_of_ne_zero hm) hpp (le_of_not_gt hok)
      obtain ⟨heq,hder⟩ := activeForm (lag := angle order lag) (point := scaled point) hbase haa
      simp only [FastCore.tangent,tangentWith,ha,bad,true_and,ite_true,ite_false,Bool.false_eq_true,false_and]
      exact tangentRound hlag hbase hz ht hcn hbefore hafter (heq.le.trans (add_le_add le_rfl hcost))
        ((sub_le_sub hlo le_rfl).trans hder.ge) (hder.le.trans (sub_le_sub hhi le_rfl))
  · obtain ⟨heq,hder⟩ := freeForm (lag := angle order lag) (point := scaled point) (not_congr branch |>.mp ha)
    simp only [FastCore.tangent,tangentWith,ha,ite_false,Bool.false_eq_true,false_and]
    apply tangentRound hlag hbase hz ht hcn hbefore hafter
    · rw [heq,sqMul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbefore hlag.sine.le).trans
        (mul_le_mul_of_nonneg_right hx (sc_nn _)))
    · rw [hder,sqMul,scaled_unit,mul_one]
      exact sub_le_sub hs le_rfl
    · rw [hder,sqMul,scaled_unit,mul_one]
      exact sub_le_sub hx le_rfl

private theorem field_form (data off width : ℕ) :
    field data off width = data / 2^off % 2^width := by
  rw [field, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,one_mul]

private theorem field_zero (off width : ℕ) : field 0 off width = 0 := by simp [field_form]

private theorem field_add (data width idx value pos : ℕ)
    (fit : field data (width*idx) width + value < 2^width) :
    field (data + (value <<< (width*idx))) (width*pos) width =
      field data (width*pos) width + if pos = idx then value else 0 := by
  rw [field_form,field_form,Nat.shiftLeft_eq,Nat.mul_comm value]
  rw [field_form] at fit
  rcases lt_trichotomy pos idx with lt | eq | gt
  · rw [ite_eq_right lt.ne,add_zero]
    obtain ⟨rest,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
    have he : width*idx = width*pos + (width+width*rest) := by rw [hr, Nat.succ_eq_add_one]; ring
    rw [he,pow_add,pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
      mul_assoc, Nat.add_mul_mod_self_left]
  · subst pos
    rw [ite_eq_left rfl, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
      Nat.mod_eq_of_lt (show value < 2^width by omega),Nat.mod_eq_of_lt fit]
  · rw [ite_eq_right gt.ne',add_zero]
    obtain ⟨rest,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt gt)
    have he : width*pos = width*idx + width + width*rest := by rw [hr, Nat.succ_eq_add_one]; ring
    rw [he,pow_add,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity)]
    have same (val : ℕ) (hv : val % 2^width + value < 2^width) :
        (val+value)/2^width = val/2^width := by
      have hd := Nat.mod_add_div val (2^width)
      have ha : val+value = val % 2^width + value + 2^width*(val/2^width) := by omega
      rw [ha,Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hv,zero_add]
    rw [same _ fit, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    simp only [mul_assoc]

private structure Packed (state : Flow) : Prop where
  head : ∀ base, field state.heads (16*base) 16 ≤ state.count
  fresh : ∀ idx, state.count ≤ idx → field state.items (72*idx) 72 = 0
  size : state.count ≤ 65535

private abbrev Pay := (ℕ → ℝ) → ℝ

private inductive Walk (count base items : ℕ) : ℕ → ℕ → Pay → Prop
  | nil : Walk count base items 0 0 (fun _ => 0)
  | step {head next lag coeff depth : ℕ} {pay : Pay}
      (hlt : next < head) (hn : edge items head % 65536 = next)
      (hl : field (edge items head) 16 8 = lag) (hw : edge items head >>> 24 = coeff)
      (hi : lag ∈ Icc 1 count) (hs : base+lag ≤ count)
      (tail : Walk count base items next depth pay) :
      Walk count base items head (depth+1) (fun price => scaled coeff * price lag + pay price)

private theorem Walk.copy {items target base head depth : ℕ} {pay : Pay}
    (hw : Walk count base items head depth pay)
    (he : ∀ idx, 0 < idx → idx ≤ head → edge target idx = edge items idx) :
    Walk count base target head depth pay := by
  induction hw with
  | nil => exact .nil
  | step hlt hn hl hh hi hs _ ih =>
    rw [← he _ (by omega) le_rfl] at hn hl hh
    exact .step hlt hn hl hh hi hs (ih fun idx hp hu => he idx hp (by omega))

private theorem itemFits {head lag coeff : ℕ} (hh : head < 65536) (hl : lag < 256)
    (hc : coeff < 281474976710656) :
    let item := head+(lag <<< 16)+(coeff <<< 24)
    item < 2^72 ∧ item % 65536 = head ∧ field item 16 8 = lag ∧ item >>> 24 = coeff := by
  simp only [field_form,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  norm_num
  omega

private structure Covers (order count : ℕ) (state : Flow) (owed : ℕ → Pay) : Prop where
  packed : Packed state
  mass : ∀ base ∈ Icc 1 count, owed base (fun lag => Real.cos (angle order lag)) ≤
    scaled (field state.mass (48*base) 48)
  rows : ∀ base ∈ Icc 1 count, ∃ depth pay,
    Walk count base state.items (field state.heads (16*base) 16) depth pay ∧
    ∀ price : ℕ → ℝ, (∀ lag ∈ Icc 1 count, base+lag ≤ count → 0 ≤ price lag) →
      Real.sin (angle order base) * owed base price ≤ pay price

private theorem Covers.congr {state : Flow} {owed target : ℕ → Pay}
    (h : Covers order count state owed) (heq : ∀ base ∈ Icc 1 count, ∀ price, owed base price = target base price) :
    Covers order count state target := by
  refine ⟨h.packed,fun base hb => ?_,fun base hb => ?_⟩
  · rw [← heq base hb]; exact h.mass base hb
  · obtain ⟨depth,pay,hw,hs⟩ := h.rows base hb
    exact ⟨depth,pay,hw,fun price hp => by rw [← heq base hb]; exact hs price hp⟩

private def charge (owed : ℕ → Pay) (base lag : ℕ) (val : ℝ) : ℕ → Pay :=
  fun row price => owed row price + if row = base then val * price lag else 0

set_option maxHeartbeats 1200000 in
private theorem insert_sound {state : Flow} {owed : ℕ → Pay} {base lag weight : ℕ} {val : ℝ}
    (he : order = 2*count+1) (hle : order ≤ 323) (hb : 1 ≤ base) (hl : 1 ≤ lag)
    (hs : base+lag ≤ count) (hv : val ≤ scaled weight)
    (old : Covers order count state owed)
    (ok : (FastCore.insert order (table order (count+1)) base lag weight state).valid) :
    Covers order count (FastCore.insert order (table order (count+1)) base lag weight state)
      (charge owed base lag val) := by
  let inc := up (weight*(cell order count lag).cx) unit
  let coeff := up (weight*(cell order count base).sx) unit
  let head := field state.heads (16*base) 16
  let item := head+(lag <<< 16)+(coeff <<< 24)
  let new := FastCore.insert order (table order (count+1)) base lag weight state
  have check : field state.mass (48*base) 48 + inc < 281474976710656 ∧
      coeff < 281474976710656 ∧ state.count < 65535 := by
    simp only [FastCore.insert,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.2
  have small := check.2.2
  have start : head ≤ state.count := old.packed.head _
  have update (row : ℕ) : field new.heads (16*row) 16 =
      field state.heads (16*row) 16 + if row = base then state.count+1-head else 0 := by
    apply field_add
    change head + (state.count+1-head) < 65536
    omega
  have massEq (row : ℕ) : field new.mass (48*row) 48 =
      field state.mass (48*row) 48 + if row = base then inc else 0 := field_add _ _ _ _ _ check.1
  obtain ⟨fit,hn,hlag,hw⟩ := itemFits (head := head) (lag := lag) (by omega) (by omega) check.2.1
  have slots (idx : ℕ) : field new.items (72*idx) 72 =
      field state.items (72*idx) 72 + if idx = state.count then item else 0 := by
    apply field_add
    rw [old.packed.fresh _ le_rfl, zero_add]
    exact fit
  have current : edge new.items (state.count+1) = item := by
    rw [edge,Nat.add_sub_cancel,slots,old.packed.fresh _ le_rfl,ite_eq_left rfl,zero_add]
  have hb' : base ∈ Icc 1 count := mem_Icc.mpr ⟨hb,by omega⟩
  have hl' : lag ∈ Icc 1 count := mem_Icc.mpr ⟨hl,by omega⟩
  change Covers order count new _
  refine ⟨⟨?_,?_,small⟩,?_,?_⟩
  · intro row
    change _ ≤ state.count+1
    rw [update]
    split
    · subst row; change head + _ ≤ _; omega
    · have := old.packed.head row; omega
  · intro idx hidx
    change state.count+1 ≤ idx at hidx
    rw [slots,old.packed.fresh idx (by omega),ite_eq_right (by omega),add_zero]
  · intro row hr
    rw [massEq,sc_add,charge]
    apply add_le_add (old.mass row hr)
    split
    · exact (mul_le_mul hv (grid_trig he hl').2.2.2 (good_grid he hl').cosine.le (sc_nn _)).trans (scUp _ _)
    · exact sc_nn _
  · intro row hr
    obtain ⟨depth,pay,walk,dom⟩ := old.rows row hr
    have keep : Walk count row new.items (field state.heads (16*row) 16) depth pay := by
      apply walk.copy
      intro idx hp hu
      have := old.packed.head row
      rw [edge,slots,ite_eq_right (by omega),add_zero]; rfl
    rw [update]
    by_cases eq : row = base
    · subst row
      rw [ite_eq_left rfl,show field state.heads (16*base) 16 + (state.count+1-head) = state.count+1 from
        show head + (state.count+1-head) = state.count+1 by omega]
      have walk' := Walk.step (head := state.count+1) (next := head) (by omega)
        (by rw [current]; exact hn) (lag := lag) (by rw [current]; exact hlag)
        (coeff := coeff) (by rw [current]; exact hw) hl' hs keep
      refine ⟨_,_,walk',?_⟩
      intro price hprice
      rw [charge,ite_eq_left rfl,mul_add,add_comm,← mul_assoc]
      have hcoeff : Real.sin (angle order base)*val ≤ scaled coeff := by
        rw [mul_comm]
        exact (mul_le_mul hv (grid_trig he hb').2.1 (good_grid he hb').sine.le (sc_nn _)).trans (scUp _ _)
      exact add_le_add (mul_le_mul_of_nonneg_right hcoeff (hprice lag hl' hs)) (dom price hprice)
    · rw [ite_eq_right eq,add_zero]
      refine ⟨_,_,keep,fun price hp => ?_⟩
      rw [charge,ite_eq_right eq,add_zero]
      exact dom price hp

private theorem Covers.retag {state : Flow} {owed : ℕ → Pay} (h : Covers order count state owed)
    (flag : Bool) : Covers order count {state with valid := flag} owed :=
  ⟨⟨h.packed.head,h.packed.fresh,h.packed.size⟩,h.mass,h.rows⟩

private def post (owed : ℕ → Pay) (parent packed fuel : ℕ) (quantity : ℝ) : ℕ → Pay :=
  fun row price => owed row price + if row < parent then
    quantity * (tickets parent packed row fuel : ℝ) / 100000 * price (parent-row) else 0

private theorem round_weight {quantity : ℝ} {amount : ℕ} (bound : quantity ≤ scaled amount)
    (num factor : ℕ) : quantity * (num : ℝ) * factor / 100000 ≤
      scaled (up (amount*num*factor) 100000) := by
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg num)) (Nat.cast_nonneg factor)) (by norm_num))
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_bounds (amount*num*factor) (by decide : 0 < 100000)) unitR.le)
  unfold scaled
  push_cast
  ring

set_option maxHeartbeats 1800000 in
private theorem split_sound {parent amount packed remaining : ℕ} {state : Flow} {owed : ℕ → Pay}
    {quantity : ℝ} (he : order = 2*count+1) (hle : order ≤ 323) (hp : parent ≤ count)
    (hq : quantity ≤ scaled amount) (fuel : ℕ) (old : Covers order count state owed)
    (ok : (FastCore.split order (table order (count+1)) parent amount packed remaining state fuel).valid) :
    Covers order count (FastCore.split order (table order (count+1)) parent amount packed remaining state fuel)
      (post owed parent packed fuel quantity) := by
  induction fuel generalizing packed remaining state owed with
  | zero => simp [FastCore.split] at ok
  | succ fuel ih =>
    rw [FastCore.split] at ok ⊢
    split at ok
    · rename_i hz
      rw [ite_eq_left hz]
      apply (old.retag _).congr
      intro row _ price
      simp [post,tickets,hz]
    · rename_i hz
      rw [ite_eq_right hz]
      dsimp only at ok ⊢
      split at ok
      · rename_i hg
        rw [ite_eq_left hg]
        let child := packed % 256
        let lag := parent-child
        let num := field packed 8 17
        have hc : 1 ≤ child := hg.1
        have hl : child ≤ lag := hg.2.1
        have hs : child+lag = parent := hg.2.2.1
        have hn : parent-lag = child := by omega
        have valid := (split_valid _ _ _ _ _ _ _ _ ok).1
        by_cases same : child = lag
        · have eq : (packed % 256 == parent - packed % 256) = true := beq_iff_eq.mpr same
          simp only [eq,ite_true] at ok valid ⊢
          have left := insert_sound he hle hc (le_trans hc hl) (hs.le.trans hp) (round_weight hq num 2) old valid
          apply (ih left ok).congr
          intro row _ price
          rw [post,post,tickets,ite_eq_right hz]
          change charge owed child lag _ row price + _ = owed row price + if row < parent then
            quantity * (((if row = child then num else 0) + (if row = lag then num else 0) +
              tickets parent (packed >>> 25) row fuel : ℕ) : ℝ) / 100000 * price (parent-row) else 0
          by_cases eqr : row = child
          · subst row
            simp only [charge,ite_eq_left (show child < parent by omega),ite_eq_left same,ite_true,Nat.cast_add]
            dsimp only [lag]
            push_cast
            ring
          · have ne : row ≠ lag := by omega
            simp [charge,eqr,ne]
        · have eq : (packed % 256 == parent - packed % 256) ≠ true := fun h => same (beq_iff_eq.mp h)
          simp only [ite_eq_right eq] at ok valid ⊢
          have left := insert_sound he hle hc (le_trans hc hl) (hs.le.trans hp) (round_weight hq num 1) old
            (insert_valid valid)
          have both := insert_sound he hle (le_trans hc hl) hc (by omega) (round_weight hq num 1) left valid
          apply (ih both ok).congr
          intro row _ price
          rw [post,post,tickets,ite_eq_right hz]
          change charge (charge owed child lag _) lag child _ row price + _ = owed row price + if row < parent then
            quantity * (((if row = child then num else 0) + (if row = lag then num else 0) +
              tickets parent (packed >>> 25) row fuel : ℕ) : ℝ) / 100000 * price (parent-row) else 0
          by_cases eqr : row = child
          · subst row
            simp only [charge,ite_eq_left (show child < parent by omega),ite_eq_right same,ite_true,Nat.cast_add]
            dsimp only [lag]
            push_cast
            ring
          by_cases eqs : row = lag
          · subst row
            simp only [charge,ite_eq_left (show lag < parent by omega),ite_eq_right (Ne.symm same),ite_true,
              Nat.cast_add,hn]
            push_cast
            ring
          simp [charge,eqr,eqs]
      · contradiction

private def ratioAt (order count : ℕ) (prob : ℕ → ℕ → ℝ) (parent : ℕ) :=
  stage order count prob count parent / Real.sin (angle order parent)

private def due (order count : ℕ) (prob : ℕ → ℕ → ℝ) (parent base : ℕ) : Pay :=
  fun price => ∑ lag ∈ Icc 1 count, if parent < base+lag then
    2 * ratioAt order count prob (base+lag) * prob base lag * price lag else 0

private theorem due_row {base parent : ℕ} (hb : parent ≤ base) (price : ℕ → ℝ) :
    Real.sin (angle order base) * due order count prob parent base price =
      ∑ lag ∈ Icc 1 count, flow order count prob base lag * price lag := by
  rw [due,Finset.mul_sum]
  apply sum_congr rfl
  intro lag hl
  have := (mem_Icc.mp hl).1
  rw [ite_eq_left (by omega),flow,receive,ratioAt]
  ring

private theorem amount_bound {state : Flow} {parent : ℕ} (he : order = 2*count+1) (hle : order ≤ 323)
    (hp : parent ∈ Icc 1 count) (old : Covers order count state (due order count prob parent)) :
    ratioAt order count prob parent ≤ scaled (up sq (cell order count parent).sn +
      field state.mass (48*parent) 48) := by
  have hs := (good_grid he hp).sine
  have hn := (grid_pos he hle hp).1
  have hi := scDivUp unit hn
  rw [scaled_unit] at hi
  rw [ratioAt,stage_balance order count prob parent hp,← due_row (parent := parent) le_rfl]
  rw [add_div,mul_div_cancel_left₀ _ hs.ne',sc_add]
  exact add_le_add ((one_div_le_one_div_of_le (scaled_pos hn) (grid_trig he hp).1).trans hi) (old.mass _ hp)

set_option maxHeartbeats 800000 in
private theorem post_due {law : List ℕ} {parent base : ℕ} (hp : 2 ≤ parent) (hu : parent ≤ count)
    (hb : base ∈ Icc 1 count) (price : ℕ → ℝ) :
    post (due order count (probability law count) parent) parent (packedFor law count parent) 130
      (ratioAt order count (probability law count) parent) base price =
    due order count (probability law count) (parent-1) base price := by
  have hbase := mem_Icc.mp hb
  let prob := probability law count
  let term := fun lag => 2 * ratioAt order count prob (base+lag) * prob base lag * price lag
  have inc : (if base < parent then ratioAt order count prob parent *
      (tickets parent (packedFor law count parent) base 130 : ℝ) / 100000 * price (parent-base) else 0) =
      ∑ lag ∈ Icc 1 count, if base+lag = parent then term lag else 0 := by
    by_cases lt : base < parent
    · rw [ite_eq_left lt,sum_eq_single_of_mem (parent-base) (by rw [mem_Icc]; omega)]
      · have he : base+(parent-base) = parent := by omega
        rw [ite_eq_left he]
        have hprob : prob base (parent-base) =
            (tickets parent (packedFor law count parent) base 130 : ℝ) / 200000 := by
          rw [show prob = probability law count by rfl,probability,ite_eq_left (by omega),he]
        dsimp only [term]
        rw [hprob,he]
        ring
      · intro lag _ hne
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right lt]
      symm
      apply sum_eq_zero
      intro lag hl
      have := (mem_Icc.mp hl).1
      rw [ite_eq_right (by omega)]
  rw [post,inc,due,due,← sum_add_distrib]
  apply sum_congr rfl
  intro lag _
  change (if parent < base+lag then term lag else 0) + _ = if parent-1 < base+lag then term lag else 0
  split_ifs <;> first | omega | simp

private def start : Flow := ⟨0,0,0,0,true⟩

private theorem start_covers (hp : SymmetricSplittingLaw order count prob) :
    Covers order count start (due order count prob count) := by
  have zero : Covers order count start (fun _ _ => 0) := by
    refine ⟨⟨by simp [start,field_zero],by simp [start,field_zero],by decide⟩,fun _ _ => sc_nn _,?_⟩
    intro base _
    simp only [start,field_zero]
    exact ⟨_,_,Walk.nil,by simp⟩
  apply zero.congr
  intro base _ price
  symm
  apply sum_eq_zero
  intro lag _
  split
  · rename_i lt
    have hz : prob base lag = 0 := by
      by_contra hne
      exact lt.not_ge (hp.2.2.2.1 base lag hne).2.2
    rw [hz,mul_zero,zero_mul]
  · rfl

set_option maxHeartbeats 1200000 in
private theorem descend_sound {law suffix : List ℕ} {state : Flow} {parent : ℕ}
    (he : order = 2*count+1) (hle : order ≤ 323) (hu : parent ≤ count) (len : suffix.length = parent-1)
    (agree : ∀ idx ≤ parent, packedFor suffix parent idx = packedFor law count idx)
    (old : Covers order count state (due order count (probability law count) parent))
    (ok : (descend order (table order (count+1)) parent state suffix).valid) :
    Covers order count (descend order (table order (count+1)) parent state suffix)
      (due order count (probability law count) 1) := by
  induction suffix generalizing state parent with
  | nil =>
    simp only [descend,Bool.and_eq_true,beq_iff_eq] at ok
    rw [descend,← ok.2]
    exact old.retag _
  | cons word rest ih =>
    rw [List.length_cons] at len
    have hp : 2 ≤ parent := by omega
    rw [descend] at ok ⊢
    have valid := (descend_valid _ _ _ _ _ ok).1
    have amt := amount_bound he hle (mem_Icc.mpr ⟨by omega,hu⟩) old
    have next := split_sound he hle hu amt 130 old valid
    refine ih (by omega) (by omega) ?_ ?_ ok
    · intro idx hi
      rw [← agree idx (by omega),packedFor,packedFor,
        show parent-idx = parent-1-idx+1 by omega,List.getElem?_cons_succ]
    · apply next.congr
      intro base hb price
      have hw := agree parent le_rfl
      simp only [packedFor,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at hw
      rw [hw]
      exact post_due hp hu hb price

private def maxPrice (order lag : ℕ) := M_c (angle order lag)

private def atPrice (order base : ℕ) (point : ℝ) (lag : ℕ) :=
  F_cd (angle order lag) (angle order base) point

private def Passes (order base : ℕ) (pay : Pay) : Prop :=
  pay (maxPrice order) ≤ 1 ∧ ∀ point ∈ Set.Ioo (0 : ℝ) 1, pay (atPrice order base point) ≤ Phi point

private theorem base_mem {base : ℕ} (hb : base ∈ Ico 1 count) : base ∈ Icc 1 count :=
  mem_Icc.mpr ⟨(mem_Ico.mp hb).1,(mem_Ico.mp hb).2.le⟩

private theorem left_gate {base lag : ℕ} {point : ℝ} (he : order = 2*count+1)
    (hb : base ∈ Ico 1 count) (hl : lag ∈ Icc 1 count) (hp : 0 ≤ point) :
    atPrice order base point lag ≤ scaled (up ((cell order count lag).sx *
      (half+1-(cell order count lag).lo)) unit) := by
  have ha := good_grid he hl
  have hh : Real.pi / 2 ≤ scaled (half+1) := by
    have upper := half_bracket.2.le
    norm_num [scaled,half,unit] at upper ⊢
    exact upper
  apply (left_ray ha (good_grid he (base_mem hb)) hp).trans
  exact (mul_le_mul (grid_trig he hl).2.1 ((sub_le_sub hh (grid_low he hl)).trans (sc_diff _ _))
    (sub_nonneg.mpr ha.2.le) (sc_nn _)).trans (scUp _ _)

private theorem right_gate {base lag last : ℕ} {point : ℝ} (he : order = 2*count+1)
    (hb : base ∈ Ico 1 count) (hl : lag ∈ Icc 1 count) (hp : point ∈ Set.Ioo (0 : ℝ) 1)
    (ht : scaled last ≤ point) (gate : 100*last*last + 19*(cell order count lag).cn*(cell order count lag).cn >
      100*sq) : atPrice order base point lag ≤ maxPrice order lag * Phi point := by
  apply right_ray (good_grid he hl) (good_grid he (base_mem hb)) hp
  let num := (cell order count lag).cn
  have cast : 100 * (unit : ℝ)^2 < 100 * (last : ℝ)^2 + 19 * (num : ℝ)^2 := by
    simp only [pow_two,← mul_assoc]
    exact_mod_cast gate
  have gt : 100 < 100 * (scaled last)^2 + 19 * (scaled num)^2 := by
    simpa only [scaled,div_pow,add_div,mul_div_assoc] using (lt_div_iff₀ (pow_pos unitR 2)).mpr cast
  exact gt.trans_le (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sc_nn _) ht 2) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sc_nn _) (grid_trig he hl).2.2.1 2) (by norm_num)))

variable {base head items depth : ℕ} {pay : Pay}

private theorem Walk.empty (walk : Walk count base items head depth pay) (hz : head = 0) :
    Passes order base pay := by
  cases walk with
  | nil => exact ⟨zero_le_one,fun _ hx => Phi_nonneg hx.1⟩
  | step hlt => omega

set_option maxHeartbeats 900000 in
private theorem Walk.terms_bound {point ids fuel : ℕ} (walk : Walk count base items head depth pay)
    (he : order = 2*count+1) (h5 : 5 ≤ order) (hle : order ≤ 323) (hb : base ∈ Ico 1 count)
    (hp : 0 < point) (hu : point < unit) (hf : depth < fuel) :
    pay (atPrice order base (scaled point)) ≤
      squareVal (terms order (table order (count+1)) items base point head ids fuel) := by
  induction walk generalizing ids fuel with
  | nil => exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  | @step head next lag coeff depth pay hlt hn hl hw hi hs tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hh : (head == 0) ≠ true := by rw [ne_eq,beq_iff_eq]; omega
      simp only [terms,ite_eq_right hh,hn,hl,hw,sqAdd,sqMul]
      apply add_le_add _ (ih (ids := ids >>> 14) (fuel := fuel) (by omega))
      exact mul_le_mul_of_nonneg_left (tangent_small_sound (code := ids % 16384 + 1)
        h5 hle he hb hi hs hp hu (by omega) (by omega)) (sc_nn coeff)

private theorem Walk.convex {low high : ℕ} (walk : Walk count base items head depth pay)
    (he : order = 2*count+1) (hb : base ∈ Ico 1 count) :
    ConvexOn ℝ (Set.Icc (scaled low) (scaled high)) (fun point => pay (atPrice order base point)) := by
  induction walk with
  | nil => exact convexOn_const _ (convex_Icc _ _)
  | @step head next lag coeff depth pay hlt hn hl hw hi hs tail ih =>
    refine ⟨convex_Icc _ _,?_⟩
    intro left hleft right hright first last ha hb' hab
    have hconv := Transfer.F_convex (good_grid he hi) (Or.inr (good_grid he (base_mem hb)))
    have hedge := hconv.2 (show left ∈ Set.Ici (0 : ℝ) from (sc_nn _).trans hleft.1)
      (show right ∈ Set.Ici (0 : ℝ) from (sc_nn _).trans hright.1) ha hb' hab
    have htail := ih.2 hleft hright ha hb' hab
    simp only [smul_eq_mul,atPrice] at hedge htail ⊢
    exact (add_le_add (mul_le_mul_of_nonneg_left hedge (sc_nn coeff)) htail).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
private theorem Walk.rays_bound {first last maxCost leftCost fuel : ℕ}
    (walk : Walk count base items head depth pay) (he : order = 2*count+1) (hle : order ≤ 323)
    (hb : base ∈ Ico 1 count) (hf : 0 < first) (hu : first < unit)
    (ok : rays order (table order (count+1)) items first last head maxCost leftCost fuel) :
    depth < fuel ∧ squareVal maxCost + pay (maxPrice order) ≤ scaled lam ∧
    (∀ point : ℝ, 0 ≤ point → squareVal leftCost + pay (atPrice order base point) ≤
      scaled lam * Phi (scaled first)) ∧
    ∀ point ∈ Set.Ioo (0 : ℝ) 1, scaled last ≤ point →
      pay (atPrice order base point) ≤ pay (maxPrice order) * Phi point := by
  induction walk generalizing maxCost leftCost fuel with
  | nil =>
    cases fuel with
    | zero => simp [rays] at ok
    | succ fuel =>
      simp only [rays,beq_self_eq_true,ite_true,decide_eq_true_eq] at ok
      refine ⟨Nat.succ_pos _,?_,fun _ _ => ?_,by simp⟩
      · rw [add_zero]
        exact (sqUp _).trans (scaled_le ok.1.le)
      · rw [add_zero]
        exact (sqUp _).trans (cost_ok hf hu.le ok.2)
  | @step head next lag coeff depth pay hlt hn hl hw hi hs tail ih =>
    cases fuel with
    | zero => simp [rays] at ok
    | succ fuel =>
      have hh : (head == 0) ≠ true := by rw [ne_eq,beq_iff_eq]; omega
      simp only [rays,ite_eq_right hh,hn,hl,hw,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨hd,hm,hleft,hright⟩ := ih ok.2
      refine ⟨Nat.succ_lt_succ hd,?_,?_,?_⟩
      · rw [sqAdd,sqMul,add_assoc] at hm
        exact le_trans (add_le_add le_rfl (add_le_add
          (mul_le_mul_of_nonneg_left (grid_price he hle hi).2 (sc_nn coeff)) le_rfl)) hm
      · intro point hp
        have bound := hleft point hp
        rw [sqAdd,sqMul,add_assoc] at bound
        exact le_trans (add_le_add le_rfl (add_le_add
          (mul_le_mul_of_nonneg_left (left_gate he hb hi hp) (sc_nn coeff)) le_rfl)) bound
      · intro point hp ht
        rw [add_mul,mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (right_gate he hb hi hp ht ok.1) (sc_nn coeff))
          (hright point hp ht)

private theorem lam_one : scaled lam ≤ 1 := by rw [scaled_lam]; norm_num

private theorem Walk.endpoint {point ids : ℕ} (walk : Walk count base items head depth pay)
    (he : order = 2*count+1) (h5 : 5 ≤ order) (hle : order ≤ 323) (hb : base ∈ Ico 1 count)
    (hp : 0 < point) (hu : point < unit) (hd : depth < 256) :
    pay (atPrice order base (scaled point)) ≤
      scaled (up (terms order (table order (count+1)) items base point head ids 256) unit) :=
  (walk.terms_bound he h5 hle hb hp hu hd).trans (sqUp _)

set_option maxHeartbeats 1600000 in
private theorem points_aux {first prev cost : ℕ} {plan : List ℕ}
    (walk : Walk count base items head depth pay) (he : order = 2*count+1)
    (h5 : 5 ≤ order) (hle : order ≤ 323) (hb : base ∈ Ico 1 count)
    (hf : 0 < first) (hu : first < unit) (hp : 0 < prev)
    (endpoint : depth < 256 → pay (atPrice order base (scaled prev)) ≤ scaled cost)
    (middle : depth < 256 → ∀ point ∈ Set.Ioo (0 : ℝ) 1, scaled first < point → point ≤ scaled prev →
      pay (atPrice order base point) ≤ Phi point)
    (ok : points order (table order (count+1)) items base head first prev cost plan) :
    Passes order base pay := by
  induction plan generalizing prev cost with
  | nil =>
    simp only [points,Bool.and_eq_true] at ok
    obtain ⟨hd,hm,hl,hr⟩ := walk.rays_bound he hle hb hf hu ok.2
    have hz : squareVal 0 = 0 := by simp [squareVal]
    simp only [hz,zero_add] at hm hl
    have hmax := hm.trans lam_one
    refine ⟨hmax,?_⟩
    intro point hx
    rcases le_or_gt point (scaled first) with left | rest
    · exact (hl point hx.1.le).trans ((mul_le_of_le_one_left (Phi_nonneg (scaled_pos hf)) lam_one).trans
        (phi_anti hx.1 left ((scaled_le hu.le).trans_eq scaled_unit)))
    rcases le_total point (scaled prev) with mid | right
    · exact middle hd point hx rest mid
    · exact (hr point hx right).trans (mul_le_of_le_one_left (Phi_nonneg hx.1) hmax)
  | cons packed tail ih =>
    have ne : (prev == 0) ≠ true := by rw [ne_eq,beq_iff_eq]; omega
    simp only [points,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,ne,Bool.false_eq_true,false_or] at ok
    let next := packed % 17179869184
    have ht : prev < next := ok.1.1.1
    have hnext : next < unit := ok.1.1.2
    have bound := walk.endpoint (ids := packed >>> 34) he h5 hle hb (hp.trans ht) hnext
    refine ih (hp.trans ht) bound ?_ ok.2
    intro hd point hx lo hi
    rcases le_total point (scaled prev) with mid | mid
    · exact middle hd point hx lo mid
    have chordBound := chord_sound hp ht hnext (walk.convex he hb) (endpoint hd) (bound hd) ok.1.2
      (show point ∈ Set.Icc (scaled prev) (scaled next) from ⟨mid,hi⟩)
    rw [← scaled_lam] at chordBound
    exact chordBound.trans (mul_le_of_le_one_left (Phi_nonneg hx.1) lam_one)

private theorem points_sound {plan : List ℕ} (walk : Walk count base items head depth pay)
    (he : order = 2*count+1) (h5 : 5 ≤ order) (hle : order ≤ 323) (hb : base ∈ Ico 1 count)
    (ok : points order (table order (count+1)) items base head 0 0 0 plan) :
    Passes order base pay := by
  cases plan with
  | nil => simp [points] at ok
  | cons packed tail =>
    simp only [points,Bool.and_eq_true,decide_eq_true_eq,beq_self_eq_true,ite_true] at ok
    have hp := ok.1.1.1
    have hu := ok.1.1.2
    exact points_aux walk he h5 hle hb hp hu hp (walk.endpoint he h5 hle hb hp hu)
      (fun _ _ _ lt le => (lt.not_ge le).elim) ok.2

private theorem rows_sound {heads idx : ℕ} {plans : List (List ℕ)}
    (he : order = 2*count+1) (h5 : 5 ≤ order) (hle : order ≤ 323) (hb : base ∈ Ico 1 count)
    (walk : Walk count base items (field heads (16*base) 16) depth pay) (hi : idx ≤ base)
    (ok : rows order (table order (count+1)) items heads idx plans) : Passes order base pay := by
  induction plans generalizing idx with
  | nil =>
    simp only [rows,beq_iff_eq] at ok
    have := mem_Ico.mp hb
    omega
  | cons plan tail ih =>
    rw [rows,Bool.and_eq_true] at ok
    rcases hi.eq_or_lt with eq | lt
    · subst idx
      have hc := ok.1
      split at hc
      · rename_i hz
        exact walk.empty (beq_iff_eq.mp hz)
      · exact points_sound walk he h5 hle hb hc
    · exact ih lt ok.2

private theorem row_nonneg {lag : ℕ} {point : ℝ} (he : order = 2*count+1)
    (hb : base ∈ Ico 1 count) (hl : lag ∈ Icc 1 count) (hs : base+lag ≤ count) (hx : 0 ≤ point) :
    0 ≤ atPrice order base point lag := by
  apply Transfer.F_nonneg (good_grid he hl) (Or.inr (good_grid he (base_mem hb))) _ hx
  have hlo := (mem_Icc.mp hl).1
  have ha := (good_grid he (idx := lag+base) (by rw [mem_Icc]; omega)).2.le
  simpa only [angle,Nat.cast_add,add_mul,add_div] using ha

set_option maxHeartbeats 1200000 in
theorem checkSmall_sound (order : ℕ) (law : List ℕ) (plans : List (List ℕ))
    (hodd : Odd order) (h5 : 5 ≤ order) (hle : order ≤ 323)
    (h : FastCore.checkSmall order law plans = true) :
    ∃ p H, SymmetricSplittingLaw order ((order - 1) / 2) p ∧
      RowMasses order ((order - 1) / 2) p H ∧ RowCriterion order H 1 := by
  let count := (order-1)/2
  obtain ⟨hp,hm⟩ := checkSmall_masses order law plans hodd h
  have he : order = 2*count+1 := hp.1
  have hc : order/2 = count := by omega
  simp only [checkSmall,Bool.and_eq_true,beq_iff_eq,hc] at h
  have len : law.length = count-1 := h.1.1.1.2
  have cov := descend_sound (law := law) he hle le_rfl len (fun _ _ => rfl) (start_covers hp) h.1.2
  refine ⟨_,_,hp,hm,zero_lt_one,le_rfl,?_⟩
  intro base hb
  have hi := (mem_Ico.mp hb).1
  obtain ⟨depth,pay,walk,dom⟩ := cov.rows base (base_mem hb)
  obtain ⟨hmax,hprice⟩ := rows_sound he h5 hle hb walk hi h.2
  constructor
  · have bound := dom (maxPrice order) fun lag hl _ => (sc_nn _).trans (grid_price he hle hl).1
    rw [due_row hi] at bound
    exact bound.trans hmax
  · intro point hx
    have bound := dom (atPrice order base point) fun _ hl hs => row_nonneg he hb hl hs hx.1.le
    rw [due_row hi] at bound
    rw [one_mul]
    exact bound.trans (hprice point hx)

end

end Conjectures.Erdos.P1045.FastSmallSound
