import Mathlib
import Conjectures.Erdos.P1101.Part1ScaleAndSetup
import Conjectures.Erdos.P1101.Part1PermFourier

namespace Conjectures.Erdos.P1101.TrackOne

open Finset Filter
open scoped Classical Topology

noncomputable section

variable {M P J g n : ℕ} {C S : Finset ℕ}

def invPart (M row : ℕ) := Nat.gcdA (M / row) row

def phase (M : ℕ) (freq : ℤ) (row : ℕ) : ℝ :=
  -(freq : ℝ) * (invPart M row : ℝ) / row

def slotTerm (M row offset : ℕ) : ℤ :=
  ((M / row : ℕ) : ℤ) * (-invPart M row * offset)

structure Factors (M P : ℕ) (all : Finset ℕ) : Prop where
  pos : 0 < M
  base : P ∣ M
  dvd : ∀ row ∈ all, row ∣ M
  cop : ∀ row ∈ all, Nat.Coprime (M / row) row
  sep : ∀ row ∈ all, Nat.Coprime P row
  pair : (↑all : Set ℕ).Pairwise Nat.Coprime

theorem inv_mul {num den : ℕ} (hc : Nat.Coprime num den) :
    (num : ℤ) * Nat.gcdA num den ≡ 1 [ZMOD (den : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have he := Nat.gcd_eq_gcd_ab num den
  rw [hc.gcd_eq_one, Nat.cast_one] at he
  exact ⟨Nat.gcdB num den, by linarith⟩

theorem slot_hit {row : ℕ} (hc : Nat.Coprime (M / row) row) (offset : ℕ) :
    (row : ℤ) ∣ slotTerm M row offset + offset := by
  have he := Int.modEq_iff_dvd.mp (inv_mul hc)
  convert dvd_mul_of_dvd_left he (offset : ℤ) using 1
  unfold slotTerm invPart; ring

theorem other_dvd {row divisor : ℕ} (hd : divisor ∣ M) (hr : row ∣ M)
    (hc : Nat.Coprime divisor row) : (divisor : ℤ) ∣ ((M / row : ℕ) : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact hc.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hr]; exact hd)

def charAt (M : ℕ) (freq val : ℤ) : ℂ := eChar ((freq : ℝ) * val / M)

theorem char_add (freq left right : ℤ) : charAt M freq (left + right) =
    charAt M freq left * charAt M freq right := by
  simp only [charAt, Int.cast_add, mul_add, add_div, eChar_add]

theorem char_sum {Index : Type*} (freq : ℤ) (set : Finset Index) (vals : Index → ℤ) :
    charAt M freq (∑ idx ∈ set, vals idx) = ∏ idx ∈ set, charAt M freq (vals idx) := by
  induction set using Finset.induction_on with
  | empty => simp [charAt, eChar_zero]
  | @insert idx set h ih => rw [sum_insert h, prod_insert h, char_add, ih]

theorem char_part (hp : 0 < M) {row : ℕ} (hr : row ∣ M) (freq val : ℤ) :
    charAt M freq (((M / row : ℕ) : ℤ) * val) = eChar ((val : ℝ) * freq / row) := by
  have hrow := Nat.pos_of_dvd_of_pos hr hp
  rw [charAt]; congr 1
  rw [Int.cast_mul, Int.cast_natCast]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have he : ((M / row : ℕ) : ℝ) * row = M := by exact_mod_cast Nat.div_mul_cancel hr
  linear_combination (freq : ℝ) * val * he

structure Band where
  pool : Finset ℕ
  size : ℕ
  take : ℕ
  start : ℕ
  card : pool.card = size + take
  positive : 0 < size

namespace Band

variable (band : Band)

def slots (P : ℕ) (col : Fin band.size) : ℕ := band.start + col.val * P

def enumRows (chosen : Finset ℕ) (hc : chosen ∈ band.pool.powersetCard band.take) :
    Fin band.size ≃ ↥(band.pool \ chosen) :=
  (equivFinOfCardEq (by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hc).1, (mem_powersetCard.mp hc).2, band.card]
    omega)).symm

def regular (chosen : Finset ℕ) (idx : Fin band.size) : ℕ :=
  if hc : chosen ∈ band.pool.powersetCard band.take then (band.enumRows chosen hc idx).val else 0

theorem regular_eq {chosen : Finset ℕ} (hc : chosen ∈ band.pool.powersetCard band.take) (idx) :
    band.regular chosen idx = (band.enumRows chosen hc idx).val := by simp [regular, hc]

theorem regular_mem {chosen : Finset ℕ} (hc : chosen ∈ band.pool.powersetCard band.take) (idx) :
    band.regular chosen idx ∈ band.pool \ chosen := by
  rw [band.regular_eq hc]; exact Subtype.property _

abbrev Rands := (row : ↥band.pool) → Fin row.val

abbrev Draw := ↥(band.pool.powersetCard band.take) × Equiv.Perm (Fin band.size) × band.Rands

theorem draw_nonempty (hpos : ∀ row ∈ band.pool, 0 < row) : Nonempty band.Draw := by
  obtain ⟨chosen, hc⟩ := powersetCard_nonempty.mpr (show band.take ≤ band.pool.card by rw [band.card]; omega)
  exact ⟨⟨chosen, hc⟩, Equiv.refl _, fun row => ⟨0, hpos _ row.property⟩⟩

def raw (M P : ℕ) (draw : band.Draw) : ℤ :=
  (∑ idx, slotTerm M (band.regular draw.1.val idx) (band.slots P (draw.2.1 idx))) +
  ∑ row : ↥band.pool, if row.val ∈ draw.1.val then
    ((M / row.val : ℕ) : ℤ) * (draw.2.2 row).val else 0

def phases (M : ℕ) (freq : ℤ) (chosen : Finset ℕ) (idx : Fin band.size) : ℝ :=
  phase M freq (band.regular chosen idx)

def mean (M P : ℕ) (freq : ℤ) :=
  groupMean band.pool band.take id freq (band.phases M freq) (band.slots P)

theorem raw_dvd {divisor : ℕ} (draw : band.Draw)
    (hd : ∀ row ∈ band.pool, (divisor : ℤ) ∣ ((M / row : ℕ) : ℤ)) :
    (divisor : ℤ) ∣ band.raw M P draw := by
  apply dvd_add
  · exact dvd_sum fun idx _ => dvd_mul_of_dvd_left
      (hd _ (mem_sdiff.mp (band.regular_mem draw.1.property idx)).1) _
  · apply dvd_sum; intro row _; split
    · exact dvd_mul_of_dvd_left (hd _ row.property) _
    · exact dvd_zero _

theorem raw_hit {all : Finset ℕ} (hf : Factors M P all) (hsub : band.pool ⊆ all)
    (draw : band.Draw) (col : Fin band.size) :
    ∃ row ∈ band.pool, (row : ℤ) ∣ band.raw M P draw + band.slots P col := by
  let idx := draw.2.1.symm col
  let row := band.regular draw.1.val idx
  have hm := mem_sdiff.mp (band.regular_mem draw.1.property idx)
  have ho (alt : ℕ) (ha : alt ∈ band.pool) (hne : row ≠ alt) :
      (row : ℤ) ∣ ((M / alt : ℕ) : ℤ) :=
    other_dvd (hf.dvd _ (hsub hm.1)) (hf.dvd _ (hsub ha)) (hf.pair (hsub hm.1) (hsub ha) hne)
  refine ⟨row, hm.1, ?_⟩
  rw [raw, add_right_comm, ← sum_erase_add _ _ (mem_univ idx), add_assoc _ (slotTerm _ _ _),
    show draw.2.1 idx = col from draw.2.1.apply_symm_apply col]
  refine dvd_add (dvd_add ?_ (slot_hit (hf.cop _ (hsub hm.1)) _)) ?_
  · apply dvd_sum; intro alt ha
    refine dvd_mul_of_dvd_left (ho _ (mem_sdiff.mp (band.regular_mem draw.1.property alt)).1 ?_) _
    intro he
    unfold row at he
    rw [band.regular_eq draw.1.property, band.regular_eq draw.1.property] at he
    exact (mem_erase.mp ha).1 ((band.enumRows _ draw.1.property).injective (Subtype.ext he.symm))
  · apply dvd_sum; intro alt _; split
    · rename_i ha
      exact dvd_mul_of_dvd_left (ho _ alt.property (fun he => hm.2 (show row ∈ draw.1.val by rw [he]; exact ha))) _
    · exact dvd_zero _

theorem char_raw (hp : 0 < M) (hd : ∀ row ∈ band.pool, row ∣ M) (freq : ℤ) (draw : band.Draw) :
    charAt M freq (band.raw M P draw) =
      (∏ idx, eChar (band.phases M freq draw.1.val idx * band.slots P (draw.2.1 idx))) *
      ∏ row : ↥band.pool, if row.val ∈ draw.1.val then
        eChar (((draw.2.2 row).val : ℝ) * freq / row.val) else 1 := by
  rw [raw, char_add, char_sum, char_sum]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun idx _ => ?_
    rw [slotTerm, char_part hp (hd _ (mem_sdiff.mp (band.regular_mem draw.1.property idx)).1)]
    unfold phases phase; congr 1; push_cast; ring
  · refine prod_congr rfl fun row _ => ?_
    split
    · rw [char_part hp (hd _ row.property)]; push_cast; rfl
    · simp [charAt, eChar_zero]

private theorem spare_average (hpos : ∀ row ∈ band.pool, 0 < row) (freq : ℤ)
    (chosen : Finset ℕ) (hc : chosen ⊆ band.pool) :
    uniformMean (fun rand : band.Rands => ∏ row : ↥band.pool, if row.val ∈ chosen then
      eChar (((rand row).val : ℝ) * freq / row.val) else 1) =
      if chosen ⊆ admissibleSpares band.pool id freq then 1 else 0 := by
  let vals := fun (row : ↥band.pool) (res : Fin row.val) => if row.val ∈ chosen then
    eChar ((res.val : ℝ) * freq / row.val) else (1 : ℂ)
  have he (row : ↥band.pool) : uniformMean (vals row) =
      if row.val ∈ chosen then (if (row.val : ℤ) ∣ freq then 1 else 0) else 1 := by
    by_cases hr : row.val ∈ chosen
    · simpa [vals, hr] using spare_char_mean (hpos _ row.property) freq
    · have hn : (row.val : ℂ) ≠ 0 := by exact_mod_cast (hpos _ row.property).ne'
      simp [vals, hr, uniformMean, hn]
  rw [uniformMean_pi vals]
  split
  · rename_i hs
    refine prod_eq_one fun row _ => ?_
    rw [he]; split
    · rename_i hr; exact ite_eq_left (show (row.val : ℤ) ∣ freq from (mem_filter.mp (hs hr)).2)
    · rfl
  · rename_i hs
    obtain ⟨row, hr, hn⟩ := not_subset.mp hs
    have hnd : ¬(row : ℤ) ∣ freq := fun hd => hn (mem_filter.mpr ⟨hc hr, hd⟩)
    exact prod_eq_zero (mem_univ (⟨row, hc hr⟩ : ↥band.pool)) (by rw [he]; simp [hr, hnd])

theorem mean_raw (hp : 0 < M) (hd : ∀ row ∈ band.pool, row ∣ M) (freq : ℤ) :
    uniformMean (fun draw : band.Draw => charAt M freq (band.raw M P draw)) = band.mean M P freq := by
  let picks := band.pool.powersetCard band.take
  let work := fun pick : ↥picks => fun data : Equiv.Perm (Fin band.size) × band.Rands =>
    charAt M freq (band.raw M P (pick, data))
  have hpos : ∀ row ∈ band.pool, 0 < row := fun row hr => Nat.pos_of_dvd_of_pos (hd row hr) hp
  have he (pick : ↥picks) : uniformMean (work pick) =
      conditionalMean pick.val id freq (band.phases M freq pick.val) (band.slots P) := by
    let regs := fun perm : Equiv.Perm (Fin band.size) =>
      ∏ idx, eChar (band.phases M freq pick.val idx * band.slots P (perm idx))
    let extras := fun rand : band.Rands => ∏ row : ↥band.pool, if row.val ∈ pick.val then
      eChar (((rand row).val : ℝ) * freq / row.val) else (1 : ℂ)
    have hwork : work pick = fun data => regs data.1 * extras data.2 :=
      funext fun data => band.char_raw hp hd freq (pick, data)
    have hreg : uniformMean regs = permMean (band.phases M freq pick.val) (band.slots P) := by
      rw [uniformMean, Fintype.card_perm, Fintype.card_fin]; rfl
    have hc := (mem_powersetCard.mp pick.property).1
    rw [hwork, uniformMean_pair regs extras, hreg, conditionalMean_eq id freq hpos _ hc]
    unfold extras
    rw [band.spare_average hpos freq _ hc]; split <;> simp
  have splitMean : uniformMean (fun draw : band.Draw => charAt M freq (band.raw M P draw)) =
      uniformMean (fun pick : ↥picks => uniformMean (work pick)) := by
    unfold uniformMean work Draw
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum, mul_inv, mul_assoc]
  rw [splitMean]
  simp_rw [he]
  rw [uniformMean, Fintype.card_coe, sum_coe_sort picks (fun chosen =>
    conditionalMean chosen id freq (band.phases M freq chosen) (band.slots P))]
  rfl

end Band

structure Layout (C S targets : Finset ℕ) (P g n tot : ℕ) where
  bands : Fin g → Band
  owner : ℕ → Fin g
  part : ∀ idx, (bands idx).pool = C.filter fun row => owner row = idx
  extra : ℕ → ℕ
  hits : ∀ val ∈ targets, (∃ row ∈ S, extra row = val) ∨
    ∃ idx col, (bands idx).slots P col = val
  total : ∑ idx, (bands idx).take = tot
  balanced : ∀ idx, n * (bands idx).take ≤ 2 * tot * (bands idx).pool.card

variable {targets : Finset ℕ} {tot : ℕ}

namespace Layout

variable (lay : Layout C S targets P g n tot)

theorem sub (idx : Fin g) : (lay.bands idx).pool ⊆ C := by rw [lay.part]; exact filter_subset _ _

theorem band_sum {Val : Type*} [AddCommMonoid Val] (vals : ℕ → Val) :
    (∑ idx, ∑ row ∈ (lay.bands idx).pool, vals row) = ∑ row ∈ C, vals row := by
  simp_rw [lay.part]; exact sum_fiberwise _ _ _

abbrev Outcome := (idx : Fin g) → (lay.bands idx).Draw

def raw (M : ℕ) (out : lay.Outcome) : ℤ :=
  (∑ row ∈ S, slotTerm M row (lay.extra row)) + ∑ idx, (lay.bands idx).raw M P (out idx)

def start (M : ℕ) (out : lay.Outcome) : ℕ := (lay.raw M out % (M : ℤ)).toNat

theorem outcome_nonempty (hf : Factors M P (C ∪ S)) : Nonempty lay.Outcome := by
  exact ⟨fun idx => Classical.choice ((lay.bands idx).draw_nonempty fun row hr =>
    Nat.pos_of_dvd_of_pos (hf.dvd row (mem_union_left _ (lay.sub idx hr))) hf.pos)⟩

theorem start_mod (hm : 0 < M) (out : lay.Outcome) :
    (lay.start M out : ℤ) ≡ lay.raw M out [ZMOD (M : ℤ)] := by
  rw [start, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.emod_emod _ _

theorem start_lt (hm : 0 < M) (out : lay.Outcome) : lay.start M out < M := by
  have hu := Int.emod_lt_of_pos (lay.raw M out) (show (0 : ℤ) < M by positivity)
  unfold start; omega

theorem start_base (hf : Factors M P (C ∪ S)) (out : lay.Outcome) : P ∣ lay.start M out := by
  rw [← Int.natCast_dvd_natCast]
  apply ((lay.start_mod hf.pos out).of_dvd (Int.natCast_dvd_natCast.mpr hf.base)).dvd_iff.mpr
  have hd (row) (hr : row ∈ C ∪ S) := other_dvd hf.base (hf.dvd _ hr) (hf.sep _ hr)
  apply dvd_add
  · exact dvd_sum fun row hr => dvd_mul_of_dvd_left (hd row (mem_union_right _ hr)) _
  · exact dvd_sum fun idx _ => (lay.bands idx).raw_dvd _ fun row hr =>
      hd row (mem_union_left _ (lay.sub idx hr))

theorem start_hit (hf : Factors M P (C ∪ S)) (hdis : Disjoint C S)
    (out : lay.Outcome) {val : ℕ} (hv : val ∈ targets) :
    ∃ row ∈ C ∪ S, row ∣ lay.start M out + val := by
  have finish (row) (hr : row ∈ C ∪ S) (hd : (row : ℤ) ∣ lay.raw M out + val) :
      row ∣ lay.start M out + val := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_add]
    exact (((lay.start_mod hf.pos out).of_dvd (Int.natCast_dvd_natCast.mpr (hf.dvd _ hr))).add
      (Int.ModEq.refl (val : ℤ))).dvd_iff.mpr hd
  have other (row alt : ℕ) (hr : row ∈ C ∪ S) (ha : alt ∈ C ∪ S) (hne : row ≠ alt) :=
    other_dvd (hf.dvd row hr) (hf.dvd alt ha) (hf.pair hr ha hne)
  rcases lay.hits val hv with ⟨row, hr, rfl⟩ | ⟨idx, col, rfl⟩
  · have hm : row ∈ C ∪ S := mem_union_right _ hr
    refine ⟨row, hm, finish row hm ?_⟩
    rw [raw, add_right_comm, ← sum_erase_add _ _ hr, add_assoc _ (slotTerm _ _ _)]
    refine dvd_add (dvd_add ?_ (slot_hit (hf.cop _ hm) _)) ?_
    · exact dvd_sum fun alt ha => dvd_mul_of_dvd_left (other row alt hm
        (mem_union_right _ (mem_erase.mp ha).2) (mem_erase.mp ha).1.symm) _
    · refine dvd_sum fun idx _ => (lay.bands idx).raw_dvd _ ?_
      intro alt ha
      have hc := lay.sub idx ha
      exact other row alt hm (mem_union_left _ hc) (fun he => disjoint_left.mp hdis (he.symm ▸ hc) hr)
  · obtain ⟨row, hr, hd⟩ := (lay.bands idx).raw_hit hf (fun _ ha => mem_union_left _ (lay.sub idx ha))
      (out idx) col
    have hc := lay.sub idx hr
    have hm : row ∈ C ∪ S := mem_union_left _ hc
    refine ⟨row, hm, finish row hm ?_⟩
    rw [raw, add_assoc, ← sum_erase_add _ _ (mem_univ idx), add_assoc]
    refine dvd_add ?_ (dvd_add ?_ hd)
    · exact dvd_sum fun alt ha => dvd_mul_of_dvd_left (other row alt hm (mem_union_right _ ha)
        (fun he => disjoint_left.mp hdis hc (he.symm ▸ ha))) _
    · refine dvd_sum fun alt ha => (lay.bands alt).raw_dvd _ ?_
      intro num hnum
      refine other row num hm (mem_union_left _ (lay.sub alt hnum)) ?_
      rintro rfl
      rw [lay.part] at hr hnum
      exact (mem_erase.mp ha).1 ((mem_filter.mp hnum).2.symm.trans (mem_filter.mp hr).2)

private theorem char_start (hm : 0 < M) (freq : ℤ) (out : lay.Outcome) :
    eChar ((freq : ℝ) * lay.start M out / M) = charAt M freq (lay.raw M out) := by
  obtain ⟨shift, he⟩ := Int.modEq_iff_dvd.mp (lay.start_mod hm out).symm
  have he' := congrArg (Int.cast : ℤ → ℝ) he
  push_cast at he'
  have eqn : (freq : ℝ) * lay.start M out / M = (freq : ℝ) * lay.raw M out / M +
      ((freq * shift : ℤ) : ℝ) := by
    push_cast; field_simp; linear_combination (freq : ℝ) * he'
  rw [eqn, eChar_add, eChar_int, mul_one]; rfl

theorem avg_eq (hf : Factors M P (C ∪ S)) (freq : ℤ) :
    ‖avgChar M (lay.start M) freq‖ = ‖∏ idx, (lay.bands idx).mean M P freq‖ := by
  let fixed := charAt M freq (∑ row ∈ S, slotTerm M row (lay.extra row))
  let value := fun (idx : Fin g) (draw : (lay.bands idx).Draw) =>
    charAt M freq ((lay.bands idx).raw M P draw)
  have he (out : lay.Outcome) : eChar ((freq : ℝ) * lay.start M out / M) =
      fixed * ∏ idx, value idx (out idx) := by
    rw [lay.char_start hf.pos, raw, char_add, char_sum freq univ]
  unfold avgChar
  simp_rw [he]
  rw [← mul_sum, mul_left_comm, norm_mul, show ‖fixed‖ = 1 from norm_eChar _, one_mul]
  change ‖uniformMean (fun out : lay.Outcome => ∏ idx, value idx (out idx))‖ = _
  rw [uniformMean_pi value]
  exact congrArg norm (prod_congr rfl fun idx _ => (lay.bands idx).mean_raw hf.pos
    (fun row hr => hf.dvd row (mem_union_left _ (lay.sub idx hr))) freq)

end Layout

abbrev Token (size J : ℕ) := Fin size ×
  {counts : Fin J → Fin (size + 1) // (∑ bin, (counts bin).val) = size}

def tokenLaw {size : ℕ} (rate : ℝ) (msg : Token size J) : Option (Fin J) → ℝ
  | none => rate
  | some bin => (1 - rate) * (((msg.2.val bin).val : ℝ) / size)

theorem law_pos {size : ℕ} {rate : ℝ} (hr : 0 < rate) (hl : rate < 1)
    (msg : Token size J) (sym : Option (Fin J)) : 0 ≤ tokenLaw rate msg sym := by
  have := sub_pos.mpr hl
  cases sym <;> simp only [tokenLaw] <;> positivity

theorem law_sum {size : ℕ} (rate : ℝ) (msg : Token size J) : ∑ sym, tokenLaw rate msg sym = 1 := by
  have hp : 0 < size := Nat.zero_lt_of_lt msg.1.isLt
  rw [Fintype.sum_option]
  simp only [tokenLaw, ← mul_sum, ← sum_div, ← Nat.cast_sum, msg.2.property,
    div_self (by positivity : (size : ℝ) ≠ 0)]
  ring

namespace Band

variable (band : Band) [NeZero J]

def cell (M P J : ℕ) [NeZero J] (freq : ℤ) (pos : Fin band.size) (row : ℕ) : Fin J :=
  binOf (gridOrigin band.size J pos.val) (phase M freq row * P)

def symbols (M P J : ℕ) [NeZero J] (freq : ℤ) (chosen : Finset ℕ) (pos : Fin band.size)
    (row : ℕ) : Option (Fin J) :=
  if row ∈ chosen then none else some (band.cell M P J freq pos row)

def listing (M P J : ℕ) [NeZero J] (freq : ℤ) (chosen : Finset ℕ) (pos : Fin band.size)
    (idx : Fin band.size) : Fin J := band.cell M P J freq pos (band.regular chosen idx)

def token (M P J : ℕ) [NeZero J] (freq : ℤ) (chosen : Finset ℕ) (pos : Fin band.size) : Token band.size J :=
  ⟨pos, ⟨histogramCode (band.listing M P J freq chosen pos), sum_histogram _⟩⟩

def entropy (M P J : ℕ) [NeZero J] (freq : ℤ) (chosen : Finset ℕ) (pos : Fin band.size) : ℝ :=
  binEntropy band.size (histogram (band.listing M P J freq chosen pos))

def chance (M P J : ℕ) [NeZero J] (rate : ℝ) (freq : ℤ) (chosen : Finset ℕ) (pos : Fin band.size)
    (row : ℕ) : ℝ := tokenLaw rate (band.token M P J freq chosen pos)
      (band.symbols M P J freq chosen pos row)

variable {rate : ℝ} {chosen : Finset ℕ}

theorem chance_reg (hc : chosen ∈ band.pool.powersetCard band.take) (freq : ℤ)
    (pos : Fin band.size) (idx : Fin band.size) :
    band.chance M P J rate freq chosen pos (band.enumRows chosen hc idx).val =
      (1 - rate) * labelProb univ (band.listing M P J freq chosen pos)
        (band.listing M P J freq chosen pos idx) := by
  let lab := band.listing M P J freq chosen pos
  have hm := (mem_sdiff.mp (band.enumRows chosen hc idx).property).2
  have he : band.symbols M P J freq chosen pos (band.enumRows chosen hc idx).val = some (lab idx) := by
    simp [symbols, hm, lab, listing, band.regular_eq hc]
  rw [chance, he, tokenLaw, labelProb, card_univ, Fintype.card_fin]; rfl

theorem chance_pos (hr : 0 < rate) (hl : rate < 1) (hc : chosen ∈ band.pool.powersetCard band.take)
    (freq : ℤ) (pos : Fin band.size) (row) (hm : row ∈ band.pool) :
    0 < band.chance M P J rate freq chosen pos row := by
  by_cases he : row ∈ chosen
  · simpa [chance, symbols, he, tokenLaw] using hr
  obtain ⟨idx, hi⟩ := (band.enumRows chosen hc).surjective ⟨row, mem_sdiff.mpr ⟨hm, he⟩⟩
  have hi' : (band.enumRows chosen hc idx).val = row := congrArg Subtype.val hi
  rw [← hi', band.chance_reg hc, labelProb, card_univ, Fintype.card_fin]
  exact mul_pos (sub_pos.mpr hl) (div_pos (Nat.cast_pos.mpr (card_pos.mpr
    ⟨idx, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)) (Nat.cast_pos.mpr band.positive))

theorem cost_sum (_hr : 0 < rate) (hl : rate < 1) (hc : chosen ∈ band.pool.powersetCard band.take)
    (freq : ℤ) (pos : Fin band.size) :
    (∑ row ∈ band.pool, -Real.log (band.chance M P J rate freq chosen pos row)) =
      band.entropy M P J freq chosen pos + band.size * (-Real.log (1 - rate)) +
      band.take * (-Real.log rate) := by
  let cost := fun row => -Real.log (band.chance M P J rate freq chosen pos row)
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hc
  rw [← sum_sdiff hsub]
  apply congrArg₂ (· + ·)
  · rw [← sum_coe_sort (band.pool \ chosen) cost,
      ← (band.enumRows chosen hc).sum_comp (fun row => cost row.val)]
    let lab := band.listing M P J freq chosen pos
    have he (idx : Fin band.size) : cost (band.enumRows chosen hc idx).val =
        -Real.log (labelProb univ lab (lab idx)) + -Real.log (1 - rate) := by
      have hpos : 0 < labelProb univ lab (lab idx) := by
        rw [labelProb, card_univ, Fintype.card_fin]
        exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))
          (Nat.cast_pos.mpr band.positive)
      unfold cost
      rw [band.chance_reg hc, Real.log_mul (sub_pos.mpr hl).ne' hpos.ne']
      unfold lab; ring
    simp_rw [he]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, entropy,
      binEntropy_eq_fullEntropy]; rfl
  · have he : ∀ row ∈ chosen, cost row = -Real.log rate := by
      intro row hm; simp [cost, chance, symbols, hm, tokenLaw]
    rw [sum_congr rfl he, sum_const, hcard, nsmul_eq_mul]

theorem spare_cell (freq : ℤ) (pos : Fin band.size) {row : ℕ} (hp : 0 < row)
    (hd : (row : ℤ) ∣ freq) : band.cell M P J freq pos row =
      binOf (J := J) (gridOrigin band.size J pos.val) 0 := by
  obtain ⟨mult, rfl⟩ := hd
  have he : phase M (↑row * mult) row * P = 0 + ((-mult * invPart M row * P : ℤ) : ℝ) := by
    unfold phase; push_cast; field_simp; ring
  rw [cell, he, binOf_add_int]

end Band

namespace Layout

variable (lay : Layout C S targets P g n tot)

abbrev Header (J : ℕ) := (idx : Fin g) → Token (lay.bands idx).size J

theorem sum_sizes : ∑ idx, (lay.bands idx).size + tot = C.card := by
  have he := lay.band_sum (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, Band.card, sum_add_distrib, lay.total] at he
  exact he

theorem size_le (idx : Fin g) : (lay.bands idx).size ≤ C.card := by
  have hh := card_le_card (lay.sub idx)
  rw [(lay.bands idx).card] at hh; omega

theorem header_bound (J : ℕ) (hn : C.card ≤ n) :
    Fintype.card (lay.Header J) ≤ ((n + 1) ^ g * (n + 1) ^ (g * J)) := by
  let embed := fun msg : lay.Header J =>
    ((fun idx => (msg idx).1.castLE ((lay.size_le idx).trans (by omega : C.card ≤ n + 1))),
     (fun idx bin => ((msg idx).2.val bin).castLE (Nat.succ_le_succ ((lay.size_le idx).trans hn))))
  have hi : Function.Injective embed := by
    intro left right he; funext idx
    exact Prod.ext (Fin.ext (congrArg (fun data : BinHeader g n J (n + 1) => (data.1 idx).val) he))
      (Subtype.ext (funext fun bin => Fin.ext
        (congrArg (fun data : BinHeader g n J (n + 1) => (data.2 idx bin).val) he)))
  rw [← card_binHeader]
  exact Fintype.card_le_of_injective embed hi

def law (J : ℕ) (rate : ℝ) (msg : lay.Header J) (row : ℕ) := tokenLaw rate (msg (lay.owner row))

variable [NeZero J]

structure Record (M J : ℕ) (freq : ℤ) where
  chosen : Fin g → Finset ℕ
  pos : ∀ idx, Fin (lay.bands idx).size
  mem : ∀ idx, chosen idx ∈ (lay.bands idx).pool.powersetCard (lay.bands idx).take
  qual : ∀ idx, chosen idx ⊆ admissibleSpares (lay.bands idx).pool id freq ∨
    (lay.bands idx).mean M P freq = 0

variable {lay} {freq : ℤ}

namespace Record

variable (rec : lay.Record M J freq)

def head : lay.Header J := fun idx => (lay.bands idx).token M P J freq (rec.chosen idx) (rec.pos idx)

def label (row : ℕ) := (lay.bands (lay.owner row)).symbols M P J freq
  (rec.chosen (lay.owner row)) (rec.pos (lay.owner row)) row

def energy := ∑ idx, (lay.bands idx).entropy M P J freq (rec.chosen idx) (rec.pos idx)

def cost (rate : ℝ) := ∑ row ∈ C, -Real.log (lay.law J rate rec.head row (rec.label row))

theorem energy_nonneg : 0 ≤ rec.energy := by
  unfold energy Band.entropy; simp_rw [binEntropy_eq_fullEntropy]
  exact sum_nonneg fun _ _ => fullEntropy_nonneg _ _

theorem support {rate : ℝ} (hr : 0 < rate) (hl : rate < 1) (row) (hm : row ∈ C) :
    0 < lay.law J rate rec.head row (rec.label row) := by
  exact (lay.bands (lay.owner row)).chance_pos (M := M) (P := P) (J := J) hr hl
    (rec.mem _) freq (rec.pos _) row (by rw [lay.part]; exact mem_filter.mpr ⟨hm, rfl⟩)

theorem cost_eq {rate : ℝ} (hr : 0 < rate) (hl : rate < 1) :
    rec.cost rate = rec.energy + ((C.card : ℝ) - tot) * (-Real.log (1 - rate)) + tot * (-Real.log rate) := by
  have hsum : (∑ idx, ((lay.bands idx).size : ℝ)) = (C.card : ℝ) - tot := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_sum]; exact_mod_cast lay.sum_sizes
  rw [cost, ← lay.band_sum]
  have he (idx : Fin g) : (∑ row ∈ (lay.bands idx).pool, -Real.log
      (lay.law J rate rec.head row (rec.label row))) =
      (lay.bands idx).entropy M P J freq (rec.chosen idx) (rec.pos idx) +
        (lay.bands idx).size * (-Real.log (1 - rate)) + (lay.bands idx).take * (-Real.log rate) := by
    rw [← (lay.bands idx).cost_sum hr hl (rec.mem idx)]
    refine sum_congr rfl fun row hm => ?_
    rw [lay.part] at hm
    have hid := (mem_filter.mp hm).2
    subst idx; rfl
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hsum, ← Nat.cast_sum, lay.total]; rfl

theorem cost_restore (ht : 0 < tot) (htc : tot < C.card) :
    rec.cost ((tot : ℝ) / C.card) ≤ rec.energy + tot * (1 + Real.log ((C.card : ℝ) / tot)) := by
  have hn : (tot : ℝ) < C.card := by exact_mod_cast htc
  have hc : (0 : ℝ) < C.card := lt_trans (by positivity) hn
  have hl := (div_lt_one hc).mpr hn
  have hd := sub_pos.mpr hl
  have he : ((C.card : ℝ) - tot) * (-Real.log (1 - (tot : ℝ) / C.card)) ≤ tot := by
    rw [← Real.log_inv]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hd))
      (sub_nonneg.mpr hn.le)).trans_eq ?_
    rw [one_sub_div hc.ne', inv_div, mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hn).ne']; ring
  rw [rec.cost_eq (by positivity) hl, ← Real.log_inv ((tot : ℝ) / C.card), inv_div]
  linarith

omit [NeZero J] in
theorem spare_ok (hactive : avgChar M (lay.start M) freq ≠ 0) (hf : Factors M P (C ∪ S))
    (idx : Fin g) : rec.chosen idx ⊆ admissibleSpares (lay.bands idx).pool id freq := by
  refine (rec.qual idx).resolve_right fun hz => ?_
  have he := lay.avg_eq hf freq
  rw [prod_eq_zero (mem_univ idx) hz, norm_zero, norm_eq_zero] at he
  exact hactive he

theorem same_cell {other : ℤ} (alt : lay.Record M J other) (hf : Factors M P (C ∪ S))
    (ha : avgChar M (lay.start M) freq ≠ 0) (hb : avgChar M (lay.start M) other ≠ 0)
    (hh : rec.head = alt.head) (row) (hr : row ∈ C) (he : rec.label row = alt.label row) :
    ∃ shift : ℤ, |phase M freq row * P - phase M other row * P - shift| < (J : ℝ)⁻¹ := by
  let idx := lay.owner row
  have hpos : rec.pos idx = alt.pos idx := congrArg Prod.fst (congrFun hh idx)
  have hp := Nat.pos_of_dvd_of_pos (hf.dvd row (mem_union_left _ hr)) hf.pos
  change (lay.bands idx).symbols M P J freq (rec.chosen idx) (rec.pos idx) row =
    (lay.bands idx).symbols M P J other (alt.chosen idx) (alt.pos idx) row at he
  have heq : (lay.bands idx).cell M P J freq (rec.pos idx) row =
      (lay.bands idx).cell M P J other (alt.pos idx) row := by
    unfold Band.symbols at he
    split_ifs at he with hfirst hsecond hsecond
    · have hd : (row : ℤ) ∣ freq := (mem_filter.mp (rec.spare_ok ha hf idx hfirst)).2
      have hd' : (row : ℤ) ∣ other := (mem_filter.mp (alt.spare_ok hb hf idx hsecond)).2
      rw [Band.spare_cell _ _ _ hp hd, Band.spare_cell _ _ _ hp hd', hpos]
    · exact Option.some.inj he
  rw [hpos] at heq
  exact binOf_close (J := J) heq

end Record

variable (lay) {slack saving : ℝ}

def errors (J : ℕ) (slack : ℝ) := ∑ idx, synthesisErr (lay.bands idx).size J slack

theorem pool_pos (idx : Fin g) : 0 < (lay.bands idx).pool.card := by
  rw [Band.card]; exact Nat.add_pos_left (lay.bands idx).positive _

private theorem sum_admissible (freq : ℤ) :
    ∑ idx, (admissibleSpares (lay.bands idx).pool id freq).card = (admissibleSpares C id freq).card := by
  unfold admissibleSpares
  simp_rw [card_filter]
  exact lay.band_sum _

private theorem spare_prod (hn : 0 < n) (freq : ℤ)
    (hbad : 2 * ((admissibleSpares C id freq).card : ℝ) ≤ n * Real.exp saving) :
    (∏ idx, (((admissibleSpares (lay.bands idx).pool id freq).card : ℝ) /
      (lay.bands idx).pool.card) ^ (lay.bands idx).take) ≤ Real.exp (tot * saving) := by
  let bad := fun idx => ((admissibleSpares (lay.bands idx).pool id freq).card : ℝ)
  let ratio := fun idx => bad idx / (lay.bands idx).pool.card
  let bill := fun idx => ((lay.bands idx).take : ℝ) * (saving + (ratio idx / Real.exp saving - 1))
  have point (idx) : ratio idx ^ (lay.bands idx).take ≤ Real.exp (bill idx) := by
    unfold bill
    rw [Real.exp_nat_mul, Real.exp_add]
    apply pow_le_pow_left₀ (by unfold ratio bad; positivity)
    rw [mul_comm, ← div_le_iff₀ (Real.exp_pos _)]
    simpa using Real.add_one_le_exp (ratio idx / Real.exp saving - 1)
  have cost (idx) : ((lay.bands idx).take : ℝ) * (ratio idx / Real.exp saving) ≤
      (2 * tot / ((n : ℝ) * Real.exp saving)) * bad idx := by
    have hp := lay.pool_pos idx
    have hbal : (n : ℝ) * (lay.bands idx).take ≤ 2 * tot * ((lay.bands idx).pool.card : ℝ) := by
      exact_mod_cast lay.balanced idx
    unfold ratio
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hbal (by unfold bad; positivity : 0 ≤ bad idx)]
  have totalCost := sum_le_sum (s := univ) (fun idx _ => cost idx)
  have hsum : ∑ idx, bad idx = ((admissibleSpares C id freq).card : ℝ) := by
    unfold bad; rw [← Nat.cast_sum, lay.sum_admissible]
  rw [← mul_sum, hsum, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at totalCost
  refine (prod_le_prod₀ (fun idx _ => by unfold ratio bad; positivity) (fun idx _ => point idx)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  unfold bill
  simp_rw [mul_add, mul_sub, mul_one]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, lay.total]
  have hp : (0 : ℝ) < n * Real.exp saving := by positivity
  have ht : (2 * tot : ℝ) * (admissibleSpares C id freq).card ≤ tot * ((n : ℝ) * Real.exp saving) := by
    linarith [mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℝ) tot)]
  linarith [le_of_mul_le_mul_right (totalCost.trans ht) hp]

theorem exists_record (hf : Factors M P (C ∪ S)) (hn : 0 < n) (hs : 0 < slack) (hl : slack < 1)
    (freq : ℤ) (hbad : 2 * ((admissibleSpares C id freq).card : ℝ) ≤ n * Real.exp saving) :
    ∃ rec : lay.Record M J freq, ‖avgChar M (lay.start M) freq‖ ≤
      Real.exp (tot * saving + (-rec.energy / 2 + lay.errors J slack)) := by
  obtain ⟨chosen, pos, hc, had, hu⟩ := groupMean_product_entropy (J := J) hs hl
    (fun idx => (lay.bands idx).size) (fun idx => (lay.bands idx).take)
    (fun idx => (admissibleSpares (lay.bands idx).pool id freq).card)
    (fun idx => (lay.bands idx).pool) (fun idx => (lay.bands idx).positive) lay.pool_pos
    (fun idx => by rw [Band.card]; omega) id freq
    (fun idx row hr => Nat.pos_of_dvd_of_pos (hf.dvd row (mem_union_left _ (lay.sub idx hr))) hf.pos)
    (fun idx => (lay.bands idx).phases M freq) (fun idx => (lay.bands idx).slots P)
    (fun idx => (lay.bands idx).start) P (fun _ _ => rfl) (fun _ => le_rfl)
  refine ⟨⟨chosen, pos, hc, had⟩, ?_⟩
  rw [lay.avg_eq hf, Real.exp_add]
  exact hu.trans (mul_le_mul_of_nonneg_right (lay.spare_prod hn freq hbad) (Real.exp_pos _).le)

end Layout

def Separated (M P J F : ℕ) (sample : Finset ℕ) : Prop :=
  ∀ left ∈ shortFreqs F, ∀ right ∈ shortFreqs F,
    (∀ row ∈ sample, ∃ shift : ℤ,
      |phase M left row * P - phase M right row * P - shift| < (J : ℝ)⁻¹) → left = right

def savingRate (η : ℝ) := -Real.log (1 / η) / 2

namespace Layout

variable (lay : Layout C S targets P g n tot) [NeZero J] {F m : ℕ} {slack η : ℝ}

theorem weight_bound {freq : ℤ} (rec : lay.Record M J freq) (ht : 0 < tot) (htc : tot < C.card)
    (hm : 32 * m ≤ C.card) (he : 0 < η) (hlog : 4 ≤ Real.log (1 / η))
    (hfrac : (C.card : ℝ) * η ≤ 2 * tot) (err val : ℝ)
    (hval : val ≤ Real.exp (tot * savingRate η + (-rec.energy / 2 + err))) :
    val ≤ Real.exp (err - tot) * Real.exp (-2 * ((m : ℝ) / C.card) * rec.cost ((tot : ℝ) / C.card)) := by
  have hn : 0 < C.card := by omega
  have hx : (C.card : ℝ) / tot ≤ 2 * (1 / η) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) he]; exact hfrac
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hrest : rec.cost ((tot : ℝ) / C.card) ≤ rec.energy + tot * (2 + Real.log (1 / η)) := by
    refine (rec.cost_restore ht htc).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) _
  have hm' : (m : ℝ) / C.card ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]; exact_mod_cast hm
  have hh := rec.energy_nonneg
  have hmul := mul_le_mul_of_nonneg_left hrest (by positivity : 0 ≤ (m : ℝ) / C.card)
  have hmul' := mul_le_mul_of_nonneg_right hm' (show 0 ≤ rec.energy + tot * (2 + Real.log (1 / η)) by
    have := show 0 < Real.log (1 / η) by linarith
    positivity)
  refine hval.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, savingRate]
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) tot), Nat.cast_nonneg (α := ℝ) tot]

set_option maxHeartbeats 800000 in
theorem low_sum (hf : Factors M P (C ∪ S)) (hn : 0 < n) (hs : 0 < slack) (hl : slack < 1)
    (ht : 0 < tot) (htc : tot < C.card) (hmp : 0 < m) (hm : 32 * m ≤ C.card)
    (he : 0 < η) (hlog : 4 ≤ Real.log (1 / η)) (hfrac : (C.card : ℝ) * η ≤ 2 * tot)
    (hbad : ∀ freq ∈ shortFreqs F, 2 * ((admissibleSpares C id freq).card : ℝ) ≤ n * Real.exp (savingRate η))
    (hhalf : (C.powersetCard m).card ≤ 2 * ((C.powersetCard m).filter (Separated M P J F)).card) :
    (∑ freq ∈ shortFreqs F, ‖avgChar M (lay.start M) freq‖) ≤
      Real.exp (lay.errors J slack - tot) * Fintype.card (lay.Header J) := by
  let freqs := shortFreqs F
  let avg := fun freq : ↥freqs => avgChar M (lay.start M) freq.val
  let active := univ.filter fun freq : ↥freqs => avg freq ≠ 0
  let rate := (tot : ℝ) / C.card
  have hcnt : 0 < C.card := by omega
  have hr : 0 < rate := by unfold rate; positivity
  have hr' : rate < 1 := (div_lt_one (by positivity : (0 : ℝ) < C.card)).mpr (by exact_mod_cast htc)
  choose book hbook using fun freq : ↥freqs => lay.exists_record (J := J) hf hn hs hl freq.val
    (hbad freq.val freq.property)
  have hinj : ∀ sample ∈ C.powersetCard m, Separated M P J F sample →
      Set.InjOn (fun freq => ((book freq).head, fun row : ↥sample => (book freq).label row)) ↑active := by
    intro sample hsm hrel left hleft right hright heq
    refine Subtype.ext (hrel left.val left.property right.val right.property ?_)
    intro row hmrow
    exact (book left).same_cell (book right) hf (mem_filter.mp hleft).2 (mem_filter.mp hright).2
      (congrArg Prod.fst heq) row ((mem_powersetCard.mp hsm).1 hmrow)
      (congrFun (congrArg Prod.snd heq) ⟨row, hmrow⟩)
  have hc := sampled_row_coding hcnt hmp (by omega) (Separated M P J F)
    (fun freq => (book freq).head) (fun freq => (book freq).label) (lay.law J rate)
    (fun _ _ _ => law_pos hr hr' _ _) (fun _ _ => (law_sum _ _).le)
    (fun freq _ => (book freq).support hr hr') hhalf hinj
  have heq : (∑ freq ∈ shortFreqs F, ‖avgChar M (lay.start M) freq‖) =
      ∑ freq ∈ active, ‖avg freq‖ := by
    rw [← sum_coe_sort freqs (fun freq => ‖avgChar M (lay.start M) freq‖)]
    symm
    exact sum_subset (filter_subset _ _) fun freq hf' hno => norm_eq_zero.mpr
      (by by_contra hne; exact hno (mem_filter.mpr ⟨hf', hne⟩))
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun freq _ => lay.weight_bound (book freq) ht htc hm he hlog hfrac _ _ (hbook freq)

end Layout

def share (g amount : ℕ) (idx : Fin g) := amount / g + if idx.val < amount % g then 1 else 0

theorem share_sum (hg : 0 < g) (amount : ℕ) : ∑ idx, share g amount idx = amount := by
  have heq : (range g).filter (fun num => num < amount % g) = range (amount % g) := by
    ext num
    simp only [mem_filter, mem_range]
    have := Nat.mod_lt amount hg
    omega
  unfold share
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun num => if num < amount % g then 1 else 0), sum_boole,
    heq, card_range, Nat.cast_id, Nat.div_add_mod]

theorem share_bounds (amount : ℕ) (idx : Fin g) :
    g * share g amount idx ≤ amount + g ∧ amount ≤ g * share g amount idx + g := by
  have := Nat.div_add_mod amount g
  have := Nat.mod_lt amount (Nat.zero_lt_of_lt idx.isLt)
  unfold share
  rw [mul_add]
  split <;> simp only [mul_one, mul_zero] <;> omega

theorem assign_groups (hg : 0 < g) (counts : Fin g → ℕ) (hs : ∑ idx, counts idx = C.card) :
    ∃ owner : ℕ → Fin g, ∀ idx, (C.filter (fun row => owner row = idx)).card = counts idx := by
  let enum : (Σ idx, Fin (counts idx)) ≃ ↥C := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, hs])
  let owner := fun row => if hm : row ∈ C then (enum.symm ⟨row, hm⟩).1 else ⟨0, hg⟩
  refine ⟨owner, fun idx => ?_⟩
  have he (row : ↥C) : owner row.val = (enum.symm row).1 := by simp [owner, row.property]
  symm
  rw [← Fintype.card_fin (counts idx), ← card_univ]
  apply card_bij (fun col _ => (enum ⟨idx, col⟩).val)
  · intro col _
    exact mem_filter.mpr ⟨(enum _).property, by rw [he, enum.symm_apply_apply]⟩
  · intro left _ right _ heq
    have hat := enum.injective (Subtype.ext heq : enum ⟨idx, left⟩ = enum ⟨idx, right⟩)
    simpa using hat
  · intro row hr
    obtain ⟨hm, ho⟩ := mem_filter.mp hr
    have hidx := (he ⟨row, hm⟩).symm.trans ho
    obtain ⟨⟨other, col⟩, hd⟩ := enum.surjective ⟨row, hm⟩
    rw [← hd, enum.symm_apply_apply] at hidx
    change other = idx at hidx
    subst other
    exact ⟨col, mem_univ _, congrArg Subtype.val hd⟩

theorem assign_extras {used : Finset ℕ} (hu : used ⊆ targets)
    (hs : S.card = targets.card - used.card) :
    ∃ extra : ℕ → ℕ, ∀ val ∈ targets, val ∉ used → ∃ row ∈ S, extra row = val := by
  let enum : ↥S ≃ ↥(targets \ used) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset hu, hs])
  refine ⟨fun row => if hm : row ∈ S then (enum ⟨row, hm⟩).val else 0, ?_⟩
  intro val hv hno
  obtain ⟨row, hr⟩ := enum.surjective ⟨val, mem_sdiff.mpr ⟨hv, hno⟩⟩
  exact ⟨row.val, row.property, by simp [row.property, hr]⟩

open Scale

variable {u : ℕ → ℕ} {cut h : ℕ}

theorem groups_pos (hu : GoodSeq u) (hc : 1 ≤ cut) : 0 < (residues u cut).card := by
  have hd : u 0 ∣ prefixProd u cut := dvd_prod_of_mem u (mem_range.mpr hc)
  have hp := Nat.le_of_dvd (prefixProd_pos hu.1 hu.2.1 _) hd
  refine card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (hu.1.trans_le hp), ?_⟩⟩
  exact fun idx _ hd' => (show 1 < u idx from two_le_u hu.1 hu.2.1 idx).not_ge
    (Nat.le_of_dvd (by decide) hd')

theorem progression_slots (hu : GoodSeq u) (hc : 1 ≤ cut) (hg : g = (residues u cut).card)
    (sizes : Fin g → ℕ) (hb : ∀ idx, g * sizes idx ≤ (offsets u cut h).card - g) :
    ∃ start : Fin g → ℕ,
      let slot := fun pair : Σ idx, Fin (sizes idx) =>
        start pair.1 + pair.2.val * prefixProd u cut
      Function.Injective slot ∧ ∀ pair, slot pair ∈ offsets u cut h := by
  let period := prefixProd u cut
  have hp : 0 < period := prefixProd_pos hu.1 hu.2.1 _
  have hg' : 0 < g := hg.symm ▸ groups_pos hu hc
  have ht : (offsets u cut h).card ≤ g * (h / period + 1) := by
    rw [offsets_sum hu, hg, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro val hv
    have hh : val < period := mem_range.mp (mem_filter.mp hv).1
    change (progression period h val).card ≤ h / period + 1
    rcases progression_card hh h with he | he <;> omega
  have hsize (idx) : sizes idx ≤ h / period := by
    apply le_of_mul_le_mul_left _ hg'
    rw [mul_add, mul_one] at ht
    exact (hb idx).trans (by omega)
  let enum := (equivFinOfCardEq hg.symm).symm
  let start := fun idx => (enum idx).val
  have hlt (idx) : start idx < period := mem_range.mp (mem_filter.mp (enum idx).property).1
  have hpos (idx) : 1 ≤ start idx := by
    have hh : ¬ u 0 ∣ start idx := (mem_filter.mp (enum idx).property).2 0 hc
    exact Nat.pos_of_ne_zero fun he => hh (by rw [he]; exact dvd_zero _)
  have hmod (idx) (col : ℕ) : (start idx + col * period) % period = start idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt idx)]
  refine ⟨start, ?_, ?_⟩
  · rintro ⟨idx, col⟩ ⟨other, next⟩ he
    change start idx + col.val * period = start other + next.val * period at he
    have ho := congrArg (fun num => num % period) he
    rw [hmod, hmod] at ho
    have heq := enum.injective (Subtype.ext ho : enum idx = enum other)
    subst other
    have heq' : col = next := Fin.ext (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel he))
    rw [heq']
  · rintro ⟨idx, col⟩
    change start idx + col.val * period ∈ _
    rw [offsets_by_residue hu]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hpos idx).trans (Nat.le_add_right _ _), ?_⟩, ?_⟩
    · calc
        _ ≤ period + col.val * period := Nat.add_le_add_right (hlt idx).le _
        _ = (col.val + 1) * period := by ring
        _ ≤ h / period * period := Nat.mul_le_mul_right _ (col.isLt.trans_le (hsize idx))
        _ ≤ h := Nat.div_mul_le_self _ _
    · rw [hmod]
      exact (enum idx).property

set_option maxHeartbeats 600000 in
theorem make_layout (hu : GoodSeq u) (hc : 1 ≤ cut) (hg : g = (residues u cut).card)
    (hgn : 100 * g ≤ n) (hgt : 2 * g ≤ tot) (htn : 1000 * tot ≤ n)
    (hlo : 94 * n ≤ 100 * C.card) (hhi : 100 * C.card ≤ 95 * n)
    (htar : n < (offsets u cut h).card) (hs : S.card = (offsets u cut h).card - C.card + tot) :
    ∃ lay : Layout C S (offsets u cut h) (prefixProd u cut) g n tot,
      ∀ idx, n ≤ 2 * g * (lay.bands idx).size := by
  have hg' : 0 < g := hg.symm ▸ groups_pos hu hc
  let sizes := share g (C.card - tot)
  let takes := share g tot
  have hsum : ∑ idx, sizes idx = C.card - tot := share_sum hg' _
  have htake : ∑ idx, takes idx = tot := share_sum hg' _
  have hlo' (idx) : 9 * n ≤ 10 * (g * sizes idx) := by
    have hh : C.card - tot ≤ g * sizes idx + g := (share_bounds _ idx).2
    omega
  have hhi' (idx) : g * sizes idx ≤ (offsets u cut h).card - g := by
    have hh : g * sizes idx ≤ C.card - tot + g := (share_bounds _ idx).1
    omega
  have hsize (idx) : 0 < sizes idx := by
    have hh := hlo' idx
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hh
    omega
  have hbal (idx) : n * takes idx ≤ 2 * tot * (sizes idx + takes idx) := by
    have hh : g * takes idx ≤ tot + g := (share_bounds _ idx).1
    have ht : 2 * (g * takes idx) ≤ 3 * tot := by omega
    apply le_of_mul_le_mul_left _ hg'
    nlinarith only [Nat.mul_le_mul_left n ht, Nat.mul_le_mul_left tot (hlo' idx),
      Nat.zero_le (g * tot * takes idx), Nat.zero_le (n * tot)]
  obtain ⟨owner, hpart⟩ := assign_groups (C := C) hg' (fun idx => sizes idx + takes idx)
    (by rw [sum_add_distrib, hsum, htake]; omega)
  obtain ⟨start, hinj, hmem⟩ := progression_slots hu hc hg sizes hhi'
  let slot := fun pair : Σ idx, Fin (sizes idx) => start pair.1 + pair.2.val * prefixProd u cut
  let used := univ.image slot
  have hused : used ⊆ offsets u cut h := by
    intro val hv
    obtain ⟨pair, _, rfl⟩ := mem_image.mp hv
    exact hmem pair
  have hcard : used.card = C.card - tot := by
    rw [show used = univ.image slot from rfl, card_image_of_injective _ hinj, card_univ,
      Fintype.card_sigma]
    simp only [Fintype.card_fin, hsum]
  obtain ⟨extra, hex⟩ := assign_extras (S := S) hused (by omega)
  let bands : Fin g → Band := fun idx => ⟨C.filter (fun row => owner row = idx), sizes idx,
    takes idx, start idx, hpart idx, hsize idx⟩
  refine ⟨⟨bands, owner, fun _ => rfl, extra, ?_, htake, ?_⟩, ?_⟩
  · intro val hv
    by_cases hm : val ∈ used
    · obtain ⟨⟨idx, col⟩, _, he⟩ := mem_image.mp hm
      exact Or.inr ⟨idx, col, he⟩
    · exact Or.inl (hex val hv hm)
  · intro idx
    rw [(bands idx).card]
    exact hbal idx
  · intro idx
    change n ≤ 2 * g * sizes idx
    rw [mul_assoc]
    have := hlo' idx
    omega

def tolerance (n : ℕ) := (n : ℝ) ^ (-(1 / 80000 : ℝ))

theorem tolerance_bounds (hn : 1 < n) : 0 < tolerance n ∧ tolerance n < 1 := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)⟩

theorem resolution_pos (hn : 0 < n) : 0 < resolution n := by
  unfold resolution
  positivity

theorem uniform_error (hg : 0 < g) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ num : ℕ in atTop, ∀ size : ℕ, num ≤ 2 * g * size → size ≤ num →
      synthesisErr size (resolution num) (tolerance num) ≤ eps * num := by
  let bad := fun num size : ℕ => num ≤ 2 * g * size ∧ size ≤ num ∧
    eps * num < synthesisErr size (resolution num) (tolerance num)
  let pick := fun num => if hex : ∃ size, bad num size then hex.choose else num
  have hp (num) : num ≤ 2 * g * pick num ∧ pick num ≤ num := by
    unfold pick
    split
    · rename_i hex
      exact ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩
    · exact ⟨Nat.le_mul_of_pos_left _ (by positivity), le_rfl⟩
  have hlow : ∀ᶠ num : ℕ in atTop, (num : ℝ) ≤ 2 * (g : ℝ) * pick num :=
    Eventually.of_forall fun num => by exact_mod_cast (hp num).1
  have hhigh : ∀ᶠ num : ℕ in atTop, (pick num : ℝ) ≤ 2 * (g : ℝ) * num := by
    refine Eventually.of_forall fun num => ?_
    exact_mod_cast (hp num).2.trans (Nat.le_mul_of_pos_left num (by positivity : 0 < 2 * g))
  filter_upwards [(synthesisErr_isLittleO pick (by positivity) hlow hhigh).bound he] with num hb
  intro size hlo hhi
  by_contra! hv
  have hex : ∃ size, bad num size := ⟨size, hlo, hhi, hv⟩
  have hv' : bad num (pick num) := by simpa only [pick, dite_eq_left hex] using hex.choose_spec
  change ‖synthesisErr (pick num) (resolution num) (tolerance num)‖ ≤ eps * ‖(pick num : ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (pick num))] at hb
  exact hv'.2.2.not_ge ((le_abs_self _).trans (hb.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (hp num).2) he.le)))

variable {A : ℕ} {η β τ : ℝ}

theorem tail_small (ha : 0 < A) : ∀ᶠ num : ℕ in atTop, ∀ modulus : ℕ,
    (modulus : ℝ) ≤ (num : ℝ) ^ (2 * (A : ℝ) * num) →
    (modulus : ℝ) * (1 / 2 : ℝ) ^ (num ^ 2) < 1 / 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < Real.log 2 / (4 * A) := by positivity
  have ht : Tendsto (fun num : ℕ => (num : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto ht).bound he,
    eventually_ge_atTop 2] with num hb hn
  intro modulus hm
  have hn' : (2 : ℝ) ≤ num := by exact_mod_cast hn
  have hp : (0 : ℝ) < num := by linarith
  change ‖Real.log num‖ ≤ Real.log 2 / (4 * A) * ‖(num : ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, div_mul_eq_mul_div] at hb
  have hb' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp ((le_abs_self _).trans hb)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (by positivity))
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp, Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_one, Nat.cast_pow]
  have hsq : (4 : ℝ) ≤ (num : ℝ) ^ 2 := by nlinarith
  nlinarith only [hl, mul_le_mul_of_nonneg_left hb' hp.le, mul_le_mul_of_nonneg_right hsq hl.le]

structure Budget (A : ℕ) (η : ℝ) (g n : ℕ) : Prop where
  scale : 100 * g ≤ n
  enough : 2 * g ≤ spare η n
  margin : 8 ≤ η * n
  error : ∀ size, n ≤ 2 * g * size → size ≤ n →
    synthesisErr size (resolution n) (tolerance n) ≤ η / (16 * g) * n
  tail : ∀ modulus : ℕ, (modulus : ℝ) ≤ (n : ℝ) ^ (2 * (A : ℝ) * n) →
    (modulus : ℝ) * (1 / 2 : ℝ) ^ (n ^ 2) < 1 / 2

theorem budget_eventually (ha : 0 < A) (he : 0 < η) (hg : 0 < g) :
    ∀ᶠ num : ℕ in atTop, Budget A η g num := by
  have ht : Tendsto (fun num : ℕ => (num : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (100 * g), uniform_error hg
    (by positivity : 0 < η / (16 * g)), tail_small ha,
    ht.eventually (eventually_ge_atTop ((2 * g + 8 : ℝ) / η))] with num hn herr htail hb
  have hl := (div_le_iff₀ he).mp hb
  refine ⟨hn, Nat.le_floor ?_, by linarith [Nat.cast_nonneg (α := ℝ) g], herr, htail⟩
  push_cast
  linarith

theorem header_cost (hn : 1 < n) (hj : 0 < J) {slack : ℝ} (hs : 0 < slack) (hl : slack < 1) :
    ((g + g * J : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) ≤ 2 * g * synthesisErr n J slack := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by linarith
  have hln := Real.log_nonneg hn'
  have hlj := Real.log_nonneg hj'
  have hlog : Real.log ((n : ℝ) + 1) ≤ 1 + Real.log n := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hh : (n : ℝ) + 1 ≤ Real.exp 1 * n := by nlinarith
    simpa only [Real.log_mul (Real.exp_pos 1).ne' hn0.ne', Real.log_exp] using
      Real.log_le_log (by positivity) hh
  have hi : (1 : ℝ) ≤ (1 - slack)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by linarith : 0 < 1 - slack)]
    linarith
  have hloss : 0 ≤ synthesisLoss n J slack := by
    unfold synthesisLoss
    have hnon : 0 ≤ 4 * (1 + Real.log J) / slack * (J * (3 * (1 + Real.log n)) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left hi hn0.le]
  push_cast
  calc
    _ ≤ (2 * (g : ℝ) * J) * (1 + Real.log n) := by
      apply mul_le_mul _ hlog (Real.log_nonneg (by linarith)) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) g)]
    _ ≤ _ := by unfold synthesisErr; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hloss]

theorem Layout.overhead (lay : Layout C S targets P g n tot) (hg : 0 < g) (hn : 1 < n)
    (hc : C.card ≤ n) (hb : Budget A η g n) (hsize : ∀ idx, n ≤ 2 * g * (lay.bands idx).size)
    (ht : η * n ≤ 2 * tot) :
    Real.exp (lay.errors (resolution n) (tolerance n) - tot) *
      Fintype.card (lay.Header (resolution n)) < 1 / 2 := by
  have herr : lay.errors (resolution n) (tolerance n) ≤ (g : ℝ) * (η / (16 * g) * n) := by
    unfold errors
    have hh := sum_le_sum (s := univ) fun idx _ => hb.error _ (hsize idx) ((lay.size_le idx).trans hc)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
  have heq : (g : ℝ) * (η / (16 * g) * n) = η * n / 16 := by field_simp
  have hcost := header_cost (g := g) hn (resolution_pos (Nat.zero_lt_of_lt hn))
    (tolerance_bounds hn).1 (tolerance_bounds hn).2
  have hhead := hcost.trans (mul_le_mul_of_nonneg_left
    (hb.error n (Nat.le_mul_of_pos_left _ (by positivity)) le_rfl) (by positivity))
  have hcard := lay.header_bound (resolution n) hc
  rw [← pow_add] at hcard
  have hcard' : (Fintype.card (lay.Header (resolution n)) : ℝ) ≤
      ((n : ℝ) + 1) ^ (g + g * resolution n) := by exact_mod_cast hcard
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcard' (Real.exp_pos _).le)
  rw [← Real.exp_log (show (0 : ℝ) < n + 1 by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
  apply lt_of_le_of_lt (b := Real.exp (-2))
  · apply Real.exp_le_exp.mpr
    linarith only [hb.margin, ht, herr, heq, hhead]
  · rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp 2])

theorem rate_log (he : 0 < η) (hl : η ≤ 1 / 1000) : 4 ≤ Real.log (1 / η) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  have hh : Real.exp 4 ≤ 81 := by
    have hh' : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hh', show (81 : ℝ) = 3 ^ 4 by norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  apply (le_div_iff₀ he).mpr
  nlinarith

theorem rate_saving (ha : 0 < A) (he : 0 < η) (hh : η = eta A β) :
    2 * tau A η ≤ Real.exp (savingRate η) := by
  have hs : Real.exp (savingRate η) ^ 2 = η := by
    rw [sq, ← Real.exp_add, show savingRate η + savingRate η = -Real.log (1 / η) by
      unfold savingRate; ring, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hsmall : η ≤ ((10 : ℝ) ^ 8 * A)⁻¹ ^ 2 := hh.le.trans (min_le_left _ _)
  rw [inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)] at hsmall
  have hbound : η * (16 * (A : ℝ)) ^ 2 ≤ 1 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) A]) 2) he.le
  have hsq : (2 * tau A η) ^ 2 ≤ Real.exp (savingRate η) ^ 2 := by
    rw [hs]
    unfold tau
    nlinarith only [mul_le_mul_of_nonneg_right hbound he.le]
  nlinarith [Real.exp_pos (savingRate η)]

theorem spare_count {F : ℕ} (hn : 1 < n) (hc : ∀ row ∈ C, n ≤ row)
    (hpair : (↑C : Set ℕ).Pairwise Nat.Coprime) (hf : 2 * F ≤ cutoff τ n)
    (freq : ℤ) (hfreq : freq ∈ shortFreqs F) :
    ((admissibleSpares C id freq).card : ℝ) ≤ τ * n := by
  let bad := admissibleSpares C id freq
  have hsub : bad ⊆ C := filter_subset _ _
  have hd : (∏ row ∈ bad, (row : ℤ)) ∣ freq := by
    apply prod_dvd_of_coprime
    · exact fun left hl right hr hne => (hpair (hsub hl) (hsub hr) hne).isCoprime
    · exact fun row hr => (mem_filter.mp hr).2
  rw [← Nat.cast_prod (fun row => row) bad] at hd
  have hd' : (∏ row ∈ bad, row) ∣ freq.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  obtain ⟨hne, hmem⟩ := mem_erase.mp hfreq
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hmem
  have hnat : n ^ bad.card ≤ cutoff τ n := by
    calc
      _ = ∏ _row ∈ bad, n := by rw [prod_const]
      _ ≤ ∏ row ∈ bad, row := Finset.prod_le_prod (fun row hr => hc _ (hsub hr))
      _ ≤ freq.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd'
      _ ≤ _ := by omega
  have hreal : (n : ℝ) ^ (bad.card : ℝ) ≤ (n : ℝ) ^ (τ * n) := by
    rw [Real.rpow_natCast]
    apply le_trans _ (Nat.floor_le (by positivity))
    exact_mod_cast hnat
  by_contra! hlt
  exact hreal.not_gt (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn) hlt)

theorem modulus_cap {ρ : ℝ} (hu : GoodSeq u) (hn : 1 < n) (hl : η ≤ 1 / 1000)
    (hflat : Flat u η ρ n) (hend : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A)
    (hmod : (M : ℝ) ≤ prefixProd u n * (n : ℝ) ^ (6 * A * η * n)) :
    (M : ℝ) ≤ (n : ℝ) ^ (2 * (A : ℝ) * n) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hpre : (prefixProd u n : ℝ) ≤ (n : ℝ) ^ ((A : ℝ) * n) := by
    rw [Real.rpow_mul_natCast (by positivity), Real.rpow_natCast, prefixProd, Nat.cast_prod]
    have hb (idx) (hi : idx ∈ range n) : (u idx : ℝ) ≤ (n : ℝ) ^ A := by
      apply le_trans _ hend
      exact_mod_cast hu.2.1.monotone ((mem_range.mp hi).trans hflat.upper).le
    simpa only [prod_const, card_range] using Finset.prod_le_prod₀
      (fun idx (_ : idx ∈ range n) => Nat.cast_nonneg (α := ℝ) (u idx)) hb
  refine hmod.trans ((mul_le_mul_of_nonneg_right hpre (by positivity)).trans ?_)
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  have hh : 6 * η ≤ 1 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ A * (n : ℝ))]

theorem spare_sizes (hb : Budget A η g n) (he : 0 < η) (hl : η ≤ 1 / 1000) :
    1000 * spare η n ≤ n ∧ η * n ≤ 2 * spare η n := by
  have hh : (spare η n : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have hl' : η * n < (spare η n : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have hh' : (1000 : ℝ) * spare η n ≤ n := by
      linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hh'
  · linarith [hb.margin]

set_option maxHeartbeats 600000 in
theorem Layout.small_sum {F m : ℕ} (lay : Layout C S targets P g n (spare η n))
    (hf : Factors M P (C ∪ S)) (ha : 0 < A) (hg : 0 < g) (hn : 1 < n)
    (he : 0 < η) (hl : η ≤ 1 / 1000) (heq : η = eta A β) (hb : Budget A η g n)
    (hc : C.card ≤ n) (hlo : 94 * n ≤ 100 * C.card) (hrows : ∀ row ∈ C, n ≤ row)
    (hsize : ∀ idx, n ≤ 2 * g * (lay.bands idx).size)
    (hmp : 0 < m) (hm : 32 * m ≤ C.card) (hlim : 2 * F ≤ cutoff (tau A η) n)
    (hcap : (M : ℝ) ≤ (n : ℝ) ^ (2 * (A : ℝ) * n))
    (hhalf : (C.powersetCard m).card ≤
      2 * ((C.powersetCard m).filter (Separated M P (resolution n) F)).card) :
    (∑ freq ∈ shortFreqs F, ‖avgChar M (lay.start M) freq‖) + (M : ℝ) * (1 / 2 : ℝ) ^ (n ^ 2) < 1 := by
  have hn0 := Nat.zero_lt_of_lt hn
  let : NeZero (resolution n) := ⟨(resolution_pos hn0).ne'⟩
  obtain ⟨hs, hs'⟩ := tolerance_bounds hn
  obtain ⟨htn, ht⟩ := spare_sizes hb he hl
  have hgt := hb.enough
  have hfrac : (C.card : ℝ) * η ≤ 2 * spare η n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) he.le).trans ht
  have hpair : (↑C : Set ℕ).Pairwise Nat.Coprime :=
    fun _ hleft _ hright hne => hf.pair (mem_union_left _ hleft) (mem_union_left _ hright) hne
  have hbad (freq) (hh : freq ∈ shortFreqs F) :
      2 * ((admissibleSpares C id freq).card : ℝ) ≤ n * Real.exp (savingRate η) := by
    linarith only [spare_count hn hrows hpair hlim freq hh,
      mul_le_mul_of_nonneg_left (rate_saving ha he heq) (Nat.cast_nonneg (α := ℝ) n)]
  have hsum := lay.low_sum hf hn0 hs hs' (by omega) (by omega) hmp hm he (rate_log he hl)
    hfrac hbad hhalf
  have hlow := hsum.trans_lt (lay.overhead hg hn hc hb hsize ht)
  linarith only [hlow, hb.tail M hcap]

end

end Conjectures.Erdos.P1101.TrackOne
