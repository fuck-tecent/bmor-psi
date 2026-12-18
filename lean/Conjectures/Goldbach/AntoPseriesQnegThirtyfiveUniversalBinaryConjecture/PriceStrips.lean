import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RoughSieve
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Parameters
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.DivisorTransfer
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.DivisorLimit

/-! Sieve each marked divisor at the level permitted by its own product.
The same rule subdivides the single-prime auxiliary terms. The ordered
tuples in one error fiber have multiplicity at most the stabilizer. -/
open Finset Filter Real Mine41
open scoped Classical
noncomputable section
namespace Disc35
open Grid Sieve Prices Divisor

namespace Pricing

variable {X i : ℕ} {B y : ℝ} {z : R} {a : Weight R} {w : List ℕ} {l : List Idl}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem lower_check :
    everyBelow (fun i => Nat.ble (slimLo i) 10000000000) 967 = true := by decide +kernel

theorem price_eq (q : Bool) (hi : i < 967) :
    (Model.rate q i:ℝ) / 10000000000 = multiplier q i := by
  have hl := Nat.ble_eq.mp (everyBelow_spec lower_check i hi)
  cases q
  · change (↑(10000000000 - slimLo i : ℕ):ℝ) / 10000000000 =
      1 + (-1) * ((slimLo i:ℝ)/10000000000)
    rw [Nat.cast_sub hl]
    push_cast
    ring
  change (↑(10000000000 + slimHi i : ℕ):ℝ) / 10000000000 =
    1 + 1 * ((slimHi i:ℝ)/10000000000)
  push_cast
  ring

theorem support_location (hx : 1 < X) (hw : Supported w) (hl : l ∈ distinct X w) :
    l.toFinset ⊆ primeBand (cutoff X) (log X) ∧
    wt ell l.toFinset + levelAt (meshIndex X l.prod) * cutoff X ≤ budget X := by
  obtain ⟨hp,hn⟩ := mem_distinct hl
  have hr := packet_rough hx hp
  have hm := mesh_exponent hx hw hp
  have he : (∏ p ∈ l.toFinset, p) = l.prod :=
    (List.prod_toFinset id hn).trans (congrArg List.prod (List.map_id _))
  have hs : Primes l.toFinset := fun p h => packet_primes hp p (List.mem_toFinset.mp h)
  have hlp := logScale_pos hx
  constructor
  · intro p ht
    have hq := hs _ ht
    have hd : p ∣ l.prod := he ▸ dvd_prod_of_mem (fun q => q) ht
    refine mem_primeBand.mpr ⟨hq,(lt_div_iff₀ hlp).mp (hr.2 p hq hd),?_⟩
    have h₁ := (log_le_log (massN_pos hq.ne_zero)
      (show massN p ≤ massN l.prod from Nat.cast_le.mpr (norm_le_of_dvd hd hr.1)))
    have h₂ : coord X l.prod ≤ 64 := by linarith [Nat.cast_nonneg (α:=ℝ) (meshIndex X l.prod)]
    have h₃ := (div_le_iff₀ hlp).mp h₂
    unfold logScale at h₃
    exact h₁.trans (by change ell l.prod ≤ log X; linarith)
  have h₁ : wt ell l.toFinset = ell l.prod := by
    rw [wt,← he,ell,massN,hs.norm]; rfl
  have ht := mul_le_mul_of_nonneg_right hm hlp.le
  rw [add_mul,coord,div_mul_cancel₀ _ hlp.ne',logScale] at ht
  rw [h₁,levelAt,cutoff,budget,logScale]
  linarith

theorem one_list (h : Base B) (hx : 1 < X) (hb : B ≤ cutoff X) (ha : Clean B z a)
    (hy : 0 ≤ y) (hw : Supported w) (hl : l ∈ distinct X w) (q : Bool) :
    dir q * (sift z X a l.prod - y * survival B X * (priceAt X q l.prod / phi l.prod)) ≤
      portion B z X a y l.toFinset := by
  obtain ⟨hp,hn⟩ := mem_distinct hl
  obtain ⟨hd,ht⟩ := support_location hx hw hl
  have hi := (mesh_room hx hw hp).2
  have he : (∏ p ∈ l.toFinset, p) = l.prod :=
    (List.prod_toFinset id hn).trans (congrArg List.prod (List.map_id _))
  have ht' : coeff freq l.toFinset = weight l := List.prod_toFinset freq hn
  have hu := rough_bounds h hx hb ha hy hd q (by omega : meshIndex X l.prod ≤ 1100) ht
  rw [he,ht',weight_eq_phi hl] at hu
  rw [priceAt,price_eq q hi]
  rw [mul_comm (1 / phi l.prod),mul_one_div] at hu
  exact hu

theorem order_count (hx : 1 < X) (hw : Supported w) (D : Finset Idl) :
    ((distinct X w).filter (fun l => D = l.toFinset)).card ≤ stab w := by
  by_cases ht : ((distinct X w).filter (fun l => D = l.toFinset)).Nonempty
  · obtain ⟨l,hl⟩ := ht
    obtain ⟨hl',hD⟩ := mem_filter.mp hl
    subst D
    obtain ⟨hp,hn⟩ := mem_distinct hl'
    have he : l.toFinset.val.map (label X) = (w : Multiset ℕ) := by
      rw [Pattern.val_list hn,Multiset.map_coe,((mem_packet hx hw.valid).mp hp).2]
    rw [← Pattern.orders_full he]
    apply card_le_card
    intro u hu
    obtain ⟨hu,hf⟩ := mem_filter.mp hu
    obtain ⟨hu,hn⟩ := mem_distinct hu
    exact Pattern.mem_orders.mpr ⟨hn,fun i hi => hf.symm ▸ List.mem_toFinset.mpr hi,
      ((mem_packet hx hw.valid).mp hu).2⟩
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
  exact Nat.zero_le _

theorem portions_le (hx : 1 < X) (hw : Supported w) :
    ∑ l ∈ distinct X w, portion B z X a y l.toFinset ≤
      (stab w:ℝ) * discrepancySum B z X a y := by
  simp only [portion,sum_filter,discrepancySum,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (order_count hx hw _)) (abs_nonneg _)

def sampled (X : ℕ) (a : Weight R) (z : R) (w : List ℕ) :=
  (∑ l ∈ distinct X w, sift z X a l.prod) / (stab w:ℝ)

theorem sample_cost (h : Base B) (hx : 1 < X) (hb : B ≤ cutoff X) (ha : Clean B z a)
    (hy : 0 ≤ y) (hw : Supported w) (q : Bool) :
    dir q * (sampled X a z w - y * survival B X * priced X q w) ≤ discrepancySum B z X a y := by
  rw [sampled,priced,← mul_div_assoc,← sub_div,← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr (stab_positive w)),mul_comm (discrepancySum ..),
    mul_sum,← sum_sub_distrib,mul_sum]
  exact (sum_le_sum fun _ hl => one_list h hx hb ha hy hw hl q).trans (portions_le hx hw)

def response (X : ℕ) (a : Weight R) (z : R) (f : ℕ → Idl → ℝ) :=
  ∑ x ∈ a.points, a.mass x * f X (prin (z-x))

def roughPoints (X : ℕ) (a : Weight R) (z : R) :=
  a.points.filter fun x => Rough X (prin (z-x))

theorem sample_identity (X : ℕ) (a : Weight R) (z : R) (w : List ℕ) :
    (∑ x ∈ roughPoints X a z, a.mass x * Divisor.count X (prin (z-x)) w) = sampled X a z w := by
  simp only [count_sum,← mul_div_assoc,← sum_div,sampled]
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter,roughPoints,filter_filter]
  rw [sift,Weight.measure]
  exact sum_congr (by ext x; simp only [mem_filter]) (fun _ _ => rfl)

theorem expand_linear {α : Type} (X : ℕ) (a : Weight R) (z : R)
    (s : List α) (c : α → ℝ) (u : α → List ℕ) :
    (∑ x ∈ roughPoints X a z, a.mass x *
      ((s.map (fun r => c r * Divisor.count X (prin (z-x)) (u r))).sum / Cert.unit)) =
      (s.map (fun r => c r * sampled X a z (u r))).sum / Cert.unit := by
  simp only [← mul_div_assoc,← sum_div]
  congr 1
  induction s with
  | nil => simp
  | cons r s ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [ih,← sample_identity,mul_sum]
    exact congrArg (· + _) (sum_congr rfl fun x _ => mul_left_comm _ _ _)

theorem response_W (X : ℕ) (a : Weight R) (z : R) :
    response X a z Divisor.W = expandW (sampled X a z) := by
  simp only [response,Divisor.W,expandW,mul_ite,mul_zero,← sum_filter]
  exact expand_linear X a z Cert.terms signedCoeff (fun r => decode r.code)

theorem response_V (X : ℕ) (a : Weight R) (z : R) :
    response X a z Divisor.V = expandV (sampled X a z) := by
  simp only [response,Divisor.V,expandV,mul_ite,mul_zero,← sum_filter]
  exact expand_linear X a z Cert.auxiliary.zipIdx (fun r => (r.1.1:ℝ)) (fun r => decode r.2)

/-- The two constants multiply a single summed discrepancy, independently
of the number of divisors present at a particular scale. -/
def chargeW := (Cert.terms.map (fun r => (r.weight:ℝ))).sum / Cert.unit
def chargeV := (Cert.auxiliary.zipIdx.map (fun r => (r.1.1:ℝ))).sum / Cert.unit

theorem chargeW_nn : 0 ≤ chargeW :=
  div_nonneg (List.sum_nonneg fun _ h => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem chargeV_nn : 0 ≤ chargeV :=
  div_nonneg (List.sum_nonneg fun _ h => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem price_linear {α : Type} (s : List α) (f g c : α → ℝ) (σ M E : ℝ)
    (h : ∀ r ∈ s, σ * (f r - M * g r) ≤ c r * E) :
    σ * ((s.map f).sum / Cert.unit - M * ((s.map g).sum / Cert.unit)) ≤
      (s.map c).sum / Cert.unit * E := by
  rw [← mul_div_assoc,← sub_div,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  induction s with
  | nil => simp
  | cons r s ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [h r List.mem_cons_self,ih (fun r' h' => h r' (List.mem_cons_of_mem _ h'))]

theorem cost_W (h : Base B) (hx : 1 < X) (hb : B ≤ cutoff X) (ha : Clean B z a)
    (hy : 0 ≤ y) (q : Bool) :
    dir q * (response X a z Divisor.W - y * survival B X * priceW X q) ≤
      chargeW * discrepancySum B z X a y := by
  rw [response_W,expandW,priceW,listSum_sum,chargeW]
  refine price_linear _ _ _ _ _ _ _ ?_
  intro r hr
  have ht := sample_cost h hx hb ha hy (signed_support hr)
  by_cases hp : r.pos = true
  · have he := mul_le_mul_of_nonneg_left (ht q) (Nat.cast_nonneg r.weight)
    simp only [signedCost,signedCoeff,ite_eq_left hp]
    linarith only [he]
  have he := mul_le_mul_of_nonneg_left (ht (!q)) (Nat.cast_nonneg r.weight)
  rw [dir_rev] at he
  simp only [signedCost,signedCoeff,ite_eq_right hp]
  linarith only [he]

theorem cost_V (h : Base B) (hx : 1 < X) (hb : B ≤ cutoff X) (ha : Clean B z a)
    (hy : 0 ≤ y) :
    response X a z Divisor.V - y * survival B X * priceV X ≤
      chargeV * discrepancySum B z X a y := by
  rw [response_V,priceV,expandV,expandV,chargeV,← one_mul
    ((Cert.auxiliary.zipIdx.map (fun r => (r.1.1:ℝ) * sampled X a z (decode r.2))).sum /
      Cert.unit - _)]
  refine price_linear _ _ _ _ _ _ _ ?_
  intro r hr
  have ht := sample_cost h hx hb ha hy (aux_support hr) true
  rw [dir] at ht
  change 1 * _ ≤ _ at ht
  have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r.1.1)
  linarith only [he]

end Pricing
open Pricing

theorem residual_cost {X : ℕ} {B y : ℝ} {z : R} {a : Weight R}
    (h : Base B) (hx : 1 < X) (hb : B ≤ cutoff X) (ha : Clean B z a) (hy : 0 ≤ y) :
    (∀ q, dir q * (response X a z Divisor.W - y * survival B X * priceW X q) ≤
      chargeW * discrepancySum B z X a y) ∧
    response X a z Divisor.V - y * survival B X * priceV X ≤
      chargeV * discrepancySum B z X a y :=
  ⟨cost_W h hx hb ha hy,cost_V h hx hb ha hy⟩

end Disc35
end
