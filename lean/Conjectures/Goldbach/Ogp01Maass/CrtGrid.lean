import Conjectures.Goldbach.Ogp01Maass.CrtTransport

noncomputable section
namespace MaassReduction.Harcos.Crt
open Finset DeltaShift

variable {q : ℕ} {F : ℝ → ℂ} {E J : ℝ}

lemma range_sum [NeZero q] (e : Equiv.Perm (ZMod q)) (f : ℕ → ℂ) :
    (∑ m ∈ range q, f (e m).val) = ∑ m ∈ range q, f m := by
  refine sum_bij' (fun m _ => (e m).val) (fun m _ => (e.symm m).val)
    (fun m _ => mem_range.mpr (ZMod.val_lt _)) (fun m _ => mem_range.mpr (ZMod.val_lt _))
    ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    rw [ZMod.natCast_val,ZMod.cast_id,e.symm_apply_apply,ZMod.val_natCast_of_lt (mem_range.mp hm)]
  · intro m hm
    rw [ZMod.natCast_val,ZMod.cast_id,e.apply_symm_apply,ZMod.val_natCast_of_lt (mem_range.mp hm)]

lemma periodic_grid (hq : 0 < q) (hF : Function.Periodic F 1)
    (y : ℝ) (k : ℤ) :
    ∑ m ∈ range q, F (((m:ℝ)+k)/q + y) = ∑ m ∈ range q, F ((m:ℝ)/q + y) := by
  let : NeZero q := ⟨hq.ne'⟩
  let e : Equiv.Perm (ZMod q) := Equiv.addRight (k:ZMod q)
  rw [← range_sum e (fun m => F ((m:ℝ)/q + y))]
  refine sum_congr rfl fun m _ => ?_
  have hm : (((e m).val:ℤ) : ZMod q) = ((m+k:ℤ):ZMod q) := by
    rw [Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id,Int.cast_add,Int.cast_natCast]
    rfl
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hm)
  have hj' : (m:ℝ)+k - (e m).val = q * (j:ℝ) := by exact_mod_cast hj
  rw [show ((m:ℝ)+k)/q + y = (e m).val/(q:ℝ) + y + j*1 by
    field_simp
    linarith only [hj']]
  exact hF.int_mul j _

lemma translate_sum (hq : 0 < q) (hF : Function.Periodic F 1)
    (hd : ∀ x y : ℝ, |x-y| ≤ 1/(q:ℝ) → ‖F x-F y‖ ≤ E)
    (x y : ℝ) :
    ‖(∑ m ∈ range q, F ((m:ℝ)/q + x)) - (∑ m ∈ range q, F ((m:ℝ)/q + y))‖ ≤ (q:ℝ)*E := by
  let k := ⌊(x-y)*q⌋
  have hk : (k:ℝ) ≤ (x-y)*q := Int.floor_le _
  have hk' : (x-y)*q < (k:ℝ)+1 := Int.lt_floor_add_one _
  rw [← periodic_grid hq hF y k,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq ?_)
  · intro m _
    apply hd
    rw [abs_le]
    constructor
    · field_simp
      linarith only [hk,Nat.cast_nonneg (α := ℝ) q]
    · field_simp
      linarith only [hk']
  · rw [card_range,nsmul_eq_mul]

lemma sample_bound [NeZero q] (e : Equiv.Perm (ZMod q)) (x : ℝ) (g : ℕ → ℂ)
    (hF : ∀ x : ℝ, ‖F x‖ ≤ J) (hg : ‖g 0‖ ≤ J)
    (he : ∀ m ∈ range q, m ≠ 0 → g m = F ((e m).val/(q:ℝ) + x)) :
    ‖(∑ m ∈ range q, g m) - (∑ m ∈ range q, F ((m:ℝ)/q + x))‖ ≤ J+J := by
  have h0 : 0 ∈ range q := mem_range.mpr (NeZero.pos q)
  rw [← range_sum e (fun m => F ((m:ℝ)/q + x)),← sum_sub_distrib,
    sum_eq_single_of_mem 0 h0 (fun m hm hn => sub_eq_zero.mpr (he m hm hn))]
  exact (norm_sub_le _ _).trans (add_le_add hg (hF _))

lemma discrepancy [NeZero q] (e : Equiv.Perm (ZMod q)) (x y : ℝ) (g h : ℕ → ℂ)
    (hF : ∀ x : ℝ, ‖F x‖ ≤ J) (hg : ‖g 0‖ ≤ J) (hh : ‖h 0‖ ≤ J)
    (heg : ∀ m ∈ range q, m ≠ 0 → g m = F ((e m).val/(q:ℝ) + x))
    (heh : ∀ m ∈ range q, m ≠ 0 → h m = F ((e m).val/(q:ℝ) + y))
    (hp : Function.Periodic F 1)
    (hd : ∀ x y : ℝ, |x-y| ≤ 1/(q:ℝ) → ‖F x-F y‖ ≤ E) :
    ‖average q (fun m => g m - h m)‖ ≤ 4*J/q + E := by
  have hq : 0 < q := NeZero.pos _
  have ha := sample_bound e x g hF hg heg
  have hb := sample_bound e y h hF hh heh
  have hc := translate_sum hq hp hd x y
  rw [average,norm_div,Complex.norm_natCast,sum_sub_distrib,div_le_iff₀ (by positivity), add_mul,
    div_mul_cancel₀ _ (by positivity)]
  let X := ∑ m ∈ range q, F ((m:ℝ)/q + x)
  let Y := ∑ m ∈ range q, F ((m:ℝ)/q + y)
  rw [show (∑ m ∈ range q, g m) - (∑ m ∈ range q, h m) =
    ((∑ m ∈ range q, g m)-X) - ((∑ m ∈ range q, h m)-Y) + (X-Y) by abel]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc).trans_eq
    (by ring))

end MaassReduction.Harcos.Crt
end
