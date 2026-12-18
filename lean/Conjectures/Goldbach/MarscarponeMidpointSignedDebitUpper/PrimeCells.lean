import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Quadrature
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Support

namespace SignedDebit
open Finset Filter MidpointWorkbench.ErdosStraus.PrimeEstimates.Mertens
open scoped Topology Classical
noncomputable section

def primeCut (Y : ℝ) (closed : Prop) := if closed then ⌊Y⌋₊ else ⌈Y⌉₊-1

theorem cutoff_iff {Y : ℝ} (hy : 0 < Y) (cl : Prop) (p : ℕ) :
    p ≤ primeCut Y cl ↔ (p:ℝ) < Y ∨ ((p:ℝ) = Y ∧ cl) := by
  unfold primeCut
  by_cases h : cl
  · rw [ite_eq_left h,Nat.le_floor_iff hy.le]
    simp [h,le_iff_lt_or_eq]
  · rw [ite_eq_right h,Nat.le_sub_one_iff_lt (Nat.ceil_pos.mpr hy),Nat.lt_ceil]
    simp [h]

theorem cutoff_le {Y : ℝ} (hy : 0 < Y) (cl : Prop) :
    (primeCut Y cl:ℝ) ≤ Y :=
  ((cutoff_iff hy cl _).mp le_rfl).elim LT.lt.le (fun h => h.1.le)

theorem cutoff_lt {Y : ℝ} (hy : 0 < Y) {p : ℕ} (h : (p:ℝ) < Y) (cl : Prop) :
    p ≤ primeCut Y cl := (cutoff_iff hy cl p).mpr (.inl h)

theorem cut_dist {Y : ℝ} (hy : 0 < Y) (cl : Prop) :
    |primeReciprocalSum (primeCut Y cl) - primeReciprocalSum ⌊Y⌋₊| ≤ 1/Y := by
  have hsub : primesUpTo (primeCut Y cl) ⊆ primesUpTo ⌊Y⌋₊ := fun p hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1,(mem_primesUpTo.mp hp).2.trans
      (Nat.le_floor (cutoff_le hy cl))⟩
  let T := primesUpTo ⌊Y⌋₊ \ primesUpTo (primeCut Y cl)
  have ht (p : ℕ) (hp : p ∈ T) : (p:ℝ) = Y := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hu⟩ := mem_primesUpTo.mp h
    exact le_antisymm ((Nat.le_floor_iff hy.le).mp hu) (le_of_not_gt
      (fun hl => h' (mem_primesUpTo.mpr ⟨hpr,cutoff_lt hy hl cl⟩)))
  have hd : (∑ p ∈ T, 1/(p:ℝ)) + primeReciprocalSum (primeCut Y cl) =
      primeReciprocalSum ⌊Y⌋₊ := sum_sdiff hsub
  have hh : T.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    Nat.cast_injective (R := ℝ) ((ht p hp).trans (ht q hq).symm)
  rw [abs_sub_comm,← hd,add_sub_cancel_right,abs_of_nonneg
    (sum_nonneg (fun _ _ => by positivity))]
  calc
    _ = ∑ _ ∈ T, 1/Y := sum_congr rfl (fun p hp => by rw [ht p hp])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hh)

theorem cut_limit (cl : Prop) :
    Tendsto (fun Y : ℝ => primeReciprocalSum (primeCut Y cl) -
      (Real.log (Real.log Y)+mertensSecondConstant)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have ht := (tendsto_id.const_div_atTop (1:ℝ)).add (Real.tendsto_log_atTop.const_div_atTop C)
  rw [zero_add] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with Y hy
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (primeReciprocalSum ⌊Y⌋₊) _).trans
    (add_le_add (cut_dist (by linarith) cl) (hM Y hy))

def cell (X : ℝ) (cl : ℝ → Prop) (x y : ℝ) :=
  primesUpTo (primeCut (X^y) (cl y)) \ primesUpTo (primeCut (X^x) (cl x))

theorem cut_mono {X x y : ℝ} (h : 1 < X) (hxy : x < y) (cl : ℝ → Prop) :
    primeCut (X^x) (cl x) ≤ primeCut (X^y) (cl y) := by
  have hx : 0 < X := by linarith
  exact cutoff_lt (by positivity) ((cutoff_le (by positivity) _).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt h hxy)) _

theorem cell_iff {X : ℝ} {cl : ℝ → Prop} {x y : ℝ} {p : ℕ} :
    p ∈ cell X cl x y ↔ p.Prime ∧ primeCut (X^x) (cl x) < p ∧ p ≤ primeCut (X^y) (cl y) := by
  rw [cell,Finset.mem_sdiff,mem_primesUpTo,mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp,hu⟩,hn⟩
    exact ⟨hp,lt_of_not_ge (fun h => hn ⟨hp,h⟩),hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hp,hu⟩,fun h => (not_le.mpr hl) h.2⟩

theorem cell_bounds {X : ℝ} (h : 1 < X) {cl : ℝ → Prop} {x y : ℝ} {p : ℕ}
    (hp : p ∈ cell X cl x y) : X^x ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^y := by
  have hx : 0 < X := by linarith
  obtain ⟨_,hl,hu⟩ := cell_iff.mp hp
  exact ⟨le_of_not_gt fun ht => (not_le.mpr hl) (cutoff_lt (by positivity) ht _),
    (Nat.cast_le.mpr hu).trans (cutoff_le (by positivity) _)⟩

theorem cell_split {X x y z : ℝ} (h : 1 < X) (hxy : x < y) (hyz : y < z)
    (cl : ℝ → Prop) :
    cell X cl x z = cell X cl x y ∪ cell X cl y z ∧
    Disjoint (cell X cl x y) (cell X cl y z) := by
  have h₁ := cut_mono h hxy cl
  have h₂ := cut_mono h hyz cl
  constructor
  · ext p
    simp only [mem_union,cell_iff]
    by_cases hp : p.Prime
    · simp only [hp,true_and]; omega
    · simp [hp]
  · exact disjoint_left.mpr fun p hp hq => (not_lt.mpr (cell_iff.mp hp).2.2) (cell_iff.mp hq).2.1

theorem cell_limit {x y : ℝ} (hx : 0 < x) (hxy : x < y) (cl : ℝ → Prop) :
    Tendsto (fun X : ℝ => ∑ p ∈ cell X cl x y, 1/(p:ℝ)) atTop (𝓝 (Real.log (y/x))) := by
  have hy := hx.trans hxy
  have h₁ := (cut_limit (cl x)).comp (tendsto_rpow_atTop hx)
  have h₂ := (cut_limit (cl y)).comp (tendsto_rpow_atTop hy)
  have ht := (h₂.sub h₁).add_const (Real.log (y/x))
  rw [sub_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  have hX₀ : 0 < X := by linarith
  have hL := Real.log_pos hX
  have hs : primesUpTo (primeCut (X^x) (cl x)) ⊆ primesUpTo (primeCut (X^y) (cl y)) :=
    fun p hp => mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1,
      (mem_primesUpTo.mp hp).2.trans (cut_mono hX hxy cl)⟩
  have hd : (∑ p ∈ cell X cl x y, 1/(p:ℝ)) + primeReciprocalSum (primeCut (X^x) (cl x)) =
      primeReciprocalSum (primeCut (X^y) (cl y)) := sum_sdiff hs
  simp only [Function.comp_apply,Real.log_rpow hX₀,Real.log_mul hy.ne' hL.ne',
    Real.log_mul hx.ne' hL.ne',Real.log_div hy.ne' hx.ne']
  linarith only [hd]

end
end SignedDebit
