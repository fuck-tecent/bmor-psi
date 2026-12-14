import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelectCut
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelectRows

/-! Exact expansion of the peeled block, followed by the single choice per row. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (save)
open scoped Classical
namespace MR
namespace Peel

variable {ε : ℝ} {H M N Q R A K : ℕ} {x : Shell}

private def encode (H Q R A K : ℕ) (x : Shell) (f g j P : ℕ → ℝ) : Test →ₗ[ℂ] ℂ where
  toFun U := ∑ b ∈ bs Q x, ∑ d ∈ ds H b, ∑ s ∈ d.divisors, ∑ r ∈ r4Rs H R, ∑ m ∈ r.divisors,
    U b m (r/m) * ((f (b/d) *
      ((aw A H x s g m * ak K H x (d/s) j (r/m)) * P (b*r)) : ℝ) : ℂ)
  map_add' U V := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c U := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_sum]

private theorem encode_local (hs : Site ε H x) (hp : Params ε H M N Q R A K)
    (f g j P : ℕ → ℝ) (U V : Test)
    (h : ∀ b m n : ℕ, 0 < b → b ≤ 2*H → 0 < m → m ≤ 2*H → 0 < n → n ≤ 2*H →
      U b m n = V b m n) :
    encode H Q R A K x f g j P U = encode H Q R A K x f g j P V := by
  obtain ⟨hq,hr⟩ := qr_small hs hp
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hb1,hb2⟩ := mem_Ico.mp (mem_filter.mp hb).1
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r hr'
  have hr2 := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hr').1).1).2
  have hrH : r ≤ 2*H := by omega
  apply sum_congr rfl
  intro m hm
  have hm1 := Nat.pos_of_mem_divisors hm
  have hm2 := Nat.divisor_le hm
  rw [h b m (r/m) (hp.fit.qp.trans_le hb1) (by omega) hm1 (hm2.trans hrH)
    (Nat.div_pos hm2 hm1) ((Nat.div_le_self _ _).trans hrH)]

private theorem encode_cut (H Q R A K : ℕ) (x : Shell) (f g j P : ℕ → ℝ) :
    encode H Q R A K x f g j P (fun b m n => if threshold H < b*(m*n) then 1 else 0) =
      (block H Q R A K x f g j P : ℂ) := by
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, block, divisorConvolution,
    Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro m hm
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
  by_cases h : threshold H < b*r <;> simp [h]

private theorem encode_tensor (H Q R A K : ℕ) (x : Shell) (f g j P : ℕ → ℝ)
    (u : ℕ → ℂ) (v w : ℕ → ℝ) :
    encode H Q R A K x f g j P (tensor u (liftR v) (liftR w)) =
      ∑ b ∈ bs Q x, ∑ d ∈ ds H b, ∑ s ∈ d.divisors,
        (f (b/d) : ℂ) * u b * mass H R b P (candidate H R A K x g j v w (d,s)) := by
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro s _
  rw [mass, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [candidate_conv _ _ _ _ _ _ _ _ _ _ _ hr]
  simp only [divisorConvolution, Pi.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    tensor, liftR, sum_mul, mul_sum]
  apply sum_congr rfl
  intro m _
  ring

theorem block_bound (hs : Site ε H x) (hp : Params ε H M N Q R A K)
    (hlog : 1 ≤ Real.log H) (f g j P : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (hg : ∀ n, |g n| ≤ 1) (hj : ∀ n, |j n| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hcost : ∀ (S : Finset ℕ) (z : Rows), Family H Q R x S z →
      Selected H R A K x S z → cellCost H R S z P ≤ C) :
    |block H Q R A K x f g j P| ≤ 400 * Real.log H * C := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := hs.big; omega)
  have hT : 1 ≤ threshold H := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hH (by norm_num))
  have hsmall : threshold H ≤ H := by
    have hh : (threshold H:ℝ) ≤ H :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hH (by norm_num))
    exact_mod_cast hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← encode_cut]
  refine triple_cut hH hlog hT (by omega) _ (encode_local hs hp f g j P) hC ?_
  intro u v w hu hv hw
  rw [encode_tensor]
  exact select_rows hs hp hf hg hj hu hv hw P hcost

private theorem save_cut {H p : ℕ} (hlog : 400 ≤ Real.log H) :
    400 * Real.log H * save H (p+2) ≤ save H p := by
  have hpos : 0 < Real.log H := lt_of_lt_of_le (by norm_num) hlog
  calc
    _ ≤ Real.log H * Real.log H * save H (p+2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hpos.le)
        (by unfold save; positivity)
    _ = save H p := by
      unfold save
      rw [pow_add, ← sq]
      field_simp

end Peel

theorem peel_of_cell {ε : ℝ} (h : CellBound ε) : PeelBound ε := by
  intro p
  obtain ⟨u,hu⟩ := h (p+2)
  refine ⟨u, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hu, hl.eventually_ge_atTop 400] with k hc hlog
  let H := (2^k : ℕ)
  change 400 ≤ Real.log H at hlog
  have h1 : 1 ≤ Real.log H := le_trans (by norm_num) hlog
  have hpos : 0 < Real.log H := zero_lt_one.trans_le h1
  dsimp only at hc ⊢
  intro x hs M N B α hrect hbudget Q R A K hp f g j hf hg hj
  exact (Peel.block_bound hs hp h1 f g j _ hf hg hj
    (by unfold save; positivity) (hc x hs M N B α hrect hbudget Q R A K hp)).trans
    (Peel.save_cut hlog)

end MR
end
