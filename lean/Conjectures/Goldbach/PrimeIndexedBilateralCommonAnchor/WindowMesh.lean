import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinScales
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinWindows
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.IntegerTransform

open Finset

namespace BilateralAnchor.Mellin

theorem gridδ_tiny {N : ℕ} [NeZero N] (hn : 2 ≤ (N : ℝ)) :
    gridδ N * N ≤ 1/100 := by
  have hk : 0 < (gridK N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [gridδ, div_mul_eq_mul_div, div_le_div_iff₀ hk (by norm_num),
    gridK, Nat.cast_mul, Nat.cast_pow]
  have hb := pow_le_pow_right₀ (by linarith : 1 ≤ (N : ℝ)) (by decide : 2 ≤ 120)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]

theorem mesh_cover {N H L δ x u : ℝ} (hN : 0 < N) (hH : 0 < H) (hL : 0 < L)
    (hd : 0 < δ) (hs : 2 * δ ≤ H / (N * L)) (hx : N/6 ≤ x)
    (hxu : x ≤ u) (hu : u ≤ N) (hh : u ≤ x + 1100 * H) :
    let r := ⌊(H / (N * L)) / δ⌋₊
    ∃ i : ℕ, (i : ℝ) ≤ 13200 * L ∧
      x * Real.exp (δ * ((i*r : ℕ) : ℝ)) ≤ u ∧
      u ≤ x * Real.exp (δ * ((i*r : ℕ) : ℝ)) + H / L := by
  intro r
  let s := δ * r
  have hr : (r : ℝ) ≤ (H / (N * L)) / δ := Nat.floor_le (by positivity)
  have hr' : (H / (N * L)) / δ < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : H / (N * L) / 2 ≤ s := by
    unfold s
    linarith [(div_lt_iff₀ hd).mp hr']
  have h₂ : s ≤ H / (N * L) := by
    rw [show s = (r : ℝ) * δ from mul_comm ..]
    exact (le_div_iff₀ hd).mp hr
  have h₀ : 0 < s := lt_of_lt_of_le (by positivity) h₁
  have hx' : 0 < x := by linarith
  have hu' := hx'.trans_le hxu
  let v := Real.log (u / x)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div hx').mpr hxu)
  let i := ⌊v/s⌋₊
  have hi : (i : ℝ) * s ≤ v :=
    (le_div_iff₀ h₀).mp (Nat.floor_le (by positivity))
  have hi' : v < ((i : ℝ) + 1) * s :=
    (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  have hbound : v ≤ 6600 * H / N := by
    refine (Real.log_le_sub_one_of_pos (div_pos hu' hx')).trans ?_
    rw [div_sub_one hx'.ne', div_le_div_iff₀ hx' hN]
    nlinarith [mul_le_mul_of_nonneg_right hh hN.le, mul_le_mul_of_nonneg_left hx hH.le]
  refine ⟨i, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ h₀
    refine hi.trans (hbound.trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 13200 * L))
    exact le_of_eq (by field_simp; norm_num)
  · rw [Nat.cast_mul, show δ * ((i : ℝ) * r) = i * s by unfold s; ring,
      mul_comm x, ← le_div_iff₀ hx']
    exact (Real.le_log_iff_exp_le (div_pos hu' hx')).mp hi
  · rw [Nat.cast_mul, show δ * ((i : ℝ) * r) = i * s by unfold s; ring]
    have he : x * Real.exp ((i : ℝ) * s) = u * Real.exp ((i : ℝ) * s - v) := by
      rw [Real.exp_sub, show Real.exp v = u / x from Real.exp_log (div_pos hu' hx')]
      field_simp
    rw [he]
    have hh₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((i : ℝ) * s - v)) hu'.le
    have hh₂ := mul_le_mul_of_nonneg_left
      (show v - (i : ℝ) * s ≤ s by linarith only [hi']) hu'.le
    have hh₃ : u * s ≤ H / L :=
      (mul_le_mul hu h₂ h₀.le hN.le).trans_eq (by field_simp)
    linarith

end BilateralAnchor.Mellin

open Filter

namespace BilateralAnchor.Mellin

theorem window_ratio {N w : ℕ} [NeZero N] (hn : 2 ≤ (N : ℝ))
    (hlog : 330 ≤ Real.log N) (hw : gridδ N * w ≤ 13200 * H N / N) :
    (w : ℝ) / gridK N ≤ (H N : ℝ) / N := by
  have hk : 0 < (gridK N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : 0 < (N : ℝ) := by linarith
  have hd := gridδ_pos hn
  rw [div_le_div_iff₀ hk hN]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc, mul_left_comm _ (H N : ℝ), gridδ_total]
  exact ((le_div_iff₀ hN).mp hw).trans (by
    rw [mul_comm _ (40 * _)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem windowOK_of_short {N w : ℕ} [NeZero N] (hn : 2 ≤ (N : ℝ))
    (hlog : 330 ≤ Real.log N) (hH : 26400 * (H N : ℝ) ≤ N)
    (hw : gridδ N * w ≤ 13200 * H N / N) : windowOK N w := by
  have hk : 0 < (gridK N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : 0 < (N : ℝ) := by linarith
  have h := window_ratio hn hlog hw
  refine ⟨?_, ?_, h.trans ?_⟩
  · have hw' := h.trans ((div_le_one hN).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (H N)]))
    exact Nat.cast_le.mp ((div_le_one hk).mp hw')
  · apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp
    exact hw.trans ((div_le_iff₀ hN).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hN.le]))
  · have hh : (H N : ℝ) ≤ gridBase N ^ (100 : ℤ) := by
      rw [gridBase, ← Real.rpow_intCast, ← Real.rpow_mul hN.le,
        show (1 / 1000 : ℝ) * ((100 : ℤ) : ℝ) = 1 / 10 by norm_num]
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10))
    have h₁ : 1 ≤ gridBase N :=
      Real.one_le_rpow (by linarith : 1 ≤ (N : ℝ)) (by norm_num)
    have h₀ : 0 < gridBase N := zero_lt_one.trans_le h₁
    refine (div_le_div_of_nonneg_right hh hN.le).trans ?_
    rw [← gridBase_pow N, ← zpow_sub₀ h₀.ne']
    exact zpow_le_zpow_right₀ h₁ (by norm_num)

theorem mesh_size (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ∧ 330 ≤ Real.log N ∧
      26400 * (H N : ℝ) ≤ N ∧ ⌈Real.log N ^ A⌉₊ ≤ H N ∧
      13200 * (⌈Real.log N ^ A⌉₊ : ℝ) + 1 ≤ Real.log N ^ (A+3) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (A : ℝ)
    (show (0 : ℝ) < 1/10 by norm_num)).bound (by norm_num : (0 : ℝ) < 1/2)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 9/10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 330), hp.eventually (eventually_ge_atTop 26400),
    tendsto_natCast_atTop_atTop.eventually hlog] with N hn hl hh h
  change 2 ≤ (N : ℝ) at hn
  change 330 ≤ Real.log N at hl
  change 26400 ≤ (N : ℝ)^(9/10 : ℝ) at hh
  have hn' : 0 < (N : ℝ) := by linarith
  have hl' : 1 ≤ Real.log N := by linarith
  have h₁ : 1 ≤ Real.log N ^ A := one_le_pow₀ hl'
  have h₂ : 0 ≤ Real.log N ^ A := zero_le_one.trans h₁
  have hc := Nat.ceil_lt_add_one h₂
  refine ⟨hn,hl,?_,?_,?_⟩
  · have hb : (H N : ℝ) ≤ (N : ℝ)^(1/10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10))
    refine (mul_le_mul hh hb (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn', show (9/10:ℝ)+1/10 = 1 by norm_num, Real.rpow_one]
  · simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg h₂,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10))] at h
    exact Nat.le_floor (show (⌈Real.log N ^ A⌉₊ : ℝ) ≤ (N : ℝ)^(1/10 : ℝ) by linarith)
  · rw [pow_add]
    have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 330) hl 3
    linarith only [mul_le_mul_of_nonneg_left h₃ h₂, hc, h₁]

end BilateralAnchor.Mellin

open Filter Finset

namespace BilateralAnchor.Mellin

theorem window_mesh (A : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ W : Finset ℕ,
    (W.card : ℝ) ≤ (Real.log N)^(A+3) ∧ (∀ w ∈ W, windowOK N w) ∧
    ∀ x u : ℝ, (N : ℝ)/6 ≤ x → x ≤ u → u ≤ N → u ≤ x + 1100 * H N →
      ∃ w ∈ W, x * Real.exp (gridδ N * w) ≤ u ∧
        u ≤ x * Real.exp (gridδ N * w) + H N / (Real.log N)^A := by
  filter_upwards [mesh_size A] with N hN
  obtain ⟨hn,hlog,hH,hL,hcard⟩ := hN
  have hn' : 0 < (N : ℝ) := by linarith
  let _ : NeZero N := ⟨(Nat.cast_pos.mp hn').ne'⟩
  let L := ⌈Real.log N ^ A⌉₊
  let d := (H N : ℝ) / (N * (L : ℝ))
  let r := ⌊d / gridδ N⌋₊
  let W := (range (13200 * L + 1)).image fun i => i * r
  have hd := gridδ_pos hn
  have hl : 0 < Real.log N := by linarith
  have h₁ : Real.log N ^ A ≤ (L : ℝ) := Nat.le_ceil _
  have h₂ : (L : ℝ) ≤ H N := Nat.cast_le.mpr hL
  have h₃ : 0 < (L : ℝ) := lt_of_lt_of_le (by positivity) h₁
  have hh := h₃.trans_le h₂
  have hs : 2 * gridδ N ≤ d := by
    unfold d
    rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_assoc 2]
    exact (mul_le_of_le_one_left h₃.le
      (by linarith only [gridδ_tiny hn] : 2 * (gridδ N * N) ≤ 1)).trans h₂
  refine ⟨W,?_,?_,?_⟩
  · have h : W.card ≤ 13200 * L + 1 := card_image_le.trans_eq (card_range _)
    refine (Nat.cast_le.mpr h).trans ?_
    push_cast
    exact hcard
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hi' : (i : ℝ) ≤ 13200 * L := by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hd' : 0 < d := div_pos hh (by positivity)
    have hr : (r : ℝ) ≤ d / gridδ N := Nat.floor_le (div_nonneg hd'.le hd.le)
    apply windowOK_of_short hn hlog hH
    rw [Nat.cast_mul, show gridδ N * ((i : ℝ) * r) = i * ((r : ℝ)*gridδ N) by ring]
    refine (mul_le_mul hi' ((le_div_iff₀ hd).mp hr) (by positivity) (by positivity)).trans_eq ?_
    unfold d
    field_simp
  · intro x u hx hxu hu hh'
    obtain ⟨i,hi,ha,hb⟩ := mesh_cover hn' hh h₃ hd hs hx hxu hu hh'
    have hi' : i ≤ 13200 * L := by exact_mod_cast hi
    exact ⟨i * r, mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi'), rfl⟩, ha,
      hb.trans (add_le_add le_rfl (div_le_div₀ hh.le le_rfl (by positivity) h₁))⟩

end BilateralAnchor.Mellin

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

variable {N a b c q : ℕ} {l v u : ℝ}
    (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q)

theorem atomError_add (hj : a+b+c ≤ 10)
    (hl : 0 < l) (hv : l ≤ v) (hu : v ≤ u) (t : ℝ) :
    atomError hN χ a b c t l u =
      atomError hN χ a b c t l v + atomError hN χ a b c t v u := by
  have hr : atomRange hN χ a b c t (Ioc ⌊l⌋₊ ⌊u⌋₊) =
      atomRange hN χ a b c t (Ioc ⌊l⌋₊ ⌊v⌋₊) + atomRange hN χ a b c t (Ioc ⌊v⌋₊ ⌊u⌋₊) := by
    have ha := Nat.floor_mono hv
    have hb := Nat.floor_mono hu
    have he : Ioc ⌊l⌋₊ ⌊u⌋₊ = Ioc ⌊l⌋₊ ⌊v⌋₊ ∪ Ioc ⌊v⌋₊ ⌊u⌋₊ := by
      ext x
      simp only [mem_union,mem_Ioc]
      omega
    rw [he]
    exact sum_union (disjoint_left.mpr fun _ hx hy =>
      (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2)
  have hi : atomModel χ N a b c t l u =
      atomModel χ N a b c t l v + atomModel χ N a b c t v u := by
    unfold atomModel
    split
    · have hi := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr (sliceNorm_integrable hj N t hl))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
          (sliceNorm_integrable hj N t (hl.trans_le hv)))
      rw [intervalIntegral.integral_of_le hv,intervalIntegral.integral_of_le hu,
        intervalIntegral.integral_of_le (hv.trans hu)] at hi
      exact hi.symm
    · simp
  rw [atomError,hr,hi,atomError,atomError]
  ring

theorem atomModel_bound (hj : a+b+c ≤ 10) (hu : l ≤ u) (N : ℕ) (t : ℝ) :
    ‖atomModel χ N a b c t l u‖ ≤ (u-l) * sliceCap := by
  have hc : 0 ≤ sliceCap := by unfold sliceCap; positivity
  rw [atomModel]
  split
  · calc
      _ ≤ ∫ _ in Set.Ioc l u, sliceCap := by
        refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun n => ?_)
        rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sliceNorm_nonneg _ _ _ _ _)]
        exact sliceNorm_cap hj N _
      _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le hu,smul_eq_mul]
  · rw [norm_zero]
    exact mul_nonneg (sub_nonneg.mpr hu) hc

theorem atomRange_bound (hj : a+b+c ∈ Icc 1 10)
    (hl : 2 ≤ l) (hu : l ≤ u) (huN : u ≤ N) (t : ℝ) :
    ‖atomRange hN χ a b c t (Ioc ⌊l⌋₊ ⌊u⌋₊)‖ ≤ (u-l+1) * (Real.log N * 10^10) := by
  apply (norm_sum_le ..).trans
  have h₀ := Real.log_natCast_nonneg N
  refine (sum_le_card_nsmul _ _ (Real.log N * 10^10) ?_).trans ?_
  · intro n hn
    have h₁ := Nat.le_floor (show ((2:ℕ):ℝ) ≤ l by simpa using hl)
    have h₂ := Nat.floor_le_of_le huN
    obtain ⟨hv,hv'⟩ := mem_Ioc.mp hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (twist_bound _ _ _)).trans
      (primeAtom_bound hN (by omega) (by omega) hj)
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hu)]
    linarith [Nat.lt_floor_add_one l,Nat.floor_le (by linarith : 0 ≤ u)]

theorem atomError_bound (hj : a+b+c ∈ Icc 1 10)
    (hl : 2 ≤ l) (hu : l ≤ u) (huN : u ≤ N) (t : ℝ) :
    ‖atomError hN χ a b c t l u‖ ≤
      (u-l+1) * (Real.log N * 10^10) + (u-l)*sliceCap :=
  (norm_sub_le ..).trans (add_le_add (atomRange_bound hN χ hj hl hu huN t)
    (atomModel_bound χ (mem_Icc.mp hj).2 hu N t))

end BilateralAnchor.Cost
