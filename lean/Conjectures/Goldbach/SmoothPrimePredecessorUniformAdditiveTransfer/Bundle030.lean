import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle013
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle014
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle029

section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

theorem long_energy {N Z : ℕ} {β : ℕ → ℂ} {D : ℝ}
    (hβ : ∀ n ∈ longSet N Z, ‖β n‖ ≤ D) :
    ∑ n ∈ longSet N Z, ‖β n‖^2 ≤ (N:ℝ) * D^2 := by
  calc
    _ ≤ ∑ _n ∈ longSet N Z, D^2 := sum_le_sum fun n hn =>
          pow_le_pow_left₀ (norm_nonneg _) (hβ n hn) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (longSet_card N Z)) (sq_nonneg _)

theorem residual_point {C B L : ℝ} {x r : ℂ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 2 ≤ L)
    (hx : ‖x‖ ≤ L^C) (hr : ‖x-r‖ ≤ (L^C)^2*L^B) :
    ‖r‖ ≤ L^(2*C+B+1) := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have he : (L^C)^2*L^B = L^(2*C+B) := by
    rw [pow_sq_real hp,← Real.rpow_add hp,two_mul]
  have hR := hr.trans_eq he
  have hX := hx.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith : C ≤ 2*C+B))
  calc
    ‖r‖ = ‖x-(x-r)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ L^(2*C+B)+L^(2*C+B) := add_le_add hX hR
    _ ≤ L^(2*C+B+1) := by
      rw [Real.rpow_add hp (2*C+B) 1,Real.rpow_one,← mul_two]
      exact mul_le_mul_of_nonneg_left hL (by positivity)

variable {ι : Type*}





set_option maxHeartbeats 2000000 in
theorem eventual_p1_marked {δ C G P B : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hJ : 2 ≤ δ*((J+1:ℕ):ℝ))
    (hC : 0 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ (N Z R : ℕ) (L : ℝ) (β : ℕ → ℂ),
      0 < N → N ≤ Y → (∀ n ∈ longSet N Z, ‖β n‖ ≤ (log Y)^C) →
      ∃ r : ℕ → ℂ,
        (∀ n ∉ longSet N Z, r n = 0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ) * ((log Y)^C)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(2*C+B+1)) ∧
        (∀ (W : ℕ → ℂ) (H : ℝ), 0 ≤ H →
          (∀ i : Index R L, ‖∑ n ∈ longSet N Z, W n * packet i n‖ ≤ H) →
          ‖(∑ n ∈ longSet N Z, W n * β n) - ∑ n ∈ longSet N Z, W n * r n‖
            ≤ ((log Y)^C)^2 * (log Y)^B * H) ∧
        ∀ {M d b K : ℕ} {B₀ : ℝ} (a : ℝ) (S : Finset ι) (m : ι → ℕ)
          (s : ι → Finset ℕ) (v : ι → ℕ → ℂ) (c : ℕ → ℂ),
          (Y:ℝ)^δ ≤ M → M ≤ Y → 0<d → d≤R → b<d →
          (K:ℝ) ≤ (Y:ℝ)^2 → (K:ℝ)/((M*N:ℕ):ℝ) ≤ (log Y)^G →
          (∀ t ∈ Set.Icc a (a+K), |t| ≤ L) →
          (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C) →
          0<B₀ → (∀ i ∈ S, 0 < m i) →
          (∀ i ∈ S, ∀ p ∈ s i, Nat.Prime p) →
          (∀ i ∈ S, ∀ p ∈ s i, (m i:ℝ)*p ≤ 4*B₀) →
          (∀ i ∈ S, ∀ p ∈ s i, (log Y)^((1:ℝ)/10)/2 ≤ log p) →
          (∀ i ∈ S, ∀ p ∈ s i, log p ≤ (log Y)^((1:ℝ)/5)) →
          (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
          (∫ u in a..(a+K), ‖markedPoly S m s v u *
            poly (Ioc (M/2) M) c u * poly (longClass N Z d b) r u‖^2) ≤
            (4*B₀*(∑ i ∈ S, (m i:ℝ)⁻¹))^2 * (((M*N:ℕ):ℝ)^2 * (log Y)^(-P)) := by
  have hB' : 0 ≤ B := by unfold corrCost at hB; linarith
  have hD : 0 ≤ 2*C+B+1 := by positivity
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2,
    eventual_c8_saving hδ hJ hC hD hG hP hB]
    with Y hL hsave N Z R L β hn hny hβ
  change 2 ≤ log Y at hL
  have hlog : 0 < log Y := by linarith
  obtain ⟨r,hs,he,hpt,hzero,hret⟩ := split_actual_long N Z R L β hn
    (by positivity : 0 < (log Y)^B) (long_energy hβ)
  have hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(2*C+B+1) :=
    fun n hn' => residual_point hC hB' hL (hβ n hn') (hpt n hn')
  refine ⟨r,hs,he,hr,hret,?_⟩
  intro M d b K B₀ a S m s v c hm hmy hd hR hb hk hK hL' hc hB₀ hmi hp hbox hlo hhi hv
  have hab : a ≤ a+K := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hf : Continuous (poly (Ioc (M/2) M) c) := by unfold poly wave; fun_prop
  have hg : Continuous (poly (longClass N Z d b) r) := by unfold poly wave; fun_prop
  apply marked_transfer S m s v _ _ a (a+K) hab hB₀ (by positivity) hmi hp hbox hf hg
  intro i hi hs'
  have hmem := (s i).max'_mem hs'
  have hq : 0 < peak (s i) := by
    rw [peak_def hs']
    exact_mod_cast (hp i hi _ hmem).pos
  have hu : ∀ p ∈ s i, (p:ℝ)<2*peak (s i) := by
    intro p hp'
    have hple : (p:ℝ) ≤ peak (s i) := by
      rw [peak_def hs']
      exact_mod_cast (s i).le_max' p hp'
    linarith
  have hq₁ : (log Y)^((1:ℝ)/10)/2 ≤ log (peak (s i)) := by
    rw [peak_def hs']
    exact hlo i hi _ hmem
  have hq₂ : log (peak (s i)) ≤ (log Y)^((1:ℝ)/5) := by
    rw [peak_def hs']
    exact hhi i hi _ hmem
  simpa only [add_zero] using hsave a 0 (s i) (v i) c r hm hmy hn hny hd hR hb
    (hp i hi) hq hu hq₁ hq₂ (hv i hi) hk hK hL' hc hr hzero


end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin L5Coeff
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def angle (J i : ℕ) : ℝ := 2*π*(i:ℝ)/J - π

def dirSum (J : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range J, wave x k

def weight (J : ℕ) (z : ℝ) (i : ℕ) : ℝ := ‖dirSum J (angle J i - z)‖^2 / (J:ℝ)^2

theorem weight_nn (J : ℕ) (z : ℝ) (i : ℕ) : 0 ≤ weight J z i := by
  unfold weight; positivity

theorem wave_add (x y t : ℝ) : wave (x+y) t = wave x t * wave y t := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_tadd (x y t : ℝ) : wave x (y+t) = wave x y * wave x t := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_negative (x y : ℝ) : wave x (-y) = conj (wave x y) := by
  have he := wave_time x 0 y
  simpa [wave] using he.symm

theorem sum_cyclic {A : Type*} [AddCommMonoid A] {J : ℕ} [NeZero J] (f : ℕ → A) :
    (∑ i ∈ range J, f i) = ∑ i : ZMod J, f i.val := by
  refine sum_bij (fun i _ => (i : ZMod J)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
  · intro j _
    exact ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro i hi
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem angle_char {J : ℕ} [NeZero J] (i k : ZMod J) :
    wave (angle J i.val) k.val = wave (-π) k.val * ZMod.stdAddChar (i*k) := by
  have he : ZMod.stdAddChar (i*k) = wave (2*π*(i.val:ℝ)/J) k.val := by
    have hic : ((((i.val:ℤ)*(k.val:ℤ)):ℤ):ZMod J) = i*k := by simp
    rw [← hic, ZMod.stdAddChar_coe]
    unfold wave
    push_cast
    congr 1
    ring
  rw [angle,sub_eq_add_neg,wave_add,he,mul_comm]

theorem angle_parseval {J : ℕ} (hJ : 0 < J) (c : ℕ → ℂ) :
    (∑ i ∈ range J, ‖∑ k ∈ range J, c k * wave (angle J i) k‖^2) =
      (J:ℝ) * ∑ k ∈ range J, ‖c k‖^2 := by
  let _ : NeZero J := ⟨hJ.ne'⟩
  let a : ZMod J → ℂ := fun k => c k.val * wave (-π) k.val
  rw [sum_cyclic, sum_cyclic (fun k => ‖c k‖^2)]
  refine Eq.trans ?_ ((cyclic_parseval a).trans ?_)
  · apply sum_congr rfl
    intro i _
    rw [sum_cyclic,cyclicTransform]
    suffices he : (∑ k : ZMod J, c k.val * wave (angle J i.val) k.val) =
        ∑ k : ZMod J, a k * ZMod.stdAddChar (i*k) by rw [he]
    exact sum_congr rfl fun k _ => by rw [angle_char,← mul_assoc]
  · simp only [a,norm_mul,wave_norm,mul_one]

theorem weight_mass {J : ℕ} (hJ : 0 < J) (z : ℝ) :
    (∑ i ∈ range J, weight J z i) = 1 := by
  have hh : 0 < (J:ℝ) := by exact_mod_cast hJ
  have he (i : ℕ) : dirSum J (angle J i-z) =
      ∑ k ∈ range J, wave (-z) k * wave (angle J i) k := by
    unfold dirSum
    exact sum_congr rfl fun k _ => by rw [sub_eq_add_neg,wave_add,mul_comm]
  simp only [weight,he,← sum_div,angle_parseval hJ (fun k => wave (-z) k),wave_norm,
    one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [sq,div_self (by positivity)]

theorem angle_bound {J i : ℕ} (hJ : 0 < J) (hi : i ∈ range J) : |angle J i| ≤ π := by
  have ht : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hu : (i:ℝ) ≤ J := by exact_mod_cast (mem_range.mp hi).le
  rw [angle,abs_le]
  constructor
  · linarith [show 0 ≤ 2*π*(i:ℝ)/J by positivity]
  · have h : 2*π*(i:ℝ)/J ≤ 2*π := (div_le_iff₀ ht).mpr (by gcongr)
    linarith

theorem angle_gap {J i j : ℕ} (hJ : 0 < J) (hij : i ≠ j) :
    1/|angle J i-angle J j| ≤ (J:ℝ)*gap i j := by
  have ht : 0 < (J:ℝ) := by exact_mod_cast hJ
  suffices hh : ∀ i j : ℕ, i < j → 1/|angle J i-angle J j| ≤ (J:ℝ)*gap i j by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hh i j h
    · rw [abs_sub_comm,gap_symm]
      exact hh j i h
  intro a b hab
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have he : angle J b-angle J a=2*π*((b:ℝ)-a)/J := by unfold angle; ring
  rw [abs_sub_comm,he,abs_of_pos (by positivity : 0 < 2*π*((b:ℝ)-a)/J),
    gap,Nat.sub_eq_zero_of_le hab.le,Nat.cast_zero,div_zero,zero_add,Nat.cast_sub hab.le]
  have hd : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  calc
    _ ≤ 1/(((b:ℝ)-a)/J) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hd) ht.le
    _ = _ := by field_simp


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin
open scoped BigOperators ComplexConjugate Classical
noncomputable section

theorem chord {x : ℝ} (hx : |x| ≤ π+2) : |x| ≤ 12 * ‖Complex.exp (Complex.I*x)-1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hu : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have htr : |x/2| = |x|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases hd : |x/2| ≤ π/2
  · have hh := (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
      (Real.mul_abs_le_abs_sin hd)
    linarith [abs_nonneg x]
  · have hy : 1/2 ≤ π-|x/2| := by linarith [Real.pi_gt_three]
    have hz : |π-(|x/2|)| ≤ π/2 := by rw [abs_of_nonneg (by linarith : 0 ≤ π-|x/2|)];linarith
    have hh := (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
      (Real.mul_abs_le_abs_sin hz)
    rw [abs_of_nonneg (by linarith : 0 ≤ π-|x/2|), Real.sin_pi_sub] at hh
    have hs : |sin (|x/2|)| = |sin (x/2)| := by
      rcases le_total 0 (x/2) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,sin_neg,abs_neg]
    rw [hs] at hh
    linarith [Real.pi_lt_four]

theorem dir_norm (J : ℕ) (x : ℝ) : ‖dirSum J x‖ ≤ (J:ℝ) := by
  unfold dirSum
  exact (norm_sum_le _ _).trans_eq (by simp [wave_norm])

theorem dir_dist (J : ℕ) {x : ℝ} (hx : |x| ≤ π+2) : ‖dirSum J x‖ * |x| ≤ 24 := by
  have e (k : ℕ) : wave x k = Complex.exp (Complex.I*x) ^ k := by
    rw [← Complex.exp_nat_mul,wave]
    push_cast
    rw [mul_comm]
  have h : ‖dirSum J x‖ * ‖Complex.exp (Complex.I*x)-1‖ ≤ 2 := by
    rw [← norm_mul,dirSum]
    simp_rw [e]
    rw [geom_sum_mul,← e]
    exact (norm_sub_le _ _).trans_eq (by rw [wave_norm,norm_one]; norm_num)
  linarith [mul_le_mul_of_nonneg_left (chord hx) (norm_nonneg (dirSum J x))]

def eps (J : ℕ) : ℝ := 24/(J:ℝ) + (1152/(J:ℝ))*(2*(1+log J))

theorem eps_nonneg (J : ℕ) : 0 ≤ eps J := by
  have := Real.log_natCast_nonneg J
  unfold eps; positivity

theorem first_moment {J : ℕ} (hJ : 0 < J) {z : ℝ} (hz : |z| ≤ 2) :
    (∑ i ∈ range J, weight J z i * |angle J i-z|) ≤ eps J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range J) (fun i => |angle J i-z|)
    (nonempty_range_iff.mpr hJ.ne')
  have hdist (k : ℕ) (hk : k ∈ range J) :
      ‖dirSum J (angle J k-z)‖ * |angle J k-z| ≤ 24 :=
    dir_dist J ((abs_sub _ _).trans (add_le_add (angle_bound hJ hk) hz))
  have hp (k : ℕ) (hk : k ∈ range J) : weight J z k * |angle J k-z| ≤
      (if k=i then 24/(J:ℝ) else 0) + (1152/(J:ℝ))*gap i k := by
    let D := ‖dirSum J (angle J k-z)‖
    let a := |angle J k-z|
    have hd : 0 ≤ D := norm_nonneg _
    have ha : 0 ≤ a := abs_nonneg _
    have hda : D*a ≤ 24 := hdist k hk
    change D^2/(J:ℝ)^2*a ≤ _
    by_cases he : k=i
    · rw [ite_eq_left he]
      refine le_add_of_le_of_nonneg ?_ (by unfold gap; positivity)
      calc
        _ = D*(D*a)/(J:ℝ)^2 := by ring
        _ ≤ (J:ℝ)*24/(J:ℝ)^2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul (dir_norm J _) hda (by positivity) hj.le)
            (sq_nonneg _)
        _ = 24/(J:ℝ) := by field_simp
    rw [ite_eq_right he,zero_add]
    let b := |angle J i-angle J k|
    have hb : 0 < b := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun heq => he ?_)
      unfold angle at heq
      have heq' := (div_left_inj₀ hj.ne').mp (sub_left_inj.mp heq)
      exact_mod_cast (mul_left_cancel₀ (by positivity : 2*π ≠ 0) heq').symm
    have hba : b ≤ 2*a := by
      have h := abs_sub_le (angle J i) z (angle J k)
      rw [abs_sub_comm z] at h
      unfold b a
      linarith [hmin k hk]
    have heq : D^2*a*b ≤ 1152 := by
      calc
        _ ≤ D^2*a*(2*a) := mul_le_mul_of_nonneg_left hba (by positivity)
        _ = 2*(D*a)^2 := by ring
        _ ≤ 2*(24:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hda _) (by norm_num)
        _ = 1152 := by norm_num
    calc
      _ = (D^2*a*b)/(J:ℝ)^2*(1/b) := by field_simp
      _ ≤ 1152/(J:ℝ)^2*((J:ℝ)*gap i k) :=
        mul_le_mul (div_le_div_of_nonneg_right heq (sq_nonneg _)) (angle_gap hJ (Ne.symm he))
          (by positivity) (by positivity)
      _ = _ := by field_simp
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi,← mul_sum,eps]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (gap_sum (fun _ hk => (mem_range.mp hk).le) (mem_range.mp hi).le) (by positivity))

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def spec (S : Finset ℕ) (z : ℕ → ℝ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S, c n * wave (z n) t

def spread (J : ℕ) (S : Finset ℕ) (z : ℕ → ℝ) (c : ℕ → ℂ) (h : ℝ) (i : ℕ) :=
  ∑ n ∈ S, c n * wave (z n) h * (weight J (z n) i : ℂ)

theorem norm_sq_coe (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*conj x := by
  rw [← Complex.normSq_eq_norm_sq,Complex.mul_conj]

theorem shift_wave (x z h k l : ℝ) :
    wave z h * (conj (wave (x-z) l) * wave (x-z) k) =
      conj (wave x l) * (wave z (h+l-k) * wave x k) := by
  rw [mul_comm (conj (wave (x-z) l)),wave_time,← wave_sub,
    ← wave_time x k l, ← wave_negative z (k-l)]
  rw [← show h + -(k-l) = h+l-k by ring, wave_tadd]
  ring

theorem spread_expansion {J : ℕ} (hJ : 0 < J) (S : Finset ℕ) (z : ℕ → ℝ)
    (c : ℕ → ℂ) (h : ℝ) (i : ℕ) :
    (J:ℂ)^2 * spread J S z c h i =
      ∑ l ∈ range J, conj (wave (angle J i) l) *
        ∑ k ∈ range J, spec S z c (h+l-k) * wave (angle J i) k := by
  have hJc : (J:ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  unfold spread spec
  simp only [mul_sum,sum_mul]
  conv_rhs => enter [2,l]; rw [sum_comm]
  rw [sum_comm (s:=range J) (t:=S)]
  apply sum_congr rfl
  intro n _
  have hw : (weight J (z n) i:ℂ) = conj (dirSum J (angle J i-z n)) *
      dirSum J (angle J i-z n) / (J:ℂ)^2 := by
    rw [weight,Complex.ofReal_div,norm_sq_coe,Complex.ofReal_pow,
       Complex.ofReal_natCast,mul_comm]
  rw [hw, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hJc)]
  unfold dirSum
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  have he := shift_wave (angle J i) (z n) h k l
  linear_combination (c n) * he

theorem sum_cs (J : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ range J, f i‖^2 ≤ (J:ℝ) * ∑ i ∈ range J, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1:ℝ)) (fun i => ‖f i‖)

def gridMass (J : ℕ) (f : ℝ → ℂ) (h : ℝ) : ℝ :=
  ∑ r ∈ range (2*J), ‖f ((r:ℝ)+(-(J:ℝ)+h))‖^2

theorem grid_upper {J k : ℕ} (hk : k ∈ range J) (f : ℝ → ℂ) (h : ℝ) :
    (∑ l ∈ range J, ‖f (h+l-k)‖^2) ≤ gridMass J f h := by
  have hk' := mem_range.mp hk
  let ι : ℕ → ℕ := fun l => J-k+l
  let g : ℕ → ℝ := fun r => ‖f ((r:ℝ)+(-(J:ℝ)+h))‖^2
  have hm : (range J).image ι ⊆ range (2*J) := by
    intro r hr
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
    rw [mem_range] at hl ⊢
    unfold ι
    omega
  have hinj : Set.InjOn ι (range J) := by
    intro x _ y _ heq
    exact Nat.add_left_cancel heq
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) hm (fun _ _ _ => sq_nonneg _))
  rw [sum_image hinj]
  apply sum_le_sum
  intro l _
  have heq : ((ι l:ℕ):ℝ)+(-(J:ℝ)+h) = h+l-k := by
    unfold ι
    rw [Nat.cast_add,Nat.cast_sub hk'.le]
    ring
  exact le_of_eq (by unfold g; rw [heq])

set_option maxHeartbeats 1000000 in
theorem sampled_energy {J : ℕ} (hJ : 0 < J) (S : Finset ℕ) (z : ℕ → ℝ) (c : ℕ → ℂ)
    (h : ℝ) :
    (∑ i ∈ range J, ‖spread J S z c h i‖^2) ≤ gridMass J (spec S z c) h / J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  let f := spec S z c
  let inner : ℕ → ℕ → ℂ := fun i l =>
    ∑ k ∈ range J, f (h+l-k) * wave (angle J i) k
  have hbound (i : ℕ) : ((J:ℝ)^2)^2 * ‖spread J S z c h i‖^2 ≤
      (J:ℝ) * ∑ l ∈ range J, ‖inner i l‖^2 := by
    rw [← mul_pow,← Complex.norm_natCast J,← norm_pow,← norm_mul,
      spread_expansion hJ]
    simpa only [norm_mul,RCLike.norm_conj,wave_norm,one_mul,Complex.norm_natCast]
      using sum_cs J (fun l => conj (wave (angle J i) l) * inner i l)
  have hpar (l : ℕ) : (∑ i ∈ range J, ‖inner i l‖^2) =
      (J:ℝ) * ∑ k ∈ range J, ‖f (h+l-k)‖^2 :=
    angle_parseval hJ (fun k => f (h+l-k))
  apply le_of_mul_le_mul_left _ (show 0 < ((J:ℝ)^2)^2 by positivity)
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => hbound i)).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [hpar]
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (J:ℝ) * ((J:ℝ) * ∑ _k ∈ range J, gridMass J f h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ hk => grid_upper hk f h) hj.le) hj.le
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; unfold f; field_simp


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def pair (S : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :=
  ∑ j ∈ S, ∑ k ∈ S, a j * conj (b k) * K j k

def energy (S : Finset ℕ) (a b : ℕ → ℂ) :=
  (∑ j ∈ S, ‖a j‖^2) + ∑ j ∈ S, ‖b j‖^2

def rowCost (N : ℕ) (D E : ℝ) := D + E*(2*(1+log N))

theorem rowCost_nonneg (N : ℕ) {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) :
    0 ≤ rowCost N D E := by
  have := Real.log_natCast_nonneg N
  unfold rowCost; positivity

theorem mixed_schur {S : Finset ℕ} {N : ℕ} (hs : ∀ k ∈ S, k ≤ N)
    (a b : ℕ → ℂ) (R : ℕ → ℕ → ℂ) {D E : ℝ} (he : 0 ≤ E)
    (hr : ∀ j ∈ S, ∀ k ∈ S, ‖R j k‖ ≤ major D E 0 j k) :
    ‖pair S a b R‖ ≤ rowCost N D E * energy S a b := by
  let m := major D E 0
  have hm : ∀ j k, m j k = m k j := by
    intro j k
    unfold m major
    rw [gap_symm j k]
    simp [eq_comm]
  have hrow (c : ℕ → ℂ) : ∑ j ∈ S, ∑ k ∈ S, ‖c j‖^2*m j k ≤
      rowCost N D E * ∑ j ∈ S, ‖c j‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum,mul_comm (rowCost N D E)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [m,major,add_zero,sum_add_distrib,sum_ite_eq,hj,ite_true,← mul_sum,rowCost]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_sum hs (hs j hj)) he)
  have hcol : ∑ j ∈ S, ∑ k ∈ S, ‖b k‖^2*m j k ≤
      rowCost N D E * ∑ j ∈ S, ‖b j‖^2 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      congrArg (fun x => ‖b j‖^2*x) (hm k j))) (hrow b)
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ‖a j * conj (b k) * R j k‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (‖a j‖^2*m j k + ‖b k‖^2*m j k) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      have hx : 0 ≤ m j k := (norm_nonneg _).trans (hr j hj k hk)
      refine le_trans (mul_le_mul_of_nonneg_left (hr j hj k hk) (by positivity)) ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hx
      nlinarith [sq_nonneg (‖a j‖-‖b k‖),mul_nonneg (norm_nonneg (a j)) (norm_nonneg (b k))]
    _ ≤ _ := by
      simp only [sum_add_distrib,energy,mul_add]
      exact add_le_add (hrow a) hcol

def mapped (f : ℕ → ℝ) (K : ℝ → ℝ → ℂ) (j k : ℕ) := K (f j) (f k)

def average (J : ℕ) (K : ℝ → ℝ → ℂ) (z w : ℝ) :=
  ∑ i ∈ range J, ∑ j ∈ range J, ((weight J z i * weight J w j:ℝ):ℂ) *
    K (angle J i) (angle J j)

theorem averaged_error {J : ℕ} (hJ : 0 < J) {K : ℝ → ℝ → ℂ}
    {z w T : ℝ} (hz : |z| ≤ 2) (hw : |w| ≤ 2) (ht : 0 ≤ T)
    (he : ∀ x y : ℝ, |x| ≤ π → |y| ≤ π →
      ‖K z w - K x y‖ ≤ T*(|x-z|+|y-w|)) :
    ‖K z w - average J K z w‖ ≤ T*(eps J + eps J) := by
  have hsum : (∑ i ∈ range J, ∑ j ∈ range J,
      ((weight J z i * weight J w j:ℝ):ℂ) * K z w) = K z w := by
    simp only [← sum_mul,← Complex.ofReal_sum,← mul_sum,weight_mass hJ,mul_one,
      Complex.ofReal_one,one_mul]
  have heq : K z w - average J K z w = ∑ i ∈ range J, ∑ j ∈ range J,
      ((weight J z i * weight J w j:ℝ):ℂ) * (K z w - K (angle J i) (angle J j)) := by
    simp only [mul_sub,sum_sub_distrib,hsum,average]
  rw [heq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ range J, ∑ j ∈ range J, T*
        (weight J z i*|angle J i-z| *weight J w j+weight J z i*(weight J w j*|angle J j-w|)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hn := mul_nonneg (weight_nn J z i) (weight_nn J w j)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
      exact (mul_le_mul_of_nonneg_left
        (he _ _ (angle_bound hJ hi) (angle_bound hJ hj)) hn).trans_eq (by ring)
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib,weight_mass hJ,mul_one,← sum_mul,one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (first_moment hJ hz) (first_moment hJ hw)) ht

theorem pair_average (J : ℕ) (S : Finset ℕ) (z : ℕ → ℝ) (c d : ℕ → ℂ)
    (h : ℝ) (K : ℝ → ℝ → ℂ) :
    pair S (fun n => c n * wave (z n) h) (fun n => d n * wave (z n) h)
      (mapped z (average J K)) =
    pair (range J) (spread J S z c h) (spread J S z d h) (mapped (angle J) K) := by
  unfold pair spread mapped average
  simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,mul_sum,sum_mul]
  conv_lhs => enter [2,n]; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => enter [2,i,2,n]; rw [sum_comm]
  conv_lhs => enter [2,i]; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring



end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin
open scoped BigOperators ComplexConjugate Classical
noncomputable section

structure Localized (K : ℝ → ℝ → ℂ) (X A R H : ℝ) : Prop where
  hX : 0 < X
  hA : 0 ≤ A
  hR : 0 ≤ R
  hH : 0 ≤ H
  amp : ∀ z w, |z| ≤ π → |w| ≤ π → ‖K z w‖ ≤ A
  supp : ∀ z w, |z| ≤ π → |w| ≤ π → K z w ≠ 0 → X*|z-w| ≤ R
  lip : ∀ z w x y, |z| ≤ π → |w| ≤ π → |x| ≤ π → |y| ≤ π →
     ‖K z w - K x y‖ ≤ H*X*(|x-z|+|y-w|)

def off (A R H : ℝ) := 4*A + 2*H*R

variable {K : ℝ → ℝ → ℂ} {X A R H : ℝ} {J N : ℕ}

theorem off_nn (h : Localized K X A R H) : 0 ≤ off A R H :=
  (add_nonneg) (mul_nonneg (by norm_num) h.hA) (mul_nonneg (mul_nonneg (by norm_num) h.hH) h.hR)

theorem off_delta (h : Localized K X A R H)
    {z w x y : ℝ} (hz : |z| ≤ π) (hw : |w| ≤ π) (hx : |x| ≤ π) (hy : |y| ≤ π) :
    ‖K z w-K x y‖ * |z-w| ≤ off A R H * (|x-z|+|y-w|) := by
  let d := |x-z|+|y-w|
  have hd : 0 ≤ d := by unfold d; positivity
  have ha := h.hA
  have hr := h.hR
  have hh := h.hH
  have hX := h.hX
  by_cases hnear : |z-w| ≤ 2*d
  · have he : ‖K z w-K x y‖ ≤ 2*A :=
      (norm_sub_le _ _).trans ((add_le_add (h.amp _ _ hz hw) (h.amp _ _ hx hy)).trans_eq
        (two_mul A).symm)
    refine (mul_le_mul he hnear (abs_nonneg _) (by positivity)).trans ?_
    change 2*A*(2*d) ≤ off A R H * d
    unfold off
    nlinarith only [show 0 ≤ 2*H*R*d by positivity]
  by_cases hb : K z w = 0 ∧ K x y = 0
  · rw [hb.1,hb.2,sub_zero,norm_zero,zero_mul]
    exact mul_nonneg (off_nn h) hd
  have hs : X*|z-w| ≤ 2*R := by
    by_cases ht : K z w = 0
    · have hu : K x y ≠ 0 := fun he => hb ⟨ht,he⟩
      have hv : |z-w| ≤ 2*|x-y| := by
        have h1 := abs_sub_le z x w
        rw [abs_sub_comm z x] at h1
        unfold d at hnear
        linarith [abs_sub_le x y w]
      linarith [mul_le_mul_of_nonneg_left hv hX.le, h.supp _ _ hx hy hu]
    · linarith [h.supp _ _ hz hw ht]
  refine (mul_le_mul_of_nonneg_right (h.lip _ _ _ _ hz hw hx hy) (abs_nonneg _)).trans ?_
  change H*X*d*|z-w| ≤ off A R H*d
  unfold off
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ H*d by positivity),
    show 0 ≤ 4*A*d by positivity]

def gridCost (J : ℕ) (X A R : ℝ) := rowCost J A (A*R/X*J)

theorem grid_nonneg (h : Localized K X A R H) (J : ℕ) : 0 ≤ gridCost J X A R :=
  rowCost_nonneg _ h.hA (mul_nonneg (div_nonneg (mul_nonneg h.hA h.hR) h.hX.le)
    (Nat.cast_nonneg J))

theorem grid_major (h : Localized K X A R H) (hJ : 0 < J)
    (i : ℕ) (hi : i ∈ range J) (j : ℕ) (hj : j ∈ range J) :
    ‖mapped (angle J) K i j‖ ≤ major A (A*R/X*J) 0 i j := by
  have hX := h.hX
  have hA := h.hA
  have hR := h.hR
  have hb : 0 ≤ A*R/X*J*gap i j := by unfold gap; positivity
  unfold mapped major
  by_cases he : i=j
  · rw [ite_eq_left he,add_zero]
    exact (h.amp _ _ (angle_bound hJ hi) (angle_bound hJ hj)).trans (le_add_of_nonneg_right hb)
  rw [ite_eq_right he,zero_add,add_zero]
  by_cases hz : K (angle J i) (angle J j) = 0
  · rw [hz,norm_zero]
    exact hb
  have hs := h.supp _ _ (angle_bound hJ hi) (angle_bound hJ hj) hz
  have hd : 0 < |angle J i-angle J j| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => he ?_)
    unfold angle at heq
    have heq' := (div_left_inj₀ (show (J:ℝ) ≠ 0 by positivity)).mp (sub_left_inj.mp heq)
    exact_mod_cast mul_left_cancel₀ (by positivity : 2*π ≠ 0) heq'
  calc
    _ ≤ A*R/X*(1/|angle J i-angle J j|) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hd,le_div_iff₀ hX]
      exact (mul_le_mul (h.amp _ _ (angle_bound hJ hi) (angle_bound hJ hj)) hs
        (by positivity) hA).trans' (le_of_eq (by ring))
    _ ≤ _ := by
      rw [mul_assoc (A*R/X) (J:ℝ)]
      exact mul_le_mul_of_nonneg_left (angle_gap hJ he) (by positivity)

def coord (q : ℝ) (n : ℕ) := log n-q

def errorCost (N J : ℕ) (X A R H : ℝ) :=
  rowCost N (H*X*(eps J + eps J)) (off A R H*N*(eps J + eps J))

theorem error_nonneg (h : Localized K X A R H) (N J : ℕ) : 0 ≤ errorCost N J X A R H := by
  have he := eps_nonneg J
  exact rowCost_nonneg _ (mul_nonneg (mul_nonneg h.hH h.hX.le) (add_nonneg he he))
    (mul_nonneg (mul_nonneg (off_nn h) (Nat.cast_nonneg N)) (add_nonneg he he))

theorem off_gap {j k : ℕ} (hj : j ∈ Icc 1 N) (hk : k ∈ Icc 1 N) (hne : j ≠ k) (q : ℝ) :
    0 < |coord q j-coord q k| ∧ 1/|coord q j-coord q k| ≤ (N:ℝ)*gap j k := by
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj1
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk1
  rw [coord,coord,sub_sub_sub_cancel_right]
  constructor
  · refine abs_pos.mpr (sub_ne_zero.mpr fun he => hne ?_)
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr ht) he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← mul_div_assoc,mul_one,← mul_assoc]
  rcases lt_or_gt_of_ne hne with h|h
  · exact log_gap hj1 h hk2
  · rw [abs_sub_comm,gap_symm]
    exact log_gap hk1 h hj2

theorem error_major (h : Localized K X A R H) (hJ : 0 < J)
    {j k : ℕ} (hj : j ∈ Icc 1 N) (hk : k ∈ Icc 1 N)
    {q : ℝ} (hz : |coord q j| ≤ 2) (hw : |coord q k| ≤ 2) :
    ‖mapped (coord q) K j k - mapped (coord q) (average J K) j k‖ ≤
      major (H*X*(eps J + eps J)) (off A R H*N*(eps J + eps J)) 0 j k := by
  have hp : (2:ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hr := off_nn h
  have he := eps_nonneg J
  unfold mapped major
  by_cases hne : j=k
  · rw [ite_eq_left hne, add_zero]
    refine (averaged_error hJ hz hw (mul_nonneg h.hH h.hX.le)
      (h.lip _ _ · · (hz.trans hp) (hw.trans hp))).trans ?_
    exact le_add_of_nonneg_right (by unfold gap; positivity)
  rw [ite_eq_right hne,zero_add,add_zero]
  obtain ⟨hd,hg⟩ := off_gap hj hk hne q
  have hdiff (x y : ℝ) (hx : |x| ≤ π) (hy : |y| ≤ π) :
      ‖K (coord q j) (coord q k)-K x y‖ ≤
        (off A R H/|coord q j-coord q k|)*(|x-coord q j|+|y-coord q k|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    exact off_delta h (hz.trans hp) (hw.trans hp) hx hy
  refine (averaged_error hJ hz hw (by positivity) hdiff).trans ?_
  calc
    _ = off A R H*(eps J+eps J)*(1/|coord q j-coord q k|) := by ring
    _ ≤ off A R H*(eps J+eps J)*((N:ℝ)*gap j k) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {J N : ℕ} {X A R H q : ℝ} {K : ℝ → ℝ → ℂ} {S : Finset ℕ}

def adjust (K : ℝ → ℝ → ℂ) (t : ℝ) (z w : ℝ) := K z w * conj (wave (z-w) t)

def shifted (z : ℕ → ℝ) (a : ℕ → ℂ) (t : ℝ) (i : ℕ) := a i*wave (z i) t

theorem shift_pair (S : Finset ℕ) (z : ℕ → ℝ) (K : ℝ → ℝ → ℂ) (a b : ℕ → ℂ) (t : ℝ) :
    pair S a b (mapped z K) = pair S (shifted z a t) (shifted z b t)
      (mapped z (adjust K t)) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold shifted mapped adjust
  have he : wave (z i-z j) t * conj (wave (z i-z j) t) = 1 := by
    rw [← norm_sq_coe,wave_norm]
    norm_num
  rw [map_mul]
  calc
    _ = a i*conj (b j)*K (z i) (z j) * (wave (z i-z j) t * conj (wave (z i-z j) t)) := by rw [he,mul_one]
    _ = _ := by nth_rw 1 [← wave_sub (z i) (z j) t]; ring

theorem summand_difference (S : Finset ℕ) (a b : ℕ → ℂ) (R Q : ℕ → ℕ → ℂ) :
    pair S a b R - pair S a b Q = pair S a b (fun j k => R j k-Q j k) := by
  simp only [pair,mul_sub,sum_sub_distrib]

theorem shift_energy (S : Finset ℕ) (z : ℕ → ℝ) (a b : ℕ → ℂ) (t : ℝ) :
    energy S (shifted z a t) (shifted z b t) = energy S a b := by
  simp only [energy,shifted,norm_mul,wave_norm,mul_one]

theorem spec_energy (S : Finset ℕ) (q : ℝ) (a : ℕ → ℂ) (t : ℝ) :
    ‖spec S (coord q) a t‖ = ‖poly S a t‖ := by
  have he : spec S (coord q) a t = poly S a t * conj (wave q t) := by
    unfold spec coord poly
    simp only [← wave_sub,sum_mul,mul_assoc]
  rw [he,norm_mul,RCLike.norm_conj,wave_norm,mul_one]

theorem grid_bound (hJ : 0 < J) (h : Localized K X A R H)
    (S : Finset ℕ) (q : ℝ) (a b : ℕ → ℂ) (t : ℝ) :
    ‖pair (range J) (spread J S (coord q) a t) (spread J S (coord q) b t)
      (mapped (angle J) K)‖ ≤ gridCost J X A R/J *
        (gridMass J (poly S a) t+gridMass J (poly S b) t) := by
  have hA := h.hA
  have hR := h.hR
  have hX := h.hX
  have hu (c : ℕ → ℂ) : (∑ i ∈ range J, ‖spread J S (coord q) c t i‖^2) ≤
      gridMass J (poly S c) t / J := by
    simpa only [gridMass,spec_energy] using sampled_energy hJ S (coord q) c t
  refine (mixed_schur (fun _ hi => (mem_range.mp hi).le) _ _ _
    (by positivity) (grid_major h hJ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hu a) (hu b)) (grid_nonneg h J)).trans_eq ?_
  ring

theorem error_bound (hJ : 0 < J) (h : Localized K X A R H)
    (hs : S ⊆ Icc 1 N) (hz : ∀ n ∈ S, |coord q n| ≤ 2) (a b : ℕ → ℂ) :
    ‖pair S a b (mapped (coord q) K) - pair S a b (mapped (coord q) (average J K))‖ ≤
      errorCost N J X A R H * energy S a b := by
  rw [summand_difference]
  have hg := off_nn h
  have he := eps_nonneg J
  exact mixed_schur (fun _ hn => (mem_Icc.mp (hs hn)).2) a b _ (by positivity)
    (fun _ hj _ hk => error_major h hJ (hs hj) (hs hk) (hz _ hj) (hz _ hk))

theorem triangle {x y : ℂ} {a b : ℝ} (h : ‖x-y‖ ≤ b) (g : ‖y‖ ≤ a) :
    ‖x‖ ≤ a+b := by
  have e : x = y + (x-y) := by ring
  exact (congrArg norm e).le.trans ((norm_add_le _ _).trans (add_le_add g h))

set_option maxHeartbeats 600000 in
theorem fixed_shift (hJ : 0 < J) (t : ℝ) (h : Localized (adjust K t) X A R H)
    (hs : S ⊆ Icc 1 N) (hz : ∀ n ∈ S, |coord q n| ≤ 2) (a b : ℕ → ℂ) :
    ‖pair S a b (mapped (coord q) K)‖ ≤ gridCost J X A R/J *
        (gridMass J (poly S a) t+gridMass J (poly S b) t) +
        errorCost N J X A R H * energy S a b := by
  have he := error_bound hJ h hs hz (shifted (coord q) a t) (shifted (coord q) b t)
  rw [shift_energy] at he
  rw [shift_pair S (coord q) K a b t]
  refine triangle he ?_
  change ‖pair S (fun n => a n * wave (coord q n) t) (fun n => b n * wave (coord q n) t)
      (mapped (coord q) (average J (adjust K t)))‖ ≤ _
  rw [pair_average]
  exact grid_bound hJ h S q a b t

def window (J : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :=
  ∫ t in -(J:ℝ)..(J:ℝ), ‖poly S a t‖^2

theorem integrate_grid (J : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, gridMass J (poly S a) t) = window J S a := by
  have hf : Continuous (fun t => ‖poly S a t‖^2) := by unfold poly wave; fun_prop
  have ht := translate_integral hf (2*J) (-(J:ℝ))
  rw [show -(J:ℝ)+((2*J:ℕ):ℝ)=(J:ℝ) by push_cast; ring] at ht
  exact ht.symm



theorem compare (hJ : 0 < J)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Localized (adjust K t) X A R H)
    (hs : S ⊆ Icc 1 N) (hz : ∀ n ∈ S, |coord q n| ≤ 2) (a b : ℕ → ℂ) :
    ‖pair S a b (mapped (coord q) K)‖ ≤ gridCost J X A R/J *
        (window J S a+window J S b) + errorCost N J X A R H * energy S a b := by
  let c := gridCost J X A R/J
  let e := errorCost N J X A R H * energy S a b
  let p := ‖pair S a b (mapped (coord q) K)‖
  have hi (d : ℕ → ℂ) : Continuous (fun t => gridMass J (poly S d) t) := by
    unfold gridMass poly wave
    fun_prop
  have hc : Continuous (fun t => c*(gridMass J (poly S a) t + gridMass J (poly S b) t)) :=
    continuous_const.mul ((hi a).add (hi b))
  have he : Continuous (fun _ : ℝ => e) := continuous_const
  have hp : Continuous (fun _ : ℝ => p) := continuous_const
  have hh := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (hp.intervalIntegrable 0 1) ((hc.add he).intervalIntegrable 0 1)
    (fun t ht => fixed_shift hJ t (h _ ht) hs hz a b)
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi a).intervalIntegrable _ _) ((hi b).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,one_smul,one_smul,
    integrate_grid,integrate_grid] at hh
  exact hh

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ψ ψ' ψ'' : ℝ → ℝ} {M A R X : ℝ}

theorem lip_from_deriv {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, ‖g x‖ ≤ C) (x y : ℝ) :
    ‖f x-f y‖ ≤ C*‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun z _ => (hd z).differentiableAt) _ (convex_univ : Convex ℝ Set.univ)
    (Set.mem_univ y) (Set.mem_univ x)
  intro z _
  rw [(hd z).deriv]
  exact hb z

theorem psi_lip (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (x y : ℝ) : ‖ψ x - ψ y‖ ≤ (M+2*A)*|x-y| := by
  rw [← Real.norm_eq_abs]
  apply lip_from_deriv h₁
  intro u
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (h₁ u).continuousAt
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope ψ ψ' (show u < u+1 by linarith)
    hc.continuousOn (fun t _ => h₁ t)
  rw [add_sub_cancel_left,div_one] at he
  have h1 : ‖ψ' v‖ ≤ 2*A := by
    rw [he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hA _) (hA _))
  have h2 : ‖ψ' u-ψ' v‖ ≤ M := by
    have hp : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    apply (lip_from_deriv h₂ hM u v).trans
    apply mul_le_of_le_one_right hp
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hv.1,hv.2]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h2 h1)

theorem exp_lip {z w : ℝ} (hz : |z| ≤ π) (hw : |w| ≤ π) :
    |exp z-exp w| ≤ exp π*|z-w| := by
  have h (u v : ℝ) (hu : |u| ≤ π) : exp u-exp v ≤ exp π*|u-v| := by
    have he := Real.add_one_le_exp (v-u)
    rw [exp_sub,le_div_iff₀ (exp_pos u)] at he
    calc
      _ ≤ exp u*(u-v) := by nlinarith only [he]
      _ ≤ exp u*|u-v| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos u).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (exp_monotone ((le_abs_self _).trans hu)) (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨h _ _ hz,(h _ _ hw).trans_eq (by rw [abs_sub_comm w])⟩

theorem exp_inverse_lip {z w : ℝ} (hz : |z| ≤ π) (hw : |w| ≤ π) :
    |z-w| ≤ exp π*|exp z-exp w| := by
  have h (u v : ℝ) (hv : |v| ≤ π) : u-v ≤ exp π*|exp u-exp v| := by
    have he := Real.add_one_le_exp (u-v)
    rw [exp_sub,le_div_iff₀ (exp_pos v)] at he
    calc
      _ ≤ exp (-v)*(exp u-exp v) := by
        rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos v)]
        nlinarith only [he]
      _ ≤ exp (-v)*|exp u-exp v| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (exp_monotone ((neg_le_abs _).trans hv)) (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨h _ _ hw,(h _ _ hz).trans_eq (by rw [abs_sub_comm (exp w)])⟩

theorem wave_diff (z w t : ℝ) : ‖wave z t-wave w t‖ ≤ |t| * |z-w| := by
  have he : wave z t-wave w t = (wave (z-w) t-1)*wave w t := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [he,norm_mul,wave_norm,mul_one]
  have ht : wave (z-w) t = Complex.exp (Complex.I*(((z-w)*t:ℝ):ℂ)) := by
    rw [wave,Complex.ofReal_mul,mul_assoc]
  rw [ht,mul_comm |t| |z-w|,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(z-w)*t)

theorem diff_delta (z w u v : ℝ) :
    |z-w-(u-v)| ≤ |u-z|+|v-w| := by
  rw [show z-w-(u-v)=(z-u)+(v-w) by ring,abs_sub_comm u z]
  exact abs_add_le _ _

theorem mul_diff (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring,← norm_mul,← norm_mul]
  exact norm_add_le _ _

def phase (ψ : ℝ → ℝ) (v y : ℝ) := (ψ y : ℂ)*wave y v

def actual (ψ : ℝ → ℝ) (X v z w : ℝ) := phase ψ v (X*(exp z-exp w))

def lipCost (A M v : ℝ) := (M+2*A + A*|v|)*exp π + A

theorem phase_lip (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (v z w : ℝ) :
    ‖phase ψ v z - phase ψ v w‖ ≤ (M+2*A + A*|v|)*|z-w| := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  unfold phase
  apply (mul_diff _ _ _ _).trans
  rw [wave_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    (add_mul) (M+2*A),mul_assoc A]
  exact add_le_add (psi_lip h₁ h₂ hM hA _ _)
    (mul_le_mul (hA _) (wave_diff z w v) (norm_nonneg _) hA₀)

theorem phase_amp (hA : ∀ x, ‖ψ x‖ ≤ A) (X v z w : ℝ) : ‖actual ψ X v z w‖ ≤ A := by
  rw [actual,phase,norm_mul,wave_norm,mul_one,Complex.norm_real]
  exact hA _

set_option maxHeartbeats 850000 in
theorem true_local (hX : 1 ≤ X) (hR : 0 ≤ R) (hz : ∀ x, R ≤ |x| → ψ x=0)
    (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (v t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Localized (adjust (actual ψ X v) t) X A (exp π * R) (lipCost A M v) := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hp := zero_lt_one.trans_le hX
  refine ⟨hp,hA₀,by positivity,by unfold lipCost; positivity,?_,?_,?_⟩
  · intro z w _ _
    rw [adjust,norm_mul,RCLike.norm_conj,wave_norm,mul_one]
    exact phase_amp hA _ _ _ _
  · intro z w hzp hwp hne
    have he : X*|exp z-exp w| ≤ R := by
      by_contra! h
      rw [← abs_of_pos hp,← abs_mul] at h
      exact hne (by simp [adjust,actual,phase,hz _ h.le])
    apply (mul_le_mul_of_nonneg_left (exp_inverse_lip hzp hwp) hp.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (exp_pos π).le
  · intro z w x y hzp hwp hxp hyp
    let d := |x-z|+|y-w|
    let C := M+2*A+A*|v|
    have hc : 0 ≤ C := by unfold C; positivity
    have hd : 0 ≤ d := by unfold d; positivity
    have hdiff : |X*(exp z-exp w)-X*(exp x-exp y)| ≤ X*(exp π*d) := by
      rw [← mul_sub,abs_mul,abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply (diff_delta _ _ _ _).trans
      rw [show exp π*d=exp π*|x-z|+exp π*|y-w| by unfold d; ring]
      exact add_le_add (exp_lip hxp hzp) (exp_lip hyp hwp)
    have h1 : ‖actual ψ X v z w-actual ψ X v x y‖ ≤ C*(X*(exp π*d)) :=
      (phase_lip h₁ h₂ hM hA _ _ _).trans (mul_le_mul_of_nonneg_left hdiff hc)
    have h2 : ‖conj (wave (z-w) t)-conj (wave (x-y) t)‖ ≤ X*d := by
      rw [← map_sub,RCLike.norm_conj]
      refine (wave_diff _ _ _).trans ?_
      rw [abs_of_nonneg ht.1]
      exact mul_le_mul (ht.2.trans hX) (diff_delta _ _ _ _) (abs_nonneg _) hp.le
    unfold adjust
    apply (mul_diff _ _ _ _).trans
    rw [RCLike.norm_conj,wave_norm,mul_one]
    refine (add_le_add h1 (mul_le_mul (phase_amp hA _ _ _ _) h2 (norm_nonneg _) hA₀)).trans_eq ?_
    change C*(X*(exp π*d))+A*(X*d)=(C*exp π+A)*X*d
    ring

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Finset Real Mellin CResidual
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {ι κ : Type*}

def foldKey (S : Finset ι) (y : ι → ℕ) (a : ι → ℂ) (n : ℕ) :=
  ∑ i ∈ S.filter (fun i => y i=n), a i

theorem foldKey_sum {S : Finset ι} {y : ι → ℕ} {U : Finset ℕ}
    (hy : ∀ i ∈ S, y i ∈ U) (a : ι → ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ U, foldKey S y a n * f n) = ∑ i ∈ S, a i * f (y i) := by
  rw [← sum_fiberwise_of_maps_to hy (fun i => a i * f (y i))]
  apply sum_congr rfl
  intro n _
  rw [foldKey,sum_mul]
  exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])

theorem foldKey_pair {S : Finset ι} {T : Finset κ} {y : ι → ℕ} {z : κ → ℕ} {U V : Finset ℕ}
    (hy : ∀ i ∈ S, y i ∈ U) (hz : ∀ j ∈ T, z j ∈ V)
    (a : ι → ℂ) (b : κ → ℂ) (K : ℕ → ℕ → ℂ) :
    (∑ n ∈ U, ∑ k ∈ V, foldKey S y a n * conj (foldKey T z b k) * K n k) =
      ∑ i ∈ S, ∑ j ∈ T, a i * conj (b j) * K (y i) (z j) := by
  simp only [mul_assoc,← mul_sum]
  rw [foldKey_sum hy]
  apply sum_congr rfl
  intro i _
  congr 1
  have he (n : ℕ) : conj (foldKey T z b n) = foldKey T z (fun j => conj (b j)) n := by
    simp [foldKey,map_sum]
  simp_rw [he]
  exact foldKey_sum hz _ _

def c5Range (B M N : ℕ) := Icc ((B*M*N+3)/4) (4*B*M*N)
def c5Set (S : Finset ι) (s : ι → Finset ℕ) (M N Z d b : ℕ) :=
  (S.sigma s) ×ˢ ((Ioc (M/2) M) ×ˢ longClass N Z d b)
abbrev Triple (ι : Type*) := (Σ _ : ι, ℕ) × ℕ × ℕ
def c5Key (m : ι → ℕ) (p : Triple ι) := m p.1.1*p.1.2*(p.2.1*p.2.2)
def c5Weight (v : ι → ℕ → ℂ) (c r : ℕ → ℂ) (p : Triple ι) :=
  v p.1.1 p.1.2 * (c p.2.1 * r p.2.2)
def c5Coeff (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ) (v : ι → ℕ → ℂ)
    (M N Z d b : ℕ) (c r : ℕ → ℂ) :=
  foldKey (c5Set S s M N Z d b) (c5Key m) (c5Weight v c r)

theorem c5Key_range {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ} {B M N Z d b : ℕ}
    (hB : ∀ i ∈ S, ∀ p ∈ s i, B ≤ m i*p ∧ m i*p ≤ 4*B)
    (q : Triple ι) (hq : q ∈ c5Set S s M N Z d b) : c5Key m q ∈ c5Range B M N := by
  rcases q with ⟨⟨i,p⟩,k,n⟩
  obtain ⟨hip,hkn⟩ := mem_product.mp hq
  obtain ⟨hi,hp⟩ := mem_sigma.mp hip
  obtain ⟨hk,hn⟩ := mem_product.mp hkn
  obtain ⟨h1,h2⟩ := hB i hi p hp
  change k ∈ Ioc (M/2) M at hk
  change n ∈ longClass N Z d b at hn
  obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
  change m i*p*(k*n) ∈ Icc _ _
  refine mem_Icc.mpr ⟨?_,?_⟩
  · have h : B*M*N ≤ 4*(m i*p*(k*n)) := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul h1 (show M ≤ 2*k by omega))
        (show N ≤ 2*n by omega)).trans_eq ?_
      ring
    omega
  · rw [Nat.mul_assoc (4*B)]
    exact Nat.mul_le_mul h2 (Nat.mul_le_mul hk₂ hn₂)

private theorem prod_wave (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wave (Real.log (m*n : ℕ)) t = wave (Real.log m) t * wave (Real.log n) t := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), wave, wave, wave, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem c5Coeff_poly {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ} {B M N Z d b : ℕ}
    (hB₀ : 0 < B) (hB : ∀ i ∈ S, ∀ p ∈ s i, B ≤ m i*p ∧ m i*p ≤ 4*B)
    (v : ι → ℕ → ℂ) (c r : ℕ → ℂ) (t : ℝ) :
    poly (c5Range B M N) (c5Coeff S m s v M N Z d b c r) t =
      markedPoly S m s v t * poly (Ioc (M/2) M) c t * poly (longClass N Z d b) r t := by
  unfold poly c5Coeff
  rw [foldKey_sum (c5Key_range hB), c5Set,sum_product, sum_sigma]
  unfold markedPoly row
  simp only [sum_mul]
  refine sum_congr rfl fun i hi => sum_congr rfl fun p hp => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_product,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun n hn => ?_
  have hk0 := (mem_Icc.mp (dyadic_bounds hk)).1
  have hn0 := (mem_Icc.mp (longClass_bounds hn)).1
  dsimp only [c5Weight,c5Key]
  rw [prod_wave _ _ (hB₀.trans_le (hB i hi p hp).1) (Nat.mul_pos hk0 hn0),prod_wave k n hk0 hn0]
  ring
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Finset Real Mellin CResidual
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {ι : Type*}

theorem c5Coeff_bound {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ} {M N Z d b : ℕ}
    (hinj : Set.InjOn (fun i : Σ _ : ι, ℕ => m i.1*i.2) (S.sigma s))
    {v : ι → ℕ → ℂ} {c r : ℕ → ℂ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hv : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ C)
    (hr : ∀ n ∈ longClass N Z d b, ‖r n‖ ≤ D)
    {u : ℕ} (hu : 0 < u) :
    ‖c5Coeff S m s v M N Z d b c r u‖ ≤ C*D*(u.divisors.card:ℝ)^2 := by
  let V := (c5Set S s M N Z d b).filter (fun p => c5Key m p = u)
  have hcard : V.card ≤ (u.divisors ×ˢ u.divisors).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      have h := (mem_filter.mp hp).2
      have hd : p.2.1*p.2.2 ∣ u := by
        rw [← h]; exact dvd_mul_left _ _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) hd,hu.ne'⟩,
        Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hd,hu.ne'⟩⟩
    · intro p hp q hq he
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      obtain ⟨hi,hkn⟩ := mem_product.mp hp
      obtain ⟨hj,_⟩ := mem_product.mp hq
      apply Prod.ext _ he
      apply hinj hi hj
      have h := hp'.trans hq'.symm
      have hk : 0 < p.2.1*p.2.2 := by
        obtain ⟨hk,hn⟩ := mem_product.mp hkn
        exact Nat.mul_pos (mem_Icc.mp (dyadic_bounds hk)).1 (mem_Icc.mp (longClass_bounds hn)).1
      unfold c5Key at h
      rw [← show p.2 = q.2 from he] at h
      exact mul_right_cancel₀ hk.ne' h
  unfold c5Coeff foldKey
  refine (norm_sum_le_of_le _ (n:=fun _ => C*D) ?_).trans ?_
  · intro p hp
    obtain ⟨hi,hkn⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hi,hp⟩ := mem_sigma.mp hi
    obtain ⟨hk,hn⟩ := mem_product.mp hkn
    rw [c5Weight,norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hv _ hi _ hp)).trans
      (mul_le_mul (hc _ hk) (hr _ hn) (norm_nonneg _) hC)
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [card_product,← pow_two] at hcard
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {B M N J : ℕ} {ψ ψ' ψ'' : ℝ → ℝ} {W A R : ℝ}

def kernel (ψ : ℝ → ℝ) (B : ℕ) (v : ℝ) (u w : ℕ) : ℂ :=
  phase ψ v (((u:ℝ)-w)/B)

theorem log_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 4*y) :
    log x - log y ≤ 2 := by
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := log_le_log hx h
  rw [Real.log_mul (by norm_num) hy.ne'] at he
  linarith

theorem prod_range (hb : 0 < B) (hm : 0 < M) (hn : 0 < N) :
    c5Range B M N ⊆ Icc 1 (4*B*M*N) ∧
      ∀ u ∈ c5Range B M N, |coord (log ((B*M*N:ℕ):ℝ)) u| ≤ 2 := by
  have hu : 0 < B*M*N := by positivity
  have hs : c5Range B M N ⊆ Icc 1 (4*B*M*N) := by
    intro u hu'
    simp only [c5Range,mem_Icc] at hu' ⊢
    omega
  refine ⟨hs,?_⟩
  intro u hu'
  have hp : 0 < (u:ℝ) := by exact_mod_cast (mem_Icc.mp (hs hu')).1
  have hx : ((B*M*N:ℕ):ℝ) ≤ 4*(u:ℝ) := by
    have := (mem_Icc.mp hu').1
    exact_mod_cast (show B*M*N ≤ 4*u by omega)
  have hy : (u:ℝ) ≤ 4*((B*M*N:ℕ):ℝ) := by
    have he : u ≤ 4*(B*M*N) := (mem_Icc.mp hu').2.trans_eq (by ring)
    exact_mod_cast he
  rw [coord,abs_sub_le_iff]
  exact ⟨log_two hp (by positivity) hy,log_two (by positivity) hp hx⟩

theorem real_kernel (hb : 0 < B) (hm : 0 < M) (hn : 0 < N)
    (v : ℝ) (ψ : ℝ → ℝ) {u w : ℕ} (hu : 0 < u) (hw : 0 < w) :
    kernel ψ B v u w =
      mapped (coord (log ((B*M*N:ℕ):ℝ))) (actual ψ ((M*N:ℕ):ℝ) v) u w := by
  unfold mapped actual kernel coord
  rw [Real.exp_sub,Real.exp_sub,exp_log (by positivity : (0:ℝ)<u),
    exp_log (by positivity : (0:ℝ)<w),exp_log (by positivity : (0:ℝ)<((B*M*N:ℕ):ℝ))]
  congr 1
  push_cast
  field_simp

theorem fourth_energy {S : Finset ℕ} {Q : ℕ} (hq : 0 < Q) (hs : S ⊆ Icc 1 Q)
    {c : ℕ → ℂ} {D : ℝ} (hc : ∀ n ∈ S, ‖c n‖ ≤ D*(n.divisors.card:ℝ)^2) :
    (∑ n ∈ S, ‖c n‖^2) ≤ D^2 * (Q*(1+log Q)^16) := by
  calc
    _ ≤ ∑ n ∈ S, D^2*(n.divisors.card:ℝ)^4 := by
      apply sum_le_sum
      intro n hn
      exact (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
        by positivity)).trans (sum_divisors_pow_le 4 hq)) (sq_nonneg D)

def bound (B M N J : ℕ) (A R W v P D : ℝ) : ℝ :=
  gridCost J ((M*N:ℕ):ℝ) A (exp π*R) / J * (P+P) +
  errorCost (4*B*M*N) J ((M*N:ℕ):ℝ) A (exp π*R) (lipCost A W v) *
   (2*(D^2 * (((4*B*M*N:ℕ):ℝ)*(1+log ((4*B*M*N:ℕ):ℝ))^16)))

set_option maxHeartbeats 850000 in


theorem signed_bound (hJ : 0 < J) (hb : 0 < B) (hm : 0 < M) (hn : 0 < N)
    (hR : 0 ≤ R) (hz : ∀ x, R ≤ |x| → ψ x=0)
    (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hW : ∀ x, ‖ψ'' x‖ ≤ W)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (v : ℝ) (a b : ℕ → ℂ)
    {P D : ℝ} (ha : window J (c5Range B M N) a ≤ P) (hb' : window J (c5Range B M N) b ≤ P)
    (hca : ∀ n ∈ c5Range B M N, ‖a n‖ ≤ D*(n.divisors.card:ℝ)^2)
    (hcb : ∀ n ∈ c5Range B M N, ‖b n‖ ≤ D*(n.divisors.card:ℝ)^2) :
    ‖pair (c5Range B M N) a b (kernel ψ B v)‖ ≤ bound B M N J A R W v P D := by
  obtain ⟨hs,hq⟩ := prod_range hb hm hn
  have hX : (1:ℝ) ≤ ((M*N:ℕ):ℝ) := by exact_mod_cast (show 0 < M*N by positivity)
  have h := true_local hX hR hz h₁ h₂ hW hA v
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  have he : pair (c5Range B M N) a b (kernel ψ B v) =
      pair (c5Range B M N) a b (mapped (coord (log ((B*M*N:ℕ):ℝ)))
        (actual ψ ((M*N:ℕ):ℝ) v)) := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro w hw
    rw [real_kernel hb hm hn v ψ (mem_Icc.mp (hs hu)).1 (mem_Icc.mp (hs hw)).1]
  rw [he]
  refine (compare hJ h hs hq a b).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ha hb') (div_nonneg (grid_nonneg h0 J)
      (Nat.cast_nonneg J))) (mul_le_mul_of_nonneg_left ?_ (error_nonneg h0 _ _)))
  rw [two_mul]
  exact add_le_add (fourth_energy (by positivity) hs hca) (fourth_energy (by positivity) hs hcb)

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred
open Finset MeasureTheory
open scoped BigOperators Classical



theorem norm_sum_weighted_moment_le {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (k : ι → ℕ) {R : ℝ}
    (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖∑ j ∈ S, c j * ((z ^ k j : ℝ) : ℂ)‖ ≤ R) :
    ‖∑ j ∈ S, c j * (((1 + (k j : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ R := by
  let f (j : ι) (z : ℝ) := c j * ((z ^ k j : ℝ) : ℂ)
  have hi (j : ι) (_ : j ∈ S) : IntervalIntegrable (f j) volume 0 1 :=
    (show Continuous (f j) by unfold f; fun_prop).intervalIntegrable _ _
  have he (j : ι) :
      (∫ z in (0:ℝ)..1, f j z) = c j * (((1 + (k j : ℝ))⁻¹ : ℝ) : ℂ) := by
    unfold f
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_pow]
    simp [one_div, add_comm]
  have hu : ∀ z ∈ Set.uIoc (0 : ℝ) 1, ‖∑ j ∈ S, f j z‖ ≤ R := by
    intro z hz
    rw [Set.uIoc_of_le zero_le_one] at hz
    exact h z ⟨hz.1.le, hz.2⟩
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [intervalIntegral.integral_finsetSum hi] at hb
  simpa only [he, sub_zero, abs_one, mul_one] using hb



theorem norm_sum_weighted_bandMoments_le {ι : Type*} (S : Finset ι)
    (T : Finset ℕ) (c : ι → ℂ) (k : ℕ → ι → ℕ) {R : ℝ}
    (h : ∀ z : ℕ → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      ‖∑ j ∈ S, c j * ((∏ i ∈ T, z i ^ k i j : ℝ) : ℂ)‖ ≤ R) :
    ‖∑ j ∈ S, c j * ((∏ i ∈ T, (1 + (k i j : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ R := by
  induction T using Finset.induction_on generalizing c with
  | empty => simpa using h (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  | @insert i T hi ih =>
    simp only [prod_insert hi, Complex.ofReal_mul, ← mul_assoc]
    apply ih
    intro z hz
    have hp (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        ‖∑ j ∈ S, (c j * ((∏ t ∈ T, z t ^ k t j : ℝ) : ℂ)) *
          ((u ^ k i j : ℝ) : ℂ)‖ ≤ R := by
      let y := Function.update z i u
      have hy : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1 := by
        intro t
        by_cases ht : t = i
        · simpa [y, ht] using hu
        · simpa [y, ht] using hz t
      refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (h y hy)
      intro j _
      have he : (∏ t ∈ T, y t ^ k t j) = ∏ t ∈ T, z t ^ k t j := by
        apply prod_congr rfl
        intro t ht
        have hne : t ≠ i := by rintro rfl; exact hi ht
        simp [y, hne]
      rw [prod_insert hi, he, show y i = u by simp [y], Complex.ofReal_mul]
      ring
    have hb := norm_sum_weighted_moment_le S
      (fun j => c j * ((∏ t ∈ T, z t ^ k t j : ℝ) : ℂ)) (k i) hp
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) hb
    intro j _
    ring



noncomputable def markExclusion (B : ℕ → Finset ℕ) (I T : Finset ℕ) (h : ℕ) : ℝ :=
  if ∀ j ∈ I \ T, (∃ i ∈ T, j < i) → bandDivisors B h j = ∅ then 1 else 0

theorem markingWeight_eq_moments (B : ℕ → Finset ℕ) (I T : Finset ℕ) (h : ℕ) :
    markingWeight B I T h = markExclusion B I T h *
      ∏ i ∈ T, (1 + ((bandDivisors B h i).card : ℝ))⁻¹ := by
  unfold markingWeight markExclusion
  split
  · rw [one_mul]
    exact prod_attach T (fun i => (1 + ((bandDivisors B h i).card : ℝ))⁻¹)
  · rw [zero_mul]



theorem markingWeight_return {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (h : ι → ℕ) (B : ℕ → Finset ℕ) (I T : Finset ℕ) {R : ℝ}
    (hb : ∀ z : ℕ → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      ‖∑ j ∈ S, c j * (markExclusion B I T (h j) : ℂ) *
        ((∏ i ∈ T, ∏ q ∈ B i,
          (1 - Bonferroni.divisibilityWeights (fun _ => 1-z i) (h j) q) : ℝ) : ℂ)‖ ≤ R) :
    ‖∑ j ∈ S, c j * (markingWeight B I T (h j) : ℂ)‖ ≤ R := by
  simp only [markingWeight_eq_moments, Complex.ofReal_mul, ← mul_assoc]
  apply norm_sum_weighted_bandMoments_le S T
    (fun j => c j * (markExclusion B I T (h j) : ℂ))
    (fun i j => (bandDivisors B (h j) i).card)
  intro z hz
  simpa only [Bonferroni.single_band_product, bandDivisors] using hb z hz

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni
open scoped BigOperators Classical



theorem count_pos_multiples_le (R m : ℕ) (hm : 0 < m) :
    (((Ioc 0 R).filter (fun h => m ∣ h)).card : ℝ) ≤ (R : ℝ) / m := by
  have hcard : ((Ioc 0 R).filter (fun h => m ∣ h)).card ≤ (Ioc 0 (R/m)).card := by
    apply card_le_card_of_injOn (fun h => h / m)
    · intro h hh
      obtain ⟨hh,hd⟩ := mem_filter.mp hh
      obtain ⟨h0,hR⟩ := mem_Ioc.mp hh
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hm, Nat.div_le_div_right hR⟩
    · intro h hh k hk he
      have h1 := Nat.mul_div_cancel' (mem_filter.mp hh).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hk).2
      exact h1.symm.trans ((congrArg (fun z => m*z) he).trans h2)
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  apply (le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr
  exact_mod_cast ((Nat.mul_le_mul_right m hcard).trans (Nat.div_mul_le_self R m))

theorem sieve_trunc_prefix (S : Finset ℕ) (x : ℕ → ℝ) (k R : ℕ)
    (hp : ∀ q ∈ S, Nat.Prime q) (hx : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1) :
    (∑ h ∈ Ioc 0 R,
      |(∏ q ∈ S, (1-divisibilityWeights x h q)) - trunc S (divisibilityWeights x h) k|)
      ≤ (R:ℝ) * ((∑ q ∈ S, x q/(q:ℝ))^(k+1)/(Nat.factorial (k+1):ℝ)) := by
  have hpair : (S : Set ℕ).Pairwise Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr hne
  have hm : (∑ h ∈ Ioc 0 R, elementary S (divisibilityWeights x h) (k+1)) ≤
      (R:ℝ)*elementary S (fun q => x q/(q:ℝ)) (k+1) := by
    simp_rw [elementary_divisor_sum S x (k+1) _ hpair]
    rw [sum_comm]
    unfold elementary
    rw [mul_sum]
    refine sum_le_sum fun T hT => ?_
    have hTS := (mem_powersetCard.mp hT).1
    have ht : 0 ≤ ∏ q ∈ T, x q := prod_nonneg fun q hq => (hx q (hTS hq)).1
    have hm : 0 < ∏ q ∈ T, q := prod_pos fun q hq => (hp q (hTS hq)).pos
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (count_pos_multiples_le R _ hm) ht).trans_eq ?_
    rw [prod_div_distrib, Nat.cast_prod]
    ring
  refine (sum_le_sum fun h _ => trunc_abs_error S (divisibilityWeights x h) ?_ k).trans (hm.trans ?_)
  · intro q hq
    by_cases hd : q ∣ h
    · simpa [divisibilityWeights,hd] using hx q hq
    · simp [divisibilityWeights,hd]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hf : (0:ℝ) < (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
    apply (le_div_iff₀ hf).mpr
    rw [mul_comm]
    exact elementary_factorial_bound S _ (fun q hq => div_nonneg (hx q hq).1 (by positivity)) (k+1)


theorem factorial_tail_rpow (s L P : ℝ) (hs : 0 ≤ s) (hL : 0 < L) (j : ℕ)
    (hj : Real.exp 1 * s + Real.log L * P ≤ j) :
    s ^ j / (j.factorial : ℝ) ≤ 1 / L ^ P := by
  have h := Real.pow_div_factorial_le_exp (Real.exp 1 * s) (by positivity) j
  rw [mul_pow, mul_div_assoc, ← Real.exp_nat_mul, mul_one] at h
  apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (j : ℝ))).mp
  refine h.trans ?_
  rw [Real.rpow_def_of_pos hL, ← mul_div_assoc, mul_one, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

theorem PrimeBands.disjoint_family {B : ℕ → Finset ℕ} (hB : PrimeBands B) (I : Finset ℕ) :
    (I : Set ℕ).PairwiseDisjoint B := by
  intro i _ j _ hij
  exact disjoint_left.mpr (fun _ hi hj => hij (hB.index_eq hi hj))

noncomputable def bandTailOrder (N x : ℕ) (P : ℝ) : ℕ :=
  ⌈Real.exp 1 * ((N:ℝ) * (2 * Real.log 2)) + Real.log (Real.log (x:ℝ)) * P⌉₊



theorem eventually_localBand_tail {κ : ℝ} (hκ : 0 < κ) (P : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (N : ℕ) (I : Finset ℕ), I ⊆ range N →
      ∀ (u : ℕ → ℝ), (∀ p ∈ I.biUnion (localBands κ x), 0 ≤ u p ∧ u p ≤ 1) →
      ∀ R : ℕ, (∑ h ∈ Ioc 0 R,
       |(∏ p ∈ I.biUnion (localBands κ x), (1 - divisibilityWeights u h p)) -
         trunc (I.biUnion (localBands κ x)) (divisibilityWeights u h) (bandTailOrder N x P)|)
      ≤ (R:ℝ) / Real.log (x:ℝ) ^ P := by
  filter_upwards [(tendsto_bandWidth_atTop hκ).eventually eventually_canonicalBand_reciprocals_upper,
    (tendsto_bandWidth_atTop hκ).eventually_gt_atTop 0, eventually_gt_atTop (1:ℕ)]
    with x hr hw hx N I hI u hu R
  have hB : PrimeBands (localBands κ x) := canonicalBand_primeBands hw
  have hp (p : ℕ) (h : p ∈ I.biUnion (localBands κ x)) : Nat.Prime p := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact hB.prime i p hi
  refine (sieve_trunc_prefix _ _ _ R hp hu).trans ?_
  rw [div_eq_mul_one_div (R:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply factorial_tail_rpow _ _ _ (sum_nonneg (fun p h => div_nonneg (hu p h).1 (by positivity)))
    (Real.log_pos (by exact_mod_cast hx))
  have hb : (∑ p ∈ I.biUnion (localBands κ x), u p / (p:ℝ)) ≤ (N:ℝ)*(2*Real.log 2) := by
    calc
      _ ≤ ∑ p ∈ I.biUnion (localBands κ x), (p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p h
        simpa only [one_div] using div_le_div_of_nonneg_right (hu p h).2 (Nat.cast_nonneg (α:=ℝ) p)
      _ = ∑ i ∈ I, ∑ p ∈ localBands κ x i, (p:ℝ)⁻¹ := sum_biUnion (hB.disjoint_family I)
      _ ≤ ∑ _i ∈ I, 2 * Real.log 2 := sum_le_sum fun i _ => hr i
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by have := Real.log_pos (show (1:ℝ)<2 by norm_num); positivity)
        exact_mod_cast (card_le_card hI).trans_eq (card_range N)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le) _).trans ?_
  unfold bandTailOrder
  exact (Nat.le_ceil _).trans (by simp)
end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni
open scoped BigOperators Classical

def skippedBands (I T : Finset ℕ) : Finset ℕ :=
  (I \ T).filter (fun j => ∃ k ∈ T, j < k)

def activeBands (I T : Finset ℕ) := skippedBands I T ∪ T

theorem activeBands_subset {I T : Finset ℕ} (hT : T ⊆ I) : activeBands I T ⊆ I :=
  union_subset (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1) hT

theorem PrimeBands.exists_sieveWeights {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I T : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : ℕ → ℝ, (∀ p, 0 ≤ u p ∧ u p ≤ 1) ∧
     ∀ h : ℕ, (∏ p ∈ (activeBands I T).biUnion B, (1-divisibilityWeights u h p)) =
       markExclusion B I T h * ∏ i ∈ T, z i ^ (bandDivisors B h i).card := by
  have hex (p : ℕ) : ∃ x : ℝ, (0 ≤ x ∧ x ≤ 1) ∧
      ∀ i, p ∈ B i → x = 1 - (if i ∈ T then z i else 0) := by
    by_cases h : ∃ i, p ∈ B i
    · obtain ⟨i,hi⟩ := h
      refine ⟨1-(if i ∈ T then z i else 0), ?_, ?_⟩
      · obtain ⟨h0,h1⟩ := hz i
        split <;> constructor <;> linarith
      · intro j hj
        rw [hB.index_eq hi hj]
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose u hu hx using hex
  refine ⟨u, hu, fun h => ?_⟩
  have hi (i : ℕ) :
      (∏ p ∈ B i, (1-divisibilityWeights u h p)) =
       (if i ∈ T then z i else 0) ^ (bandDivisors B h i).card := by
    refine Eq.trans ?_ (single_band_product (B i) h (if i ∈ T then z i else 0))
    apply prod_congr rfl
    intro p hp
    simp only [divisibilityWeights, hx p i hp]
  have hd : Disjoint (skippedBands I T) T :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 h2
  rw [prod_biUnion (hB.disjoint_family _), activeBands, prod_union hd]
  congr 1
  · have hskip : (∏ i ∈ skippedBands I T, ∏ p ∈ B i, (1-divisibilityWeights u h p)) =
       ∏ i ∈ skippedBands I T, if bandDivisors B h i = ∅ then (1 : ℝ) else 0 := by
      apply prod_congr rfl
      intro i hI
      rw [hi, ite_eq_right (disjoint_left.mp hd hI)]
      split
      · rename_i he
        simp [he]
      · rename_i he
        exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
    rw [hskip, prod_ite_zero, prod_const_one]
    simp only [skippedBands, mem_filter, and_imp, markExclusion]
  · exact prod_congr rfl fun i hi' => by rw [hi, ite_eq_left hi']



theorem eventually_markingWeight_trunc {κ : ℝ} (hκ : 0 < κ) (P : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (N : ℕ) (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R : ℕ) (c : ℕ → ℂ) (C Q : ℝ), 0 ≤ C →
      (∀ h ∈ Ioc L R, ‖c h‖ ≤ C) →
      (∀ u : ℕ → ℝ, (∀ p, 0 ≤ u p ∧ u p ≤ 1) →
        ‖∑ h ∈ Ioc L R, c h * (trunc ((activeBands I T).biUnion (localBands κ x))
          (divisibilityWeights u h) (bandTailOrder N x P) : ℂ)‖ ≤ Q) →
      ‖∑ h ∈ Ioc L R, c h * (markingWeight (localBands κ x) I T h : ℂ)‖ ≤
        Q + C * ((R:ℝ) / Real.log (x:ℝ) ^ P) := by
  filter_upwards [eventually_localBand_tail hκ P,
    (tendsto_bandWidth_atTop hκ).eventually_gt_atTop 0]
    with x ht hw N I T hI hT L R c C Q hC hc hQ
  let B := localBands κ x
  have hB : PrimeBands B := canonicalBand_primeBands hw
  let S := (activeBands I T).biUnion B
  simp only [markingWeight_eq_moments, Complex.ofReal_mul, ← mul_assoc]
  apply norm_sum_weighted_bandMoments_le (Ioc L R) T
    (fun h => c h * (markExclusion B I T h : ℂ)) (fun i h => (bandDivisors B h i).card)
  intro z hz
  obtain ⟨u,hu,he⟩ := hB.exists_sieveWeights I T z hz
  let f (h : ℕ) := ∏ p ∈ S, (1-divisibilityWeights u h p)
  let g (h : ℕ) := trunc S (divisibilityWeights u h) (bandTailOrder N x P)
  have herr : ∑ h ∈ Ioc L R, |f h - g h| ≤ (R:ℝ) / Real.log (x:ℝ) ^ P := by
    have hsub : Ioc L R ⊆ Ioc 0 R := Ioc_subset_Ioc (Nat.zero_le L) le_rfl
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => abs_nonneg (f h - g h))).trans
      (ht N (activeBands I T) ((activeBands_subset hT).trans hI) u (fun p _ => hu p) R)
  have hdecomp : (∑ h ∈ Ioc L R, c h * (markExclusion B I T h : ℂ) *
      ((∏ i ∈ T, z i ^ (bandDivisors B h i).card : ℝ) : ℂ)) =
      (∑ h ∈ Ioc L R, c h * (g h : ℂ)) +
      ∑ h ∈ Ioc L R, c h * ((f h - g h : ℝ) : ℂ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    have hf : f h = _ := he h
    rw [hf, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add (hQ u hu) ?_)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left herr hC)
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc h hh) (abs_nonneg _)

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

noncomputable def crtBudget (J : Finset ℕ) (L R : ℕ) (v : ℝ) :=
  ((J.card : ℝ) + ∑ q ∈ J, (1 : ℝ) / q) *
    (1 + 2 * |v| * Real.log ((R:ℝ) / (L+1)))

theorem crtBudget_nonneg (J : Finset ℕ) {L R : ℕ} (hLR : L < R) (v : ℝ) :
    0 ≤ crtBudget J L R v := by
  have hl : 0 ≤ Real.log ((R:ℝ) / (L+1)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hLR))
  unfold crtBudget
  positivity

theorem single_divisor_crt (J : Finset ℕ) {L R m : ℕ} (a f : ℕ) (hLR : L < R)
    (hm : 0 < m) (hf : 0 < f)
    (hc : ∀ q ∈ J, 0 < q ∧ m.Coprime q ∧ f.Coprime q) (v : ℝ) :
    ‖∑ h ∈ Ioc L R, (mellinPhase v h * (centeredOnResidue J m a h : ℂ)) *
      ((if f ∣ h then (1 : ℝ) else 0) : ℂ)‖ ≤ crtBudget J L R v := by
  by_cases hw : ∃ w, w ≡ a [MOD m] ∧ f ∣ w
  · obtain ⟨w,hwa,hwf⟩ := hw
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
      (centered_progression_mellin J (a := w) hLR (Nat.lcm_pos hm hf)
        (fun q hq => ⟨(hc q hq).1, Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul m f)
          ((hc q hq).2.1.mul_left (hc q hq).2.2)⟩) v)
    intro h _
    unfold centeredOnResidue
    simp only [← periodic_sieve_progression_iff hwa hwf]
    by_cases ha : h ≡ a [MOD m] <;> by_cases hd : f ∣ h <;> simp [ha,hd]
  · rw [sum_eq_zero]
    · simpa using crtBudget_nonneg J hLR v
    intro h _
    by_cases hd : f ∣ h
    · have ha : ¬ h ≡ a [MOD m] := fun hh => hw ⟨h,hh,hd⟩
      simp [centeredOnResidue,ha]
    · simp [hd]

noncomputable def sieveCount (S : Finset ℕ) (k : ℕ) : ℝ :=
   ∑ j ∈ range (k+1), ((S.powersetCard j).card : ℝ)

theorem trunc_crt (J S : Finset ℕ) {L R m : ℕ} (a k : ℕ) (hLR : L < R)
    (hm : 0 < m) (hp : ∀ p ∈ S, Nat.Prime p)
    (hc : ∀ q ∈ J, 0 < q ∧ m.Coprime q ∧ ∀ p ∈ S, p.Coprime q)
    (v : ℝ) (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p ∧ u p ≤ 1) :
    ‖∑ h ∈ Ioc L R, (mellinPhase v h * (centeredOnResidue J m a h : ℂ)) *
      (trunc S (divisibilityWeights u h) k : ℂ)‖ ≤
      sieveCount S k * crtBudget J L R v := by
  have hpair : (S : Set ℕ).Pairwise Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr hne
  let c (h : ℕ) := mellinPhase v h * (centeredOnResidue J m a h : ℂ)
  have ht (T : Finset ℕ) (hs : T ⊆ S) :
      ‖∑ h ∈ Ioc L R, c h * ((if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, u p else 0 : ℝ) : ℂ)‖
        ≤ crtBudget J L R v := by
    let f := ∏ p ∈ T, p
    have hf : 0 < f := prod_pos fun p h => (hp p (hs h)).pos
    have hi (q : ℕ) (hq : q ∈ J) : 0 < q ∧ m.Coprime q ∧ f.Coprime q :=
      ⟨(hc q hq).1, (hc q hq).2.1, Nat.coprime_prod_left_iff.mpr
        (fun p h => (hc q hq).2.2 p (hs h))⟩
    have hb : ‖((∏ p ∈ T, u p : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun p _ => (hu p).1)]
      exact prod_le_one₀ (fun p _ => (hu p).1) (fun p _ => (hu p).2)
    have hb' := mul_le_mul_of_nonneg_right hb (norm_nonneg
      (∑ h ∈ Ioc L R, c h * ((if f ∣ h then (1:ℝ) else 0) : ℂ)))
    rw [one_mul, ← norm_mul, mul_sum] at hb'
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
      (hb'.trans (single_divisor_crt J a f hLR hm hf hi v))
    intro h _
    by_cases hdiv : f ∣ h
    · simp only [show (∏ p ∈ T, p) = f from rfl, hdiv, ite_true, Complex.ofReal_one, mul_one]
      ring
    · simp [show (∏ p ∈ T, p) = f from rfl, hdiv]
  simp_rw [sieve_trunc_exact S u k _ hpair, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  rw [sum_comm, sieveCount, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  simp_rw [Complex.ofReal_sum, mul_sum, ← mul_assoc]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro T hT
  have hswap (a b z : ℂ) : a * b * z = b * (a*z) := by ring
  simp_rw [hswap _ (↑((-1:ℝ)^j) : ℂ), ← mul_sum]
  rw [norm_mul]
  simpa using (mul_le_mul_of_nonneg_left (ht T (mem_powersetCard.mp hT).1)
    (norm_nonneg (↑((-1:ℝ)^j) : ℂ)))

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

theorem centeredOnResidue_interior (Y : ℕ) (η : ℝ) (m a h : ℕ) :
    centeredOnResidue (interior Y η) m a h =
      if h ≡ a [MOD m] then F Y η h - CI Y η else 0 := by
  unfold centeredOnResidue F CI
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [one_div]

theorem centeredOnResidue_interior_norm {Y h : ℕ} (η : ℝ) (m a : ℕ)
    (hh : 0 < h) (hhY : h ≤ Y) :
    ‖(centeredOnResidue (interior Y η) m a h : ℂ)‖ ≤ 1 + |CI Y η| := by
  have hs : (interior Y η).filter (fun q => q ∣ h) ⊆ large Y h := by
    intro q hq
    simp only [interior, large, mem_filter, Nat.mem_primesLE] at hq ⊢
    have hp : q.Prime := by tauto
    have hd : q ∣ h := by tauto
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hh.ne'⟩, by tauto⟩
  have h1 : F Y η h ≤ 1 := by
    unfold F
    exact_mod_cast (card_le_card hs).trans (card_large_le_one hh hhY)
  rw [Complex.norm_real, Real.norm_eq_abs, centeredOnResidue_interior]
  split
  · refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rwa [abs_of_nonneg (show 0 ≤ F Y η h by unfold F; positivity)]
  · rw [abs_zero]; positivity




theorem eventually_actualMarkedCRT {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (N : ℕ) (P : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y → ∀ (η : ℝ) (I T : Finset ℕ),
      I ⊆ range N → T ⊆ I → ∀ (L R m a : ℕ), L < R → R ≤ Y → 0 < m → m^2 ≤ Y →
      ∀ v : ℝ,
      ‖∑ h ∈ Ioc L R, (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ)) *
          (markingWeight (localBands κ x) I T h : ℂ)‖ ≤
        sieveCount ((activeBands I T).biUnion (localBands κ x)) (bandTailOrder N x P) *
        crtBudget (interior Y η) L R v +
        (1 + |CI Y η|) * ((R:ℝ) / Real.log (x:ℝ) ^ P) := by
  filter_upwards [eventually_markingWeight_trunc hκ P, eventually_localBands_bounds hκ hκ₁ N]
    with x ht hb Y hxY η I T hI hT L R m a hLR hRY hm hmY v
  apply ht N I T hI hT L R _ _ _ (by positivity)
  · intro h hh
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hh
    rw [norm_mul, mellinPhase_norm, one_mul]
    exact centeredOnResidue_interior_norm η m a (Nat.zero_lt_of_lt hl) (hr.trans hRY)
  intro u hu
  let S := (activeBands I T).biUnion (localBands κ x)
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p ∧ p^2 ≤ Y := by
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
    exact ⟨hb.1.prime i p hp, (hb.2 i (hI (activeBands_subset hT hi)) p hp).2.2.trans hxY⟩
  refine trunc_crt (interior Y η) S a _ hLR hm (fun p h => (hp p h).1) ?_ v u hu
  intro q hq
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  have hq' := (Nat.mem_primesLE.mp hq).2
  have hlt : m < q := by
    by_contra! he
    exact (not_le_of_gt hs.1) ((Nat.pow_le_pow_left he 2).trans hmY)
  refine ⟨hq'.pos, (hq'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt)).symm, ?_⟩
  intro p hh
  apply (Nat.coprime_primes (hp p hh).1 hq').mpr
  rintro rfl
  exact (not_le_of_gt hs.1) (hp p hh).2

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset
open scoped BigOperators Classical

theorem sieveCount_exp (S : Finset ℕ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hs : (S.card:ℝ) ≤ Real.exp t) :
    sieveCount S k ≤ Real.exp ((k:ℝ)*(1+t)) := by
  have hu (j : ℕ) (hj : j ∈ range (k+1)) :
      ((S.powersetCard j).card:ℝ) ≤ Real.exp ((k:ℝ)*t) := by
    rw [card_powersetCard]
    calc
      _ ≤ (S.card:ℝ)^j := by exact_mod_cast Nat.choose_le_pow S.card j
      _ ≤ (Real.exp t)^j := pow_le_pow_left₀ (by positivity) hs j
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)) ht
  unfold sieveCount
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem localBands_card_exp (N x : ℕ) (κ : ℝ) {I : Finset ℕ} (hI : I ⊆ range N)
    (hw : 0 ≤ bandWidth κ x) :
    ((I.biUnion (localBands κ x)).card:ℝ) ≤ Real.exp ((2 * (16:ℝ)^N)*bandWidth κ x) := by
  let y := Real.exp ((2 * (16:ℝ)^N)*bandWidth κ x)
  have hs : I.biUnion (localBands κ x) ⊆ Ioc 0 ⌊y⌋₊ := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    have hp' := mem_canonicalBand.mp (show p ∈ canonicalBand (bandWidth κ x) i from hp)
    apply mem_Ioc.mpr
    refine ⟨hp'.1.pos, Nat.le_floor (hp'.2.2.trans (Real.exp_le_exp.mpr ?_))⟩
    unfold canonicalBandScale
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (mem_range.mp (hI hi)).le)
      (by norm_num : (0:ℝ) ≤ 2)) hw
  have hh := card_le_card hs
  rw [Nat.card_Ioc, Nat.sub_zero] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (Real.exp_pos _).le)


theorem eventually_bandTailOrder_exp {κ ε : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hε : 0 < ε) (N : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ x : ℕ in atTop,
     (bandTailOrder N x P : ℝ)*(1+(2*(16:ℝ)^N)*bandWidth κ x) ≤ Real.log (x:ℝ)*ε := by
  let b : ℝ := 2 * 16^N
  let a := Real.exp 1 * ((N:ℝ) * (2 * Real.log 2))
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 ≤ a := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold a; positivity
  let C := (a + P + 1)*(1+b)
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound := (isLittleO_log_rpow_atTop (sub_pos.mpr hκ₁)).bound (div_pos hε hC)
  filter_upwards [ht.eventually hbound, ht.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop 1] with x hx hL hll hw
  let L := Real.log (x:ℝ)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hll' : 1 ≤ Real.log L := hll
  change ‖Real.log L‖ ≤ ε / C * ‖L ^ (1 - κ)‖ at hx
  rw [Real.norm_of_nonneg (zero_le_one.trans hll'), Real.norm_of_nonneg
    (Real.rpow_nonneg hL'.le _)] at hx
  have hk : (bandTailOrder N x P : ℝ) ≤ (a+P+1)*Real.log L := by
    have hll0 := zero_le_one.trans hll'
    unfold bandTailOrder
    change (⌈a + Real.log L * P⌉₊:ℝ) ≤ _
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith only [hll', ha]
  have hw' : (1 + b*bandWidth κ x) ≤ (1+b)*bandWidth κ x := by linarith
  change (bandTailOrder N x P:ℝ)*(1+b*bandWidth κ x) ≤ L*ε
  have hw0 : 0 ≤ bandWidth κ x := zero_le_one.trans hw
  calc
    _ ≤ ((a+P+1)*Real.log L)*((1+b)*bandWidth κ x) :=
      mul_le_mul hk hw' (by positivity) ((Nat.cast_nonneg _).trans hk)
    _ = C * Real.log L * L ^ κ := by
      change _ * ((1+b) * L^κ) = _
      unfold C; ring
    _ ≤ C * (ε / C * L ^ (1-κ)) * L^κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC.le) (by positivity)
    _ = L * ε := by
      rw [← mul_assoc C, mul_div_cancel₀ _ hC.ne', mul_assoc, ← Real.rpow_add hL',
        sub_add_cancel, Real.rpow_one, mul_comm]

theorem eventually_sieveCount_rpow {κ ε : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hε : 0 < ε) (N : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ x : ℕ in atTop, ∀ I ⊆ range N,
      sieveCount (I.biUnion (localBands κ x)) (bandTailOrder N x P) ≤ (x:ℝ)^ε := by
  filter_upwards [eventually_bandTailOrder_exp hκ hκ₁ hε N hP, eventually_gt_atTop (0:ℕ),
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop 0] with x hx hx0 hw I hI
  rw [Real.rpow_def_of_pos (by exact_mod_cast hx0 : 0 < (x:ℝ))]
  refine (sieveCount_exp _ _ _ ?_ (localBands_card_exp N x κ hI hw)).trans (Real.exp_le_exp.mpr hx)
  positivity
end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

theorem interior_card_cut (Y : ℕ) (η : ℝ) :
    ((interior Y η).card:ℝ) ≤ (Y:ℝ) ^ (1-η) := by
  have hsub : interior Y η ⊆ Ioc 0 ⌊cut Y η⌋₊ := by
    intro q hq
    obtain ⟨hq, -, hcut⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hq).2.pos, Nat.le_floor hcut⟩
  have hh := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by unfold cut; positivity))

theorem interior_harmonic_card (Y : ℕ) (η : ℝ) :
    (∑ q ∈ interior Y η, (1:ℝ)/q) ≤ ((interior Y η).card:ℝ) := by
  calc
    _ ≤ ∑ _q ∈ interior Y η, (1:ℝ) := by
      apply sum_le_sum
      intro q hq
      have hp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      exact div_le_self zero_le_one (by exact_mod_cast hp.one_le)
    _ = _ := by simp

theorem eventually_crtBudget_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ (L R : ℕ), L < R → R ≤ Y →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
        crtBudget (interior Y η) L R v ≤ (Y:ℝ)^(1-3*(η/5)) := by
  have he : 0 < η/5 := by positivity
  have ht : Tendsto (fun Y : ℕ => Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop he).bound (show (0:ℝ)<1/6 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, ht.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with Y hs hlog hY L R hLR hRY v hv
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY.le
  have hy0 := zero_lt_one.trans_le hy
  have hp : 1 ≤ (Y:ℝ)^(η/5) := Real.one_le_rpow hy he.le
  change ‖Real.log (Y:ℝ)‖ ≤ 1/6 * ‖(Y:ℝ)^(η/5)‖ at hs
  rw [Real.norm_of_nonneg (zero_le_one.trans hlog), Real.norm_of_nonneg
    (Real.rpow_nonneg hy0.le _)] at hs
  have hlog' : Real.log ((R:ℝ)/(L+1)) ≤ Real.log (Y:ℝ) := by
    have hr : 0 < (R:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hLR
    exact Real.log_le_log (by positivity)
      ((div_le_self hr.le (by simp)).trans (by exact_mod_cast hRY))
  have hc : ((interior Y η).card : ℝ) + (∑ q ∈ interior Y η, (1:ℝ)/q) ≤
      2 * (Y:ℝ)^(1-η) := by
    linarith only [interior_harmonic_card Y η, interior_card_cut Y η]
  have h2 : 1 + 2 * |v| * Real.log ((R:ℝ)/(L+1)) ≤
      3 * (Y:ℝ)^(η/5) * Real.log (Y:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 2*|v|)
    have h3 := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hlog)
    have h4 := one_le_mul_of_one_le_of_one_le hp hlog
    linarith only [h1,h3,h4]
  unfold crtBudget
  calc
    _ ≤ (2 * (Y:ℝ)^(1-η)) * (3 * (Y:ℝ)^(η/5) * Real.log (Y:ℝ)) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((interior Y η).card : ℝ) +
       (∑ q ∈ interior Y η, (1:ℝ)/q))).trans
        (mul_le_mul_of_nonneg_right hc (by have := zero_le_one.trans hlog; positivity))
    _ = (Y:ℝ)^(1-η) * (Y:ℝ)^(η/5) * (6 * Real.log (Y:ℝ)) := by ring
    _ ≤ (Y:ℝ)^(1-η) * (Y:ℝ)^(η/5) * (Y:ℝ)^(η/5) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
    _ = _ := by rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; ring



theorem eventually_lowMellin_marked {κ η P : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R m a : ℕ), L < R → R ≤ Y → (Y:ℝ)^(1-η/5) ≤ R → 0 < m → m^2 ≤ Y →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
      ‖∑ h ∈ Ioc L R, (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ)) *
          (markingWeight (localBands κ x) I T h : ℂ)‖ ≤
        C * ((R:ℝ) / Real.log (x:ℝ) ^ P) := by
  obtain ⟨B,hB,hbound⟩ := center_factor_bounded η
  have he : 0 < η/5 := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop P he).bound zero_lt_one
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (eventually_crtBudget_rpow hη)
  refine ⟨1+B, by positivity, ?_⟩
  filter_upwards [eventually_actualMarkedCRT hκ hκ₁ N P,
    eventually_sieveCount_rpow hκ hκ₁ he N hP, eventually_ge_atTop Y₀,
    eventually_ge_atTop (4:ℕ), tendsto_natCast_atTop_atTop.eventually hsmall]
    with x ha hs hx₀ hx4 hxlog Y hxY I T hI hT L R m a hLR hRY hbig hm hmY v hv
  have hx : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hy : 0 < (Y:ℝ) := (zero_lt_one.trans hx).trans_le (by exact_mod_cast hxY)
  have hl := Real.log_pos hx
  have hxY' : (x:ℝ)^(η/5) ≤ (Y:ℝ)^(η/5) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxY) he.le
  change ‖Real.log (x:ℝ)^P‖ ≤ 1 * ‖(x:ℝ)^(η/5)‖ at hxlog
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hxlog
  refine (ha Y hxY η I T hI hT L R m a hLR hRY hm hmY v).trans ?_
  rw [add_mul 1 B, one_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (hbound Y (hx4.trans hxY)) (by positivity))
  have hS := (hs (activeBands I T) ((activeBands_subset hT).trans hI)).trans hxY'
  have hC := hY₀ Y (hx₀.trans hxY) L R hLR hRY v hv
  refine (mul_le_mul hS hC (crtBudget_nonneg _ hLR v) (by positivity)).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < Real.log (x:ℝ)^P)).mpr
  refine (mul_le_mul_of_nonneg_left (hxlog.trans hxY') (by positivity)).trans ?_
  rw [← Real.rpow_add hy, ← Real.rpow_add hy,
    show η/5 + (1-3*(η/5)) + η/5 = 1-η/5 by ring]
  exact hbig
end SmoothPred

end


section
namespace SmoothPred
open Filter Finset L5
open scoped BigOperators Classical

theorem marked_complex_abel {L R : ℕ} (hLR : L < R) (u W : ℕ → ℂ)
    (C : ℝ) (hp : ∀ t, L ≤ t → t ≤ R → ‖∑ h ∈ Ioc L t, u h‖ ≤ C) :
    ‖∑ h ∈ Ioc L R, W h * u h‖ ≤
      C * (‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖) := by
  let g (h : ℕ) := if L < h then u h else 0
  have hg (t : ℕ) : (∑ h ∈ range (t+1), g h) = ∑ h ∈ Ioc L t, u h := by
    have he : ((range (t+1)).filter fun h => L < h) = Ioc L t := by
      ext h
      simp only [mem_filter, mem_range, mem_Ioc, Nat.lt_succ_iff, and_comm]
    unfold g
    rw [← sum_filter, he]
  have hg' : (∑ h ∈ Ioc L R, W h * g h) = ∑ h ∈ Ioc L R, W h * u h :=
    sum_congr rfl fun h hh => by simp [g, (mem_Ioc.mp hh).1]
  have ha := sum_Ioc_by_parts (R := ℂ) W g hLR
  simp only [smul_eq_mul, hg, hg', Ioc_eq_empty_of_le le_rfl, sum_empty, mul_zero, sub_zero] at ha
  rw [ha]
  refine (norm_sub_le ..).trans ?_
  calc
    _ ≤ ‖W R‖ * C + ∑ h ∈ Ioc L (R-1), ‖W (h+1)-W h‖ * C := by
      rw [Complex.norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (hp R hLR.le le_rfl) (norm_nonneg _))
        ((norm_sum_le _ _).trans ?_)
      exact sum_le_sum fun h hh => by
        rw [Complex.norm_mul]
        have hs := (mem_Ioc.mp hh)
        exact mul_le_mul_of_nonneg_left (hp h hs.1.le (hs.2.trans (Nat.sub_le ..))) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

theorem marked_reverse_prefix {H : ℕ} (u : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ t, t < H → ‖∑ h ∈ Ioc t H, u h‖ ≤ C) (L R : ℕ) (hLR : L ≤ R) (hR : R ≤ H) :
    ‖∑ h ∈ Ioc L R, u h‖ ≤ 2*C := by
  have hp' (t : ℕ) (ht : t ≤ H) : ‖∑ h ∈ Ioc t H, u h‖ ≤ C := by
    rcases ht.eq_or_lt with rfl|hlt
    · simpa using hC
    · exact hp _ hlt
  have hde : (∑ h ∈ Ioc L R, u h) + ∑ h ∈ Ioc R H, u h = ∑ h ∈ Ioc L H, u h := by
    rw [← sum_union]
    · congr 1
      ext i
      simp only [mem_union, mem_Ioc]
      omega
    · exact disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  rw [eq_sub_of_add_eq hde]
  simpa only [two_mul] using (norm_sub_le _ _).trans
    (add_le_add (hp' L (hLR.trans hR)) (hp' R hR))

noncomputable def markedMellinWeight (Y : ℕ) (η v : ℝ) (B : ℕ → Finset ℕ)
    (I T : Finset ℕ) (h : ℕ) : ℂ :=
  mellinPhase v h * ((F Y η h - CI Y η : ℝ) : ℂ) * (markingWeight B I T h : ℂ)

theorem marked_periodic_reindex (Y : ℕ) (η v : ℝ) (B : ℕ → Finset ℕ)
    (I T : Finset ℕ) (h m : ℕ) (hm : 0 < m) (θ : ℕ → ℂ) :
    θ (h % m) * markedMellinWeight Y η v B I T h =
    ∑ a ∈ range m, θ a * (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ) *
          (markingWeight B I T h : ℂ)) := by
  rw [sum_eq_single_of_mem (h % m) (mem_range.mpr (Nat.mod_lt _ hm))]
  · have hc : h ≡ h % m [MOD m] := by simp [Nat.ModEq]
    rw [centeredOnResidue_interior, ite_eq_left hc]
    rfl
  · intro a ha hne
    have hc : ¬ h ≡ a [MOD m] := fun he => hne (by
      unfold Nat.ModEq at he
      rwa [Nat.mod_eq_of_lt (mem_range.mp ha), eq_comm] at he)
    simp [centeredOnResidue_interior,hc]

theorem eventually_lowMellin_periodic_abel {κ η P : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R H m : ℕ), L < R → R ≤ H → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → m^2 ≤ Y → ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
      ∀ θ : ℕ → ℂ, (∀ a ∈ range m, ‖θ a‖ ≤ 1) → ∀ W : ℕ → ℂ,
      ‖∑ h ∈ Ioc L R, W h * (θ (h % m) * markedMellinWeight Y η v (localBands κ x) I T h)‖ ≤
        (m:ℝ) * (C * ((H:ℝ) / Real.log (x:ℝ) ^ P)) *
          (‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖) := by
  obtain ⟨C,hC,hc⟩ := eventually_lowMellin_marked hκ hκ₁ hη hP N
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY I T hI hT
    L R H m hLR hRH hHY hH hm hmY v hv θ hθ W
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  apply marked_complex_abel hLR
  intro t hLt htR
  simp_rw [marked_periodic_reindex Y η v (localBands κ x) I T _ m hm θ]
  rw [sum_comm]
  let D := C * ((H:ℝ)/Real.log (x:ℝ)^P)
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ _a ∈ range m, 2*D := by
      apply norm_sum_le_of_le
      intro a ha
      rw [← mul_sum, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hθ a ha)).trans ?_
      apply marked_reverse_prefix (H := H) _ hD _ L t hLt (htR.trans hRH)
      exact fun l hl => hx Y hxY I T hI hT l H m a hl hHY hH hm hmY v hv
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; unfold D; ring

end SmoothPred

end
