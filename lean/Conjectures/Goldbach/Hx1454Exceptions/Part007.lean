import Conjectures.Goldbach.Hx1454Exceptions.Part005
import Conjectures.Goldbach.Hx1454Exceptions.Part006

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.DampedAbel -/
section
namespace HXEX19.Damped

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem abel (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (h : w N = 0) :
    ∑ j ∈ range N, (w j : ℂ) * a j =
      ∑ m ∈ range N, ((w m : ℂ) - (w (m+1) : ℂ)) * ∑ j ∈ range (m+1), a j := by
  let v (j : ℕ) := (w j : ℂ) * ∑ k ∈ range j, a k
  have ht : ∑ j ∈ range N, (v (j+1) - v j) = 0 := by
    rw [sum_range_sub]
    simp [v,h]
  conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold v
  rw [sum_range_succ]
  ring

variable {ψ : ℝ → ℝ} {K : ℝ≥0} {X : ℕ}

theorem abel_energy (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hX : 0 < X) (a : ℕ → ℂ) :
    ‖∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) * a j‖^2 ≤
      (K:ℝ)^2 / X * ∑ m ∈ range (4*X), ‖∑ j ∈ range (m+1), a j‖^2 := by
  let w (j : ℕ) := ψ ((j:ℝ)/(4*X))
  let d (j : ℕ) := (w j : ℂ) - (w (j+1) : ℂ)
  let p (m : ℕ) := ∑ j ∈ range (m+1), a j
  have h4 : 0 < 4*(X:ℝ) := by positivity
  have he : w (4*X) = 0 := by
    apply hψ.zero
    push_cast
    exact (one_le_div h4).mpr le_rfl
  have hm (m : ℕ) (h : m ≤ 4*X) : (m:ℝ)/(4*X) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one h4).mpr (by exact_mod_cast h)⟩
  have hd (m : ℕ) (h : m ∈ range (4*X)) : ‖d m‖ ≤ (K:ℝ)/(4*X) := by
    have hl := mem_range.mp h
    have hh := hK.dist_le_mul _ (hm m hl.le) _ (hm (m+1) hl)
    rw [Real.dist_eq, Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div,
      show (m:ℝ) - (m + 1) = -1 by ring, abs_div, abs_neg, abs_one, abs_of_pos h4,
      ← mul_div_assoc, mul_one] at hh
    unfold d
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold w
    push_cast
    exact hh
  have hb : ∑ m ∈ range (4*X), ‖d m‖^2 ≤ (K:ℝ)^2 / X := by
    apply (sum_le_sum fun m h => pow_le_pow_left₀ (norm_nonneg _) (hd m h) 2).trans
    rw [sum_const, nsmul_eq_mul, card_range]
    push_cast
    field_simp
    nlinarith [sq_nonneg (K:ℝ)]
  change ‖∑ j ∈ range (4*X), (w j : ℂ) * a j‖^2 ≤ _
  rw [abel a w _ he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq (range (4*X)) (fun m => ‖d m‖) (fun m => ‖p m‖)).trans
  exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)

theorem cutoff_bound (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hX : 4096 ≤ X) {a : ℕ → ℂ} (ha : Summable (fun n => ‖damp X a n‖))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s : ℝ, ‖positiveFrequencySeries (damp X a) (s : AddCircle (1:ℝ))‖ ≤
      C * (X:ℝ) ^ (2/3 : ℝ) * (X:ℝ) ^ (1/144 : ℝ) * Real.sqrt (1 + X * |s|)) :
    ‖∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) * a j‖ ≤
      (K:ℝ) * Real.exp 4 * 68 * C * (X:ℝ) ^ (65/96 : ℝ) := by
  have hX' : 4096 ≤ (X:ℝ) := by exact_mod_cast hX
  have hxn : 0 < X := by omega
  have hx : 0 < (X:ℝ) := by positivity
  have he : ((X:ℝ) ^ (2/3 : ℝ))^2 * ((X:ℝ) ^ (1/144 : ℝ))^2 * (X:ℝ) ^ (1/144 : ℝ) =
      ((X:ℝ) ^ (65/96 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (abel_energy hψ hK hxn a).trans
  apply (mul_le_mul_of_nonneg_left ((prefix_energy hx ha (4*X) (by push_cast; exact le_rfl)).trans
    (mul_le_mul_of_nonneg_left (weighted_integral hX' h) (sq_nonneg _))) (by positivity)).trans
  calc
    _ = 4608 * ((K:ℝ) * Real.exp 4 * C)^2 * (((X:ℝ) ^ (2/3 : ℝ))^2 *
          ((X:ℝ) ^ (1/144 : ℝ))^2 * (X:ℝ) ^ (1/144 : ℝ)) := by field_simp
    _ ≤ 68^2 * ((K:ℝ) * Real.exp 4 * C)^2 * ((X:ℝ) ^ (65/96 : ℝ))^2 := by
      rw [he]
      gcongr
      norm_num
    _ = _ := by ring

end HXEX19.Damped
end

/- Goldbach19.DampedShort -/
section
namespace HXEX19.Damped

open GoldbachDensity GoldbachDensityCircle ExtendedModel ArcChoice ArithmeticFunction
open AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def atom (i : ℕ × ℕ) (b : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (vonMangoldt n : ℂ) * fourier (n : ℤ) ((b + arcCenter i : ℝ) : AddCircle (1:ℝ)) -
      amplitude i.1 * fourier (n : ℤ) (b : AddCircle (1:ℝ))

theorem atom_series {X : ℝ} (hx : 1 ≤ X) (i : ℕ × ℕ) (b : ℝ) (t : AddCircle (1:ℝ)) :
    Summable (fun n => ‖damp X (atom i b) n‖) ∧
    positiveFrequencySeries (damp X (atom i b)) t = error X i b t := by
  let v (n : ℕ) := mangoldtWeight X n *
    fourier (n:ℤ) (t + ((b + arcCenter i : ℝ) : AddCircle (1:ℝ)))
  let w (n : ℕ) := (rate X : ℂ)^n * fourier (n:ℤ) (t + (b : AddCircle (1:ℝ)))
  have hx' : 0 < X := by linarith
  have hv : Summable v := Summable.of_norm (by simpa [v] using mangoldtWeight_summable hx)
  have hw : Summable w := Summable.of_norm (by simpa [w] using geom_summable hx')
  have hd := hv.sub (hw.mul_left (amplitude i.1))
  have he (n : ℕ) : damp X (atom i b) n * fourier (n:ℤ) t =
      if n = 0 then 0 else v n - amplitude i.1 * w n := by
    by_cases h : n = 0
    · simp [h,damp,atom]
    rw [ite_eq_right h, damp, atom, ite_eq_right h]
    simp only [v,w,mangoldtWeight,← rate_pow,Complex.ofReal_mul,Complex.ofReal_pow,
      fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    ring
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hd.norm
    intro n
    have hn := congrArg norm (he n)
    simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] at hn
    rw [hn]
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · exact le_rfl
  have hz : v 0 - amplitude i.1 * w 0 = -amplitude i.1 := by
    simp [v,w,mangoldtWeight]
  have H := hd.tsum_eq_add_tsum_ite 0
  rw [hv.tsum_sub (hw.mul_left _), tsum_mul_left, hz] at H
  rw [error, ← geom_eq hx', positiveFrequencySeries]
  simp_rw [he]
  change _ = (∑' n, v n) - amplitude i.1 * ((∑' n, w n) - 1)
  linear_combination -H

variable {ψ : ℝ → ℝ} {X : ℕ}

theorem atom_sum (hψ : Cutoff ψ) (hx : 0 < X) (cell : AddCircle (1:ℝ) → ℕ × ℕ)
    (t : AddCircle (1:ℝ)) :
    discrepancy ψ X cell t = ∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) *
      atom (cell t) (arcCoordinate (cell t) t) j := by
  let i := cell t
  have ht := lift_arcCoordinate i t
  have hb : t - (arcCenter i : AddCircle (1:ℝ)) = (arcCoordinate i t : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_add] at ht
    exact sub_eq_of_eq_add ht.symm
  have hz (j : ℕ) (hj : j ∉ range (4*X)) : weights ψ X j = 0 := by
    have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
    simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]
  rw [discrepancy,localModel,positiveFrequencySeries, positiveFrequencySeries,
    tsum_eq_sum (s := range (4*X)) (fun j hj => by simp [primeWeights,hz j hj]),
    tsum_eq_sum (s := range (4*X)) (fun j hj => by simp [hz j hj]), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = 0
  · simp [h,primeWeights,weights,atom]
  simp only [atom, h, ite_false, primeWeights, weights]
  unfold i at ht hb
  rw [ht,hb]
  unfold amplitude
  ring

theorem short_error_lipschitz (hg : DirichletGRH) (hψ : Cutoff ψ)
    {K : ℝ≥0} (hK : LipschitzOnWith K ψ (Set.Icc 0 1)) : ShortError ψ := by
  obtain ⟨C,hc,h⟩ := shifted hg
  refine ⟨(K:ℝ) * Real.exp 4 * 68 * C, 4096, ?_⟩
  intro X hX t hs
  have hx : 0 < X := by omega
  have hX' : 4096 ≤ (X:ℝ) := by exact_mod_cast hX
  have h1 : 1 ≤ (X:ℝ) := by linarith
  let i := pick (order X) t
  let b := arcCoordinate i t
  have hq := order_ge_two hx
  obtain ⟨hi, _, _, ha⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 t).1
  rw [atom_sum hψ hx]
  apply cutoff_bound hψ hK hX (atom_series h1 i b 0).1 hc.le
  intro s
  rw [(atom_series h1 i b _).2]
  exact h X i b s hX' hi ha hs.1 hs.2

theorem short_error (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) : ShortError ψ := by
  obtain ⟨_,hK⟩ := hreg.exists_lipschitzOnWith (by simp) (convex_Icc 0 1) isCompact_Icc
  exact short_error_lipschitz hg hψ hK

end HXEX19.Damped
end

/- Goldbach19.AllModels -/
section
namespace HXEX19.ArcChoice

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def signal (ψ : ℝ → ℝ) (X : ℕ) :=
  positiveFrequencySeries (primeWeights ψ X)

def dominant (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) : Prop :=
  ∀ j ∈ majorArcIndices (4 * X), 2 * ‖localModel ψ X (fun _ => j) t‖ ≤ ‖signal ψ X t‖

variable {ψ : ℝ → ℝ} {X : ℕ} {t : AddCircle (1:ℝ)}

theorem high_avoids_all (hx : 0 < X) (ht : t ∈ highMinor ψ X)
    (j : ℕ × ℕ) (hj : j ∈ majorArcIndices (4*X)) : ¬ Short X j t := by
  intro h
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hq : j.1 ≤ order X := by
    apply Nat.le_floor
    apply h.1.trans
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/3 ≤ 1/2)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  obtain ⟨hi, _, ha, hg⟩ := mem_majorArcIndices.mp hj
  exact ht.2 j (mem_majorArcIndices.mpr ⟨hi, hq, ha, hg⟩) h

theorem high_dominant (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t ∈ highMinor ψ X, dominant ψ X t := by
  obtain ⟨C,hC,hφ⟩ := totient_ratio_bound (by norm_num : (0:ℝ)<1/192)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/192)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hpow.eventually (eventually_ge_atTop (8*C*4^(1/192:ℝ))))
  refine ⟨max 1 N, ?_⟩
  intro X hX t ht j hj
  have hx : 0 < X := (le_max_left _ _).trans hX
  have hx' : 0 < (X:ℝ) := by positivity
  obtain ⟨hi, hq, _, _⟩ := mem_majorArcIndices.mp hj
  have hp : 8*C*4^(1/192:ℝ) ≤ (X:ℝ)^(1/192:ℝ) := hN X ((le_max_right _ _).trans hX)
  have hr : (j.1 : ℝ) / j.1.totient ≤ C * (4*(X:ℝ))^(1/192:ℝ) :=
    (hφ j.1 hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by norm_num)) hC.le)
  apply le_trans _ (show (X:ℝ) ^ (65/96:ℝ) ≤ ‖signal ψ X t‖ from ht.1.le)
  rw [localModel, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1)
    (Nat.cast_nonneg _)) (kernel_outside hψ hm hx (high_avoids_all hx ht j hj))
    (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ = 8 * ((j.1:ℝ) / j.1.totient) * (X:ℝ)^(2/3:ℝ) := by ring
    _ ≤ 8 * (C * (4*(X:ℝ))^(1/192:ℝ)) * (X:ℝ)^(2/3:ℝ) := by gcongr
    _ = 8*C*4^(1/192:ℝ) * ((X:ℝ)^(1/192:ℝ) * (X:ℝ)^(2/3:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
      ring
    _ ≤ (X:ℝ)^(1/192:ℝ) * ((X:ℝ)^(1/192:ℝ) * (X:ℝ)^(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add hx', ← Real.rpow_add hx']; norm_num

end HXEX19.ArcChoice
end

/- Goldbach19.Levels -/
section
namespace HXEX19.Levels

open Finset

variable {ι : Type*} {f : ι → ℝ} {B : ℝ}

private theorem weak (hb : 0 ≤ B) (s : Finset ι)
    (h : ∀ t ⊆ s, ∀ V : ℝ, 0 < V → (∀ j ∈ t, V ≤ f j ∧ f j < 2 * V) →
      (t.card : ℝ) * V^4 ≤ B) :
    ∀ W : ℝ, 0 < W → (∀ j ∈ s, W ≤ f j) → (s.card : ℝ) * W^4 ≤ 2*B := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W hW hs
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image f hne
      have hpos := hW.trans_le (hs _ hi)
      let t := s.filter fun j => f j < 2*f i
      let u := s.filter fun j => ¬ f j < 2*f i
      have hu : u ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi,by simp [hi,show f i < 2*f i by linarith]⟩
      have ht := h t (filter_subset _ _) (f i) hpos (fun j hj =>
        ⟨hm j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)
      have hu' := ih u hu (fun v hv => h v (hv.trans hu.1)) (2 * f i)
        (by positivity) (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
      have hc : (t.card:ℝ) + u.card = s.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := s) (fun j => f j < 2*f i)
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le (hs i hi) 4)
        (Nat.cast_nonneg s.card)).trans
      rw [← hc]
      linarith only [ht,hu',hb]
    · simp [not_nonempty_iff_eq_empty.mp hne,hb]

theorem sum_fourth (hb : 0 ≤ B) (s : Finset ι) (hp : ∀ j ∈ s, 0 < f j)
    (h : ∀ t ⊆ s, ∀ V : ℝ, 0 < V → (∀ j ∈ t, V ≤ f j ∧ f j < 2 * V) →
      (t.card : ℝ) * V^4 ≤ B) :
    ∑ j ∈ s, (f j)^4 ≤ 2*B * (harmonic s.card : ℝ) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image f hne
      have hit := erase_ssubset hi
      have hw := weak hb s h (f i) (hp _ hi) hm
      have hsum := ih _ hit (fun j hj => hp j (hit.1 hj)) (fun v hv => h v (hv.trans hit.1))
      have hc := card_erase_add_one hi
      have hval : (f i)^4 ≤ 2*B / ((s.erase i).card + 1 : ℝ) := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm, ← Nat.cast_succ, Nat.succ_eq_add_one, hc]
        exact hw
      rw [← sum_erase_add s _ hi, ← hc, harmonic_succ]
      push_cast
      rw [mul_add, ← div_eq_mul_inv]
      exact add_le_add hsum hval
    · simp [not_nonempty_iff_eq_empty.mp hne]

theorem bands (hb : 0 ≤ B) (s : Finset ι) {g : ι → ℝ} {R v : ℝ}
    (hg : ∀ j ∈ s, 1 ≤ g j ∧ g j ≤ R) (hR : 1 ≤ R)
    (h : ∀ t ⊆ s, ∀ P : ℝ, 1 ≤ P → (∀ j ∈ t, P ≤ g j ∧ g j < 2 * P) →
      (t.card : ℝ) * v ≤ B) :
    (s.card : ℝ) * v ≤ B * (1 + Real.log R / Real.log 2) := by
  classical
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices ∀ P : ℝ, 1 ≤ P → P ≤ R → (∀ j ∈ s, P ≤ g j) →
      (s.card : ℝ) * v ≤ B * (1 + (Real.log R - Real.log P) / Real.log 2) by
    simpa using this 1 le_rfl hR (fun j hj => (hg j hj).1)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro P hp hpr hs
    have hp0 : 0 < P := by linarith
    have hn := sub_nonneg.mpr (Real.log_le_log hp0 hpr)
    have he : B ≤ B * (1 + (Real.log R - Real.log P) / Real.log 2) :=
      le_mul_of_one_le_right hb (le_add_of_nonneg_right (div_nonneg hn h2.le))
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image g hne
      have hi' := (hg i hi).1
      let t := s.filter fun j => g j < 2 * g i
      let u := s.filter fun j => ¬ g j < 2 * g i
      have ht := h t (filter_subset _ _) (g i) hi' (fun j hj =>
        ⟨hm j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)
      have hc : (t.card:ℝ) + u.card = s.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := s) (fun j => g j < 2*g i)
      rw [← hc,add_mul]
      by_cases hu' : u.Nonempty
      · have hu : u ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
          ⟨i,hi,by simp [hi,show g i < 2*g i by linarith]⟩
        have hlo (j : ι) (hj : j ∈ u) : 2 * P ≤ g j :=
          (mul_le_mul_of_nonneg_left (hs i hi) (by norm_num : (0:ℝ) ≤ 2)).trans
            (le_of_not_gt (mem_filter.mp hj).2)
        obtain ⟨k,hk⟩ := hu'
        have hiu := ih u hu (fun j hj => hg j (hu.1 hj)) (fun w hw => h w (hw.trans hu.1))
          (2*P) (by linarith) ((hlo k hk).trans (hg k (hu.1 hk)).2) hlo
        apply (add_le_add ht hiu).trans_eq
        rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp0.ne']
        field_simp
        ring
      · rw [not_nonempty_iff_eq_empty.mp hu', card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact ht.trans he
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
      exact hb.trans he

end HXEX19.Levels
end

/- Goldbach19.GridCount -/
section
namespace HXEX19.ArcChoice

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def sample (X j : ℕ) : AddCircle (1:ℝ) := ((j:ℝ)/(4*X) : ℝ)

noncomputable def denominator (X : ℕ) (t : AddCircle (1:ℝ)) : ℝ :=
  ((pick (order X) t).1 : ℝ)

def peaks (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) : Set (AddCircle (1:ℝ)) :=
  highMinor ψ X ∩ {x | (X:ℝ) ^ (11/16 + δ/2) < ‖signal ψ X x‖}

def Block (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V P : ℝ) : Prop :=
  J ⊆ range (4*X) ∧ 0 < V ∧ 1 ≤ P ∧ ∀ j ∈ J,
    let x := t + sample X j
    (X:ℝ) ^ (11/16 + δ/2) < ‖signal ψ X x‖ ∧ dominant ψ X x ∧
    (V ≤ ‖signal ψ X x‖ ∧ ‖signal ψ X x‖ < 2*V) ∧
    P ≤ denominator X x ∧ denominator X x < 2*P

def GridCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P, Block ψ X δ t J V P →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {X : ℕ}

theorem integrate_samples (hx : 0 < X) {f : AddCircle (1:ℝ) → ℝ}
    (hf : Integrable f haarAddCircle) {B : ℝ}
    (h : ∀ t, ∑ j ∈ range (4*X), f (t + sample X j) ≤ B * (4*(X:ℝ))) :
    (∫ t, f t ∂haarAddCircle) ≤ B := by
  have hi (j : ℕ) (_ : j ∈ range (4*X)) :
      Integrable (fun t => f (t + sample X j)) haarAddCircle := hf.comp_add_right _
  have he := integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
  rw [integral_finsetSum _ hi,integral_const,probReal_univ,one_smul] at he
  simp only [integral_add_right_eq_self,sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,
    Nat.cast_ofNat] at he
  rw [mul_comm B] at he
  exact le_of_mul_le_mul_left he (by positivity)

private theorem denom_bounds (hx : 0 < X) (t : AddCircle (1:ℝ)) :
    1 ≤ denominator X t ∧ denominator X t ≤ 4*(X:ℝ) := by
  have h := order_ge_two hx
  obtain ⟨hp,hq,_⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 t).1
  unfold denominator
  constructor
  · exact_mod_cast hp
  · apply le_trans (Nat.cast_le.mpr hq)
    apply le_trans (Nat.floor_le (Real.sqrt_nonneg _))
    have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem level_bound {δ : ℝ} (hx : 0 < X)
    (hd : ∀ t ∈ highMinor ψ X, dominant ψ X t)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t J V P, Block ψ X δ t J V P → (J.card:ℝ) * V^4 ≤ B)
    (t : AddCircle (1:ℝ)) :
    (∑ j ∈ range (4*X), (peaks ψ X δ).indicator (fun x => ‖signal ψ X x‖^4) (t + sample X j))
      ≤ 2 * (B * (1 + Real.log (4*(X:ℝ)) / Real.log 2)) * (1 + Real.log (4*(X:ℝ))) := by
  let s := (range (4*X)).filter fun j => t + sample X j ∈ peaks ψ X δ
  let f (j : ℕ) := ‖signal ψ X (t + sample X j)‖
  let g (j : ℕ) := denominator X (t + sample X j)
  have h4 : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*X)
  have hs : s ⊆ range (4*X) := filter_subset _ _
  have he (j : ℕ) (hj : j ∈ s) : t + sample X j ∈ peaks ψ X δ := (mem_filter.mp hj).2
  have hp (j : ℕ) (hj : j ∈ s) : 0 < f j :=
    lt_trans (by positivity : 0 < (X:ℝ)^(65/96:ℝ)) (he j hj).1.1
  have hlog : 0 ≤ Real.log (4*(X:ℝ)) := Real.log_nonneg h4
  have hc : (harmonic s.card : ℝ) ≤ 1 + Real.log (4*(X:ℝ)) := by
    by_cases hz : s.card = 0
    · simp [hz,show 0 ≤ 1 + Real.log (4*(X:ℝ)) by linarith]
    have hn := card_le_card hs
    rw [card_range] at hn
    exact (harmonic_le_one_add_log _).trans (by
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hn)))
  have hi : 0 ≤ B * (1 + Real.log (4*(X:ℝ)) / Real.log 2) :=
    by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  simp only [Set.indicator_apply]
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hi))
  apply Levels.sum_fourth hi s hp
  intro J hJ V hV hval
  apply Levels.bands hb J (g := g) (fun j _ => denom_bounds hx _) h4
  intro L hL P hP hden
  apply h t L V P
  refine ⟨hL.trans (hJ.trans hs), hV, hP, ?_⟩
  intro j hj
  have ht := he j (hJ (hL hj))
  exact ⟨ht.2, hd _ ht.1, hval j (hL hj), hden j hj⟩

private theorem losses {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      2 * x ^ (19/8 + ε/2) * (1 + Real.log (4*x) / Real.log 2) * (1 + Real.log (4*x)) ≤
        C * x ^ (19/8 + ε) := by
  let A := 4 ^ (ε/4) / (ε/4)
  have hd : 0 < ε/4 := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2 * (1 + A/Real.log 2) * (1 + A), by positivity, ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  have hp := Real.one_le_rpow hx hd.le
  have hlog : Real.log (4*x) ≤ A * x^(ε/4) := by
    apply (Real.log_le_rpow_div (by positivity : 0 ≤ 4*x) hd).trans_eq
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
    unfold A
    ring
  have h1 : 1 + Real.log (4*x) / Real.log 2 ≤ (1 + A/Real.log 2) * x^(ε/4) := by
    apply (add_le_add hp (div_le_div_of_nonneg_right hlog h2.le)).trans_eq
    ring
  have h3 : 1 + Real.log (4*x) ≤ (1 + A) * x^(ε/4) := (add_le_add hp hlog).trans_eq (by ring)
  have h4 : 0 ≤ Real.log (4*x) := Real.log_nonneg (by linarith)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ 2 * x ^ (19/8 + ε/2))) h3 (by positivity) (by positivity)).trans_eq
  rw [show (19/8:ℝ) + ε = 19/8 + ε/2 + ε/4 + ε/4 by ring,
    Real.rpow_add hx' _ (ε/4), Real.rpow_add hx' (19/8+ε/2) (ε/4)]
  ring

private theorem low_integral (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) {δ : ℝ} :
    (∫ t in highMinor ψ X, ‖signal ψ X t‖^4 ∂haarAddCircle) ≤
      (∫ t in peaks ψ X δ, ‖signal ψ X t‖^4 ∂haarAddCircle) +
      4 * (X:ℝ)^(19/8 + δ) * Real.log (4*(X:ℝ))^2 := by
  let H := (X:ℝ) ^ (11/16 + δ/2)
  have he := highMinor_measurable hψ hx
  have hc : Continuous (signal ψ X) := series_continuous (primeWeights_summable hψ hx)
  have hp : MeasurableSet (peaks ψ X δ) :=
    he.inter (measurableSet_lt measurable_const hc.norm.measurable)
  have hi : Integrable (fun t => ‖signal ψ X t‖^4) haarAddCircle :=
    (hc.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun t => ‖signal ψ X t‖^2) haarAddCircle :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_indicator he, ← integral_indicator hp]
  apply (integral_mono (hi.indicator he) ((hi.indicator hp).add (hi2.const_mul (H^2))) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hi.indicator hp) (hi2.const_mul _), integral_const_mul]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left (prime_energy_log hψ hm hx) (sq_nonneg H)).trans_eq
    have hx' : 0 < (X:ℝ) := by positivity
    have hs : H^2 * (X:ℝ) = (X:ℝ)^(19/8 + δ) := by
      unfold H
      rw [← Real.rpow_mul_natCast hx'.le, show (19/8:ℝ) + δ = (11/16 + δ/2) * ↑(2:ℕ) + 1 by
        push_cast; ring, Real.rpow_add hx', Real.rpow_one]
    rw [← hs]
    ring
  intro t
  simp only [Pi.add_apply]
  by_cases ht : t ∈ highMinor ψ X
  · rw [Set.indicator_of_mem ht]
    by_cases h : H < ‖signal ψ X t‖
    · rw [Set.indicator_of_mem (show t ∈ peaks ψ X δ from ⟨ht,h⟩)]
      exact le_add_of_nonneg_right (by positivity)
    rw [Set.indicator_of_notMem (show t ∉ peaks ψ X δ from fun z => h z.2),zero_add]
    exact (show ‖signal ψ X t‖^4 = ‖signal ψ X t‖^2 * ‖signal ψ X t‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2) (sq_nonneg _))
  rw [Set.indicator_of_notMem ht,
    Set.indicator_of_notMem (show t ∉ peaks ψ X δ from fun z => ht z.1)]
  exact le_add_of_nonneg_right (by positivity)

theorem high_of_grid (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ}
    (hε : 0 < ε) (hg : GridCount ψ (ε/2)) : HighFourth ψ ε := by
  obtain ⟨K,hK,N,h⟩ := hg
  obtain ⟨M,hd⟩ := high_dominant hψ hm
  obtain ⟨C,hC,hc⟩ := losses hε
  refine ⟨(K+2)*C, max 1 (max N M), ?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hs : Continuous (signal ψ X) := series_continuous (primeWeights_summable hψ hx)
  have he : MeasurableSet (peaks ψ X (ε/2)) :=
    (highMinor_measurable hψ hx).inter (measurableSet_lt measurable_const hs.norm.measurable)
  have hi : Integrable (fun t => ‖signal ψ X t‖^4) haarAddCircle :=
    (hs.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpeak : (∫ t in peaks ψ X (ε/2), ‖signal ψ X t‖^4 ∂haarAddCircle) ≤
      K*C*(X:ℝ)^(19/8 + ε) := by
    rw [← integral_indicator he]
    apply integrate_samples hx (hi.indicator he)
    intro t
    apply (level_bound hx (hd X (by omega)) (by positivity) (h X (by omega)) t).trans
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc X h1) hK.le) (show 0 ≤ 4*(X:ℝ) by positivity)).trans_eq ?_)
    · exact le_of_eq (by ring)
    · ring
  apply (low_integral hψ hm hx (δ := ε/2)).trans
  have hl : 0 ≤ Real.log (4*(X:ℝ)) := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (4*(X:ℝ)) ≤ 1 + Real.log (4*(X:ℝ)) / Real.log 2 := by
    have hh : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact (le_div_iff₀ h2).mpr (mul_le_of_le_one_right hl hh)
  have hl2 := mul_le_mul hlog (le_add_of_nonneg_left zero_le_one : Real.log (4*(X:ℝ)) ≤
    1 + Real.log (4*(X:ℝ))) hl (by positivity)
  have hb := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 4*(X:ℝ)^(19/8+ε/2))
  linarith only [hpeak,hb,hc X h1]

end HXEX19.ArcChoice
end
