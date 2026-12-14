import Conjectures.Goldbach.Anon05Joint.AjBase
import Conjectures.Goldbach.Anon05Joint.AdADistance
import Conjectures.Goldbach.Anon05Sign.AsPFinish

open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05
namespace Large

open As05 Aj05Aux.Repel

lemma joint_gap {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-7/16:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-7/16:ℝ) * ↑(2:ℕ) + 1 = 1/8 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| →
      c * V X ^ (1/8:ℝ) ≤ D X (log X) X X (F u) 0 := by
  refine ⟨1/10^50,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually Repel.big,ht.eventually Repel.low,
    ht.eventually eventually_gap, (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop 1)] with X hbig hlow hl' hl u hu hs
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  change 1 ≤ log (log X) at hl
  obtain ⟨hg,hg'⟩ := joint_gap hl hl' hu hs
  unfold V
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using (show 1 ≤ log X by linarith),by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht',hper,hmul,hvan,hunit,rfl⟩
  have h : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hf : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hf⟩ := hf
    have hn := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
    linarith only [hlow q χ t u hg h hq₂ hf,hg',hn]
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hl
      (by norm_num : (1:ℝ)/8 ≤ 1)) (by positivity)) (hbig q χ m t u h hq₂ hm ht' hf)

lemma large_scales {c v l d : ℝ} (_hc : 0 < c) (hv : 1 ≤ v) (hl : 1 ≤ l)
    (he : log l = v) (hd : c*v^(1/8:ℝ) ≤ d)
    (hlog : log v ≤ (min (1/200000:ℝ) (c/40)*b/2)*v^(1/8:ℝ)) :
    v ^ (2/b) ≤ min (l^(1/200000:ℝ)) (exp (d/40)) := by
  have hv0 : 0 < v := by linarith
  have hl0 : 0 < l := by linarith
  have hb := b_pos
  have hu : log v * (2/b) ≤ min (1/200000:ℝ) (c/40)*v^(1/8:ℝ) := by
    rw [←mul_div_assoc,div_le_iff₀ hb]
    linarith only [hlog]
  have hlow := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hhigh := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [Real.rpow_def_of_pos hv0,Real.rpow_def_of_pos hl0,he]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith only [hlow,Real.rpow_le_self_of_one_le hv (by norm_num : (1/8:ℝ)≤1)]
  · linarith only [hhigh,hd]

lemma large_log (c : ℝ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, log (V X) ≤ min (1/200000:ℝ) (c/40)*b/2*(V X)^(1/8:ℝ) := by
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := b_pos
  have hpos : 0 < min (1/200000:ℝ) (c/40)*b/2 := by positivity
  filter_upwards [hV.eventually (eventually_ge_atTop 1),
    hV.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound hpos)]
    with X hX h
  have hv : 0 < V X := by linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (V X)^(1/8:ℝ))] at h
  exact (le_norm_self _).trans h

lemma phase_sum (s t : ℝ) {z : G} (h0 : z ≠ 0) (h1 : z+1 ≠ 0) :
    phase (s * (omega z : ℝ) + t * (omega (z+1) : ℝ)) = F s z * F t (z+1) := by
  rw [F,ite_eq_right h0,F,ite_eq_right h1,phase,phase,phase,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_corr (X : ℕ) (s t : ℝ) :
    cf X s t = corr X (F s) (F t) 1 1 0 / ((As05.S X).card : ℂ) := by
  unfold cf corr
  refine congrArg (fun c : ℂ => c / ((As05.S X).card : ℂ)) ?_
  rw [show coset (X : ℝ) 1 0 = disk X by simp [coset],
    As05.S_sum X (fun z => F s z * F t (z+1)) (by simp [F]) (by simp [F])]
  refine sum_congr rfl ?_
  intro w hw
  exact phase_sum s t (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2

lemma cf_swap {X : ℝ} (hx : 1 ≤ X) (s t : ℝ) :
    ‖corr X (F s) (F t) 1 1 0 - corr X (F t) (F s) (-1) 1 0‖ ≤ 200 * √X := by
  let f : G → ℂ := fun z => F t z * F s (z + -1)
  have hf : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    dsimp [f]
    rw [norm_mul]
    simpa using mul_le_mul ((F_B t).2.1 z) ((F_B s).2.1 (z + -1)) (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hx
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hs := disk_translate (zero_le_one.trans hx) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : G) : f (1+z) = F s z * F t (z+1) := by
    simp [f,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,f] using hs

lemma bound (hall : As05.AsDiskAll) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ u v : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| → ∀ η : G, N η = 1 →
        ‖corr X (F u) (F v) η 1 0‖ ≤ K * X / (V X)^2 := by
  obtain ⟨c,hc,hsep⟩ := lower
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u v hu hu' η hη
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast (show 3≤X by omega)
  have hl1 : 1 ≤ log (X:ℝ) := by linarith
  have hsep'' := hsep' u hu hu'
  let L := min ((log X)^(1/200000:ℝ)) (exp (D X (log X) X X (F u) 0 / 40))
  have hL : V X ^ (2/b) ≤ L := large_scales hc hv hl1 rfl hsep'' hlog
  have hb := b_pos
  have hL1 : 1 ≤ L^(1/100:ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hv (by positivity)).trans hL) (by norm_num)
  have hq := Real.rpow_le_self_of_one_le hl1 (by norm_num : (4/200000:ℝ)≤1)
  have hs' := As05.shift_size hx3 hl hs
  have hbase := hdisk X (log X) X X (F u) (F v) 0 0 hx3 (F_B _) (F_B _)
    (F_U _) hq hs' η 1 hη.ge (hη.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then F u z*F v (z+η) else 0‖/(π*X) ≤
    K*L^(-b) at hbase
  rw [corr_sum] at hbase
  have h := As05.shift_decay (by linarith : 0<(X:ℝ)) hK hv (by positivity) hL hbase
  rw [div_mul_cancel₀ _ hb.ne',Real.rpow_ofNat] at h
  exact h

end Large

theorem large (hall : As05.AsDiskAll) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ C / (V X)^2 := by
  obtain ⟨K,hK,hbound⟩ := Large.bound hall
  refine ⟨K+200, by positivity, ?_⟩
  filter_upwards [hbound, As05.log_bound 2, eventually_ge_atTop 10000,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 2))] with X hB hlog hx hl s t hs ht hu
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hlog' : 0 < log X := by linarith
  have hv : 0 < V X := log_pos (by linarith)
  have hV : V X ≤ log X := by unfold V; linarith [Real.log_le_sub_one_of_pos hlog']
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
  have hsize : (V X)^2 ≤ √(X:ℝ) := (pow_le_pow_left₀ hv.le hV 2).trans hlog
  have hb : ‖corr X (F s) (F t) 1 1 0‖ ≤ K * X / (V X)^2 + 200 * √(X:ℝ) := by
    rcases le_max_iff.mp hu with h|h
    · exact (hB s t hs h 1 N_one).trans (le_add_of_nonneg_right (by positivity))
    · rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (Large.cf_swap hx' s t) (hB t s ht h (-1) (by simp)))
  have hlb := As05.S_lower hx
  have hpos : 0 < ((As05.S X).card:ℝ) := by linarith
  rw [Large.cf_corr,norm_div,Complex.norm_natCast,div_le_iff₀ hpos]
  refine hb.trans ?_
  have hne : V X ^ 2 ≠ 0 := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < V X ^ 2 by positivity)
  rw [add_mul,div_mul_cancel₀ _ hne,div_mul_eq_mul_div,div_mul_cancel₀ _ hne]
  have he : √(X:ℝ) * V X ^ 2 ≤ X := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg X)] using
      mul_le_mul_of_nonneg_left hsize (sqrt_nonneg (X:ℝ))
  linarith only [he, hlb, mul_le_mul_of_nonneg_left hlb hK.le]

end Aj05
