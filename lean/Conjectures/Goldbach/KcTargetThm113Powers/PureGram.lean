import Conjectures.Goldbach.KcTargetThm113Powers.PureClasses
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCShared

namespace GoldbachAppendixC.Pure
open Finset ChowlaRMC ChowlaRUON Classical
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1600000 in
/-- The two-step row bound in Lemma C.1 on the genuine seven-mark memory graph. -/
theorem seven_gram_rows : ∃ A : ℝ, 0 < A ∧ ∃ Y₀ : ℝ, ∀ (P : KcThm26.CM.MomentParams)
    (m : ℕ), 4 ≤ P.H → 4*P.Y ≤ P.H → 1 ≤ P.D → 0 < P.s → 1 ≤ P.Y → Y₀ ≤ (P.Y:ℝ) →
    P.Jp = range 7 → 0 ≤ P.logScale 0 → (∀ j<6, 7*P.logScale j ≤ P.logScale (j+1)) →
    16 ≤ Real.exp (P.logScale 6) →
    (m:ℝ)^7 * ((P.Y:ℝ)^(-(1/5):ℝ) + ((P.Jn:ℝ)+1)^7*(P.Y:ℝ)^(-(1/200):ℝ) +
      (P.Jn:ℝ)*Real.exp (-P.firstScale)) ≤ 1 →
    ∀ r, (forkCount (splitLive P (liveStorage P m (GoldbachAppendixC.sharpSource P))) r:ℝ) ≤ A*P.Y := by
  classical
  obtain ⟨K,hK,Y₀,hC4⟩ := different_shared_forks_seven
  refine ⟨1024+2^40+128*K,by positivity,Y₀,?_⟩
  intro P m hH hYH hD hs hY hY₀ hJ hzero hsep hmark hscale r
  let keep := GoldbachAppendixC.sharpSource P
  let F := Changed.LiveFork P m keep r
  let b := r.1.1.val.2/r.2.val
  let bp (f : F) := f.1.1.1.val.2/f.1.2.val
  let d := r.2.val
  let dp (f : F) := f.1.2.val
  let e (f : F) := d/(d.gcd (dp f))
  let top := markAt P 6
  let diff := (univ : Finset F).filter (fun f => top (bp f)≠top b)
  have hy : 0 < (P.Y:ℝ) := by exact_mod_cast hY
  have hdep (f : F) : bp f∈departingProducts P m r := mem_departingProducts P m keep r f hH hJ
  by_cases hm : m=0
  · have hB := departingProducts_card P m r
    rw [hm] at hB
    simp only [zero_pow (by decide : (7:ℕ)≠0),Nat.le_zero,card_eq_zero] at hB
    have hf : IsEmpty F := ⟨fun f => by have h := hdep f; rw [hm,hB] at h; exact notMem_empty _ h⟩
    rw [←card_forks]
    change (Fintype.card F:ℝ)≤_
    let _ := hf
    rw [Fintype.card_eq_zero,Nat.cast_zero]; positivity
  have h1 : 1 ≤ (m:ℝ)^7 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m from Nat.one_le_iff_ne_zero.mpr hm))
  have hsmall : (P.Jn:ℝ)*Real.exp (-P.firstScale) ≤ 1 := by
    apply le_trans _ hscale
    have h₁ : 0 ≤ (P.Y:ℝ)^(-(1/5):ℝ) := by positivity
    have h₂ : 0 ≤ ((P.Jn:ℝ)+1)^7*(P.Y:ℝ)^(-(1/200):ℝ) := by positivity
    have h₃ : 0 ≤ (P.Jn:ℝ)*Real.exp (-P.firstScale) := by positivity
    exact (le_add_of_nonneg_left (add_nonneg h₁ h₂)).trans
      (le_mul_of_one_le_left (add_nonneg (add_nonneg h₁ h₂) h₃) h1)
  have hn : P.Jp.Nonempty := hJ ▸ ⟨6,by decide⟩
  have hlast : 6=P.Jp.max' hn := by
    apply le_antisymm (le_max' _ _ (hJ ▸ mem_range.mpr (by decide : 6<7)))
    apply max'_le
    intro j hj
    have hj' := mem_range.mp (hJ ▸ hj)
    omega
  apply fork_count_by_classes P (liveStorage P m keep) r top (departingProducts P m r)
    (quotientProducts P r) (M:=(m:ℝ)^7) (N:=((P.Jn:ℝ)+1)^7) (J:=(P.Jn:ℝ)) (lam:=P.firstScale)
    (K:=K) hy hK.le (by positivity) (by positivity) (by positivity)
  · exact fun f _ => hdep f
  · have hx := same_prime_forks P m keep r hH hYH hY hD hs hn 6 hlast hmark
    exact_mod_cast hx.trans (Nat.mul_le_mul_right P.Y (by decide : 64≤1024))
  · intro b₀ _
    let S := (diff.filter fun f => bp f=b₀).filter fun f => dp f=d
    change (S.card:ℝ) ≤ _
    obtain hempty | ⟨f,hf⟩ := S.eq_empty_or_nonempty
    · rw [hempty]; simp only [card_empty,Nat.cast_zero]; positivity
    have fam (x : F) (hx : x∈S) : dp x=d ∧ bp x=b₀ := ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩
    have ht := (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2
    change top (bp f) ≠ top b at ht
    rw [(fam f hf).2] at ht
    exact shared_divisor_forks P m r S b₀ (fun eq => ht (congrArg top eq)) fam hH hD hs hY
  · exact fun f _ hneq => (mem_quotientProducts P m keep r f hH hD hJ hneq).2
  · intro b₀ _ e₀ _
    let S := ((diff.filter fun f => bp f=b₀).filter fun f => dp f≠d).filter fun f => e f=e₀
    change (S.card:ℝ) ≤ _
    obtain hempty | ⟨f,hf⟩ := S.eq_empty_or_nonempty
    · rw [hempty]; simp only [card_empty,Nat.cast_zero]; positivity
    have fam (x : F) (hx : x∈S) : e x=e₀ ∧ b₀=bp x :=
      ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.symm⟩
    have he := (mem_quotientProducts P m keep r f hH hD hJ (mem_filter.mp (mem_filter.mp hf).1).2).1
    change 1<e f at he
    rw [(fam f hf).1] at he
    have ht := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).1).2
    change top (bp f) ≠ top b at ht
    rw [←(fam f hf).2] at ht
    exact hC4 P m r S e₀ b₀ hH hD hs hY₀ hJ hzero hsep he ht.symm fam
  · exact_mod_cast departingProducts_card P m r
  · exact_mod_cast quotientProducts_card P r hH hJ
  · exact quotientProducts_reciprocal P r hH hJ hsmall
  · exact hscale

set_option maxHeartbeats 1600000 in
/-- The parameter smallness (C.2) follows from the seven-factor scales. -/
theorem seven_budget {L Y lam J m : ℝ} (hL : 4 ≤ L) (hg : 130 ≤ L^(27/200:ℝ))
    (hY : L^(2800:ℝ) ≤ 4*Y) (hlam : 2800*Real.log L ≤ lam)
    (hm₀ : 0 ≤ m) (hm : m ≤ L) (hJ₀ : 0 ≤ J) (hJ : J ≤ L^(49/50:ℝ)) :
    m^7 * (Y^(-(1/5):ℝ) + (J+1)^7*Y^(-(1/200):ℝ) + J*Real.exp (-lam)) ≤ 1 := by
  have hL1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hY' : L^(2799:ℝ) ≤ Y := by
    have h := calc 4*L^(2799:ℝ) ≤ L*L^(2799:ℝ) := by gcongr
                   _ = L^(2800:ℝ) := by
                     conv_lhs => lhs; rw [←Real.rpow_one L]
                     rw [←Real.rpow_add hp]; norm_num
    linarith only [h,hY]
  have hy : 1 ≤ Y := (Real.one_le_rpow hL1 (by norm_num : (0:ℝ)≤2799)).trans hY'
  have h1 (v : ℝ) (hv : v≤0) : Y^v ≤ L^(2799*v) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hY' hv
  have hmem : Real.exp (-lam) ≤ L^(-2800:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (by linarith only [hlam])
  have hJ' : J+1≤2*L^(49/50:ℝ) := by
    have h := Real.one_le_rpow hL1 (by norm_num : 0≤(49/50:ℝ)); linarith only [hJ,h]
  have hmw : m^7 ≤ L^(7:ℝ) := by simpa using pow_le_pow_left₀ hm₀ hm 7
  have hJW : (J+1)^7 ≤ (128:ℝ)*L^(343/50:ℝ) := by
    calc _ ≤ (2*L^(49/50:ℝ))^7 := pow_le_pow_left₀ (by linarith) hJ' 7
         _ = _ := by
           rw [mul_pow,←Real.rpow_natCast (L^(49/50:ℝ)),←Real.rpow_mul hp.le]
           norm_num
  let z := L^(-(27/200):ℝ)
  have ha : m^7*Y^(-(1/5):ℝ) ≤ z := by
    calc _ ≤ L^(7:ℝ)*L^(2799*(-(1/5)):ℝ) := mul_le_mul hmw (h1 _ (by norm_num)) (Real.rpow_nonneg (by linarith) _) (by positivity)
         _ ≤ _ := by rw [←Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hb : m^7*(J+1)^7*Y^(-(1/200):ℝ) ≤ 128*z := by
    calc _ ≤ (L^(7:ℝ)*(128*L^(343/50:ℝ)))*L^(2799*(-(1/200)):ℝ) := by
           apply mul_le_mul _ (h1 _ (by norm_num)) (Real.rpow_nonneg (by linarith) _) (by positivity)
           exact mul_le_mul hmw hJW (by positivity) (by positivity)
         _ = 128*(L^(7:ℝ)*L^(343/50:ℝ)*L^(2799*(-(1/200)):ℝ)) := by ring
         _ = _ := by rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num [z]
  have hc : m^7*J*Real.exp (-lam) ≤ z := by
    calc _ ≤ (L^(7:ℝ)*L^(49/50:ℝ))*L^(-2800:ℝ) := by
           exact mul_le_mul (mul_le_mul hmw hJ hJ₀ (by positivity)) hmem (Real.exp_pos _).le (by positivity)
         _ ≤ _ := by rw [←Real.rpow_add hp,←Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hz : 130*z ≤ 1 := by
    dsimp only [z]; rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hp _)).mpr hg
  linarith only [ha,hb,hc,hz]

set_option maxHeartbeats 1600000 in
/-- Both pure exchange kernels at the seven-factor parameters, uniform in the
entrywise phases and the memory cutoff. -/
theorem seven_pure_contraction : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (P : KcThm26.CM.MomentParams) (m : ℕ), 4 ≤ P.H → 4*P.Y ≤ P.H →
    1 ≤ P.D → 0 < P.s → P.k=7 → P.Jp=range 7 →
    (∀ j<6, 7*P.logScale j ≤ P.logScale (j+1)) →
    L^(2800:ℝ) ≤ 4*(P.Y:ℝ) → 2800*Real.log L ≤ P.firstScale → (m:ℝ) ≤ L →
    (P.Jn:ℝ) ≤ L^(49/50:ℝ) → L^(49/50:ℝ) ≤ (P.Jn:ℝ)+1 →
    (∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) → (∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) →
    (∀ t, P.ψ (-t) = P.ψ t) → (∀ j ∈ P.Jp, (1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j) →
    ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖ ≤ 1) →
      weightedBound P.weight (store P m (GoldbachAppendixC.sharpSource P) z) (C*L^(-(343/100):ℝ)) ∧
      weightedBound P.weight (retrieve P m (GoldbachAppendixC.sharpSource P) z) (C*L^(-(343/100):ℝ)) := by
  obtain ⟨A,hA,Y₀,hrow⟩ := seven_gram_rows
  refine ⟨90^7*Real.sqrt A,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16:ℝ), Filter.eventually_ge_atTop Y₀,
    (tendsto_rpow_atTop (by norm_num : 0<(27/200:ℝ))).eventually_ge_atTop 130] with L hL hY₀ hg
  intro P m hH hYH hD hs hk hJ hsep hY hlam hm hJu hJd hη hψ heven hv z hz
  have hL1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hy : L ≤ (P.Y:ℝ) := by
    have hx : 4*L ≤ L^(2800:ℝ) := calc
      _ ≤ L^2 := by nlinarith
      _ ≤ _ := by rw [← Real.rpow_natCast L 2]; apply Real.rpow_le_rpow_of_exponent_le hL1; norm_num
    linarith only [hY,hx]
  have hscale := seven_budget (by linarith : 4≤L) hg hY hlam (Nat.cast_nonneg m) hm (Nat.cast_nonneg P.Jn) hJu
  have hm₆ : P.firstScale ≤ P.logScale 6 := P.firstScale_le (hJ ▸ mem_range.mpr (by decide : 6<7))
  have hm₀ : P.firstScale ≤ P.logScale 0 := P.firstScale_le (hJ ▸ mem_range.mpr (by decide : 0<7))
  have hlog := Real.log_nonneg hL1
  have hmark : 16 ≤ Real.exp (P.logScale 6) := hL.trans ((Real.exp_log hp).symm.le.trans
    (Real.exp_le_exp.mpr (by linarith only [hlam,hm₆,hlog])))
  have hy1 : 1 ≤ P.Y := by exact_mod_cast (hL1.trans hy)
  have hrows := hrow P m hH hYH hD hs hy1 (hY₀.trans hy) hJ (by linarith only [hlam,hm₀,hlog]) hsep hmark hscale
  exact pure_seven P m (GoldbachAppendixC.sharpSource P) hH (by rw [hk,hJ,card_range]) hk hD hy1
    hη hψ heven hv hL1 (by convert hJd using 1; norm_num) hA.le hrows z hz

end
end GoldbachAppendixC.Pure
