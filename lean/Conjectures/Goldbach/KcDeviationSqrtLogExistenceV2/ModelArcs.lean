import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ArcGeometry
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.NpsA

open Finset MeasureTheory Set
open KcNPS (onArcs dZ)

namespace KcSqrtLogArcs

def modelArcs (Q : ℕ) (τ : ℝ) := Icc (0:ℝ) 1 ∩ {x | onArcs Q τ x}

theorem measurable_modelArcs (Q : ℕ) (τ : ℝ) : MeasurableSet (modelArcs Q τ) := by
  apply measurableSet_Icc.inter
  have he : {x | onArcs Q τ x} =
      ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
        {x : ℝ | dZ (x-(a:ℝ)/q) ≤ τ} := by ext; simp only [mem_setOf_eq,mem_iUnion,exists_prop]; rfl
  rw [he]
  apply MeasurableSet.biUnion (Finset.Icc 1 Q).countable_toSet
  intro q _
  apply MeasurableSet.biUnion ((range q).filter _).countable_toSet
  intro a _
  exact measurableSet_le (KcNPS.arcsplit_dZ_meas.comp (measurable_id.sub_const _)) measurable_const

theorem major_subset_model {H P τ : ℝ} (hH : 0 < H) (hP : 0 ≤ P) (hτ : 4*P/H ≤ τ) :
    major H P ⊆ modelArcs ⌊4*P⌋₊ τ := by
  intro x hx
  simp only [major, mem_iUnion, exists_prop] at hx
  obtain ⟨q,hq,a,ha,hx,hl,hu⟩ := hx
  have hq1 := (Finset.mem_Icc.mp hq).1
  have hqQ := (Finset.mem_Icc.mp hq).2
  have ha' : a ≤ q := by have := mem_range.mp ha; omega
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hrad : 4*P/((q:ℝ)*H) ≤ 4*P/H := by
    gcongr
    nlinarith
  have hclose : |x - (a:ℝ)/q| ≤ τ := (abs_le.mpr ⟨by linarith, by linarith⟩ : |x - (a:ℝ)/q| ≤ 4*P/(q*H)).trans (hrad.trans hτ)
  refine ⟨hx, ?_⟩
  by_cases he : a = q
  · subst a
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hq1.trans hqQ⟩,0, by decide, ?_⟩
    have hz : (q:ℝ) ≠ 0 := by linarith
    simpa only [Nat.cast_zero,zero_div,sub_zero, div_self hz, Int.cast_one] using
      (KcNPS.arcsplit_dZ_le x 1).trans (by simpa only [Int.cast_one, div_self hz] using hclose)
  have hg : 0 < a.gcd q := Nat.gcd_pos_of_pos_right _ (by omega)
  have hda := Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  have hdq := Nat.div_mul_cancel (Nat.gcd_dvd_right a q)
  have hlt : a / a.gcd q < q / a.gcd q := by
    by_contra! h
    have := Nat.mul_le_mul_right (a.gcd q) h
    omega
  refine ⟨q/a.gcd q, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt), (Nat.div_le_self _ _).trans hqQ⟩,
    a/a.gcd q, mem_filter.mpr ⟨mem_range.mpr hlt,Nat.coprime_div_gcd_div_gcd hg⟩, ?_⟩
  have hg0 : (a.gcd q : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have heq : ((a/a.gcd q : ℕ):ℝ)/((q/a.gcd q : ℕ):ℝ) = (a:ℝ)/q := by
    rw [Nat.cast_div (Nat.gcd_dvd_left a q) hg0,Nat.cast_div (Nat.gcd_dvd_right a q) hg0]
    field_simp
  rw [heq]
  exact (KcNPS.arcsplit_dZ_le _ 0).trans (by simpa only [Int.cast_zero,sub_zero] using hclose)

theorem volume_modelArcs (Q : ℕ) {W K : ℝ} (hW : 0 < W) (hK : 0 ≤ K) :
    volume.real (modelArcs Q (K/W)) ≤ 64*((Q+1:ℝ)*(K+1))^2/W := by
  let G : ℝ := (Q+1:ℝ)*(K+1)
  have hGq : (Q:ℝ)+1 ≤ G := by dsimp [G]; nlinarith [mul_nonneg (Nat.cast_nonneg Q) hK]
  have hG : 0 ≤ G := by positivity
  apply le_trans _ (volume_major hW hG)
  apply measureReal_mono _ ((measure_mono (major_subset W G)).trans_lt measure_Icc_lt_top).ne
  rintro x ⟨hx,q,hq,a,ha,h⟩
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  have hqQ : (q:ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
  have hpos : (0:ℝ) < q := by linarith
  have hf : (a:ℝ)/q ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast (mem_range.mp (mem_filter.mp ha).1).le)
  have hf0 : 0 ≤ (a:ℝ)/q := by positivity
  let k := round (x-(a:ℝ)/q)
  change |x-(a:ℝ)/q-(k:ℝ)| ≤ K/W at h
  have hb := abs_le.mp h
  have hkG : K ≤ 4*G := by dsimp [G]; nlinarith [mul_nonneg (Nat.cast_nonneg Q) hK,(Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  have hrad := div_le_div_of_nonneg_right hkG hW.le
  by_cases hk : k=0
  · rw [hk, Int.cast_zero,sub_zero] at h
    apply mem_major hx (Finset.mem_Icc.mp hq).1 (by linarith) (mem_range.mp (mem_filter.mp ha).1).le
    refine h.trans ((div_le_div_iff₀ hW (mul_pos hpos hW)).mpr ?_)
    have hb' : K*(q:ℝ) ≤ 4*G := by
      dsimp [G]; nlinarith [mul_le_mul_of_nonneg_left hqQ hK, mul_nonneg hK (Nat.cast_nonneg Q)]
    nlinarith [mul_le_mul_of_nonneg_right hb' hW.le]
  by_cases hkn : k < 0
  · have hkn' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    apply mem_major (a:=0) (q:=1) hx (by decide) (by push_cast; linarith) (by decide)
    simpa only [Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg hx.1,Nat.cast_one,one_mul] using
      (show x ≤ 4*G/W by linarith)
  · have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    apply mem_major (a:=1) (q:=1) hx (by decide) (by push_cast; linarith) (by decide)
    simp only [Nat.cast_one,div_one,one_mul,abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith

end KcSqrtLogArcs
