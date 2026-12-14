import Conjectures.Goldbach.BwSphereMeanSquare.Window
import Conjectures.Goldbach.BwSphereMeanSquare.Sieve
namespace Sphere
open Finset Real MeasureTheory
noncomputable section
variable {b m : ℕ} {C X H : ℝ}

lemma den_pos {x : ℝ} (hx : x ∈ domain m H) :
    0 < log x ∧ 0 < log ((m:ℝ)-x) := by
  obtain ⟨h1,h2,_⟩ := mem_domain.mp hx
  exact ⟨log_pos (by linarith),log_pos (by linarith)⟩

lemma cont_den (m : ℕ) (H : ℝ) : ContinuousOn (density m) (domain m H) := by
  have ha (x) (hx : x ∈ domain m H) : x ≠ 0 := by linarith [(mem_domain.mp hx).1]
  have hb (x) (hx : x ∈ domain m H) : (m:ℝ)-x ≠ 0 := by linarith [(mem_domain.mp hx).2.1]
  exact continuousOn_const.div ((continuousOn_id.log ha).mul
    ((continuousOn_const.sub continuousOn_id).log hb)) fun x hx =>
      (mul_pos (den_pos hx).1 (den_pos hx).2).ne'

lemma den_le {x : ℝ} (hx : x ∈ domain m H) : density m x ≤ 4 := by
  obtain ⟨h1,h2,_⟩ := mem_domain.mp hx
  have ha : 1/2 ≤ log x := by linarith [log_le_log (by norm_num) h1,log_two_gt_d9]
  have hb : 1/2 ≤ log ((m:ℝ)-x) := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ m-x by linarith),log_two_gt_d9]
  exact (div_le_iff₀ (mul_pos (den_pos hx).1 (den_pos hx).2)).mpr (by nlinarith)

lemma int_const {l r : ℝ} (h : l ≤ r) (c : ℝ) :
    (∫ _ : ℝ in Set.Icc l r, c) = (r-l)*c := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul]

lemma J_bound (v : Scale b C X H) (g : Good C X m) :
    H ≤ 8*C * (log X)^2 * J m H := by
  have lp := v.lp
  have cp := v.cp
  have h : (right m H-left m H)*(1/(4*(log X)^2)) ≤ J m H := by
    rw [← int_const (ordered v g)]
    refine setIntegral_mono_on (integrableOn_const (by exact measure_Icc_lt_top.ne))
      ((cont_den _ _).integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
    intro x hx
    change x ∈ domain m H at hx
    obtain ⟨h1,h2,_⟩ := mem_domain.mp hx
    obtain ⟨ha,hb⟩ := den_pos hx
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    have h3 := v.logUpper (show 0 < x by linarith) (show x ≤ C*X by linarith [g.hi])
    have h4 := v.logUpper (show 0 < (m:ℝ)-x by linarith) (show (m:ℝ)-x ≤ C*X by linarith [g.hi])
    nlinarith [mul_le_mul h3 h4 hb.le (by positivity)]
  rw [mul_one_div,div_le_iff₀ (by positivity)] at h
  have h' := (div_le_iff₀ (by positivity : 0 < 2*C)).mp (width_ge v g)
  linarith [mul_le_mul_of_nonneg_left h cp.le]

lemma J_pos (v : Scale b C X H) (g : Good C X m) : 0 < J m H :=
  pos_of_mul_pos_right (v.hp.trans_le (J_bound v g)) (by have := v.cp; positivity)

lemma G0 (v : Scale b C X H) (g : Good C X m) : 0 ≤ G m H :=
  div_nonneg (Nat.cast_nonneg _) (J_pos v g).le

lemma point :
    ∃ N : ℝ, 256 ≤ N ∧ ∀ (b : ℕ) (C X H : ℝ), Scale b C X H → N ≤ X →
      ∀ m, Good C X m → G m H ≤ 300000*C*D m := by
  obtain ⟨N,hN,hs⟩ := pair_sieve
  refine ⟨max 256 ((N:ℝ)^2),le_max_left ..,?_⟩
  intro b C X H v hx m g
  let L := ⌈H⌉₊+1
  let A := ⌈left m H⌉₊
  have hL : (L:ℝ) = (⌈H⌉₊:ℝ)+1 := by simp [L]
  have h1 : H ≤ L := by rw [hL]; linarith [Nat.le_ceil H]
  have h2 : (L:ℝ) ≤ 2*H := by rw [hL]; linarith [Nat.ceil_lt_add_one v.hp.le,v.h16]
  have h3 : N ≤ L := by
    have hh := (le_sqrt_of_sq_le (max_le_iff.mp hx).2).trans (v.hH.trans h1)
    exact_mod_cast hh
  have h4 : log X / 2 ≤ log L := v.lh.trans (log_le_log v.hp h1)
  have h5 : 0 < log L := by linarith [v.lp]
  have h6 : 0 < m := by exact_mod_cast v.xp.trans_le g.lo
  have hsub : primePts m (window m H) ⊆
      (Ico A (A+L)).filter (fun p => p < m ∧ p.Prime ∧ (m-p).Prime) := by
    intro p hp
    obtain ⟨hw,hp',hq⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := (mem_win v g p).mp hw
    have hlt : (p:ℝ) < A + (L:ℝ) := by
      rw [hL]
      linarith [Nat.le_ceil (left m H),Nat.le_ceil H,width_le m H]
    have hq' := hq.two_le
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo,by exact_mod_cast hlt⟩,by omega,hp',hq⟩
  have hc : count m H ≤ 4114 * (L:ℝ) * D m / (log L)^2 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (hs A L m h3 h6 (even_iff_two_dvd.mp g.ev))
  have cp := v.cp
  have hp := v.hp
  have lp := v.lp
  have dp := D0 m
  have jp := J_pos v g
  apply (div_le_iff₀ jp).mpr
  apply hc.trans
  rw [div_le_iff₀ (by positivity)]
  have hf : (log X)^2 ≤ 4*(log L)^2 := by nlinarith
  calc
    _ ≤ 4114*(2*(8*C * (4*(log L)^2) * J m H))*D m := by
      have hh : H ≤ 8*C * (4*(log L)^2) * J m H := (J_bound v g).trans (by gcongr)
      gcongr
      linarith
    _ = 263296*C*D m*J m H*(log L)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma loss_point {K : ℝ} (v : Scale b C X H) {z : ℤ} (g : Valid C X z)
    (h : G z.natAbs H ≤ K * D z.natAbs) :
    loss H z ≤ (K+2)^2 := by
  let m := z.natAbs
  have hd : 0 < D m := by linarith [D1 m]
  have h0 : 0 ≤ G m H := G0 v (g.good v.xp)
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left (h0.trans h) hd
  have h1 : |G m H - S m| ≤ (K+2)*D m := by
    rw [abs_le]
    constructor <;> nlinarith [SD m,S0 m]
  have h2 : |(G m H - S m)/D m| ≤ K+2 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact h1
  exact sq_le_sq.mpr (h2.trans (le_abs_self _))
end
end Sphere
