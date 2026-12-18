import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.DriftGeom
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.DriftMass
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Ratio

open Filter MeasureTheory Set
noncomputable section

namespace Shift18

private theorem band_add_le {μ : ℝ → ℝ} (hμ : Continuous μ) (hpos : ∀ x, 0 ≤ μ x)
    (c y z r : ℝ) (hdisj : Disjoint (Icc (y-r) (y+r)) (Icc (z-r) (z+r))) :
    band μ c y r + band μ c z r ≤ M μ c := by
  have hI := density_integrable g_cont (fun _ h => g_zero h) hμ c
  change (∫ x in Icc (y-r) (y+r), density μ c x) +
    (∫ x in Icc (z-r) (z+r), density μ c x) ≤ ∫ x, density μ c x
  rw [← setIntegral_union hdisj measurableSet_Icc hI.integrableOn hI.integrableOn]
  exact setIntegral_le_integral hI (Eventually.of_forall (fun x => mul_nonneg (g_range _).1 (hpos x)))

private theorem band_cross {μ : ℝ → ℝ} (hμ : Continuous μ) (hpos : ∀ x, 0 ≤ μ x)
    {c c' y m : ℝ} (hd : |m-c| ≤ 4*a/5) (hmy : |m-y| ≤ 1/1000)
    (hc : |c-c'| ≤ a/20) :
    1/2 * band μ c y (1/1000) ≤ band μ c' y (1/1000) := by
  have hi : ∀ s : ℝ, Integrable (density μ s) :=
    density_integrable g_cont (fun _ h => g_zero h) hμ
  unfold band
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((hi c).integrableOn.const_mul _) (hi c').integrableOn measurableSet_Icc
  intro x hx
  have hxy : |x-y| ≤ (1:ℝ)/1000 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hu : |x-c| ≤ 81/100*a := by
    calc
      _ = |(x-y)+((y-m)+(m-c))| := by ring_nf
      _ ≤ |x-y| + (|y-m|+|m-c|) := (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
      _ ≤ _ := by rw [abs_sub_comm y m]; linarith [a_bounds.1]
  have hv : |x-c-(x-c')| ≤ a/20 := by
    rw [show x-c-(x-c') = -(c-c') by ring,abs_neg]
    exact hc
  have hratio := mul_le_mul_of_nonneg_right (g_ratio hu hv).1 (hpos x)
  change (1:ℝ)/2 * (g (x-c)*μ x) ≤ g (x-c')*μ x
  linarith

private theorem band_shift {μ : ℝ → ℝ} (hμ : Continuous μ) (hpos : ∀ x, 0 ≤ μ x)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {c y mid : ℝ}
    (hd : 7*a/10 ≤ s*(mid-c)) (hmy : |mid-y| ≤ 1/1000) :
    3/2 * band μ c y (1/1000) ≤ M μ (c+s*(a/10)) := by
  have hi : ∀ s : ℝ, Integrable (density μ s) :=
    density_integrable g_cont (fun _ h => g_zero h) hμ
  have hle : 3/2 * band μ c y (1/1000) ≤ band μ (c+s*(a/10)) y (1/1000) := by
    unfold band
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hi c).integrableOn.const_mul _) (hi _).integrableOn measurableSet_Icc
    intro x hx
    have h₀ := abs_le.mp hmy
    have hside : 69/100*a ≤ s*(x-c) := by
      rcases hs with rfl | rfl
      · nlinarith [hx.1,h₀.2,a_bounds.1]
      · nlinarith [hx.2,h₀.1,a_bounds.1]
    have he (u : ℝ) : g (s*u) = g u := by
      rcases hs with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul,g_even]
    have hs₂ : s*s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hleft : s*(x-c)-a/10 = s*(x-(c+s*(a/10))) := by
      linear_combination (a/10)*hs₂
    have hratio : (3:ℝ)/2 * g (x-c) ≤ g (x-(c+s*(a/10))) := by
      have aux : (3:ℝ)/2*g (s*(x-c)) ≤ g (s*(x-c)-a/10) := by
        by_cases h : s*(x-c) ≤ a
        · exact g_incr hside h
        · have h' : 0 ≤ s*(x-c) := (by linarith [a_bounds.1] : 0 ≤ 69/100*a).trans hside
          rw [g_zero (by rw [abs_of_nonneg h']; exact le_of_not_ge h),mul_zero]
          exact (g_range _).1
      rwa [he, hleft, he] at aux
    have hh := mul_le_mul_of_nonneg_right hratio (hpos x)
    change 3/2 * (g (x-c)*μ x) ≤ g (x-(c+s*(a/10)))*μ x
    linarith
  exact hle.trans (setIntegral_le_integral (hi _) (Eventually.of_forall
    (fun x => mul_nonneg (g_range _).1 (hpos x))))

private theorem no_long_growth {M₀ : ℝ → ℝ} {x y m B : ℝ}
    (hm : 0 < m) (hmB : m ≤ B) (hxy : 100/3*(1+Real.log (B/m)) ≤ y-x)
    (hM : ∀ c ∈ Icc x y, m ≤ M₀ c ∧ M₀ c ≤ B)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hg : ∀ c ∈ Icc x y, c+s*(a/10) ∈ Icc x y →
      (11/10 : ℝ)*M₀ c ≤ M₀ (c+s*(a/10))) : False := by
  have hb : 0 < B := hm.trans_le hmB
  have hlog : 0 ≤ Real.log (B/m) := Real.log_nonneg ((one_le_div hm).mpr hmB)
  let n : ℕ := ⌈20*(1+Real.log (B/m))⌉₊
  have hnlo : 20*(1+Real.log (B/m)) ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) < 20*(1+Real.log (B/m))+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlen : (n:ℝ)*(a/10) ≤ y-x := by
    have h₁ := mul_le_mul_of_nonneg_left (show a/10 ≤ (3:ℝ)/5 by linarith [a_bounds.2])
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith
  let c (j : ℕ) : ℝ := if s = 1 then x+(j:ℝ)*(a/10) else y-(j:ℝ)*(a/10)
  have hc (j : ℕ) (hj : j ≤ n) : c j ∈ Icc x y := by
    have h₁ := mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (show 0 ≤ a/10 by linarith [a_pos])
    have h₂ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ n)
      (show 0 ≤ a/10 by linarith [a_pos])).trans hlen
    unfold c
    split <;> exact ⟨by linarith,by linarith⟩
  have hsucc (j : ℕ) : c (j+1) = c j+s*(a/10) := by
    unfold c
    rcases hs with rfl | rfl <;> norm_num <;> ring
  have hlower (j : ℕ) (hj : j ≤ n) : (11/10:ℝ)^j*m ≤ M₀ (c j) := by
    induction j with
    | zero => simpa using (hM _ (hc 0 hj)).1
    | succ j ih =>
      rw [pow_succ,mul_comm ((11/10:ℝ)^j) _,mul_assoc]
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := hg (c j) (hc j (Nat.le_of_succ_le hj)) (hsucc j ▸ hc (j+1) hj)
      exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (hsucc j ▸ h₂)
  have hpower : (11/10:ℝ)^n ≤ B/m :=
    (le_div_iff₀ hm).2 ((hlower n le_rfl).trans (hM _ (hc _ le_rfl)).2)
  have hlogpow := Real.log_le_log (by positivity) hpower
  rw [Real.log_pow] at hlogpow
  have hp : (1:ℝ)/20 ≤ Real.log (11/10) := by
    have hh := Real.le_log_one_add_of_nonneg (show 0 ≤ (1:ℝ)/10 by norm_num)
    norm_num at hh
    linarith
  have hv := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

theorem drift : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (μ : ℝ → ℝ) (t R m B : ℝ),
    Continuous μ → (∀ x, 0 ≤ μ x) → 0 < m → m ≤ B → C*(1+Real.log (B/m)) ≤ R →
    (∀ c ∈ Set.Icc t (t+R), m ≤ M μ c ∧ M μ c ≤ B) →
    ∃ c ∈ Set.Icc t (t+R), ∀ y : ℝ,
      (∫ x in Set.Icc (y-r) (y+r), g (x-c) * μ x) ≤ 78/100 * M μ c := by
  refine ⟨100,1/1000,by norm_num,by norm_num,?_⟩
  intro μ t R m B hμ hpos hm hmB hR hM
  have hlog : 0 ≤ Real.log (B/m) := Real.log_nonneg ((one_le_div hm).mpr hmB)
  have hRp : 0 < R := by linarith
  by_contra! hbad
  have hc y (hy : y ∈ Icc t (t+R)) : ∃ z, (78:ℝ)/100*M μ y < band μ y z (1/1000) :=
    hbad y hy
  obtain ⟨mid,hmid,hmass⟩ := median_exists g_cont (fun _ h => g_zero h) (fun _ => (g_range _).1)
    hμ hpos (by linarith) a_pos.le hm (fun c hc => (hM c hc).1) (1/1000) (by norm_num)
  let d : ℝ → ℝ := fun c => mid c-c
  have hd : Continuous d := hmid.sub continuous_id
  have hstep (p : ℝ) (hp : p ∈ Icc t (t+R)) (q : ℝ) (hq : q ∈ Icc t (t+R))
      (hpc : |d p| ≤ 4*a/5) (hqc : |d q| ≤ 4*a/5) (hnear : |p-q| ≤ a/20) :
      d q ≤ d p + (1/250 : ℝ) - (q-p) := by
    obtain ⟨y,hy⟩ := hc p hp
    obtain ⟨z,hz⟩ := hc q hq
    have hmy := hmass p hp y hy
    have hmz := hmass q hq z hz
    have hclose : |mid q-mid p| ≤ (1:ℝ)/250 := by
      by_contra! hfar
      have hdisj : Disjoint (Icc (y-(1:ℝ)/1000) (y+1/1000)) (Icc (z-1/1000) (z+1/1000)) := by
        apply Set.disjoint_left.mpr
        intro x hx hy'
        have hxy := abs_le.mp hmy
        have hxz := abs_le.mp hmz
        have hb : |mid q-mid p| ≤ (1:ℝ)/250 :=
          abs_le.mpr ⟨by linarith [hx.1,hx.2,hy'.1,hy'.2],
            by linarith [hx.1,hx.2,hy'.1,hy'.2]⟩
        linarith
      have h₁ := band_add_le hμ hpos p y z (1/1000) hdisj
      have h₂ := band_add_le hμ hpos q y z (1/1000) hdisj
      have h₃ := band_cross hμ hpos hpc hmy hnear
      have h₄ := band_cross hμ hpos hqc hmz (by rwa [abs_sub_comm])
      linarith [(hM p hp).1,(hM q hq).1]
    dsimp [d]
    linarith [(abs_le.mp hclose).2]
  have hinter : ∃ x y : ℝ, Icc x y ⊆ Icc t (t+R) ∧
      R/3 ≤ y-x ∧ ∀ c ∈ Icc x y, 7*a/10 < |d c| := by
    by_cases h : ∀ c ∈ Icc t (t+R/3), 7*a/10 < |d c|
    · exact ⟨t,t+R/3,Icc_subset_Icc_right (by linarith),by linarith,h⟩
    · push Not at h
      obtain ⟨p,hp,hpc⟩ := h
      refine ⟨t+2*R/3,t+R,Icc_subset_Icc_left (by linarith),by linarith,?_⟩
      intro q hq
      by_contra! hqc
      have hpq : p ≤ q := by linarith [hp.2,hq.1]
      have hset : Icc p q ⊆ Icc t (t+R) := Icc_subset_Icc hp.1 hq.2
      have hshort := central_short a_bounds.1 a_bounds.2 hpq hd hpc hqc
        (fun u hu v hv => hstep u (hset hu) v (hset hv))
      linarith [hp.2,hq.1]
  obtain ⟨x,y,hsub,hyx,hside⟩ := hinter
  have hxy : x ≤ y := by linarith
  have hconst : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ c ∈ Icc x y, 7*a/10 ≤ s*d c := by
    have hx := hside x ⟨le_rfl,hxy⟩
    by_cases h : 0 ≤ d x
    · refine ⟨1,Or.inl rfl,?_⟩
      intro c hc'
      have hn : 0 ≤ d c := by
        by_contra! hneg
        obtain ⟨p,hp,hp0⟩ := intermediate_value_Icc' hc'.1 hd.continuousOn
          (show 0 ∈ Icc (d c) (d x) from ⟨hneg.le,h⟩)
        have h' := hside p ⟨hp.1,hp.2.trans hc'.2⟩
        rw [hp0,abs_zero] at h'
        linarith [a_bounds.1]
      simpa [abs_of_nonneg hn] using (hside c hc').le
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro c hc'
      have hn : d c ≤ 0 := by
        by_contra! hneg
        obtain ⟨p,hp,hp0⟩ := intermediate_value_Icc hc'.1 hd.continuousOn
          (show 0 ∈ Icc (d x) (d c) from ⟨le_of_not_ge h,hneg.le⟩)
        have h' := hside p ⟨hp.1,hp.2.trans hc'.2⟩
        rw [hp0,abs_zero] at h'
        linarith [a_bounds.1]
      simpa [abs_of_nonpos hn] using (hside c hc').le
  obtain ⟨s,hs,hs'⟩ := hconst
  apply no_long_growth hm hmB (by linarith : 100/3*(1+Real.log (B/m)) ≤ y-x)
    (fun c hc' => hM c (hsub hc')) s hs
  intro c hc' _
  obtain ⟨z,hz⟩ := hc c (hsub hc')
  have h₁ := band_shift hμ hpos s hs (hs' c hc') (hmass c (hsub hc') z hz)
  linarith [(hM c (hsub hc')).1]

end Shift18
