import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RatioSpacing

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_neg eK_norm kusmin_landau)

def reciprocalSum (M : ℕ) (A B : ℝ) : ℂ :=
  ∑ n ∈ Ioc M (2*M), eK (A*(n:ℝ)+B/n)

theorem reciprocalSum_trivial {M : ℕ} {A B : ℝ} : ‖reciprocalSum M A B‖ ≤ M := by
  apply (norm_sum_le _ _).trans
  simp [eK_norm,two_mul]

/-- The stationary reciprocal sum on a dyadic interval, including either
    sign of curvature. A is an arbitrary real linear twist. -/
theorem reciprocalSum_stationary {M : ℕ} {A B : ℝ} (hM : 0 < M) (hB : B ≠ 0)
    (hsize : |B| ≤ (M:ℝ)^2) :
    ‖reciprocalSum M A B‖ ≤ 520 / √(|B|/(32*(M:ℝ)^3)) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm₁ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hBp := abs_pos.mpr hB
  let lo := |B|/(32*(M:ℝ)^3)
  let hi := 2*|B|/(M:ℝ)^3
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : hi=64*lo := by dsimp [lo,hi]; ring
  let f := fun t : ℝ => A*t+B/t
  let d := fun t : ℝ => A-B/t^2
  let dd := fun t : ℝ => 2*B/t^3
  have hder {t : ℝ} (ht : t ≠ 0) : HasDerivAt f (d t) t := by
    have H := ((hasDerivAt_id t).const_mul A).add ((hasDerivAt_const t B).div (hasDerivAt_id t) ht)
    simpa [f,d,Pi.add_def,Pi.div_def,sub_eq_add_neg,neg_div] using H
  have hder' {t : ℝ} (ht : t ≠ 0) : HasDerivAt d (dd t) t := by
    have H := (hasDerivAt_const t A).sub ((hasDerivAt_const t B).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht))
    convert H using 1 <;> dsimp [d,dd,Pi.sub_def,Pi.div_def]
    field_simp [ht]
    ring
  have hcurv {t : ℝ} (ht : t ∈ Set.Icc (M:ℝ) (((2*M:ℕ):ℝ)+2)) :
      lo ≤ |dd t| ∧ |dd t| ≤ hi := by
    have ht₀ : 0 < t := hm.trans_le ht.1
    have ht₁ : t ≤ 4*M := by have h := ht.2; push_cast at h; linarith
    have ht₃ := pow_le_pow_left₀ ht₀.le ht₁ 3
    have hm₃ := pow_le_pow_left₀ hm.le ht.1 3
    dsimp [lo,hi,dd]
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_of_pos (pow_pos ht₀ 3)]
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left ht₃ hBp.le]
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm₃
  have hsharp := PSScratch.TypeII.vdC_second_deriv_real (F := f) (F' := d) (F'' := dd) (hi := hi)
    (show M ≤ 2*M by omega) hlo (by rw [hhi]; linarith)
    (fun t ht => hder (hm.trans_le ht.1).ne') (fun t ht => hder' (hm.trans_le ht.1).ne')
  have hsigned :
      (∀ t ∈ Set.Icc (M:ℝ) (((2*M:ℕ):ℝ)+2), lo ≤ dd t ∧ dd t ≤ hi) ∨
      (∀ t ∈ Set.Icc (M:ℝ) (((2*M:ℕ):ℝ)+2), -hi ≤ dd t ∧ dd t ≤ -lo) := by
    rcases le_total 0 B with hp | hn
    · left
      intro t ht
      have hd : 0 ≤ dd t := by dsimp [dd]; exact div_nonneg (by positivity) (pow_nonneg (hm.trans_le ht.1).le _)
      simpa only [abs_of_nonneg hd] using hcurv ht
    · right
      intro t ht
      have hd : dd t ≤ 0 := by dsimp [dd]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hm.trans_le ht.1).le _)
      have h := hcurv ht
      rw [abs_of_nonpos hd] at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have h := hsharp hsigned
  have hlom : (M:ℝ)*lo ≤ 1 := by
    dsimp [lo]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hsize hm.le,show 0 ≤ (M:ℝ)^3 by positivity]
  have hs := Real.sqrt_pos.mpr hlo
  have hmroot : (M:ℝ)*√lo ≤ 1/√lo := by
    rw [le_div_iff₀ hs,mul_assoc,Real.mul_self_sqrt hlo.le]
    exact hlom
  apply h.trans
  rw [hhi,mul_div_cancel_right₀ _ hlo.ne']
  push_cast
  rw [show 2*(M:ℝ)-M=M by ring]
  change 8*(64*(M:ℝ)*√lo+1/√lo) ≤ 520/√lo
  linear_combination 512*hmroot

private theorem reciprocalSum_gap_pos {M : ℕ} {A B δ : ℝ} {j : ℤ} (hM : 0 < M)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hlo : (j:ℝ)+δ ≤ A-B/(M:ℝ)^2) (hhi : A+B/(M:ℝ)^2 ≤ (j:ℝ)+1-δ) :
    ‖reciprocalSum M A B‖ ≤ 1/δ := by
  let F := fun n : ℕ => A*(n:ℝ)+B/n
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hF {n : ℕ} (hn : 0 < n) : F (n+1)-F n = A-B/((n:ℝ)*((n:ℝ)+1)) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [F]
    push_cast
    field_simp [hn'.ne',(by positivity : 0 < (n:ℝ)+1).ne']
    ring
  apply kusmin_landau (f := F) (m := j) hδ hδ₁
  · intro n hn _
    have hn' : (M:ℝ) ≤ n := by exact_mod_cast hn.le
    have hden : (M:ℝ)^2 ≤ (n:ℝ)*((n:ℝ)+1) := by
      rw [pow_two]
      exact mul_le_mul hn' (by linarith) hm.le (Nat.cast_nonneg _)
    rw [hF (hM.trans hn)]
    exact hlo.trans (sub_le_sub_left (div_le_div_of_nonneg_left hB (by positivity) hden) _)
  · intro n hn _
    rw [hF (hM.trans hn)]
    have h₁ : 0 ≤ B/((n:ℝ)*((n:ℝ)+1)) := by positivity
    have h₂ : 0 ≤ B/(M:ℝ)^2 := by positivity
    linarith
  · intro n hn _
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hM.trans hn
    rw [show n+2=(n+1)+1 by omega,hF (Nat.succ_pos n),hF (hM.trans hn)]
    push_cast
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left hB (by positivity)
    nlinarith

/-- The nonstationary sum is uniformly bounded by the inverse distance
    from the range of its slopes to the neighboring integers. -/
theorem reciprocalSum_nonstationary {M : ℕ} {A B δ : ℝ} {j : ℤ} (hM : 0 < M)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hlo : (j:ℝ)+δ ≤ A-|B|/(M:ℝ)^2) (hhi : A+|B|/(M:ℝ)^2 ≤ (j:ℝ)+1-δ) :
    ‖reciprocalSum M A B‖ ≤ 1/δ := by
  rcases le_total 0 B with hp | hn
  · rw [abs_of_nonneg hp] at hlo hhi
    exact reciprocalSum_gap_pos hM hp hδ hδ₁ hlo hhi
  · rw [abs_of_nonpos hn] at hlo hhi
    have h := reciprocalSum_gap_pos (A := -A) (B := -B) (j := -j-1) hM (neg_nonneg.mpr hn) hδ hδ₁
      (by push_cast; linarith only [hhi]) (by push_cast; linarith only [hlo])
    have he : reciprocalSum M (-A) (-B) = (starRingEnd ℂ) (reciprocalSum M A B) := by
      unfold reciprocalSum
      rw [map_sum]
      apply sum_congr rfl
      intro n _
      rw [← eK_neg]
      congr 1
      ring
    simpa only [he,Complex.norm_conj] using h

private theorem fract_character (x : ℝ) (h : ℤ) :
    LeanLab.Song2020.Repair591FourierMajorant.eC (Int.fract x*h) = eK (x*h) := by
  have h₀ (y : ℝ) : LeanLab.Song2020.Repair591FourierMajorant.eC y = eK y := by
    unfold LeanLab.Song2020.Repair591FourierMajorant.eC eK
    congr 1
    push_cast
    ring
  rw [h₀]
  have he : x*(h:ℝ) = Int.fract x*h+((⌊x⌋*h:ℤ):ℝ) := by
    push_cast
    rw [← add_mul,Int.fract_add_floor]
  rw [he,LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_add_intCast]

/-- Count near-integer values of an arbitrary finite family via complete
    Fourier sums. The frequency range and all constants are explicit. -/
theorem nearInteger_count_fourier {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {H : ℕ} {V : ℝ} (hH : 0 < H) (hVH : (H:ℝ)*V ≤ 1) :
    let hit := fun i => ∃ k : ℤ, |f i-k| ≤ V
    letI := Classical.propDecidable
    ((s.filter hit).card : ℝ) ≤ (9*Real.pi^2/(2*H))*
      ∑ h ∈ Icc (-(H:ℤ)) H, ‖∑ i ∈ s, eK (f i*h)‖ := by
  classical
  intro hit
  let J := Icc (-(H:ℤ)) H
  obtain ⟨g,hg,hp⟩ := LeanLab.Song2020.Repair591FourierMajorant.fejer_majorant591 H H hH (by omega)
  let P := fun x : ℝ => ∑ h ∈ J, g h*eK (x*h)
  let c := 4/(9*Real.pi^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpoint (i : ι) : (if hit i then c else 0) ≤ (P (f i)).re := by
    let y := Int.fract (f i)
    let d := min y (1-y)
    have hy : 0 ≤ y := Int.fract_nonneg _
    have hy₁ : y < 1 := Int.fract_lt_one _
    have hd : 0 ≤ d := le_min hy (by linarith)
    have h := (hp y hy hy₁).2
    simp_rw [show ∀ h : ℤ, LeanLab.Song2020.Repair591FourierMajorant.eC (y*h) = eK (f i*h) from fract_character (f i)] at h
    change 4/(Real.pi^2*(1+2*(H:ℝ)*d)^2) ≤ (P (f i)).re at h
    by_cases hh : hit i
    · rw [ite_eq_left hh]
      obtain ⟨k,hk⟩ := hh
      have hu : d ≤ V := by
        rcases le_or_gt k ⌊f i⌋ with hl | hr
        · have hl' : (k:ℝ) ≤ ⌊f i⌋ := by exact_mod_cast hl
          apply (min_le_left y (1-y)).trans
          change f i-(⌊f i⌋:ℝ) ≤ V
          linarith [(abs_le.mp hk).2]
        · have hl' : (⌊f i⌋:ℝ)+1 ≤ k := by exact_mod_cast hr
          apply (min_le_right y (1-y)).trans
          change 1-(f i-(⌊f i⌋:ℝ)) ≤ V
          linarith [(abs_le.mp hk).1]
      have h₁ : 1+2*(H:ℝ)*d ≤ 3 := by linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg H),hVH]
      have h₂ : 0 ≤ 1+2*(H:ℝ)*d := by positivity
      have h₃ : Real.pi^2*(1+2*(H:ℝ)*d)^2 ≤ 9*Real.pi^2 := by
        have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 2) (sq_nonneg Real.pi)
        linarith only [h']
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) h₃).trans h
    · rw [ite_eq_right hh]
      exact (by positivity : (0:ℝ) ≤ 4/(Real.pi^2*(1+2*(H:ℝ)*d)^2)).trans h
  have hcount : ((s.filter hit).card : ℝ)*c ≤ (∑ i ∈ s, P (f i)).re := by
    have h := sum_le_sum (fun i (_ : i ∈ s) => hpoint i)
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Complex.re_sum] using h
  have hf : ∑ i ∈ s, P (f i) = ∑ h ∈ J, g h*∑ i ∈ s, eK (f i*h) := by
    dsimp [P]
    rw [sum_comm]
    simp only [mul_sum]
  rw [hf] at hcount
  have hnorm := hcount.trans ((Complex.re_le_norm _).trans (norm_sum_le ..))
  have htotal : ((s.filter hit).card:ℝ)*c ≤ (2/(H:ℝ))*(∑ h ∈ J, ‖∑ i ∈ s, eK (f i*h)‖) := by
    apply hnorm.trans
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg h) (norm_nonneg _)
  apply (le_of_mul_le_mul_right _ hc)
  apply htotal.trans_eq
  dsimp [c,J]
  field_simp [Real.pi_ne_zero]
  ring

def nearestDistance (x : ℝ) := min (Int.fract x) (1-Int.fract x)

theorem nearestDistance_le_half (x : ℝ) : nearestDistance x ≤ 1/2 := by
  dsimp [nearestDistance]
  by_cases h : Int.fract x ≤ 1/2
  · exact (min_le_left ..).trans h
  · apply (min_le_right ..).trans
    linarith

theorem nearestDistance_le_iff {x Z : ℝ} :
    nearestDistance x ≤ Z ↔ ∃ k : ℤ, |x-k| ≤ Z := by
  constructor
  · intro h
    rcases min_le_iff.mp h with h | h
    · refine ⟨⌊x⌋,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
      exact h
    · refine ⟨⌊x⌋+1,?_⟩
      push_cast
      rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
      change 1-(x-(⌊x⌋:ℝ)) ≤ Z at h
      linarith
  · rintro ⟨k,h⟩
    rcases le_or_gt k ⌊x⌋ with hl | hr
    · apply (min_le_left (Int.fract x) (1-Int.fract x)).trans
      change x-(⌊x⌋:ℝ) ≤ Z
      linarith only [(abs_le.mp h).2,show (k:ℝ) ≤ ⌊x⌋ by exact_mod_cast hl]
    · apply (min_le_right (Int.fract x) (1-Int.fract x)).trans
      change 1-(x-(⌊x⌋:ℝ)) ≤ Z
      linarith only [(abs_le.mp h).1,show (⌊x⌋:ℝ)+1 ≤ k by exact_mod_cast hr]

/-- If the slope remains at least half the initial distance from the
    nearest integer, the inverse-distance bound holds. -/
theorem reciprocalSum_far {M : ℕ} {A B D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (hdist : D ≤ nearestDistance A) (hfar : 2*|B|/(M:ℝ)^2 ≤ D) :
    ‖reciprocalSum M A B‖ ≤ 2/D := by
  have hhalf := hdist.trans (nearestDistance_le_half A)
  have h₁ := hdist.trans (min_le_left (Int.fract A) (1-Int.fract A))
  have h₂ := hdist.trans (min_le_right (Int.fract A) (1-Int.fract A))
  change D ≤ A-(⌊A⌋:ℝ) at h₁
  change D ≤ 1-(A-(⌊A⌋:ℝ)) at h₂
  have hu : |B|/(M:ℝ)^2 ≤ D/2 := by rw [mul_div_assoc] at hfar; linarith only [hfar]
  have h := reciprocalSum_nonstationary (j := ⌊A⌋) (A := A) (B := B) (δ := D/2)
    hM (by positivity) (by linarith) (by linarith) (by linarith)
  exact h.trans_eq (by ring)

/-- A single bound covers both stationary and nonstationary reciprocal
    phases on all distance scales D ≥ 1/M. -/
theorem reciprocalSum_middle {M : ℕ} {A B D : ℝ} (hM : 0 < M)
    (hD : 1/(M:ℝ) ≤ D) (hdist : D ≤ nearestDistance A) (hB : |B| ≤ (M:ℝ)^2) :
    ‖reciprocalSum M A B‖ ≤ 520 / √(D/(64*(M:ℝ))) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hd : 0 < D := (one_div_pos.mpr hm).trans_le hD
  have hroot : 0 < √(D/(64*(M:ℝ))) := Real.sqrt_pos.mpr (by positivity)
  by_cases hfar : 2*|B|/(M:ℝ)^2 ≤ D
  · apply (reciprocalSum_far hM hd hdist hfar).trans
    rw [div_le_div_iff₀ hd hroot]
    have hM' : 1 ≤ D*(M:ℝ) := (div_le_iff₀ hm).mp hD
    have hsq : D/(64*(M:ℝ)) ≤ D^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hM' hd.le,show 0 ≤ D^2*(M:ℝ) by positivity]
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hd.le] at h
    linarith
  · have hn : B ≠ 0 := by rintro rfl; simp at hfar; linarith
    apply (reciprocalSum_stationary hM hn hB).trans
    apply div_le_div_of_nonneg_left (by norm_num) hroot (Real.sqrt_le_sqrt _)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp (le_of_not_ge hfar)
    nlinarith only [mul_le_mul_of_nonneg_right h hm.le]

end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real

/-- Partition a finite family by the size of M times its distance to
    an integer. Boundaries shared by two adjacent intervals are allowed. -/
theorem distance_sum_dyadic {ι : Type*} (s : Finset ι) (d w : ι → ℝ)
    {M B : ℝ} {J : ℕ} (hM : 0 < M) (hJ : M ≤ (2:ℝ)^J)
    (hd : ∀ i ∈ s, d i ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsmall : ∑ i ∈ s.filter (fun i => d i ≤ 1/M), w i ≤ B)
    (hblock : ∀ j < J, ∑ i ∈ s.filter (fun i => (2:ℝ)^j/M ≤ d i ∧ d i ≤ 2*(2:ℝ)^j/M), w i ≤ B) :
    ∑ i ∈ s, w i ≤ ((J:ℝ)+1)*B := by
  classical
  have hex {t : ℝ} {n : ℕ} : 1 < t → t ≤ (2:ℝ)^n →
      ∃ j < n, (2:ℝ)^j ≤ t ∧ t ≤ 2*(2:ℝ)^j := by
    induction n with
    | zero => intro ht he; simp at he; linarith
    | succ n ih =>
      intro ht he
      by_cases hn : t ≤ (2:ℝ)^n
      · obtain ⟨j,hj,h₁,h₂⟩ := ih ht hn
        exact ⟨j,hj.trans (Nat.lt_succ_self _),h₁,h₂⟩
      · exact ⟨n,Nat.lt_succ_self _,(lt_of_not_ge hn).le,by simpa [pow_succ,mul_comm] using he⟩
  let inside := fun j (i : ι) => (2:ℝ)^j/M ≤ d i ∧ d i ≤ 2*(2:ℝ)^j/M
  have hone (i : ι) (hi : i ∈ s) : w i ≤ (if d i ≤ 1/M then w i else 0) +
      ∑ j ∈ range J, if inside j i then w i else 0 := by
    have hz (j : ℕ) : 0 ≤ if inside j i then w i else 0 := by split_ifs <;> first | exact hw i hi | exact le_rfl
    by_cases h : d i ≤ 1/M
    · simp only [ite_eq_left h,le_add_iff_nonneg_right]
      exact sum_nonneg (fun j _ => hz j)
    · rw [ite_eq_right h,zero_add]
      have ht : 1 < d i*M := (div_lt_iff₀ hM).mp (lt_of_not_ge h)
      have htop := (mul_le_of_le_one_left hM.le (hd i hi)).trans hJ
      obtain ⟨j,hj,h₁,h₂⟩ := hex ht htop
      have hin : inside j i := ⟨(div_le_iff₀ hM).mpr h₁,(le_div_iff₀ hM).mpr h₂⟩
      apply (show w i = (if inside j i then w i else 0) by rw [ite_eq_left hin]).le.trans
      exact single_le_sum (fun j _ => hz j) (mem_range.mpr hj)
  apply (sum_le_sum hone).trans
  rw [sum_add_distrib,sum_comm (s := s) (t := range J)]
  simp only [← sum_filter]
  apply (add_le_add hsmall (sum_le_sum (g := fun _ => B) (fun j hj => hblock j (mem_range.mp hj)))).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

private theorem block_of_pointwise {ι : Type*} {s : Finset ι} {f : ι → ℝ} {U : ℝ}
    (h : ∀ i ∈ s, f i ≤ U) : ∑ i ∈ s, f i ≤ (s.card:ℝ)*U := by
  apply (sum_le_sum (g := fun _ => U) h).trans_eq
  simp

/-- The mean value of reciprocal exponential sums over any family with
    a uniform count of near-integer slopes. All curvature signs are allowed. -/
theorem reciprocalSum_mean_of_counts {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {M J : ℕ} {K₁ K₂ D₀ : ℝ} (hM : 0 < M) (hJ : (M:ℝ) ≤ (2:ℝ)^J)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hcurv : ∀ i ∈ s, |b i| ≤ (M:ℝ)^2 ∧ 2*|b i|/(M:ℝ)^2 ≤ D₀)
    (hcount : ∀ z : ℝ, 0 ≤ z → ((s.filter (fun i => nearestDistance (a i) ≤ z)).card:ℝ) ≤ K₁+K₂*z) :
    ∑ i ∈ s, ‖reciprocalSum M (a i) (b i)‖ ≤
      ((J:ℝ)+1)*((4160:ℝ)*(M:ℝ)*K₁+8320*K₂*(1+√((M:ℝ)*D₀))) := by
  classical
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let d := fun i => nearestDistance (a i)
  let B := 4160*(M:ℝ)*K₁+8320*K₂*(1+√((M:ℝ)*D₀))
  have hroom : (M:ℝ)*K₁+K₂ ≤ B := by
    dsimp [B]
    nlinarith only [mul_nonneg hm.le hK₁,hK₂,mul_nonneg hK₂ (Real.sqrt_nonneg ((M:ℝ)*D₀))]
  apply distance_sum_dyadic s d _ hm hJ (fun i _ => (nearestDistance_le_half (a i)).trans (by norm_num))
    (fun _ _ => norm_nonneg _)
  · have h := block_of_pointwise (s := s.filter (fun i => d i ≤ 1/(M:ℝ)))
      (fun i _ => reciprocalSum_trivial (M := M) (A := a i) (B := b i))
    apply h.trans
    apply (mul_le_mul_of_nonneg_right (hcount (1/(M:ℝ)) (by positivity)) hm.le).trans
    apply le_trans _ hroom
    field_simp [hm.ne']
    ring_nf
    exact le_rfl
  · intro j _
    let D := (2:ℝ)^j/(M:ℝ)
    let t := s.filter (fun i => D ≤ d i ∧ d i ≤ 2*D)
    have hD : 0 < D := by dsimp [D]; positivity
    have hMD : 1/(M:ℝ) ≤ D := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) hm.le
    have ht : t ⊆ s.filter (fun i => d i ≤ 2*D) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
    have hcard := (Nat.cast_le.mpr (card_le_card ht)).trans (hcount (2*D) (by positivity))
    have htdef : s.filter (fun i => (2:ℝ)^j/(M:ℝ) ≤ d i ∧ d i ≤ 2*(2:ℝ)^j/(M:ℝ)) = t := by
      ext i
      simp only [t,D,mem_filter,mul_div_assoc]
    rw [htdef]
    by_cases hlarge : D₀ ≤ D
    · have hw (i : ι) (hi : i ∈ t) := reciprocalSum_far (A := a i) (B := b i) hM hD
        (mem_filter.mp hi).2.1 ((hcurv i (mem_filter.mp hi).1).2.trans hlarge)
      apply (block_of_pointwise hw).trans
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2/D)).trans
      have hinv : 1/D ≤ M := (div_le_iff₀ hD).mpr (by simpa [mul_comm] using (div_le_iff₀ hm).mp hMD)
      have he : (K₁+K₂*(2*D))*(2/D) = 2*K₁*(1/D)+4*K₂ := by field_simp [hD.ne']; ring
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left hinv hK₁,mul_nonneg hm.le hK₁,hK₂,
        mul_nonneg hK₂ (Real.sqrt_nonneg ((M:ℝ)*D₀))]
    · have hw (i : ι) (hi : i ∈ t) := reciprocalSum_middle (A := a i) (B := b i) hM hMD
        (mem_filter.mp hi).2.1 (hcurv i (mem_filter.mp hi).1).1
      apply (block_of_pointwise hw).trans
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 520/√(D/(64*(M:ℝ))))).trans
      have hdst : 0 < √D := Real.sqrt_pos.mpr hD
      have hms : 0 < √(M:ℝ) := Real.sqrt_pos.mpr hm
      have hMD' : 1 ≤ √D*√(M:ℝ) := by
        rw [← Real.sqrt_mul hD.le,← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((div_le_iff₀ hm).mp hMD)
      have hbase : √(M:ℝ)/√D ≤ M := by
        rw [div_le_iff₀ hdst]
        calc
          _ = 1*√(M:ℝ) := by ring
          _ ≤ (√D*√(M:ℝ))*√(M:ℝ) := mul_le_mul_of_nonneg_right hMD' hms.le
          _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hm.le,mul_comm]
      have hcur : √D*√(M:ℝ) ≤ √((M:ℝ)*D₀) := by
        rw [← Real.sqrt_mul hD.le,mul_comm D]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) hm.le)
      have he : (K₁+K₂*(2*D))*(520/√(D/(64*(M:ℝ)))) =
          4160*K₁*(√(M:ℝ)/√D)+8320*K₂*(√D*√(M:ℝ)) := by
        rw [Real.sqrt_div hD.le,Real.sqrt_mul (by norm_num : 0 ≤ (64:ℝ))]
        norm_num
        field_simp [hdst.ne',hms.ne']
        ring_nf
        simp only [Real.sq_sqrt hD.le]
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left hbase hK₁,mul_le_mul_of_nonneg_left hcur hK₂,hK₂]

/-- A frequency block of the double sum produced by the reciprocal
    curve. The coefficient of 1/m may depend arbitrarily on the shifts.
    No hypothesis on the distribution of the linear terms is needed. -/
theorem reciprocalSum_frequency_block {r T : ℝ} {S Q M L J : ℕ}
    (β : ℕ × ℕ → ℝ) (hr : r < 0) (_hT : 0 ≤ T)
    (hS : 0 < S) (hQ : 0 < Q) (hM : 0 < M)
    (hL : 1+(1/2:ℝ)^r ≤ L) (hJ : (M:ℝ) ≤ (2:ℝ)^J)
    (hsize : 2*(S:ℝ)*T ≤ (M:ℝ)^2)
    (hb : ∀ p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q), |β p| ≤ T) :
    let G := inversePowerSeparation r
    let K₁ := 16*(L*S:ℕ)*(Q:ℝ)*(2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ)))
    let K₂ := (256/G)*(L*S:ℕ)^2*(Q:ℝ)^2/(S:ℝ)+4*(L:ℝ)*(S:ℝ)*(Q:ℝ)^2
    ∑ z ∈ Ioc S (2*S) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q)),
       ‖reciprocalSum M ((z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r) ((z.1:ℝ)*β z.2)‖ ≤
      ((J:ℝ)+1)*(4160*(M:ℝ)*K₁+8320*K₂*(1+√(4*(S:ℝ)*T/M))) := by
  classical
  intro G K₁ K₂
  let w := (Ioc S (2*S)) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q))
  let a := fun z : ℕ × (ℕ × ℕ) => (z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r
  let b := fun z : ℕ × (ℕ × ℕ) => (z.1:ℝ)*β z.2
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : 1 ≤ (L:ℝ) := by linarith only [hL,Real.rpow_pos_of_pos (by norm_num : 0 < (1/2:ℝ)) r]
  have hls : 1 ≤ (L*S:ℕ) := Nat.mul_pos (by exact_mod_cast hl) hS
  have h₁ : 0 ≤ K₁ := by
    have hlog₁ : 0 ≤ Real.log (2*(L*S:ℕ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*(L*S) by omega))
    have hlog₂ : 0 ≤ Real.log (2*(Q:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*Q by omega))
    dsimp [K₁]
    positivity
  have hG : 0 < G := by
    change 0 < min 1 ((-r)*(2:ℝ)^(r-1))
    exact lt_min (by norm_num) (mul_pos (neg_pos.mpr hr) (by positivity))
  have h₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hcurv (z : ℕ × (ℕ × ℕ)) (hz : z ∈ w) :
      |b z| ≤ (M:ℝ)^2 ∧ 2*|b z|/(M:ℝ)^2 ≤ 4*(S:ℝ)*T/(M:ℝ)^2 := by
    have hz' := mem_product.mp hz
    have hs' : (z.1:ℝ) ≤ 2*S := by exact_mod_cast (mem_Ioc.mp hz'.1).2
    have hbd : |b z| ≤ 2*(S:ℝ)*T := by
      dsimp [b]; rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hs' (hb z.2 hz'.2) (abs_nonneg _) (by positivity)
    exact ⟨hbd.trans hsize,div_le_div_of_nonneg_right (by linarith only [hbd]) (by positivity)⟩
  have hcount (u : ℝ) (hu : 0 ≤ u) :
      ((w.filter (fun z => nearestDistance (a z) ≤ u)).card:ℝ) ≤ K₁+K₂*u := by
    let v := min u 1
    have hv₀ : 0 ≤ v := le_min hu zero_le_one
    have hv₁ : v ≤ 1 := min_le_right .. 
    have he : w.filter (fun z => nearestDistance (a z) ≤ u) = resonances S Q r v := by
      ext z
      simp only [w,resonances,mem_filter]
      apply and_congr_right
      intro _
      rw [← nearestDistance_le_iff]
      change nearestDistance (a z) ≤ u ↔ nearestDistance (a z) ≤ min u 1
      exact ⟨fun h => le_min h ((nearestDistance_le_half _).trans (by norm_num)),fun h => h.trans (min_le_left ..)⟩
    rw [he]
    apply (resonances_card hr hv₀ hv₁ hS hQ hL).trans
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left u 1) h₂) K₁)
    change _ ≤ K₁+K₂*v
    dsimp [K₁,K₂,G]
    ring_nf
    exact le_rfl
  apply (reciprocalSum_mean_of_counts w a b hM hJ h₁ h₂ hcurv hcount).trans_eq
  rw [show (M:ℝ)*(4*(S:ℝ)*T/(M:ℝ)^2)=4*(S:ℝ)*T/M by field_simp [hm.ne']]

private theorem even_frequency_sum (h : ℕ) (f : ℤ → ℝ) (heven : ∀ j, f (-j)=f j) :
    ∑ j ∈ Icc (-(h:ℤ)) h, f j = f 0 + 2*∑ j ∈ Icc 1 h, f j := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hset : Icc (-((h+1:ℕ):ℤ)) (h+1:ℕ) =
        insert (-((h+1:ℕ):ℤ)) (insert ((h+1:ℕ):ℤ) (Icc (-(h:ℤ)) h)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have h₁ : (-((h+1:ℕ):ℤ)) ∉ insert ((h+1:ℕ):ℤ) (Icc (-(h:ℤ)) h) := by
      simp only [mem_Icc,mem_insert]; omega
    have h₂ : ((h+1:ℕ):ℤ) ∉ Icc (-(h:ℤ)) h := by simp
    have hnat : Icc 1 (h+1) = insert (h+1) (Icc 1 h) := by ext j; simp only [mem_Icc,mem_insert]; omega
    rw [hset,sum_insert h₁,sum_insert h₂,heven,ih,hnat,sum_insert (by simp)]
    ring

private theorem dyadic_positive_sum (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (2^k), f j = f 1 + ∑ l ∈ range k, ∑ j ∈ Ioc (2^l) (2*2^l), f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Icc 1 (2^(k+1)) = Icc 1 (2^k) ∪ Ioc (2^k) (2*2^k) := by
      ext n
      simp only [mem_Icc,mem_union,mem_Ioc,pow_succ]
      have hp : 0 < 2^k := by positivity
      omega
    have hd : Disjoint (Icc 1 (2^k)) (Ioc (2^k) (2*2^k)) := by
      apply disjoint_left.mpr; intro n hn₁ hn₂
      exact (not_lt_of_ge (mem_Icc.mp hn₁).2) (mem_Ioc.mp hn₂).1
    rw [hset,sum_union hd,ih,sum_range_succ]
    ring

open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_neg)

/-- Finite Fejér estimate on a single affine plus reciprocal curve. -/
theorem reciprocal_hits_fourier {M H : ℕ} {A B V : ℝ} (hH : 0 < H) (hV : (H:ℝ)*V ≤ 1) :
    (((Ioc M (2*M)).filter (fun m : ℕ => nearestDistance (A*m+B/m) ≤ V)).card:ℝ) ≤
      (9*Real.pi^2/(2*H))*((M:ℝ)+2*∑ s ∈ Icc 1 H, ‖reciprocalSum M ((s:ℝ)*A) ((s:ℝ)*B)‖) := by
  classical
  let f := fun m : ℕ => A*m+B/m
  let normF := fun j : ℤ => ‖∑ m ∈ Ioc M (2*M), eK (f m*j)‖
  have h := nearInteger_count_fourier (Ioc M (2*M)) f hH hV
  simp_rw [← nearestDistance_le_iff] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ∑ j ∈ Icc (-(H:ℤ)) H, normF j ≤ _
  have heven (j : ℤ) : normF (-j) = normF j := by
    dsimp [normF]
    simp_rw [Int.cast_neg,mul_neg,eK_neg,← map_sum,Complex.norm_conj]
  rw [even_frequency_sum H normF heven]
  have h₁ (s : ℕ) : normF s = ‖reciprocalSum M ((s:ℝ)*A) ((s:ℝ)*B)‖ := by
    dsimp [normF,reciprocalSum,f]
    congr 1
    apply sum_congr rfl
    intro m _
    congr 1
    push_cast
    ring
  have h₀ : normF 0 = M := by
    simp [normF,eK,two_mul]
  simp only [h₀,h₁,le_refl]

def curveHitCount (M Q : ℕ) (r V : ℝ) (β : ℕ × ℕ → ℝ) : ℝ :=
  ∑ p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q),
    (((Ioc M (2*M)).filter (fun m : ℕ => nearestDistance (((p.1:ℝ)/p.2)^r*m+β p/m) ≤ V)).card:ℝ)

def reciprocalBlockBound (r T : ℝ) (S Q M L J : ℕ) : ℝ :=
  let K₁ := 16*(L*S:ℕ)*(Q:ℝ)*(2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ)))
  let K₂ := (256/inversePowerSeparation r)*(L*S:ℕ)^2*(Q:ℝ)^2/(S:ℝ)+4*(L:ℝ)*(S:ℝ)*(Q:ℝ)^2
  ((J:ℝ)+1)*(4160*(M:ℝ)*K₁+8320*K₂*(1+√(4*(S:ℝ)*T/M)))

/-- A count of integer points near the actual family indexed by the
    two Weyl shifts. The real reciprocal coefficients can vary freely. -/
theorem curveHitCount_bound {r T V : ℝ} {k Q M L J : ℕ}
    (β : ℕ × ℕ → ℝ) (hr : r < 0) (hT : 0 ≤ T) (hQ : 0 < Q) (hM : 0 < M)
    (hL : 1+(1/2:ℝ)^r ≤ L) (hJ : (M:ℝ) ≤ (2:ℝ)^J)
    (hV : (2:ℝ)^k*V ≤ 1) (hsize : 2*(2:ℝ)^k*T ≤ (M:ℝ)^2)
    (hb : ∀ p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q), |β p| ≤ T) :
    curveHitCount M Q r V β ≤ (9*Real.pi^2/(2*(2:ℝ)^k))*
      (3*(M:ℝ)*((Q:ℝ)+1)^2+2*∑ l ∈ range k, reciprocalBlockBound r T (2^l) Q M L J) := by
  classical
  let H : ℕ := 2^k
  let pset := Icc Q (2*Q) ×ˢ Icc Q (2*Q)
  let w := fun (s : ℕ) (p : ℕ × ℕ) => ‖reciprocalSum M ((s:ℝ)*((p.1:ℝ)/p.2)^r) ((s:ℝ)*β p)‖
  have hH : 0 < H := by dsimp [H]; positivity
  have hcast : (H:ℝ)=(2:ℝ)^k := by dsimp [H]; push_cast; rfl
  let C := 9*Real.pi^2/(2*(2:ℝ)^k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcard : (pset.card:ℝ) = ((Q:ℝ)+1)^2 := by
    dsimp [pset]; rw [card_product,Nat.card_Icc]
    rw [show 2*Q+1-Q=Q+1 by omega]
    push_cast
    ring
  have hmajor : curveHitCount M Q r V β ≤ ∑ p ∈ pset, C*((M:ℝ)+2*∑ s ∈ Icc 1 H,w s p) := by
    apply sum_le_sum
    intro p _
    simpa only [w,C,← hcast] using reciprocal_hits_fourier (A := ((p.1:ℝ)/p.2)^r) (B := β p) hH (hcast ▸ hV)
  apply hmajor.trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hcard]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [sum_comm (s := pset),dyadic_positive_sum k]
  have hfirst := block_of_pointwise (s := pset) (fun p _ => reciprocalSum_trivial (M := M)
    (A := (1:ℕ)*((p.1:ℝ)/p.2)^r) (B := (1:ℕ)*β p))
  change (∑ p ∈ pset, w 1 p) ≤ _ at hfirst
  rw [hcard] at hfirst
  have hblocks : ∑ l ∈ range k, ∑ s ∈ Ioc (2^l) (2*2^l), ∑ p ∈ pset, w s p ≤
      ∑ l ∈ range k, reciprocalBlockBound r T (2^l) Q M L J := by
    apply sum_le_sum
    intro l hl
    have hlk := Nat.le_of_lt (mem_range.mp hl)
    have hs : (2:ℝ)^l ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hlk
    have hbd : 2*((2^l:ℕ):ℝ)*T ≤ (M:ℝ)^2 := by
      push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hT).trans hsize
    rw [← sum_product']
    exact reciprocalSum_frequency_block β hr hT (by positivity) hQ hM hL hJ hbd hb
  linarith only [hfirst,hblocks]

def curveFrequencyConstant (r t : ℝ) (L : ℕ) :=
  4160*16*(L:ℝ)+8320*((256/inversePowerSeparation r)*(L:ℝ)^2+4*L)*(1+2*√t)

def curveLog (L Q : ℕ) := 2+Real.log (2*(L*Q:ℕ))+Real.log (2*(Q:ℝ))

theorem curveLog_one_le {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) : 1 ≤ curveLog L Q := by
  have h₁ : 0 ≤ Real.log (2*(L*Q:ℕ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*(L*Q) by have h := Nat.mul_pos hL hQ; omega))
  have h₂ : 0 ≤ Real.log (2*(Q:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*Q by omega))
  dsimp [curveLog]
  linarith

theorem curveFrequencyConstant_nonneg {r t : ℝ} {L : ℕ} (hr : r < 0) :
    0 ≤ curveFrequencyConstant r t L := by
  have hg : 0 < inversePowerSeparation r := lt_min (by norm_num) (mul_pos (neg_pos.mpr hr) (by positivity))
  dsimp [curveFrequencyConstant]
  positivity

/-- The condition Q⁵ ≤ M³ controls the stationary contribution in each
    frequency block all the way to the needed power Q=M^(3/5). -/
theorem reciprocalBlockBound_power {r t : ℝ} {S H Q M L J : ℕ} (hr : r < 0) (ht : 0 ≤ t)
    (hS : 0 < S) (hSH : S ≤ H) (hHQ : H ≤ Q) (hQM : Q ≤ M) (hL : 0 < L)
    (hpow : (Q:ℝ)^5 ≤ (M:ℝ)^3) :
    reciprocalBlockBound r (t*(Q:ℝ)^2) S Q M L J ≤
      ((J:ℝ)+1)*curveFrequencyConstant r t L*(M:ℝ)*
        ((H:ℝ)*Q*curveLog L Q+(Q:ℝ)^2) := by
  have hQ := hS.trans_le (hSH.trans hHQ)
  have hM := hQ.trans_le hQM
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hsH : (S:ℝ) ≤ H := by exact_mod_cast hSH
  have hsQ : (S:ℝ) ≤ Q := by exact_mod_cast hSH.trans hHQ
  have hsM : (S:ℝ) ≤ M := by exact_mod_cast (hSH.trans hHQ).trans hQM
  have hLog : 0 ≤ curveLog L Q := zero_le_one.trans (curveLog_one_le hL hQ)
  have hlog : 2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ)) ≤ curveLog L Q := by
    have hLS : 0 < L*S := Nat.mul_pos hL hS
    have hv : 2*(L*S) ≤ 2*(L*Q) := by gcongr; exact hSH.trans hHQ
    have h : Real.log (2*(L*S:ℕ)) ≤ Real.log (2*(L*Q:ℕ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < 2*(L*S) by omega)) (by exact_mod_cast hv)
    dsimp [curveLog]
    linarith
  have hp := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsQ 3) (sq_nonneg (Q:ℝ))).trans
    (show (Q:ℝ)^3*(Q:ℝ)^2 ≤ (M:ℝ)^3 by convert hpow using 1; ring)
  have hroot : (S:ℝ)*√(4*(S:ℝ)*(t*(Q:ℝ)^2)/M) ≤ 2*√t*(M:ℝ) := by
    have hx : 0 ≤ 4*(S:ℝ)*(t*(Q:ℝ)^2)/M := by positivity
    have hw : ((S:ℝ)*√(4*(S:ℝ)*(t*(Q:ℝ)^2)/M))^2 ≤ (2*√t*(M:ℝ))^2 := by
      rw [mul_pow,Real.sq_sqrt hx,mul_pow,mul_pow,Real.sq_sqrt ht]
      rw [← mul_div_assoc,div_le_iff₀ hm]
      nlinarith only [mul_le_mul_of_nonneg_left hp ht]
    exact le_of_sq_le_sq hw (by positivity)
  let G := inversePowerSeparation r
  have hg : 0 < G := lt_min (by norm_num) (mul_pos (neg_pos.mpr hr) (by positivity))
  let C := (256/G)*(L:ℝ)^2+4*L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₁ : 16*(L*S:ℕ)*(Q:ℝ)*(2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ))) ≤
      (16*(L:ℝ))*((H:ℝ)*Q*curveLog L Q) := by
    apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 16*(L*S:ℕ)*(Q:ℝ))).trans
    push_cast
    calc
      _ = (16*(L:ℝ))*((S:ℝ)*Q*curveLog L Q) := by ring
      _ ≤ _ := by gcongr
  have h₂ : (256/G)*(L*S:ℕ)^2*(Q:ℝ)^2/(S:ℝ)+4*(L:ℝ)*(S:ℝ)*(Q:ℝ)^2 = C*(S:ℝ)*(Q:ℝ)^2 := by
    dsimp [C]; push_cast; field_simp [hs.ne']
  have hw : (S:ℝ)*(1+√(4*(S:ℝ)*(t*(Q:ℝ)^2)/M)) ≤ (M:ℝ)*(1+2*√t) := by linarith only [hsM,hroot]
  have h₂b := mul_le_mul_of_nonneg_left hw (mul_nonneg hC (sq_nonneg (Q:ℝ)))
  unfold reciprocalBlockBound
  change ((J:ℝ)+1)*_ ≤ _
  rw [h₂]
  have hmain := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4160*(M:ℝ) by positivity)
  have htotal : 4160*(M:ℝ)*(16*(L*S:ℕ)*(Q:ℝ)*(2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ))))+
      8320*(C*(S:ℝ)*(Q:ℝ)^2)*(1+√(4*(S:ℝ)*(t*(Q:ℝ)^2)/M)) ≤
      curveFrequencyConstant r t L*(M:ℝ)*((H:ℝ)*Q*curveLog L Q+(Q:ℝ)^2) := by
    change _ ≤ (4160*16*(L:ℝ)+8320*C*(1+2*√t))*(M:ℝ)*_
    have hcross₁ : 0 ≤ (L:ℝ)*(M:ℝ)*(Q:ℝ)^2 := by positivity
    have hcross₂ : 0 ≤ C*(1+2*√t)*(M:ℝ)*((H:ℝ)*Q*curveLog L Q) := by positivity
    linarith only [hmain,h₂b,hcross₁,hcross₂]
  exact (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (J:ℝ)+1)).trans_eq (by ring)

private theorem cutoff_choice {Q : ℕ} {V : ℝ} (hQ : 0 < Q) (hV : 0 ≤ V) (hV₁ : V ≤ 1) :
    ∃ k : ℕ, 2^k ≤ Q ∧ (2:ℝ)^k*V ≤ 1 ∧ 1/(2:ℝ)^k ≤ 2*(V+1/Q) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  by_cases hc : (Q:ℝ)*V ≤ 1
  · let k := Nat.log 2 Q
    have hlow : 2^k ≤ Q := Nat.pow_log_le_self 2 hQ.ne'
    have hu : (Q:ℝ) ≤ 2*(2:ℝ)^k := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) Q
      rw [pow_succ,mul_comm] at h
      exact_mod_cast h.le
    refine ⟨k,hlow,(mul_le_mul_of_nonneg_right (by exact_mod_cast hlow) hV).trans hc,?_⟩
    have h := (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^k) hq).mpr (by linarith only [hu] : 1*(Q:ℝ) ≤ 2*(2:ℝ)^k)
    exact h.trans (by rw [show 2/(Q:ℝ)=2*(1/Q) by ring]; linarith only [hV])
  · have hv : 0 < V := by
      rcases eq_or_lt_of_le hV with h | h
      · rw [← h,mul_zero] at hc; norm_num at hc
      · exact h
    let N := ⌊1/V⌋₊
    have hn : 0 < N := Nat.floor_pos.mpr ((one_le_div hv).mpr hV₁)
    let k := Nat.log 2 N
    have hlow : 2^k ≤ N := Nat.pow_log_le_self 2 hn.ne'
    have hfloor : (N:ℝ) ≤ 1/V := Nat.floor_le (by positivity)
    have hinv : 1/V < (N:ℝ)+1 := Nat.lt_floor_add_one _
    have hNQ : N ≤ Q := by exact_mod_cast hfloor.trans ((div_le_iff₀ hv).mpr (le_of_not_ge hc))
    have hhi : (N:ℝ)+1 ≤ 2*(2:ℝ)^k := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N
      rw [pow_succ,mul_comm] at h
      exact_mod_cast h
    refine ⟨k,hlow.trans hNQ,(le_div_iff₀ hv).mp ((by exact_mod_cast hlow : (2:ℝ)^k ≤ N).trans hfloor),?_⟩
    have h := (div_le_iff₀ hv).mp ((le_of_lt hinv).trans hhi)
    have h' : 1/(2:ℝ)^k ≤ 2*V := (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
    linarith only [h',show 0 ≤ 1/(Q:ℝ) by positivity]

def curveCountBound (r t V : ℝ) (M Q L J : ℕ) :=
  let u := 2*(V+1/(Q:ℝ))
  (9*Real.pi^2/2)*(3*(M:ℝ)*((Q:ℝ)+1)^2*u+
    2*(J:ℝ)*((J:ℝ)+1)*curveFrequencyConstant r t L*(M:ℝ)*((Q:ℝ)*curveLog L Q+(Q:ℝ)^2*u))

/-- An explicit diagonal plus volume bound, up to logarithmic factors,
    for the reciprocal family at Q⁵ ≤ M³. -/
theorem curveHitCount_spacing {r t V : ℝ} {Q M L J : ℕ} (β : ℕ × ℕ → ℝ)
    (hr : r < 0) (ht : 0 ≤ t) (hV : 0 ≤ V) (hV₁ : V ≤ 1)
    (hQ : 0 < Q) (hQM : Q ≤ M) (hL : 1+(1/2:ℝ)^r ≤ L) (hJ : (M:ℝ) ≤ (2:ℝ)^J)
    (hpow : (Q:ℝ)^5 ≤ (M:ℝ)^3) (hsize : 2*t*(Q:ℝ)^3 ≤ (M:ℝ)^2)
    (hb : ∀ p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q), |β p| ≤ t*(Q:ℝ)^2) :
    curveHitCount M Q r V β ≤ curveCountBound r t V M Q L J := by
  obtain ⟨k,hkQ,hkV,hinv⟩ := cutoff_choice hQ hV hV₁
  let H : ℕ := 2^k
  have hh : 0 < H := by dsimp [H]; positivity
  have hh' : 0 < (2:ℝ)^k := by positivity
  have hH : (H:ℝ)=(2:ℝ)^k := by dsimp [H]; push_cast; rfl
  have hkQ' : (2:ℝ)^k ≤ Q := by exact_mod_cast hkQ
  have hj : k ≤ J := by
    by_contra! hn
    have hlt := pow_lt_pow_right₀ (by norm_num : 1 < (2:ℝ)) hn
    linarith only [hlt,hJ,hkQ',show (Q:ℝ) ≤ M by exact_mod_cast hQM]
  have hL' : 0 < L := by
    exact_mod_cast (show 0 < (L:ℝ) by linarith only [hL,Real.rpow_pos_of_pos (by norm_num : 0 < (1/2:ℝ)) r])
  have hC := curveFrequencyConstant_nonneg (t := t) (L := L) hr
  have hl := curveLog_one_le hL' hQ
  let C := curveFrequencyConstant r t L
  let A := ((J:ℝ)+1)*C*(M:ℝ)
  let u := 2*(V+1/(Q:ℝ))
  let W := (H:ℝ)*(Q:ℝ)*curveLog L Q+(Q:ℝ)^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := by dsimp [A,C]; positivity
  have hsz : 2*(2:ℝ)^k*(t*(Q:ℝ)^2) ≤ (M:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hkQ' (show 0 ≤ 2*t*(Q:ℝ)^2 by positivity)
    linarith only [h,hsize]
  have h := curveHitCount_bound β hr (by positivity : 0 ≤ t*(Q:ℝ)^2) hQ (hQ.trans_le hQM) hL hJ hkV hsz hb
  have hsum : ∑ l ∈ range k, reciprocalBlockBound r (t*(Q:ℝ)^2) (2^l) Q M L J ≤ (J:ℝ)*(A*W) := by
    apply (sum_le_sum (g := fun _ => A*W) (fun l hlr => reciprocalBlockBound_power
      hr ht (by positivity) (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (mem_range.mp hlr).le)
      hkQ hQM hL' hpow)).trans
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (mul_nonneg hA hW)
  have hfactor : 0 ≤ 9*Real.pi^2/(2*(2:ℝ)^k) := by positivity
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (2:ℝ)))
    (3*(M:ℝ)*((Q:ℝ)+1)^2)) hfactor).trans
  rw [show curveCountBound r t V M Q L J =
    (9*Real.pi^2/2)*(3*(M:ℝ)*((Q:ℝ)+1)^2*u+2*(J:ℝ)*A*((Q:ℝ)*curveLog L Q+(Q:ℝ)^2*u))
    by dsimp [curveCountBound,u,A,C]; ring]
  have he : 9*Real.pi^2/(2*(2:ℝ)^k)*(3*(M:ℝ)*((Q:ℝ)+1)^2+2*((J:ℝ)*(A*W))) =
      (9*Real.pi^2/2)*(3*(M:ℝ)*((Q:ℝ)+1)^2*(1/(2:ℝ)^k)+
        2*(J:ℝ)*A*((Q:ℝ)*curveLog L Q+(Q:ℝ)^2*(1/(2:ℝ)^k))) := by
    dsimp [W]
    rw [hH]
    field_simp [hh'.ne']
  rw [he]
  gcongr

/-- Simpler homogeneous form of the reciprocal-family bound. -/
theorem curveCountBound_diagonal_volume {r t V : ℝ} {M Q L J : ℕ}
    (hr : r < 0) (hV : 0 ≤ V) (hQ : 0 < Q) (hL : 0 < L) :
    curveCountBound r t V M Q L J ≤
      ((9*Real.pi^2/2)*(24+6*curveFrequencyConstant r t L))*
      ((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+V*M*(Q:ℝ)^2) := by
  let C := curveFrequencyConstant r t L
  let U := 2*(V+1/(Q:ℝ))
  let N := (M:ℝ)*Q+V*M*(Q:ℝ)^2
  let B := ((J:ℝ)+1)^2
  let D := curveLog L Q
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hq₁ : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hD : 1 ≤ D := curveLog_one_le hL hQ
  have hB : 1 ≤ B := by dsimp [B]; nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (J:ℝ)]
  have hC : 0 ≤ C := curveFrequencyConstant_nonneg hr
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hEq : (M:ℝ)*(Q:ℝ)^2*U=2*N := by dsimp [N,U]; field_simp [hq.ne']; ring
  have hmain : 3*(M:ℝ)*((Q:ℝ)+1)^2*U ≤ 24*N := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (Q:ℝ)+1)
        (by linarith : (Q:ℝ)+1 ≤ 2*Q) 2) (by positivity : 0 ≤ 3*(M:ℝ))) hU
    linarith only [h,hEq]
  have hmQ : (M:ℝ)*Q ≤ N := by dsimp [N]; exact le_add_of_nonneg_right (by positivity)
  have hnD : N ≤ D*N := le_mul_of_one_le_left hN hD
  have hsum : (M:ℝ)*((Q:ℝ)*D+(Q:ℝ)^2*U) ≤ 3*(D*N) := by
    linarith only [mul_le_mul_of_nonneg_left hmQ (zero_le_one.trans hD),hEq,hnD]
  have hJ : (J:ℝ)*((J:ℝ)+1) ≤ B := by dsimp [B]; nlinarith only [Nat.cast_nonneg (α := ℝ) J]
  have hterm := mul_le_mul (mul_le_mul_of_nonneg_right hJ hC) hsum
    (show 0 ≤ (M:ℝ)*((Q:ℝ)*D+(Q:ℝ)^2*U) by positivity) (mul_nonneg (zero_le_one.trans hB) hC)
  have hN' : N ≤ B*(D*N) := hnD.trans (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hD) hN) hB)
  change (9*Real.pi^2/2)*(3*(M:ℝ)*((Q:ℝ)+1)^2*U+
    2*(J:ℝ)*((J:ℝ)+1)*C*M*((Q:ℝ)*D+(Q:ℝ)^2*U)) ≤ _
  calc
    _ ≤ (9*Real.pi^2/2)*((24+6*C)*B*D*N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hmain,hterm,hN']
    _ = _ := by ring

end
end RivatSargos2001
