import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series45
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47
import Mathlib.Analysis.Calculus.ContDiff.Deriv

-- Adapted for this bundle from SuperPolyChar2.Part63S86SmoothJet. See entry for licenses and changes.
section Part63S86SmoothJet
namespace SuperPolyChar2.Part63.S86.ThreeSmallest

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b1A SuperPolyChar2.Part36b1b
open scoped Classical ContDiff
noncomputable section

set_option maxHeartbeats 4000000 in
def psi (t : ℝ) : ℝ :=
  -t * (1 - Real.smoothTransition (t - 1) - Real.smoothTransition (-t - 1))

set_option maxHeartbeats 4000000 in
theorem psi_zero {t : ℝ} (ht : t ≤ -2 ∨ 2 ≤ t) : psi t = 0 := by
  unfold psi
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -t - 1)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0)]
    ring

set_option maxHeartbeats 4000000 in
theorem psi_smooth : ContDiff ℝ ∞ psi := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold psi
  exact (contDiff_id.neg).mul ((contDiff_const.sub
    (ht.comp (contDiff_id.sub contDiff_const))).sub
      (ht.comp (contDiff_id.neg.sub contDiff_const)))

set_option maxHeartbeats 4000000 in
theorem psi_compact : HasCompactSupport psi := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-2:ℝ)) (b := 2))
  intro t ht
  have h := Function.mem_support.mp ht
  exact ⟨le_of_not_gt (fun e => h (psi_zero (.inl e.le))),
    le_of_not_gt (fun e => h (psi_zero (.inr e.le)))⟩

set_option maxHeartbeats 4000000 in
def Jet (B : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ t, |f t| ≤ B
  | k+1, f => (∀ t, |f t| ≤ B) ∧ Differentiable ℝ f ∧ Jet B k (deriv f)

set_option maxHeartbeats 4000000 in
theorem Jet.le {B : ℝ} {k : ℕ} {f : ℝ → ℝ} (h : Jet B k f) : ∀ t, |f t| ≤ B := by
  cases k with
  | zero => rw [Jet] at h; exact h
  | succ k => rw [Jet] at h; exact h.1

set_option maxHeartbeats 4000000 in
theorem Jet.mono {B C : ℝ} {k : ℕ} {f : ℝ → ℝ} (h : Jet B k f) (hb : B ≤ C) :
    Jet C k f := by
  induction k generalizing f with
  | zero =>
    rw [Jet]
    exact fun t => (h.le t).trans hb
  | succ k ih =>
    rw [Jet] at h ⊢
    exact ⟨fun t => (h.1 t).trans hb, h.2.1, ih h.2.2⟩

set_option maxHeartbeats 4000000 in
private theorem compact_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ Jet B 0 f := by
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn hc hf.continuous.continuousOn
  refine ⟨max C 0, le_max_right .., ?_⟩
  rw [Jet]
  intro t
  by_cases ht : f t = 0
  · rw [ht, abs_zero]; exact le_max_right ..
  · have h := hC t (subset_tsupport f (Function.mem_support.mpr ht))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left ..)

set_option maxHeartbeats 4000000 in
private theorem compact_jet (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ Jet B k f := by
  induction k generalizing f with
  | zero =>
    exact compact_zero hf hc
  | succ k ih =>
    obtain ⟨hd,he⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨C,_,hC⟩ := ih he hc.deriv
    obtain ⟨B,hB,hb⟩ := compact_zero hf hc
    refine ⟨max B C, hB.trans (le_max_left ..), ?_⟩
    rw [Jet]
    exact ⟨fun t => (hb.le t).trans (le_max_left ..), hd, hC.mono (le_max_right ..)⟩

set_option maxHeartbeats 4000000 in
theorem psi_jet : ∃ B : ℝ, 0 ≤ B ∧ Jet B 3 psi :=
  compact_jet 3 psi_smooth psi_compact

set_option maxHeartbeats 4000000 in
def diff (h : ℝ) (f : ℝ → ℝ) (t : ℝ) := f t - f (t + h)

set_option maxHeartbeats 4000000 in
private theorem diff_le {B h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hb : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    |diff h f t| ≤ B * h := by
  have hg := Convex.norm_image_sub_le_of_norm_deriv_le (f:=f) (x:=t) (y:=t+h)
    (C:=B) (fun u _ => hf u) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
    (convex_univ (𝕜:=ℝ)) (Set.mem_univ _) (Set.mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hg
  rw [diff, abs_sub_comm]
  exact hg

set_option maxHeartbeats 4000000 in
theorem Jet.diff_step {B h : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : Jet B (k+1) f) (hh : 0 ≤ h) : Jet (B*h) k (diff h f) := by
  induction k generalizing f with
  | zero =>
    change (∀ t, |f t| ≤ B) ∧ Differentiable ℝ f ∧ Jet B 0 (deriv f) at hf
    change ∀ t, |diff h f t| ≤ B*h
    exact diff_le hh hf.2.1 hf.2.2.le
  | succ k ih =>
    rw [Jet] at hf ⊢
    have hd (t) : HasDerivAt (diff h f) (diff h (deriv f) t) t :=
      (hf.2.1 t).hasDerivAt.sub (HasDerivAt.comp_add_const t h (hf.2.1 (t+h)).hasDerivAt)
    have e : deriv (diff h f) = diff h (deriv f) := funext (fun t => (hd t).deriv)
    rw [e]
    exact ⟨diff_le hh hf.2.1 hf.2.2.le, fun t => (hd t).differentiableAt, ih hf.2.2⟩

set_option maxHeartbeats 4000000 in
def point (n : ℕ) (Y : ℝ) (i : ℕ) : ℝ := ((i:ℝ) - n/2) / Y

set_option maxHeartbeats 4000000 in
theorem point_add (n : ℕ) (Y : ℝ) (i d : ℕ) :
    point n Y (i+d) = point n Y i + d / Y := by
  unfold point
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem kernel_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 20000 < x) (d : ℕ) :
    kernel x n d = psi (point n (n / x) d) / x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx' : 0 < x := by linarith
  let t := point n (n / x) d
  have he : t = ((d:ℝ) - (n:ℝ)/2) * x / n := by
    unfold t point
    rw [div_div_eq_mul_div]
  change _ = psi t / x
  by_cases hd : d ≤ n
  · have hd' : ((n-d:ℕ):ℝ) = n - (d:ℝ) := Nat.cast_sub hd
    have e1 : (1/2 - (d:ℝ)/n)*x = -t := by rw [he]; field_simp; ring
    have e2 : (1/2 - ((n:ℝ)-d)/n)*x = t := by rw [he]; field_simp; ring
    simp only [kernel, shoulder, s86SmoothDegreeWeight, halfWeight, hd', e1, e2, psi]
    rcases le_total (d:ℝ) ((n:ℝ)/2) with h | h
    · have ht : t ≤ 0 := by
        rw [he]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx'.le) hn'.le
      rw [max_eq_right (sub_nonneg.mpr h),
        max_eq_left (by linarith : (n:ℝ)/2 - ((n:ℝ)-d) ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), he]
      field_simp
      ring
    · have ht : 0 ≤ t := by
        rw [he]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) hx'.le) hn'.le
      rw [max_eq_left (sub_nonpos.mpr h),
        max_eq_right (by linarith : 0 ≤ (n:ℝ)/2 - ((n:ℝ)-d)),
        Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0), he]
      field_simp
      ring
  · have hd' : (n:ℝ) < d := by exact_mod_cast Nat.lt_of_not_ge hd
    have ht : 2 ≤ t := by
      rw [he, le_div_iff₀ hn']
      nlinarith [mul_pos (sub_pos.mpr hd') hx']
    rw [kernel_zero hx hn (Or.inr (by omega : 51*n ≤ 100*d)), psi_zero (.inr ht), zero_div]

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite49x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite49x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem profile_radical (x : ℝ) (n m : ℕ) {U : K[X]} (hu : U.Monic) :
    profile x n U m = profile x n (∏ P ∈ irredSuppK U, P) m := by
  let R := ∏ P ∈ irredSuppK U, P
  have hr : R.Monic := monic_prod_of_monic _ _ (fun _ hp => monic_of_mem_irredSuppK hp)
  have hd : R ∣ U := by
    calc
      R ∣ ∏ P ∈ irredSuppK U, P ^ multK U P :=
        prod_dvd_prod_of_dvd _ _ fun P hP => dvd_pow_self P (multK_pos_of_mem_irredSuppK hP).ne'
      _ = U := (monic_eq_prod_irredSuppK hu).symm
  have sub : monicDivisorsK R ⊆ monicDivisorsK U := by
    intro a ha
    obtain ⟨am,ad⟩ := (mem_monicDivisorsK hr.ne_zero).mp ha
    exact (mem_monicDivisorsK hu.ne_zero).mpr ⟨am,ad.trans hd⟩
  symm
  apply sum_subset sub
  intro a ha h
  obtain ⟨am,ad⟩ := (mem_monicDivisorsK hu.ne_zero).mp ha
  have ns : ¬Squarefree a := by
    intro hs
    have inc : irredSuppK a ⊆ irredSuppK U := by
      intro P hP
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff am.ne_zero).mp hP
      exact (mem_irredSuppK_iff hu.ne_zero).mpr ⟨pm,pi,pd.trans ad⟩
    apply h
    refine (mem_monicDivisorsK hr.ne_zero).mpr ⟨am, ?_⟩
    exact (eq_prod_irredSuppK_of_monic_sqf am hs).symm ▸
      prod_dvd_prod_of_subset _ _ (fun P => P) inc
  rw [muK_of_not_squarefree ns, Int.cast_zero, zero_mul]

set_option maxHeartbeats 4000000 in
theorem profile_unit (x : ℝ) (n : ℕ) : profile x n (1:K[X]) = kernel x n := by
  have h : monicDivisorsK (1:K[X]) = {1} := by
    ext a
    rw [mem_monicDivisorsK one_ne_zero, mem_singleton]
    exact ⟨fun e => e.1.eq_one_of_isUnit (isUnit_of_dvd_one e.2), fun e =>
      e.symm ▸ ⟨monic_one, dvd_refl _⟩⟩
  funext m
  simp [profile, h, muK_one]

set_option maxHeartbeats 4000000 in
theorem profile_cube (x : ℝ) (n m : ℕ) {U : K[X]} (hu : U.Monic) :
    profile x n U m = cube (irredSuppK U) natDegree (kernel x n) m := by
  have h (P) (hp : P ∈ irredSuppK U) :
      P.Monic ∧ Irreducible P ∧ IsCoprime P 1 :=
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp, isCoprime_one_right⟩
  have cop (P) (hp : P ∈ irredSuppK U) (Q) (hq : Q ∈ irredSuppK U) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨pm,pi,_⟩ := h P hp
    obtain ⟨qm,qi,_⟩ := h Q hq
    exact pi.coprime_iff_not_dvd.mpr (fun dv =>
      hne (monic_prime_dvd_prime_eq pm qm pi.prime qi.prime dv))
  have H := profile_factor x n (monic_one (R:=K)) (irredSuppK U) (fun P => P) h cop m
  rw [one_mul, profile_unit] at H
  exact (profile_radical x n m hu).trans H

set_option maxHeartbeats 4000000 in
def Supported (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ t, f t ≠ 0 → (k:ℝ) - 5 ≤ t ∧ t ≤ 2

set_option maxHeartbeats 4000000 in
theorem psi_supported : Supported 3 psi := by
  intro t ht
  have h₁ : -2 ≤ t := le_of_not_gt (fun h => ht (psi_zero (.inl h.le)))
  have h₂ : t ≤ 2 := le_of_not_gt (fun h => ht (psi_zero (.inr h.le)))
  exact ⟨by norm_num; exact h₁, h₂⟩

set_option maxHeartbeats 4000000 in
theorem Supported.diff_step {k : ℕ} {f : ℝ → ℝ} (hf : Supported (k+1) f)
    {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) : Supported k (diff h f) := by
  intro t ht
  by_cases he : f t = 0
  · have he' : f (t+h) ≠ 0 := fun e => ht (by rw [diff, he, e, sub_zero])
    obtain ⟨a,b⟩ := hf _ he'
    push_cast at a
    constructor <;> linarith
  · obtain ⟨a,b⟩ := hf _ he
    push_cast at a
    exact ⟨by linarith, b⟩

set_option maxHeartbeats 4000000 in
theorem support_count {Y : ℝ} (hy : 1 ≤ Y) {k : ℕ} {f : ℝ → ℝ}
    (hf : Supported k f) (n u : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, f (point n Y (i+u)) ≠ 0) : (S.card:ℝ) ≤ 8 * Y := by
  have hy' : 0 < Y := by linarith
  by_cases he : S.Nonempty
  · let a := S.min' he
    let b := S.max' he
    have ha : a ∈ S := S.min'_mem he
    have hb : b ∈ S := S.max'_mem he
    have hab : a ≤ b := S.min'_le _ hb
    have hI : S ⊆ Icc a b :=
      fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have hc := card_le_card hI
    rw [Nat.card_Icc] at hc
    have hc' : (S.card:ℝ) + a ≤ (b:ℝ)+1 := by exact_mod_cast (show S.card+a ≤ b+1 by omega)
    have hL := (hf _ (hs a ha)).1
    have hR := (hf _ (hs b hb)).2
    unfold point at hL hR
    rw [le_div_iff₀ hy'] at hL
    rw [div_le_iff₀ hy'] at hR
    push_cast at hL hR
    nlinarith [show 0 ≤ (k:ℝ) * Y by positivity]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    linarith

set_option maxHeartbeats 4000000 in
def sample (n : ℕ) (Y x : ℝ) (f : ℝ → ℝ) (i : ℕ) : ℝ := f (point n Y i) / x

set_option maxHeartbeats 4000000 in
theorem sample_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hB : ∀ t, |f t| ≤ B)
    (n u : ℕ) (T : Finset ℕ) :
    (∑ i ∈ T, (sample n Y x f (i+u))^2) ≤ 8 * Y * (B/x)^2 := by
  let S := T.filter (fun i => f (point n Y (i+u)) ≠ 0)
  have hc := support_count hy hf n u S (fun _ hi => (mem_filter.mp hi).2)
  calc
    _ = ∑ i ∈ S, (sample n Y x f (i+u))^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi h
      have e : f (point n Y (i+u)) = 0 :=
        Classical.byContradiction (fun e => h (mem_filter.mpr ⟨hi,e⟩))
      rw [sample, e, zero_div, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ ∑ _i ∈ S, (B/x)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs, sample, abs_div, abs_of_pos hx]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hx.le)
        (div_le_div_of_nonneg_right (hB _) hx.le) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem cube_rough_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hB : ∀ t, |f t| ≤ B)
    (n u : ℕ) (T : Finset ℕ) (S : Finset K[X]) :
    (∑ i ∈ T, (cube S natDegree (sample n Y x f) (i+u))^2)
      ≤ 8 * Y * (B/x * 2^S.card)^2 := by
  induction S using Finset.induction_on generalizing u with
  | empty => simpa [cube] using sample_energy hy hx hf hB n u T
  | @insert P S hP ih =>
    let G := cube S natDegree (sample n Y x f)
    calc
      _ ≤ ∑ i ∈ T, (2 * G (i+u)^2 + 2 * G (i+(u+P.natDegree))^2) := by
        apply sum_le_sum
        intro i _
        rw [cube_insert hP, add_assoc]
        change (G _ - G _)^2 ≤ _
        nlinarith only [sq_nonneg (G (i+u) + G (i+(u+P.natDegree)))]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, card_insert_of_notMem hP, pow_succ]
        apply (add_le_add (mul_le_mul_of_nonneg_left (ih u) (by norm_num : (0:ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left (ih (u+P.natDegree)) (by norm_num : (0:ℝ) ≤ 2))).trans
        exact le_of_eq (by ring)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem cube_insert_diff (n : ℕ) (Y x : ℝ) (f : ℝ → ℝ)
    {S : Finset K[X]} {P : K[X]} (hp : P ∈ S) (i : ℕ) :
    cube S natDegree (sample n Y x f) i =
      cube (S.erase P) natDegree (sample n Y x (diff (P.natDegree / Y) f)) i := by
  conv_lhs => rw [← insert_erase hp, cube_insert (notMem_erase _ _)]
  unfold cube
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub, show i + P.natDegree + ∑ Q ∈ a, Q.natDegree =
    (i + ∑ Q ∈ a, Q.natDegree) + P.natDegree by omega]
  simp only [sample, diff, point_add, sub_div]

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem cube_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hb : Jet B k f)
    (n : ℕ) (T : Finset ℕ) (S : Finset K[X]) (hs : ∀ P ∈ S, (P.natDegree:ℝ) ≤ Y) :
    (∑ i ∈ T, (cube S natDegree (sample n Y x f) i)^2)
      ≤ 8 * Y * (B/x * budget Y k S)^2 := by
  have hy' : 0 < Y := by linarith
  induction k generalizing B f S with
  | zero =>
    simpa only [budget, add_zero] using cube_rough_energy hy hx hf hb.le n 0 T S
  | succ k ih =>
    by_cases he : S = ∅
    · subst S
      simpa [cube, budget] using sample_energy hy hx hf hb.le n 0 T
    · have hp := (first_spec (nonempty_iff_ne_empty.mpr he)).1
      have hh₀ : 0 ≤ ((first S).natDegree:ℝ) / Y := by positivity
      have hh₁ : ((first S).natDegree:ℝ) / Y ≤ 1 := (div_le_one hy').mpr (hs _ hp)
      have h := ih (hf.diff_step hh₀ hh₁) (hb.diff_step hh₀) (S.erase (first S))
        (fun P hP => hs P (mem_of_mem_erase hP))
      simp_rw [cube_insert_diff n Y x f hp]
      rw [budget, ite_eq_right he]
      exact h.trans (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
theorem profile_energy {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    {B : ℝ} (hb : Jet B 3 psi) {U : K[X]} (hu : U.Monic)
    (hs : ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) ≤ (n:ℝ)/x) :
    (∑ i ∈ range (n - U.natDegree + 1), (profile x n U i)^2) ≤
      (n:ℝ) * (Real.sqrt 8 * B * budget (n/x) 3 (irredSuppK U))^2 / x^3 := by
  have hx' : 0 < x := by linarith
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  have eq : kernel x n = sample n (n/x) x psi := funext (kernel_eq hn hx)
  simp_rw [profile_cube x n _ hu, eq]
  apply (cube_energy hy hx' psi_supported hb n _ (irredSuppK U) hs).trans
  apply le_of_eq
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  ring

universe u

set_option maxHeartbeats 4000000 in
theorem smooth_profiles :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (A : Finset F[X]) (Kmax : ℕ),
      (∀ U ∈ A, U.Monic) → (∀ U ∈ A, 5 * U.natDegree ≤ 2*n) →
      (∀ U ∈ A, ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      (n:ℝ) * (∑ U ∈ A, sieve U * (∑ k ∈ range Kmax,
        exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) (k+2) (n-U.natDegree)
          (fun d => |cube univ d (profile x n U) 0|))) ≤
      C * Real.sqrt (1 + Real.log x) / x ^ smoothCollarExponent := by
  obtain ⟨B,hB,hb⟩ := psi_jet
  refine ⟨(1000/27 * Real.exp (3 * Real.sqrt 2)) * (Real.sqrt 8 * B) *
    (73 + 512 * Real.exp 30), by positivity, ?_⟩
  intro F _ _ _ x hx n hy A Kmax hm hu hs
  have hx' : 0 < x := by linarith
  have hy' : 0 < (n:ℝ) / x := by linarith
  let a := ⌈(n:ℝ)/x⌉₊
  have ha : 0 < a := Nat.ceil_pos.mpr hy'
  have han : a ≤ n := Nat.ceil_le.mpr (div_le_self (by positivity) (by linarith))
  have hax : (n:ℝ) ≤ a * x := (div_le_iff₀ hx').mp (Nat.le_ceil _)
  have hl : ((a-1:ℕ):ℝ) ≤ (n:ℝ)/x := by
    rw [Nat.cast_sub ha, Nat.cast_one]
    have h : (a:ℝ) < (n:ℝ)/x + 1 := Nat.ceil_lt_add_one hy'.le
    linarith
  have hp (U) (hU : U ∈ A) (P) (hP : P ∈ irredSuppK U) : P.natDegree ≤ a-1 := by
    have h : P.natDegree < a := Nat.lt_ceil.mpr (hs U hU P hP)
    omega
  have h := sieve_profiles Kmax ha han hx hax hy' A hl hm hu hp
    (show 0 ≤ Real.sqrt 8 * B by positivity)
    (fun U hU => profile_energy hx hy hb (hm U hU) (fun P hP => (hs U hU P hP).le))
  exact h.trans (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
def profileSum (x : ℝ) (n : ℕ) (A : Finset K[X]) (R : ℕ) : ℝ :=
  (n:ℝ) * ∑ U ∈ A, sieve U * ∑ r ∈ range R,
    exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) r (n-U.natDegree)
      (fun d => |cube univ d (profile x n U) 0|)

set_option maxHeartbeats 4000000 in
private theorem layer_vanish {N : ℕ} {F : ℕ → ℝ}
    (h₀ : F 0 = 0) (hN : F N = 0) (D : Finset ℕ) :
    exactLayer D 0 N (fun d => |cube univ d F 0|) = 0 ∧
    exactLayer D 1 N (fun d => |cube univ d F 0|) = 0 := by
  constructor
  · simp [exactLayer, cube, h₀]
  · unfold exactLayer
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro d _
    split
    next e =>
      have hz : (d 0).val = N := by simpa only [Fin.sum_univ_one] using e
      simp only [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide, cube_insert (notMem_empty _)]
      simp [cube, h₀, hz, hN]
    next => rfl

set_option maxHeartbeats 4000000 in
private theorem root_log {x : ℝ} (hx : 20000 < x) :
    Real.sqrt (1 + Real.log x) ≤ Real.log x := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

set_option maxHeartbeats 4000000 in
theorem profileSum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (A : Finset F[X]) (R : ℕ),
      (∀ U ∈ A, U.Monic) → (∀ U ∈ A, 5 * U.natDegree ≤ 2*n) →
      (∀ U ∈ A, ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      profileSum x n A (R+2) ≤ C * smoothCollarRate x := by
  obtain ⟨C,hC,h⟩ := smooth_profiles.{u}
  refine ⟨C,hC,?_⟩
  intro F _ _ _ x hx n hy A R hm hu hs
  have hx' : 0 < x := by linarith
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  let D := Ico ⌈(n:ℝ)/x⌉₊ (n+1)
  let L (U : F[X]) (r : ℕ) :=
    exactLayer D r (n-U.natDegree) (fun d => |cube univ d (profile x n U) 0|)
  have eq (U : F[X]) (hU : U ∈ A) :
      (∑ r ∈ range (R+2), L U r) = ∑ k ∈ range R, L U (k+2) := by
    obtain ⟨a,b⟩ := profile_gaps hx hn (hm U hU) (hu U hU)
    have b' : profile x n U (n - U.natDegree) = 0 := b 0 (by simp)
    obtain ⟨e₀,e₁⟩ := layer_vanish (a 0 (by simp)) b' D
    have he : (∑ r ∈ range 2, L U r) = 0 := by
      rw [sum_range_succ, sum_range_one]
      exact (congrArg₂ (·+·) e₀ e₁).trans (zero_add 0)
    rw [Nat.add_comm R, sum_range_add, he, zero_add]
    exact sum_congr rfl (fun k _ => by rw [Nat.add_comm 2 k])
  have e (U : F[X]) (hU : U ∈ A) :
      sieve U * ∑ r ∈ range (R+2), L U r = sieve U * ∑ k ∈ range R, L U (k+2) :=
    congrArg (sieve U * ·) (eq U hU)
  unfold profileSum
  rw [sum_congr rfl e]
  apply (h x hx n hy A R hm hu hs).trans
  rw [smoothCollarRate, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (root_log hx) hC) (by positivity)

end

end SuperPolyChar2.Part63.S86.ThreeSmallest

end Part63S86SmoothJet

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneTuples. See entry for licenses and changes.
section Part63S86CaseOneTuples
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63.S86.ThreeSmallest
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite49x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite49x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def rough (a : ℕ) (F : K[X]) := (irredSuppK F).filter (fun P => a ≤ P.natDegree)

set_option maxHeartbeats 4000000 in
def cofactor (a : ℕ) (F : K[X]) : K[X] := F / (∏ P ∈ rough a F, P)

set_option maxHeartbeats 4000000 in
def Simple (a : ℕ) (F : K[X]) := ∀ P ∈ rough a F, ¬ P ^ 2 ∣ F

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem rough_properties {a : ℕ} {F P : K[X]} (hf : F.Monic) (hp : P ∈ rough a F) :
    P.Monic ∧ Irreducible P ∧ P ∣ F ∧ a ≤ P.natDegree := by
  obtain ⟨hP, hd⟩ := mem_filter.mp hp
  obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hf.ne_zero).mp hP
  exact ⟨pm,pi,pd,hd⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem rough_dvd (a : ℕ) {F : K[X]} (hf : F.Monic) : (∏ P ∈ rough a F, P) ∣ F := by
  calc
    _ ∣ ∏ P ∈ irredSuppK F, P := prod_dvd_prod_of_subset _ _ (fun P => P) (filter_subset _ _)
    _ ∣ ∏ P ∈ irredSuppK F, P ^ multK F P :=
      prod_dvd_prod_of_dvd _ _ fun P hP => dvd_pow_self P (multK_pos_of_mem_irredSuppK hP).ne'
    _ = F := (monic_eq_prod_irredSuppK hf).symm

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem split (a : ℕ) {F : K[X]} (hf : F.Monic) :
    cofactor a F * (∏ P ∈ rough a F, P) = F := by
  have hm : (∏ P ∈ rough a F, P).Monic :=
    monic_prod_of_monic _ _ fun _ hp => (rough_properties hf hp).1
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' hm.ne_zero (rough_dvd a hf)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem cofactor_monic (a : ℕ) {F : K[X]} (hf : F.Monic) : (cofactor a F).Monic := by
  have hm : (∏ P ∈ rough a F, P).Monic :=
    monic_prod_of_monic _ _ fun _ hp => (rough_properties hf hp).1
  exact hm.of_mul_monic_right ((split a hf).symm ▸ hf)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem cofactor_coprime {a : ℕ} {F P : K[X]} (hf : F.Monic)
    (hs : Simple a F) (hp : P ∈ rough a F) : IsCoprime P (cofactor a F) := by
  apply (rough_properties hf hp).2.1.coprime_iff_not_dvd.mpr
  intro hd
  apply hs P hp
  rw [sq]
  exact (mul_dvd_mul hd (dvd_prod_of_mem (fun Q => Q) hp)).trans (by
    rw [split a hf])

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem cofactor_smooth {a : ℕ} {F : K[X]} (hf : F.Monic) (hs : Simple a F)
    {P : K[X]} (hp : P ∈ irredSuppK (cofactor a F)) : P.natDegree < a := by
  obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff (cofactor_monic a hf).ne_zero).mp hp
  have cd : cofactor a F ∣ F := ⟨_, (split a hf).symm⟩
  by_contra! h
  have hP : P ∈ rough a F :=
    mem_filter.mpr ⟨(mem_irredSuppK_iff hf.ne_zero).mpr ⟨pm,pi,pd.trans cd⟩,h⟩
  exact pi.not_isUnit ((cofactor_coprime hf hs hP).isUnit_of_dvd pd)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem split_degree (a : ℕ) {F : K[X]} (hf : F.Monic) :
    (cofactor a F).natDegree + ∑ P ∈ rough a F, P.natDegree = F.natDegree := by
  have hm (P) (hp : P ∈ rough a F) := (rough_properties hf hp).1
  rw [← natDegree_prod_of_monic _ (fun P => P) hm,
    ← (cofactor_monic a hf).natDegree_mul (monic_prod_of_monic _ _ hm), split a hf]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem rough_card {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {F : K[X]} (hf : F.Monic) (hd : F.natDegree = n) :
    (rough ⌈(n:ℝ)/x⌉₊ F).card ≤ ⌊x⌋₊ := by
  let a := ⌈(n:ℝ)/x⌉₊
  have h : (rough a F).card * a ≤ n := by
    have hsum := sum_le_sum (s:=rough a F) (fun P hP => (rough_properties hf hP).2.2.2)
    rw [sum_const, smul_eq_mul] at hsum
    have he := split_degree a hf
    omega
  have h' : ((rough a F).card:ℝ) * (a:ℝ) ≤ n := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : ((rough a F).card:ℝ) * ((n:ℝ)/x) ≤ n :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans h'
  apply Nat.le_floor
  rw [← mul_div_assoc, div_le_iff₀ hx, mul_comm (n:ℝ)] at he
  exact le_of_mul_le_mul_right he hn'

set_option maxHeartbeats 4000000 in
def primeBox (h : K[X]) {r : ℕ} (d : Fin r → ℕ) : Finset (Fin r → K[X]) :=
  Fintype.piFinset (fun i => (monicIrredFinsetK K (d i)).filter (fun P => ¬ P ∣ h))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem not_dvd_shift {a : ℕ} {F h P : K[X]} (hf : F.Monic) (hc : IsCoprime h F)
    (hp : P ∈ rough a F) : ¬ P ∣ h := by
  obtain ⟨_,pi,pd,_⟩ := rough_properties hf hp
  exact fun dv => pi.not_isUnit (hc.isUnit_of_dvd' dv pd)

structure Row (a n r : ℕ) (h U F : K[X]) : Prop where
  monic : F.Monic
  degree : F.natDegree = n
  gate : IsCoprime h F
  simple : Simple a F
  small : cofactor a F = U
  count : (rough a F).card = r

namespace Row
variable {a n r : ℕ} {h U F : K[X]}

set_option maxHeartbeats 4000000 in
def enum (b : Row a n r h U F) : Fin r ≃ ↥(rough a F) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, b.count])).symm

set_option maxHeartbeats 4000000 in
def tuple (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) : K[X] :=
  (b.enum (σ i)).val

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem tuple_mem (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    b.tuple σ i ∈ rough a F := (b.enum (σ i)).property

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem cofactor_data (b : Row a n r h U F) :
    U.Monic ∧ IsCoprime h U ∧ ∀ P ∈ irredSuppK U, P.natDegree < a := by
  rw [← b.small]
  exact ⟨cofactor_monic a b.monic, b.gate.of_isCoprime_of_dvd_right ⟨_, (split a b.monic).symm⟩,
    fun _ hp => cofactor_smooth b.monic b.simple hp⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem recover (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    U * ∏ i, b.tuple σ i = F := by
  have e : (∏ i, b.tuple σ i) = ∏ P ∈ rough a F, P :=
    ((σ.trans b.enum).prod_comp (fun P => P.val)).trans
      (prod_coe_sort _ (fun P => P))
  rw [e, ← b.small, split a b.monic]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem degrees (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    U.natDegree + ∑ i, (b.tuple σ i).natDegree = n := by
  have hm (i) (_ : i ∈ univ) := (rough_properties b.monic (b.tuple_mem σ i)).1
  rw [← natDegree_prod_of_monic _ (b.tuple σ) hm,
    ← b.cofactor_data.1.natDegree_mul (monic_prod_of_monic _ _ hm), b.recover, b.degree]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem bounds (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (b.tuple σ i).natDegree ∈ Ico a (n+1) := by
  obtain ⟨_,_,pd,pa⟩ := rough_properties b.monic (b.tuple_mem σ i)
  exact mem_Ico.mpr ⟨pa, (natDegree_le_of_dvd pd b.monic.ne_zero).trans_lt
    (b.degree.trans_lt (Nat.lt_succ_self n))⟩

set_option maxHeartbeats 4000000 in
theorem tuple_box (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    b.tuple σ ∈ primeBox h (fun i => (b.tuple σ i).natDegree) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨pm,pi,_,_⟩ := rough_properties b.monic (b.tuple_mem σ i)
  exact mem_filter.mpr ⟨mem_monicIrredFinsetK.mpr ⟨pm,rfl,pi⟩,
    not_dvd_shift b.monic b.gate (b.tuple_mem σ i)⟩

set_option maxHeartbeats 4000000 in
theorem extract (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (x : ℝ) (hn : 0 < n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) F =
      (n:ℝ) * cube univ (fun i => (b.tuple σ i).natDegree) (profile x n U) 0 := by
  have info (i : Fin r) := rough_properties b.monic (b.tuple_mem σ i)
  conv_lhs => rw [← b.recover σ]
  apply actual_degree_cube x hn b.cofactor_data.1 univ (b.tuple σ) _ _ (b.degrees σ)
  · intro i _
    have hc := cofactor_coprime b.monic b.simple (b.tuple_mem σ i)
    rw [b.small] at hc
    exact ⟨(info i).1, (info i).2.1, hc⟩
  · intro i _ j _ hij
    apply (info i).2.1.coprime_iff_not_dvd.mpr
    intro dv
    have e := monic_prime_dvd_prime_eq (info i).1 (info j).1
      (info i).2.1.prime (info j).2.1.prime dv
    exact hij (σ.injective (b.enum.injective (Subtype.ext e)))

end Row

set_option maxHeartbeats 4000000 in
def boxMass (h U : K[X]) (G : K[X] → ℝ) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∑ P ∈ primeBox h d, G (U * (∏ i, P i) + h)

set_option maxHeartbeats 4000000 in
def entry (x : ℝ) (n : ℕ) (h : K[X]) (G : K[X] → ℝ) (F : K[X]) : ℝ :=
  |movingSmoothCollar n (s86SmoothDegreeWeight x n) F| * G (F+h)

set_option maxHeartbeats 4000000 in
def ordered (x : ℝ) (a n r : ℕ) (h U : K[X]) (G : K[X] → ℝ) : ℝ :=
  (∑ d : Fin r → ↥(Ico a (n+1)), if (∑ i, (d i).val) = n - U.natDegree then
    |cube univ (fun i => (d i).val) (profile x n U) 0| *
      boxMass h U G (fun i => (d i).val) else 0) / (r.factorial:ℝ)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem ordered_inj {a n r : ℕ} {h U : K[X]} (B : Finset K[X])
    (hb : ∀ F ∈ B, Row a n r h U F) :
    Function.Injective (fun j : ↥B × Equiv.Perm (Fin r) =>
      (hb j.1.val j.1.property).tuple j.2) := by
  rintro ⟨F,σ⟩ ⟨F',σ'⟩ eq
  change (hb F.val F.property).tuple σ = (hb F'.val F'.property).tuple σ' at eq
  have e : F = F' := by
    apply Subtype.ext
    calc
      _ = U * ∏ i, (hb F.val F.property).tuple σ i :=
        ((hb F.val F.property).recover σ).symm
      _ = _ := by rw [eq, Row.recover]
  subst F'
  have es : σ = σ' := by
    apply Equiv.ext
    intro i
    exact (hb F.val F.property).enum.injective (Subtype.ext (congrFun eq i))
  rw [es]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem permutations (B : Finset K[X]) (r : ℕ) (H : K[X] → ℝ) :
    (∑ j : ↥B × Equiv.Perm (Fin r), H j.1.val) = (∑ F ∈ B, H F) * r.factorial := by
  rw [Fintype.sum_prod_type, ← sum_attach B H, sum_mul]
  change (∑ F ∈ B.attach, ∑ _σ : Equiv.Perm (Fin r), H F.val) = _
  apply sum_congr rfl
  intro F _
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 4000000 in
theorem row_ordered (x : ℝ) {a n r : ℕ} (hn : 0 < n) {h U : K[X]}
    (B : Finset K[X]) (hb : ∀ F ∈ B, Row a n r h U F)
    (G : K[X] → ℝ) (hg : ∀ Y, 0 ≤ G Y) :
    (∑ F ∈ B, entry x n h G F) ≤ (n:ℝ) * ordered x a n r h U G := by
  let J := ↥B × Equiv.Perm (Fin r)
  let P (j : J) := (hb j.1.val j.1.property).tuple j.2
  let d (j : J) (i : Fin r) : ↥(Ico a (n+1)) :=
    ⟨(P j i).natDegree, (hb j.1.val j.1.property).bounds j.2 i⟩
  have hinj : Function.Injective P := ordered_inj B hb
  have hr : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold ordered
  rw [← mul_div_assoc, le_div_iff₀ hr, ← permutations, ← sum_fiberwise univ d, mul_sum]
  apply sum_le_sum
  intro e _
  let A := univ.filter (fun j : J => d j = e)
  let D := fun i => (e i).val
  have deg (j) (hj : j ∈ A) : (fun i => (P j i).natDegree) = D := by
    funext i
    exact congrArg Subtype.val (congrFun (mem_filter.mp hj).2 i)
  have hd (j) (hj : j ∈ A) : (∑ i, D i) = n - U.natDegree := by
    rw [← deg j hj]
    change (∑ i, (P j i).natDegree) = n - U.natDegree
    have hdeg : U.natDegree + (∑ i, (P j i).natDegree) = n :=
      (hb j.1.val j.1.property).degrees j.2
    omega
  split
  next =>
    have into : A.image P ⊆ primeBox h D := by
      intro W hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      rw [← deg j hj]
      exact (hb j.1.val j.1.property).tuple_box j.2
    unfold boxMass
    rw [mul_sum, mul_sum]
    apply sum_le_sum_of_injOn P hinj.injOn into
    · intro j hj
      have hE : movingSmoothCollar n (s86SmoothDegreeWeight x n) j.1.val =
          (n:ℝ) * cube univ (fun i => (P j i).natDegree) (profile x n U) 0 :=
        (hb j.1.val j.1.property).extract j.2 x hn
      have hF : U * ∏ i, P j i = j.1.val := (hb j.1.val j.1.property).recover j.2
      rw [deg j hj] at hE
      exact le_of_eq (by rw [entry, hE, hF, abs_mul, Nat.abs_cast, mul_assoc])
    · intro W _ _
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (hg _))
  next he =>
    have empty : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun j hj => he (hd j hj))
    change (∑ j ∈ A, entry x n h G j.1.val) ≤ _
    rw [empty, sum_empty, mul_zero]

set_option maxHeartbeats 4000000 in
def BoxEstimate (x : ℝ) (n : ℕ) (h : K[X]) (G : K[X] → ℝ) (B : ℝ) : Prop :=
  ∀ U : K[X], U.Monic → IsCoprime h U → 5 * U.natDegree ≤ 2*n →
    (∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
    ∀ r : ℕ, 2 ≤ r → r ≤ ⌊x⌋₊ → ∀ d : Fin r → ℕ,
    (∀ i, (n:ℝ)/x ≤ d i) → (∑ i, d i) = n - U.natDegree →
    boxMass h U G d ≤ B * sieve U / ∏ i, (d i:ℝ)

set_option maxHeartbeats 4000000 in
private theorem tiny_tuple {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hm : U.Monic) (hu : 5 * U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r < 2) (d : Fin r → ℕ) (he : (∑ i, d i) = n - U.natDegree) :
    cube univ d (profile x n U) 0 = 0 := by
  obtain ⟨ga,gb⟩ := profile_gaps hx hn hm hu
  have h₀ := ga 0 (by simp)
  have hN : profile x n U (n-U.natDegree) = 0 := gb 0 (by simp)
  interval_cases r
  · simp [cube, h₀]
  · have hz : d 0 = n - U.natDegree := by simpa only [Fin.sum_univ_one] using he
    rw [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide, cube_insert (notMem_empty _)]
    simp [cube, h₀, hz, hN]

set_option maxHeartbeats 4000000 in
theorem ordered_bound {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {h U : K[X]} (hm : U.Monic) (hc : IsCoprime h U) (hu : 5 * U.natDegree ≤ 2*n)
    (hs : ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x)
    {G : K[X] → ℝ} {B : ℝ} (hB : BoxEstimate x n h G B)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) :
    ordered x ⌈(n:ℝ)/x⌉₊ n r h U G ≤
      B * sieve U * exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) r (n-U.natDegree)
        (fun d => |cube univ d (profile x n U) 0|) := by
  rw [ordered, exactLayer, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  split
  next hsum =>
    let D : Fin r → ℕ := fun i => (d i).val
    change |cube univ D _ 0| * boxMass h U G D ≤
      B * sieve U * (|cube univ D _ 0| / _)
    by_cases h₂ : 2 ≤ r
    · have hl (i : Fin r) : (n:ℝ)/x ≤ D i :=
        Nat.ceil_le.mp (mem_Ico.mp (d i).property).1
      apply (mul_le_mul_of_nonneg_left (hB U hm hc hu hs r h₂ hr D hl hsum)
        (abs_nonneg _)).trans
      exact le_of_eq (by unfold D; ring)
    · rw [tiny_tuple hx hn hm hu (by omega) D hsum, abs_zero, zero_mul, zero_div, mul_zero]
  next => rw [mul_zero]

set_option maxHeartbeats 4000000 in
def family (x : ℝ) (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monics K n).filter fun F => IsCoprime h F ∧ Simple ⌈(n:ℝ)/x⌉₊ F ∧
    5 * (cofactor ⌈(n:ℝ)/x⌉₊ F).natDegree ≤ 2 * n

set_option maxHeartbeats 4000000 in
def smallSet (x : ℝ) (n : ℕ) (h : K[X]) :=
  (family x n h).image (cofactor ⌈(n:ℝ)/x⌉₊)

set_option maxHeartbeats 4000000 in
theorem smallSet_spec {x : ℝ} {n : ℕ} {h U : K[X]} (hm : U ∈ smallSet x n h) :
    U.Monic ∧ IsCoprime h U ∧ 5 * U.natDegree ≤ 2*n ∧
      ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hm
  obtain ⟨hf,hc,hs,hu⟩ := mem_filter.mp hF
  have hf' := (mem_monic_layer.mp hf).1
  exact ⟨cofactor_monic _ hf',
    hc.of_isCoprime_of_dvd_right ⟨_, (split _ hf').symm⟩, hu,
    fun _ hp => Nat.lt_ceil.mp (cofactor_smooth hf' hs hp)⟩

set_option maxHeartbeats 4000000 in
theorem family_profiles {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} {G : K[X] → ℝ} (hg : ∀ Y, 0 ≤ G Y)
    {B : ℝ} (hB : BoxEstimate x n h G B) :
    (∑ F ∈ family x n h, entry x n h G F) ≤
      B * profileSum x n (smallSet x n h) (⌊x⌋₊+1) := by
  let a := ⌈(n:ℝ)/x⌉₊
  have him (F : K[X]) (hf : F ∈ family x n h) : cofactor a F ∈ smallSet x n h :=
    mem_image_of_mem _ hf
  rw [← sum_fiberwise_of_maps_to him, profileSum, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro U hu
  obtain ⟨hm,hc,hs,hd⟩ := smallSet_spec hu
  let T := (family x n h).filter (fun F => cofactor a F = U)
  have deg (F) (hf : F ∈ T) : (rough a F).card ∈ range (⌊x⌋₊+1) := by
    obtain ⟨hFm,hFd⟩ := mem_monic_layer.mp (mem_filter.mp (mem_filter.mp hf).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (rough_card (by linarith : 0 < x) hn hFm hFd))
  rw [← sum_fiberwise_of_maps_to deg, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro r hr
  let A := T.filter (fun F => (rough a F).card = r)
  have hb (F : K[X]) (hf : F ∈ A) : Row a n r h U F := by
    obtain ⟨hF,hr'⟩ := mem_filter.mp hf
    obtain ⟨he,hu'⟩ := mem_filter.mp hF
    obtain ⟨hFm,hc',hs',_⟩ := mem_filter.mp he
    obtain ⟨hFm',hFd⟩ := mem_monic_layer.mp hFm
    exact ⟨hFm',hFd,hc',hs',hu',hr'⟩
  apply (row_ordered x hn A hb G hg).trans
  have h := ordered_bound hx hn hm hc hs hd hB (Nat.le_of_lt_succ (mem_range.mp hr))
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans (le_of_eq (by ring))

universe u

set_option maxHeartbeats 4000000 in
theorem family_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (h : F[X]) (G : F[X] → ℝ) (B : ℝ),
      (∀ Y, 0 ≤ G Y) → 0 ≤ B → BoxEstimate x n h G B →
      (∑ f ∈ family x n h, entry x n h G f) ≤ B * (C * smoothCollarRate x) := by
  obtain ⟨C,hC,hb⟩ := profileSum_bound.{u}
  refine ⟨C,hC,?_⟩
  intro F _ _ _ x hx n hy h G B hg hB he
  have hn : 0 < n := by
    by_contra! h'
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  have hl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have H := hb x hx n hy (smallSet x n h) (⌊x⌋₊-1)
    (fun _ hu => (smallSet_spec hu).1) (fun _ hu => (smallSet_spec hu).2.2.1)
    (fun _ hu => (smallSet_spec hu).2.2.2)
  rw [show ⌊x⌋₊-1+2 = ⌊x⌋₊+1 by omega] at H
  exact (family_profiles hx hn hg he).trans (mul_le_mul_of_nonneg_left H hB)

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneTuples

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneFourier. See entry for licenses and changes.
section Part63S86CaseOneFourier
namespace SuperPolyChar2.Part63.S86.CaseOne

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part46l4 SuperPolyChar2.Part47e
open SuperPolyChar2.Part53RaySeries SuperPolyChar2.Part53RayPolynomial
open SuperPolyChar2.Part53RayEuler SuperPolyChar2.Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def siftedCount (h M : K[X]) (j : ℕ) : ℕ :=
  ((monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h ∧ ¬ P ∣ M)).card

set_option maxHeartbeats 4000000 in
def apCount (h U M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℕ :=
  ((primeBox h d).filter (fun P => M ∣ U * (∏ i, P i) + h)).card

set_option maxHeartbeats 4000000 in
def apMain (h U M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  if IsCoprime U M then (∏ i, (siftedCount h M (d i):ℝ)) / residueUnitCount M else 0

set_option maxHeartbeats 4000000 in
def apError (h M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏ i, (((M.natDegree:ℝ)+1) * Real.sqrt (qK K) ^ (d i) + h.natDegree) / d i

set_option maxHeartbeats 4000000 in
def primeChar (h : K[X]) {M : K[X]} (χ : MulChar (AdjoinRoot M) ℂ)
    (j : ℕ) : ℂ :=
  ∑ P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h), χ (AdjoinRoot.mk M P)

set_option maxHeartbeats 4000000 in
theorem primeChar_one (h M : K[X]) (j : ℕ) :
    primeChar h (1 : MulChar (AdjoinRoot M) ℂ) j = (siftedCount h M j : ℂ) := by
  let D := (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)
  have ht : D.filter (fun P => ¬ P ∣ M) =
      (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h ∧ ¬ P ∣ M) := filter_filter _ _ _
  unfold primeChar siftedCount
  rw [← ht, ← sum_boole]
  apply sum_congr rfl
  intro P hp
  have hi := (mem_monicIrredFinsetK.mp (mem_filter.mp hp).1).2.2
  by_cases hP : P ∣ M
  · rw [ite_eq_right (not_not.mpr hP)]
    exact MulChar.map_nonunit _ ((unit_mk_iff M P).not.mpr
      (fun hc => hi.coprime_iff_not_dvd.mp hc hP))
  · rw [ite_eq_left hP]
    exact MulChar.one_apply ((unit_mk_iff M P).mpr (hi.coprime_iff_not_dvd.mpr hP))

set_option maxHeartbeats 4000000 in
theorem box_character (h U : K[X]) {M : K[X]} (χ : MulChar (AdjoinRoot M) ℂ)
    {r : ℕ} (d : Fin r → ℕ) :
    (∑ P ∈ primeBox h d, χ (AdjoinRoot.mk M (U * ∏ i, P i))) =
      χ (AdjoinRoot.mk M U) * ∏ i, primeChar h χ (d i) := by
  rw [show (∏ i, primeChar h χ (d i)) =
    ∑ P ∈ primeBox h d, ∏ i, χ (AdjoinRoot.mk M (P i)) from
    prod_univ_sum (fun i => (monicIrredFinsetK K (d i)).filter (fun P => ¬ P ∣ h))
      (fun _ P => χ (AdjoinRoot.mk M P)), mul_sum]
  simp only [map_mul, map_prod]

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem primeChar_bound {h M : K[X]} (hm : M.Monic) (hh : h ≠ 0)
    [Fintype (AdjoinRoot M)] (χ : MulChar (AdjoinRoot M) ℂ) (hχ : χ ≠ 1)
    {j : ℕ} (hj : 0 < j) :
    ‖primeChar h χ j‖ ≤ (((M.natDegree : ℝ)+1)*Real.sqrt (qK K)^j + h.natDegree)/j := by
  let ψ : Ray M 0 →* ℂ := χ.toMonoidHom.comp ((Units.coeHom (AdjoinRoot M)).comp
    (MonoidHom.fst _ _))
  have hψ : ∃ g, ψ g ≠ 1 := by
    by_contra! he
    exact hχ (MulChar.eq_one_iff.mpr (fun u => he (u,1)))
  have hv (P : K[X]) (hP : P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)) :
      valueOnMonics (rayWeight M 0 ψ) P = χ (AdjoinRoot.mk M P) := by
    have hp := (mem_monicIrredFinsetK.mp (mem_filter.mp hP).1).1
    rw [valueOnMonics, dite_eq_left hp]
    change rayValue M 0 ψ P hp = _
    unfold rayValue Part53RaySeries.point
    split_ifs with hu
    · change χ hu.unit.val = χ (AdjoinRoot.mk M P)
      rw [hu.unit_spec]
    · exact (χ.map_nonunit hu).symm
  rw [primeChar, ← sum_congr rfl hv]
  simpa using (hayesSqrtRoots_charTwo K).sifted_prime_bound hm ψ hψ hh hj

set_option maxHeartbeats 4000000 in
theorem ap_discrepancy {h M : K[X]} (hm : M.Monic) (hh : h ≠ 0)
    (hc : IsCoprime h M) (U : K[X]) {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) :
    |(apCount h U M d : ℝ) - apMain h U M d| ≤ apError h M d := by
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let C := MulChar (AdjoinRoot M) ℂ
  let : Fintype C := Fintype.ofFinite _
  let : NeZero (Monoid.exponent (AdjoinRoot M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let u := ((unit_mk_iff M (-h)).mpr hc.neg_left).unit
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let N := Nat.card (AdjoinRoot M)ˣ
  let T (χ : C) := χ (AdjoinRoot.mk M U) * ∏ i, primeChar h χ (d i)
  let P₀ : ℂ := if IsCoprime U M then ∏ i, (siftedCount h M (d i):ℂ) else 0
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.card_pos (α := (AdjoinRoot M)ˣ)
  have hNz : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have card : Fintype.card C = N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (AdjoinRoot M) ℂ
  have hT (χ : C) : T χ =
      ∑ P ∈ primeBox h d, χ (AdjoinRoot.mk M (U * ∏ i, P i)) :=
    (box_character h U χ d).symm
  have hsum : (∑ χ : C, w χ * T χ) = (N:ℂ) * (apCount h U M d : ℂ) := by
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    have he (P : Fin r → K[X]) :
        (∑ χ : C, w χ * χ (AdjoinRoot.mk M (U * ∏ i, P i))) =
          if M ∣ U * (∏ i, P i) + h then (N:ℂ) else 0 := by
      rw [← sub_neg_eq_add]
      exact class_fourier hc.neg_left _
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have principal : T 1 = P₀ := by
    unfold T P₀
    simp only [primeChar_one]
    by_cases hU : IsCoprime U M
    · rw [ite_eq_left hU, MulChar.one_apply ((unit_mk_iff M U).mpr hU), one_mul]
    · rw [ite_eq_right hU, MulChar.map_nonunit _ ((unit_mk_iff M U).not.mpr hU), zero_mul]
  have w1 : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
  have e : (∑ χ ∈ (univ : Finset C).erase 1, w χ * T χ) =
      (N:ℂ) * ((apCount h U M d:ℂ) - P₀ / (N:ℂ)) := by
    rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hNz, ← hsum,
      ← add_sum_erase _ _ (mem_univ (1:C)), w1, principal, one_mul, add_sub_cancel_left]
  have ht (χ : C) (hχ : χ ≠ 1) : ‖w χ * T χ‖ ≤ apError h M d := by
    have hw : ‖w χ‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹))
    have hU : ‖χ (AdjoinRoot.mk M U)‖ ≤ 1 := by
      by_cases hu : IsUnit (AdjoinRoot.mk M U)
      · obtain ⟨u,hu⟩ := hu
        rw [← hu]
        exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u))
      · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one
    rw [norm_mul, hw, one_mul, show T χ = χ (AdjoinRoot.mk M U) *
      ∏ i, primeChar h χ (d i) by rfl, norm_mul, norm_prod]
    exact (mul_le_of_le_one_left (by positivity) hU).trans
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => primeChar_bound hm hh χ hχ (hd i)))
  have E : 0 ≤ apError h M d := by unfold apError; positivity
  have hnorm : ‖(N:ℂ) * ((apCount h U M d:ℂ) - P₀ / (N:ℂ))‖ ≤ (N:ℝ)*apError h M d := by
    rw [← e]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _χ ∈ (univ : Finset C).erase 1, apError h M d :=
        sum_le_sum fun χ hχ => ht χ (mem_erase.mp hχ).1
      _ ≤ ∑ _χ : C, apError h M d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => E)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card]
  rw [norm_mul, Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  have main : (apMain h U M d:ℂ) = P₀ / (N:ℂ) := by
    rw [apMain, Part46l5.residue_unit_count_eq_card_units hm]
    by_cases hu : IsCoprime U M <;> simp [P₀,hu,N]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_natCast, main]
  exact H

set_option maxHeartbeats 4000000 in
def expansion (E : Finset K[X]) (β : K[X] → ℝ) (Y : K[X]) : ℝ :=
  ∑ M ∈ E, if M ∣ Y then β M else 0

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem box_expansion (h U : K[X]) {r : ℕ} (d : Fin r → ℕ)
    (E : Finset K[X]) (β : K[X] → ℝ) :
    boxMass h U (expansion E β) d = ∑ M ∈ E, β M * (apCount h U M d:ℝ) := by
  unfold boxMass expansion
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

set_option maxHeartbeats 4000000 in
theorem expansion_discrepancy {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M) :
    |boxMass h U (expansion E β) d - ∑ M ∈ E, β M * apMain h U M d| ≤
      ∑ M ∈ E, |β M| * apError h M d := by
  rw [box_expansion, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro M hm
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ap_discrepancy (he M hm).1 hh (he M hm).2 U hd)
    (abs_nonneg _)

set_option maxHeartbeats 4000000 in
private theorem product_gap {ι : Type*} (S : Finset ι)
    {A B R : ι → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ i, 0 ≤ B i) (hba : ∀ i, B i ≤ A i) (har : ∀ i, A i ≤ R i)
    (hd : ∀ i, A i - B i ≤ ε * R i) :
    (∏ i ∈ S, A i) - (∏ i ∈ S, B i) ≤ S.card * ε * ∏ i ∈ S, R i := by
  classical
  have ha (i) := (hb i).trans (hba i)
  have hr (i) := (ha i).trans (har i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hB : 0 ≤ ∏ j ∈ S, B j := prod_nonneg fun j _ => hb j
    have hR : 0 ≤ ∏ j ∈ S, R j := prod_nonneg fun j _ => hr j
    have hBR := prod_le_prod₀ (s:=S) (fun j _ => hb j)
      (fun j _ => (hba j).trans (har j))
    have h1 := (mul_le_mul_of_nonneg_left ih (ha i)).trans
      (mul_le_mul_of_nonneg_right (har i) (by positivity))
    have h2 := (mul_le_mul_of_nonneg_right (hd i) hB).trans
      (mul_le_mul_of_nonneg_left hBR (mul_nonneg he (hr i)))
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    linarith only [h1,h2]

set_option maxHeartbeats 4000000 in
def freeCount (h : K[X]) (j : ℕ) : ℕ :=
  ((monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)).card

set_option maxHeartbeats 4000000 in
theorem freeCount_bound (h : K[X]) {j : ℕ} (hj : 0 < j) :
    (freeCount h j:ℝ) ≤ (qK K:ℝ)^j / j := by
  have h1 : freeCount h j ≤ Iq K j := card_le_card (filter_subset _ _)
  have h2 := (Nat.mul_le_mul_left j h1).trans (Iq_upper_bound (K:=K) hj)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast h2

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem sifted_le (h M : K[X]) (j : ℕ) : siftedCount h M j ≤ freeCount h j := by
  apply card_le_card
  intro P hp
  obtain ⟨a,b,c⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,b⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem deletion_bound (h : K[X]) {M : K[X]} (hm : M.Monic)
    {j : ℕ} (hj : 0 < j) :
    (freeCount h j:ℝ) - siftedCount h M j ≤ (M.natDegree:ℝ) / j := by
  let A := (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)
  let B := A.filter (fun P => P ∣ M)
  have hB : B ⊆ (monicIrredFinsetK K j).filter (fun P => P ∣ M) := by
    intro P hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩
  have hcard := (card_le_card hB).trans (Part33a.card_irred_dvd_le hm.ne_zero hj)
  have hsplit : B.card + siftedCount h M j = freeCount h j := by
    have e := card_filter_add_card_filter_not (s:=A) (fun P => P ∣ M)
    simpa only [B, A, siftedCount, freeCount, filter_filter] using e
  have hle : (B.card:ℝ) * j ≤ M.natDegree := by
    exact_mod_cast (Nat.le_div_iff_mul_le hj).mp hcard
  rw [← hsplit, Nat.cast_add, add_sub_cancel_right, le_div_iff₀ (by positivity)]
  exact hle

set_option maxHeartbeats 4000000 in
def density (U M : K[X]) : ℝ :=
  if IsCoprime U M then (residueUnitCount M:ℝ)⁻¹ else 0

set_option maxHeartbeats 4000000 in
def volume (K : Type*) [Field K] [Fintype K] {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏ i, ((qK K:ℝ)^d i / d i)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem density_nonneg (U M : K[X]) : 0 ≤ density U M := by
  unfold density
  split <;> positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem volume_nonneg {r : ℕ} (d : Fin r → ℕ) : 0 ≤ volume K d := by
  unfold volume
  positivity

set_option maxHeartbeats 4000000 in
theorem principal_gap (h U : K[X]) {M : K[X]} (hm : M.Monic)
    {r a : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i) :
    |apMain h U M d - density U M * ∏ i, (freeCount h (d i):ℝ)| ≤
      density U M * (r * ((M.natDegree:ℝ) / (qK K:ℝ)^a) * volume K d) := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hqa := pow_pos (qK_cast_pos (K:=K)) a
  let A (i : Fin r) := (freeCount h (d i):ℝ)
  let B (i : Fin r) := (siftedCount h M (d i):ℝ)
  let R (i : Fin r) := (qK K:ℝ)^d i / d i
  have hb (i) : 0 ≤ B i := Nat.cast_nonneg _
  have hba (i) : B i ≤ A i := by unfold B A; exact_mod_cast (sifted_le h M (d i))
  have har (i) : A i ≤ R i := freeCount_bound h (ha.trans_le (hd i))
  have hgap (i) : A i - B i ≤ ((M.natDegree:ℝ) / (qK K:ℝ)^a) * R i := by
    apply (deletion_bound h hm (ha.trans_le (hd i))).trans
    have hp : 0 < (d i:ℝ) := by exact_mod_cast ha.trans_le (hd i)
    unfold R
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp, div_mul_eq_mul_div, le_div_iff₀ hqa]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (hd i)) (by positivity)
  have hAB : (∏ i, B i) ≤ ∏ i, A i :=
    prod_le_prod₀ (fun i _ => hb i) (fun i _ => hba i)
  have eq : apMain h U M d = density U M * ∏ i, B i := by
    unfold apMain density B
    split <;> simp [div_eq_inv_mul]
  rw [eq, ← mul_sub, abs_mul, abs_of_nonneg (density_nonneg U M),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAB)]
  have h₀ : 0 ≤ (M.natDegree:ℝ) / (qK K:ℝ)^a := by positivity
  have H := product_gap univ h₀ hb hba har hgap
  rw [card_univ, Fintype.card_fin] at H
  exact mul_le_mul_of_nonneg_left H (density_nonneg _ _)

set_option maxHeartbeats 4000000 in
theorem apError_bound (h M : K[X]) {r : ℕ} {d : Fin r → ℕ} :
    apError h M d ≤
      (((M.natDegree:ℝ) + 1 + h.natDegree)^r / (Real.sqrt (qK K))^(∑ i, d i)) *
        volume K d := by
  let q := (qK K:ℝ)
  let C := (M.natDegree:ℝ) + 1 + h.natDegree
  have hq : 1 ≤ q := by unfold q; linarith [qK_cast_ge_two (K:=K)]
  have hsq : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa using hq
  have hsq' : 0 < Real.sqrt q := by linarith
  calc
    _ ≤ ∏ i, (C / (Real.sqrt q)^(d i)) * (q^(d i) / d i) := by
      apply prod_le_prod₀
      · intro i _
        positivity
      intro i _
      have hp : 1 ≤ (Real.sqrt q)^(d i) := one_le_pow₀ hsq
      have e : q^(d i) = (Real.sqrt q)^(d i) * (Real.sqrt q)^(d i) := by
        rw [← mul_pow, ← sq, Real.sq_sqrt (by linarith)]
      rw [← mul_div_assoc, e, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hsq' _).ne']
      apply div_le_div_of_nonneg_right _ (by positivity)
      change ((M.natDegree:ℝ)+1) * Real.sqrt q ^ (d i) + h.natDegree ≤ _
      unfold C
      rw [add_mul _ (h.natDegree:ℝ)]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hp)
    _ = _ := by
      rw [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum]
      rfl

set_option maxHeartbeats 4000000 in
theorem signed_transfer {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r a m : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m) :
    |boxMass h U (expansion E β) d -
      (∑ M ∈ E, β M * density U M) * (∏ i, (freeCount h (d i):ℝ))| ≤
      (((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i) * (∑ M ∈ E, |β M|) +
        r * ((m:ℝ) / (qK K:ℝ)^a) * (∑ M ∈ E, |β M| * density U M)) * volume K d := by
  let R := ((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i)
  let D := r * ((m:ℝ) / (qK K:ℝ)^a)
  rw [box_expansion, sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
  apply sum_le_sum
  intro M hm
  obtain ⟨hM,hc,hdeg⟩ := he M hm
  have hdeg' : (M.natDegree:ℝ) ≤ m := by exact_mod_cast hdeg
  have hR : apError h M d ≤ R * volume K d := by
    apply (apError_bound h M).trans
    apply mul_le_mul_of_nonneg_right _ (volume_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hD : r * ((M.natDegree:ℝ) / (qK K:ℝ)^a) ≤ D :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdeg' (by positivity)) (by positivity)
  have e := (ap_discrepancy hM hh hc U (fun i => ha.trans_le (hd i))).trans hR
  have f := (principal_gap h U hM ha hd).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hD (volume_nonneg _)) (density_nonneg _ _))
  rw [mul_assoc, ← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_left ((abs_sub_le _ (apMain h U M d) _).trans
    (add_le_add e f)) (abs_nonneg _)).trans
  exact le_of_eq (by unfold D R; ring)

set_option maxHeartbeats 4000000 in
theorem sieve_box_upper {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r a m : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m)
    {G : K[X] → ℝ} (hg : ∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤
      expansion E β (U * (∏ i, P i) + h))
    {H : ℝ} (hp : 0 ≤ H) (hmain : (∑ M ∈ E, β M * density U M) ≤ H) :
    boxMass h U G d ≤
      (H + (((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i) * (∑ M ∈ E, |β M|) +
        r * ((m:ℝ) / (qK K:ℝ)^a) * (∑ M ∈ E, |β M| * density U M))) * volume K d := by
  have hf : (∏ i, (freeCount h (d i):ℝ)) ≤ volume K d :=
    prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => freeCount_bound h (ha.trans_le (hd i)))
  have hm := (mul_le_mul_of_nonneg_right hmain
    (show 0 ≤ (∏ i, (freeCount h (d i):ℝ)) by positivity)).trans
      (mul_le_mul_of_nonneg_left hf hp)
  have hg' : boxMass h U G d ≤ boxMass h U (expansion E β) d := sum_le_sum hg
  have e := (le_abs_self _).trans (signed_transfer hh U ha hd E β he)
  rw [add_mul]
  linarith only [hg', hm, e]

noncomputable local instance localFinite49x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite49x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem layer_norm {m : ℕ} (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W)
    (g : K[X] → ℝ) (hg : ∀ M, 0 ≤ g M)
    {L : ℝ} (hl : ∀ j ≤ m, (∑ M : MonicDegK K j, g M.val) ≤ L) :
    (∑ M ∈ E, |β M| * g M) ≤ (m+1:ℝ) * (W*L) := by
  have hm (M) (hM : M ∈ E) : M.natDegree ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (he M hM).2)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _j ∈ range (m+1), W * L := by
      apply sum_le_sum
      intro j hj
      let A := E.filter (fun M => M.natDegree = j)
      have hA : A ⊆ Part46f.monics K j := by
        intro M hM
        exact Part46h1.mem_monic_layer.mpr ⟨(he M (mem_filter.mp hM).1).1,
          (mem_filter.mp hM).2⟩
      have hmono : (∑ M ∈ A, g M) ≤ L := by
        apply (sum_le_sum_of_subset_of_nonneg hA (fun M _ _ => hg M)).trans
        rw [Part46f.monics, sum_image Subtype.val_injective.injOn]
        exact hl j (Nat.le_of_lt_succ (mem_range.mp hj))
      apply le_trans _ (mul_le_mul_of_nonneg_left hmono hw)
      rw [mul_sum]
      exact sum_le_sum (fun M hM => mul_le_mul_of_nonneg_right
        (hb M (mem_filter.mp hM).1) (hg M))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

set_option maxHeartbeats 4000000 in
theorem coefficient_norms (U : K[X]) {m : ℕ} (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W) :
    (∑ M ∈ E, |β M|) ≤ (m+1:ℝ) * (W * (qK K:ℝ)^m) ∧
    (∑ M ∈ E, |β M| * density U M) ≤ (m+1:ℝ) * (W * Real.exp 3) := by
  constructor
  · have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
    have h (j) (hj : j ≤ m) : (∑ _M : MonicDegK K j, (1:ℝ)) ≤ (qK K:ℝ)^m := by
      rw [sum_const, nsmul_eq_mul, card_univ, card_monicDegK, Nat.cast_pow, mul_one]
      exact pow_le_pow_right₀ hq hj
    simpa only [mul_one] using layer_norm E β he hw hb (fun _ => 1) (fun _ => zero_le_one) h
  · apply layer_norm E β he hw hb _ (density_nonneg U)
    intro j _
    apply le_trans _ (Part48e.reciprocal_totient_layer (K:=K) j)
    apply sum_le_sum
    intro M _
    unfold density
    split
    · exact le_rfl
    · positivity

set_option maxHeartbeats 4000000 in
theorem common_power {h : K[X]} (hh : h ≠ 0) (U : K[X]) {r a m : ℕ}
    {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (hroom : 2*(m+a) ≤ ∑ i, d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W)
    {G : K[X] → ℝ} (hg : ∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤
      expansion E β (U * (∏ i, P i) + h))
    {H : ℝ} (hp : 0 ≤ H) (hmain : (∑ M ∈ E, β M * density U M) ≤ H) :
    boxMass h U G d ≤
      (H + (m+1:ℝ) * W * (((m:ℝ)+1+h.natDegree)^r + r * (m:ℝ) * Real.exp 3) /
        (qK K:ℝ)^a) * volume K d := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hs : 1 ≤ Real.sqrt (qK K) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using hq
  have hs' : (qK K:ℝ)^(m+a) ≤ (Real.sqrt (qK K))^(∑ i, d i) := by
    apply le_trans _ (pow_le_pow_right₀ hs hroom)
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  obtain ⟨hA,hD⟩ := coefficient_norms U E β
    (m:=m) (fun M hM => ⟨(he M hM).1, (he M hM).2.2⟩) hw hb
  apply (sieve_box_upper hh U ha hd E β he hg hp hmain).trans
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg _)
  apply add_le_add le_rfl
  have hmq := pow_pos (qK_cast_pos (K:=K)) m
  have haq := pow_pos (qK_cast_pos (K:=K)) a
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ ((m:ℝ)+1+h.natDegree)^r by positivity)
    (pow_pos (qK_cast_pos (K:=K)) (m+a)) hs'
  have h2 := mul_le_mul h1 hA (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ (r:ℝ) * ((m:ℝ) / (qK K:ℝ)^a))
  apply (add_le_add h2 h3).trans
  apply le_of_eq
  rw [pow_add]
  field_simp

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem volume_eq {r : ℕ} (d : Fin r → ℕ) :
    volume K d = (qK K:ℝ)^(∑ i, d i) / ∏ i, (d i:ℝ) := by
  rw [volume, prod_div_distrib, prod_pow_eq_pow_sum]

set_option maxHeartbeats 4000000 in
theorem degree_room {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 1 ≤ (n:ℝ)/x)
    {m u : ℕ} (hm : 1000*m ≤ 22*n) (hu : 5*u ≤ 2*n) :
    2 * (m + ⌈(n:ℝ)/x⌉₊) ≤ n - u := by
  have hx' : 0 < x := by linarith
  have ha := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/x by positivity)
  have h : 1000 * (⌈(n:ℝ)/x⌉₊:ℝ) ≤ n := by
    have he : 20000 * ((n:ℝ)/x) ≤ n := by
      rw [← mul_div_assoc, div_le_iff₀ hx']
      nlinarith only [mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) n)]
    linarith
  have h' : 1000 * ⌈(n:ℝ)/x⌉₊ ≤ n := by exact_mod_cast h
  omega

set_option maxHeartbeats 4000000 in
theorem majorant_to_boxes {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 1 ≤ (n:ℝ)/x)
    {h : K[X]} (hh : h ≠ 0) {G : K[X] → ℝ} {B : ℝ}
    (cert : ∀ U : K[X], U.Monic → IsCoprime h U → 5 * U.natDegree ≤ 2*n →
      (∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      ∀ r : ℕ, 2 ≤ r → r ≤ ⌊x⌋₊ → ∀ d : Fin r → ℕ,
      (∀ i, (n:ℝ)/x ≤ d i) → (∑ i, d i) = n - U.natDegree →
      ∃ (m : ℕ) (E : Finset K[X]) (β : K[X] → ℝ) (W H : ℝ),
        1000*m ≤ 22*n ∧ (∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m) ∧
        0 ≤ W ∧ (∀ M ∈ E, |β M| ≤ W) ∧
        (∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤ expansion E β (U * (∏ i, P i) + h)) ∧
        0 ≤ H ∧ (∑ M ∈ E, β M * density U M) ≤ H ∧
        (H + (m+1:ℝ) * W * (((m:ℝ)+1+h.natDegree)^r + r * (m:ℝ) * Real.exp 3) /
            (qK K:ℝ)^⌈(n:ℝ)/x⌉₊) * (qK K:ℝ)^(n-U.natDegree) ≤ B * ThreeSmallest.sieve U) :
    BoxEstimate x n h G B := by
  intro U hm hc hu hs r hr hr' d hd hsum
  obtain ⟨m,E,β,W,H,hdeg,he,hw,hb,hg,hp,hmain,hsum'⟩ := cert U hm hc hu hs r hr hr' d hd hsum
  have ha : 0 < ⌈(n:ℝ)/x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hd' (i) := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+⌈(n:ℝ)/x⌉₊) ≤ ∑ i, d i := hsum.symm ▸ degree_room hx hn hdeg hu
  apply (common_power hh U ha hd' hroom E β he hw hb hg hp hmain).trans
  rw [volume_eq, hsum, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum' (by positivity)

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneFourier

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneLow. See entry for licenses and changes.
section Part63S86CaseOneLow
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def retained (D : K[X]) (u : K[X] → ℝ) (P : K[X]) : ℝ :=
  if 2 ≤ P.natDegree ∧ ¬ P ∣ D then min 1 (u P) else 1

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem retained_range (D : K[X]) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (P : K[X]) :
    0 ≤ retained D u P ∧ retained D u P ≤ 1 := by
  unfold retained
  split
  · exact ⟨le_min (by norm_num) (hu P),min_le_left _ _⟩
  · norm_num

set_option maxHeartbeats 4000000 in
def lowCoeff (D : K[X]) (z : ℕ) (u : K[X] → ℝ) (S : Finset K[X]) : ℝ :=
  binCoeff (range (z+1)) (inputBin K z) (depth 1) S * ∏ P ∈ S, (1-retained D u P)

set_option maxHeartbeats 4000000 in
def lowSets (D : K[X]) (z : ℕ) (u : K[X] → ℝ) : Finset (Finset K[X]) :=
  (primeBand K 1 z).powerset.filter fun S => lowCoeff D z u S ≠ 0

set_option maxHeartbeats 4000000 in
theorem lowCoeff_abs (D : K[X]) (z : ℕ) {u : K[X] → ℝ}
    (hu : ∀ P, 0 ≤ u P) (S : Finset K[X]) : |lowCoeff D z u S| ≤ 1 :=
  abs_fractional_coeff_le_one _ _ _ _ _ (fun P _ => (retained_range D hu P).1)
    (fun P _ => (retained_range D hu P).2)

set_option maxHeartbeats 4000000 in
theorem band_spec {P : K[X]} {a b : ℕ} (hp : P∈ primeBand K a b) :
    P.Monic ∧ Irreducible P ∧ a ≤ P.natDegree ∧ P.natDegree ≤ b := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hi,he⟩ := mem_monicIrredFinsetK_iff.mp hP
  rw [he]
  exact ⟨hm,hi,mem_Icc.mp hd⟩

set_option maxHeartbeats 4000000 in
theorem lowSets_spec {D : K[X]} {z : ℕ} {u : K[X] → ℝ} {S : Finset K[X]}
    (hs : S∈ lowSets D z u) :
    (∀ P∈ S, P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree ∧ P.natDegree ≤ z ∧ ¬ P∣D) ∧
      (∑ P ∈ S, P.natDegree) ≤ 12*z := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  constructor
  · intro P hp
    obtain ⟨hm,hi,_,hd⟩ := band_spec (sub hp)
    have ok : 2 ≤ P.natDegree ∧ ¬ P ∣ D := by
      by_contra bad
      have stop : 1-retained D u P = 0 := by simp [retained,bad]
      exact hc (by rw [lowCoeff, prod_eq_zero hp stop, mul_zero])
    exact ⟨hm,hi,ok.1,hd,ok.2⟩
  · have hb : binCoeff (range (z+1)) (inputBin K z) (depth 1) S ≠ 0 :=
      left_ne_zero_of_mul hc
    apply input_support_degree z 1 S sub
    intro j hj
    let c := letI : DecidableEq K[X] := Classical.decEq _; S ∩ inputBin K z j
    have e : c = S ∩ inputBin K z j := by ext P; simp only [c,mem_inter]
    have H := binCoeff_cap hb hj
    change c.card ≤ 2*(1+j)+2 at H
    rwa [e] at H

set_option maxHeartbeats 4000000 in
theorem band_two (K : Type*) [Field K] [Fintype K] (z : ℕ) :
    (primeBand K 1 z).filter (fun P => 2 ≤ P.natDegree) = primeBand K 2 z := by
  ext P
  rw [mem_filter]
  constructor
  · rintro ⟨hp,h2⟩
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    rw [(mem_monicIrredFinsetK_iff.mp hP).2.2] at h2
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨h2,(mem_Icc.mp hd).2⟩,hP⟩
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    have h := mem_Icc.mp hd
    rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]
    exact ⟨mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,h.2⟩,hP⟩,h.1⟩

set_option maxHeartbeats 4000000 in
theorem lowModel (D : K[X]) (z : ℕ) (u p : K[X] → ℝ) :
    (∑ S ∈ lowSets D z u, lowCoeff D z u S * ∏ P ∈ S, p P) =
      modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1))
        (fun P => (1-retained D u P) * p P) := by
  rw [← fractional_polynomial_eval,modelPoly]
  unfold lowSets
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  change (if _ then _ else 0) = lowCoeff D z u S * _
  split
  · rfl
  · next h => rw [not_ne_iff.mp h,zero_mul]

set_option maxHeartbeats 4000000 in
theorem low_dyadic (z : ℕ) (p : K[X] → ℝ)
    (p0 : ∀ P, 0 ≤ p P) (p1 : ∀ P, p P ≤ 1) :
    (∏ P∈ primeBand K 1 z, (1-p P)) ≤
      modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1)) p := by
  let S := letI : DecidableEq K[X] := Classical.decEq _;
    (range (z+1)).biUnion (inputBin K z)
  have e : S = primeBand K 1 z := by
    rw [← bins_partition]
    ext P
    simp only [S, mem_biUnion]
  have H := fractional_dyadic_pointwise (range (z+1)) (inputBin K z)
    (fun _ _ _ _ h => bins_disjoint K z h) 1 p p0 p1
  change (∏ P∈ S, (1-p P)) ≤ modelPoly S _ p at H
  rwa [e] at H

set_option maxHeartbeats 4000000 in
theorem low_pointwise (D Y : K[X]) (z : ℕ) {u : K[X] → ℝ}
    (hu : ∀ P, 0 ≤ u P) (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) :
    (∏ P∈ primeBand K 2 z,divFactor u Y P) ≤
      ∑ S∈ lowSets D z u, if tagPoly S ∣ Y then lowCoeff D z u S else 0 := by
  let b (P : K[X]) : ℝ := if P ∣ Y then 1 else 0
  let p (P : K[X]) := (1-retained D u P) * b P
  have p0 (P) : 0 ≤ p P := mul_nonneg (sub_nonneg.mpr (retained_range D hu P).2)
    (by unfold b; split <;> norm_num)
  have p1 (P) : p P ≤ 1 := by
    unfold p b
    split
    · rw [mul_one]
      exact sub_le_self _ (retained_range D hu P).1
    · simp
  calc
    _ ≤ ∏ P ∈ primeBand K 1 z, (1-p P) := by
      rw [← band_two, prod_filter]
      apply prod_le_prod₀
      · intro P _
        split
        · unfold divFactor; split; exact hu P; norm_num
        · norm_num
      intro P hp
      by_cases h2 : 2 ≤ P.natDegree
      · have H := hsmall P (by rw [←band_two]; exact mem_filter.mpr ⟨hp,h2⟩)
        rw [ite_eq_left h2]
        by_cases hY : P ∣ Y
        · by_cases hD : P ∣ D
          · simpa [divFactor,hY,p,b,retained,hD] using H
          · simp [divFactor,hY,p,b,retained,h2,hD,min_eq_right H]
        · simp [divFactor,hY,p,b]
      · simp [h2,p,retained]
    _ ≤ _ := low_dyadic z p p0 p1
    _ = ∑ S∈ lowSets D z u, lowCoeff D z u S * ∏ P∈ S, b P := (lowModel D z u b).symm
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      have ho := (lowSets_spec hS).1
      have hi := prod_monic_primes_dvd_iff_K (S:=S) (fun P hp => (ho P hp).1)
        (fun P hp => (ho P hp).2.1.prime) Y
      unfold b tagPoly
      rw [Finset.prod_ite_zero,prod_const_one,hi]
      split <;> simp

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneLow

