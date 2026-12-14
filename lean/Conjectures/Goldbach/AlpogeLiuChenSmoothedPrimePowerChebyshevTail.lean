import Mathlib

open MeasureTheory Set Real

namespace PrimePowerTail

private noncomputable def weight (T d c u : ℝ) : ℝ := u^(-d)-T^c*u^(-d-c)

private lemma weight_eq {T u : ℝ} (hT : 0 < T) (hu : 0 < u) (d c : ℝ) :
    weight T d c u = u^(-d)*(1-(T/u)^c) := by
  rw [weight, Real.div_rpow hT.le hu.le, Real.rpow_sub hu]
  ring

private lemma weight_nonneg {T u c : ℝ} (hT : 0 < T) (hu : T ≤ u) (hc : 0 < c) (d : ℝ) :
    0 ≤ weight T d c u := by
  have hu0 := hT.trans_le hu
  rw [weight_eq hT hu0]
  exact mul_nonneg (Real.rpow_nonneg hu0.le _) (sub_nonneg.mpr
    (Real.rpow_le_one (div_nonneg hT.le hu0.le) ((div_le_one hu0).2 hu) hc.le))

private lemma weight_shift {u : ℝ} (hu : 0 < u) (T d c : ℝ) :
    u * weight T (d+1) c u = weight T d c u := by
  have ha (s : ℝ) : u * u^(s-1) = u^s := by
    rw [mul_comm, ← Real.rpow_add_one hu.ne']
    congr 1
    ring
  unfold weight
  rw [show -(d+1) = -d-1 by ring, show -d-1-c = (-d-c)-1 by ring, mul_sub, ha,
    show u*(T^c*u^((-d-c)-1)) = T^c*(u*u^((-d-c)-1)) by ring, ha]

private lemma weight_int {s d c : ℝ} (hs : 0 < s) (hd : 1 < d) (hc : 0 < c) (T : ℝ) :
    IntegrableOn (weight T d c) (Ioi s) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -d < -1) hs).sub
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -d-c < -1) hs).const_mul (T^c))

private lemma weight_integral {s d c : ℝ} (hs : 0 < s) (hd : 1 < d) (hc : 0 < c) (T : ℝ) :
    (∫ u in Ioi s, weight T d c u) =
      s^(1-d)/(d-1)-T^c*(s^(1-d-c)/(d+c-1)) := by
  have h1 := integrableOn_Ioi_rpow_of_lt (by linarith : -d < -1) hs
  have h2 := integrableOn_Ioi_rpow_of_lt (by linarith : -d-c < -1) hs
  unfold weight
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -d < -1) hs,
    integral_Ioi_rpow_of_lt (by linarith : -d-c < -1) hs,
    show -d+1=1-d by ring, show -d-c+1=1-d-c by ring]
  rw [show 1-d = -(d-1) by ring, show -(d-1)-c= -(d+c-1) by ring]
  simp only [neg_div_neg_eq]

private lemma weight_tail {T p b c : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hb : 1 < b) (hc : 0 < c) :
    weight T b c p ≤ b * ∫ u in Ioi p, weight T (b+1) c u := by
  have hb0 : 0 < b := by linarith
  have hbc : 0 < b+c := by linarith
  rw [weight_integral hp (by linarith) hc, weight, show 1-(b+1)= -b by ring,
    show b+1-1=b by ring, show b+1+c-1=b+c by ring]
  have h : 0 ≤ c*(T^c*p^(-b-c)) := by positivity
  field_simp [hb0.ne', hbc.ne']
  nlinarith

private lemma total_integral {T b c κ : ℝ} (hT : 0 < T) (hb : 1 < b) (hc : 0 < c) :
    (∫ u in Ioi T, (κ*b)*weight T b c u) = κ*b/(b-1)*T^(1-b)*(c/(b+c-1)) := by
  rw [integral_const_mul, weight_integral hT hb hc]
  have hp : T^c*T^(1-b-c) = T^(1-b) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  rw [← mul_div_assoc, hp]
  field_simp [show b-1 ≠ 0 by linarith, show b+c-1 ≠ 0 by linarith]
  ring

private lemma finite_bound (s : Finset ℕ) {T b c κ : ℝ}
    (hT : 1 ≤ T) (hb : 1 < b) (hc : 0 < c)
    (hs : ∀ p ∈ s, p.Prime ∧ T < (p : ℝ))
    (hθ : ∀ u : ℝ, T ≤ u → Chebyshev.theta u ≤ κ*u) :
    (∑ p ∈ s, Real.log (p:ℝ)*weight T b c (p:ℝ)) ≤
      κ*b/(b-1)*T^(1-b)*(c/(b+c-1)) := by
  classical
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by linarith
  let g (p : ℕ) := (Ioi (p:ℝ)).indicator
    (fun u : ℝ => (Real.log (p:ℝ)*b)*weight T (b+1) c u)
  have hg (p : ℕ) : IntegrableOn (g p) (Ioi T) :=
    ((weight_int hT0 (by linarith : 1 < b+1) hc T).const_mul _).indicator measurableSet_Ioi
  have hone (p : ℕ) (hp : p ∈ s) : Real.log (p:ℝ)*weight T b c (p:ℝ) ≤ ∫ u in Ioi T, g p u := by
    obtain ⟨hp',hpT⟩ := hs p hp
    have hp0 := hT0.trans hpT
    have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (hT.trans hpT.le)
    dsimp only [g]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hpT.le), integral_const_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_tail hT0 hp0 hb hc) hl
  have hpoint (u : ℝ) (hu : u ∈ Ioi T) :
      (∑ p ∈ s, g p u) ≤ (κ*b)*weight T b c u := by
    have huT : T < u := hu
    have hu0 := hT0.trans huT
    let r : Finset ℕ := s.filter (fun p : ℕ => (p:ℝ) < u)
    have hsub : r ⊆ (Finset.Icc 0 ⌊u⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hps,hpu⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hu0.le).2 hpu.le⟩, (hs p hps).1⟩
    have hsum : (∑ p ∈ r, Real.log (p:ℝ)) ≤ κ*u := by
      apply le_trans _ (hθ u huT.le)
      rw [Chebyshev.theta_eq_sum_Icc]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have hw := weight_nonneg hT0 huT.le hc (b+1)
    calc
      (∑ p ∈ s, g p u) = ((∑ p ∈ r, Real.log (p:ℝ))*b)*weight T (b+1) c u := by
        dsimp only [r]
        rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hpu : (p:ℝ) < u <;> simp [g, mem_Ioi, hpu]
      _ ≤ (κ*u*b)*weight T (b+1) c u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hb0.le) hw
      _ = (κ*b)*weight T b c u := by
        rw [← weight_shift hu0 T b c]
        ring
  calc
    (∑ p ∈ s, Real.log (p:ℝ)*weight T b c (p:ℝ)) ≤ ∑ p ∈ s, ∫ u in Ioi T, g p u :=
      Finset.sum_le_sum hone
    _ = ∫ u in Ioi T, ∑ p ∈ s, g p u := (integral_finsetSum s (fun p _ => hg p)).symm
    _ ≤ ∫ u in Ioi T, (κ*b)*weight T b c u := setIntegral_mono_on
      (integrable_finsetSum s (fun p _ => hg p)) ((weight_int hT0 hb hc T).const_mul _) measurableSet_Ioi hpoint
    _ = _ := total_integral hT0 hb hc

end PrimePowerTail

open PrimePowerTail

theorem Conjectures.Goldbach.AlpogeLiuChenSmoothedPrimePowerChebyshevTail : (by
  classical
  exact
    ∀ T b c κ : ℝ,
      1 ≤ T → 1 < b → 0 < c → 0 < κ →
      (∀ u : ℝ, T ≤ u → Chebyshev.theta u ≤ κ*u) →
      let term := fun p : ℕ =>
        if p.Prime ∧ T < (p : ℝ) then
          Real.log (p : ℝ) * (p : ℝ)^(-b) * (1-(T/(p : ℝ))^c)
        else 0
      Summable term ∧
      (∑' p : ℕ, term p) ≤ κ*b/(b-1) * T^(1-b) * (c/(b+c-1))) := by
  intro T b c κ hT hb hc _ hθ
  dsimp only
  classical
  let f := fun p : ℕ =>
    if p.Prime ∧ T < (p:ℝ) then Real.log (p:ℝ)*(p:ℝ)^(-b)*(1-(T/(p:ℝ))^c) else 0
  change Summable f ∧ (∑' p, f p) ≤ _
  have hT0 : 0 < T := by linarith
  have hterm (p : ℕ) (h : T < (p:ℝ)) : Real.log (p:ℝ)*(p:ℝ)^(-b)*(1-(T/(p:ℝ))^c) =
      Real.log (p:ℝ)*weight T b c (p:ℝ) := by rw [weight_eq hT0 (hT0.trans h), mul_assoc]
  have hn : 0 ≤ f := by
    intro p
    by_cases h : p.Prime ∧ T < (p:ℝ)
    · simp only [f, ite_eq_left h, hterm p h.2]
      exact mul_nonneg (Real.log_nonneg (hT.trans h.2.le)) (weight_nonneg hT0 h.2.le hc _)
    · simp [f, h]
  have hbound (s : Finset ℕ) : (∑ p ∈ s, f p) ≤ κ*b/(b-1)*T^(1-b)*(c/(b+c-1)) := by
    let r : Finset ℕ := s.filter (fun p : ℕ => p.Prime ∧ T < (p:ℝ))
    have hr : ∀ p ∈ r, p.Prime ∧ T < (p:ℝ) := fun _ hp => (Finset.mem_filter.mp hp).2
    apply le_trans _ (finite_bound r hT hb hc hr hθ)
    apply le_of_eq
    dsimp only [f, r]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with h
    · exact hterm p h.2
    · rfl
  exact ⟨summable_of_sum_le hn hbound, (summable_of_sum_le hn hbound).tsum_le_of_sum_le hbound⟩
