import Conjectures.Erdos.P389.Part009


            
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {A U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_cs (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (X : ℕ) (n : ℤ)
    (hsub : A X ⊆ U X) :
    (ha.sample hw h z hz).val X n ^ 2 ≤ (e396_pcount U X n:ℝ) *
      ((w.E (ha.array hw h))⁻¹ * (ha.sample hw h (z^2) (w.unit_sq z hz)).val X n) := by
  let s := (A X).filter (fun p : ℕ => (p:ℤ) ∣ n)
  let f (p : ℕ) := z.val X (n/p)
  have hc : s.card ≤ e396_pcount U X n :=
    card_le_card (filter_subset_filter _ hsub)
  have he : (∑ p ∈ s, f p)^2 ≤ (e396_pcount U X n:ℝ) * ∑ p ∈ s, f p ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sum_nonneg fun _ _ => Erdos389Aux.rootSqNonnegative _))
  rw [ha.sample_apply,ha.sample_apply,← sum_filter,← sum_filter,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  simp only [s,f,Subalgebra.coe_pow,Pi.pow_apply]
  exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_nonneg_at (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (X : ℕ) (n : ℤ)
    (hprime : ∀ p ∈ A X, p.Prime) :
    0 ≤ (ha.off hw h z hz).val X n := by
  rw [ha.off_sum hw h z hz X n hprime]
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
  split
  · exact mul_nonneg (hz.1 X _) (hz.1 X _)
  · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marked_square {r M L s d ν v q : ℝ} (t : ℝ)
    (hM : 0 < M) (hr : M ≤ r) (hL : 0 < L)
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (he : d * (r-1) = L * s) (hf : s * r = L * ν)
    (hc : v^2 ≤ r * q) :
    0 ≤ L / M * s * q + (M-1)/M * d * (v^2-q) - 2*s*v*t + ν*t^2 := by
  have hr' := hM.trans_le hr
  apply nonneg_of_mul_nonneg_right _ hr'
  have hu : 0 ≤ d/M * (r-M) * (r*q-v^2) + s/L * (L*v-r*t)^2 :=
    (add_nonneg) (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hc)) (by positivity)
  refine hu.trans_eq ?_
  field_simp
  linear_combination (L * r * q - M * L * v^2) * he + M * r * t^2 * hf


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marked_square_nat {r M : ℕ} {L v q : ℝ} (t : ℝ)
    (hM : 2 ≤ M) (hL : 0 < L)
    (hc : v^2 ≤ r * q) (hoff : 0 ≤ v^2-q) :
    0 ≤ L / M * (L⁻¹ ^ (M-1) * ((r-1).descFactorial (M-1) : ℝ)) * q +
      ((M:ℝ)-1)/M * (L⁻¹ ^ (M-2) * ((r-2).descFactorial (M-2) : ℝ)) * (v^2-q) -
      2 * (L⁻¹ ^ (M-1) * ((r-1).descFactorial (M-1) : ℝ)) * v * t +
      (L⁻¹ ^ M * (r.descFactorial M : ℝ)) * t^2 := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  by_cases hr : M ≤ r
  · apply e396_marked_square t (by linarith : 0 < (M:ℝ))
      (by exact_mod_cast hr) hL (by positivity) (by positivity) _ _ hc
    · have hstep := e396_count_step (r-1) (M-2)
      rw [show r-1-1 = r-2 by omega,show M-2+1 = M-1 by omega] at hstep
      rw [← hstep,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
        show M-1 = M-2+1 by omega,pow_succ]
      field_simp
    · have hstep := e396_count_step r (M-1)
      rw [show M-1+1 = M by omega] at hstep
      rw [← hstep,Nat.cast_mul,show L⁻¹^M = L⁻¹^(M-1)*L⁻¹ from by
        rw [← pow_succ,show M-1+1 = M by omega]]
      field_simp
  · rw [Nat.descFactorial_of_lt (by omega : r-1 < M-1),
      Nat.descFactorial_of_lt (by omega : r < M)]
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,sub_zero,add_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hm) (by positivity))
      (by positivity)) hoff


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.marked_abstract (w : E396Window)
    (Y N X Q W b : w.A) {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hY : 0 ≤ Y ∧ Y ≤ 1)
    (hN : 0 ≤ N) (hn : w.E N = 1) (hq : w.E Q ≤ 1)
    (hw : w.E W = w.E (b^2)) (hx : w.E (X*b) = w.E (b^2))
    (hb : w.E (N*b^2) = w.E (b^2))
    (h : ∀ᶠ i in w.base, ∀ n : ℤ, ∀ t : ℝ, 0 ≤ a * Q.val i n + c * W.val i n -
      2 * X.val i n * t + N.val i n * t^2) :
    |w.E (Y * X) - w.E (Y * N * b)| ^ 2 ≤ a := by
  let r := w.E (Y * X) - w.E (Y * N * b)
  let G := a • Q + c • W - (2:ℝ) • (X*b) + N*b^2 -
    (2*r) • (Y * X - Y * N * b) + (r^2) • N
  have hnG : 0 ≤ w.E G := by
    refine ge_of_tendsto (w.limit G) ?_
    filter_upwards [h] with i hi
    rw [← map_zero (w.avg i)]
    apply w.mono
    intro n
    have hu := hi n (b.val i n + r * Y.val i n)
    have h₁ : 0 ≤ N.val i n := hN i n
    have h₂ : Y.val i n ^ 2 ≤ 1 := (w.unit_sq Y hY).2 i n
    have hv := mul_nonneg (mul_nonneg h₁ (Erdos389Aux.rootSqNonnegative r)) (sub_nonneg.mpr h₂)
    refine le_trans (add_nonneg hu hv) ?_
    simp only [G,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_smul,
      Subalgebra.coe_mul,Subalgebra.coe_pow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  simp only [G,map_add,map_sub,map_smul,smul_eq_mul,hn,hw,hx,hb] at hnG
  rw [sq_abs]
  have hqa := mul_le_mul_of_nonneg_left hq ha
  have hwc := mul_le_mul_of_nonneg_right hc (w.E_sq b)
  change r^2 ≤ a
  change 0 ≤ a*w.E Q + c*w.E (b^2) - 2*w.E (b^2) + w.E (b^2) - (2*r)*r + r^2*1 at hnG
  linarith only [hnG,hqa,hwc]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.marked_l2 (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (ha : w.PrimeBand A)
    (hA : 0 < w.E (ha.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (M : ℕ) (hM : 2 ≤ M) (Y : w.A) (hY : 0 ≤ Y ∧ Y ≤ 1) (z : w.A)
    (hz : 0 ≤ z ∧ z ≤ 1) (b : w.A)
    (hq : w.E (hu.shiftNu hw h 1 (M-1) * ha.sample hw h (z^2) (w.unit_sq z hz)) ≤ 1)
    (ho : w.E (hu.shiftNu hw h 2 (M-2) * ha.off hw h z hz) = w.E (b^2))
    (hv : w.E (hu.shiftNu hw h 1 (M-1) * ha.sample hw h z hz * b) = w.E (b^2))
    (hb : w.E (hu.nu hw h M * b^2) = w.E (b^2)) :
    |w.E (Y * hu.shiftNu hw h 1 (M-1) * ha.sample hw h z hz) -
      w.E (Y * hu.nu hw h M * b)| ^ 2 ≤ w.E (hu.array hw h) / (M * w.E (ha.array hw h)) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [mul_assoc Y (hu.shiftNu hw h 1 (M-1))]
  refine w.marked_abstract Y (hu.nu hw h M)
    (hu.shiftNu hw h 1 (M-1) * ha.sample hw h z hz)
    (hu.shiftNu hw h 1 (M-1) * ha.sample hw h (z^2) (w.unit_sq z hz))
    (hu.shiftNu hw h 2 (M-2) * ha.off hw h z hz) b
    (c := ((M:ℝ)-1)/M) (by positivity) ((div_le_iff₀ hm).mpr (by linarith)) hY
    (hu.nu_nonneg hw h M) (hu.E_nu hw h hU M) hq ho hv hb ?_
  filter_upwards [hsub,ha.prime] with X hx hpr
  intro n t
  have hof := ha.off_nonneg_at hw h z hz X n hpr
  rw [ha.off_apply] at hof
  have hs := e396_marked_square_nat t hM hU (ha.sample_cs hw h z hz X n hx) hof
  simp only [Subalgebra.coe_mul,Pi.mul_apply,ha.off_apply,hu.shiftNu_apply,hu.nu_apply]
  refine hs.trans_eq ?_
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.marked_bound (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (ha : w.PrimeBand A)
    (hA : 0 < w.E (ha.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X) {L : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hL : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ L X)
    (M : ℕ) (hM : 2 ≤ M) (d : ℕ) [NeZero d] [Nontrivial (Fin d)]
    (R : (ℕ → ℕ) → Prop) (hR : ∀ T, R T → Tendsto T w.base atTop)
    (u : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (b : w.A) (hb : b ∈ w.tests d R)
    (hproj : ∀ x ∈ w.tests d R, w.E ((ha.sample hw h z hz - b)*x) = 0)
    (hoff : w.E (ha.off hw h z hz) = w.E (b^2))
    (hq : w.E (hu.shiftNu hw h 1 (M-1) * ha.sample hw h (z^2) (w.unit_sq z hz)) =
      w.E (ha.sample hw h (z^2) (w.unit_sq z hz)))
    (hv : w.E (hu.shiftNu hw h 1 (M-1) * ha.sample hw h z hz * b) =
      w.E (ha.sample hw h z hz * b))
    (ho : w.E (hu.shiftNu hw h 2 (M-2) * ha.off hw h z hz) = w.E (ha.off hw h z hz))
    (hy : w.E (w.Y u * hu.shiftNu hw h 1 (M-1) * ha.sample hw h z hz) =
      w.E (w.Y u * hu.nu hw h (M-1) * z)) :
    |w.E (w.Y u * hu.nu hw h (M-1) * z) - w.E (w.Y u * hu.nu hw h M * b)| ^ 2 ≤
      w.E (hu.array hw h) / (M * w.E (ha.array hw h)) := by
  rw [← hy]
  refine hu.marked_l2 hw h hU ha hA hsub M hM (w.Y u) (w.Y_unit u) z hz b ?_
    (ho.trans hoff) ?_ ?_
  · rw [hq,ha.E_sample hw h (z^2) (w.unit_sq z hz) hA hsize hL]
    exact (w.E_mono (w.unit_sq z hz).2).trans_eq w.E_one
  · have he := hproj b hb
    rw [sub_mul,map_sub,sub_eq_zero,← sq] at he
    exact hv.trans he
  · have he := hu.nu_orth hw h hU M d R hR (b^2) ((w.tests d R).pow_mem hb 2)
    rwa [sub_mul,one_mul,map_sub,sub_eq_zero] at he
end

               
section
open Filter Topology Finset

section

variable {w : E396Window} {A U : ℕ → Finset ℕ} {B M : ℕ → ℕ}

                                                                      
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_tag (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (hu : w.PrimeBand U) (hU : 0 < w.E (hu.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (t : ℕ) (z : w.A) (hz : z ∈ w.tests d R) (b : w.A) (hb : b ∈ w.tests d R) :
    w.E ((hu.shiftNu hw h 1 t - 1) * ha.tagSum hw h z hz.1 * b) = 0 := by
  apply w.orth d R _ _ _ hb
  intro κ _ y hy
  let V := ∏ j, y j
  have hv : V ∈ w.duals d R := (w.duals d R).prod_mem (fun j _ => Algebra.subset_adjoin (hy j))
  obtain ⟨C,hC⟩ := (show w.bounded z from hz.1)
  obtain ⟨D,hD⟩ := w.duals_bdd d R _ hv
  obtain ⟨K,hK⟩ := ha.mass
  let F (p X : ℕ) (n : ℤ) := z.val X n * V.val X (p*n)
  have hf (p X : ℕ) (n : ℤ) : |F p X n| ≤ C * D := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hC X _) (hD X _) (abs_nonneg _) ((abs_nonneg _).trans (hC X 0))
  have hm : ∀ᶠ X in w.base, ∀ p ∈ A X, 0 < p ∧ p ≤ M X ^ 2 := by
    filter_upwards [hM,ha.prime] with X hm hp p hP
    have hh := hm p hP
    exact ⟨(hp p hP).pos,hh.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩
  rw [mul_assoc]
  refine hw.slot_exchange h A id F hf hsize hm hK _ _ ?_ ?_
  · exact Eventually.of_forall (fun X n => e396_tag_raw_one A X z.val V.val n)
  · intro p hp
    refine hu.erase_one_probe hw h hU t d R hR p ?_ z hz V hv
    filter_upwards [hp,hM,hsub] with X hx hm hs
    exact ⟨hs hx,hm _ hx⟩

                                                                       
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_tag_pair (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (hu : w.PrimeBand U) (hU : 0 < w.E (hu.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (t : ℕ) (z : w.A) (hz : z ∈ w.tests d R) (b : w.A) (hb : b ∈ w.tests d R) :
    w.E ((hu.shiftNu hw h 2 t - 1) * (ha.tagSum hw h z hz.1 * ha.tagSum hw h b hb.1 -
      ha.tagSum hw h (z*b) ((show w.bounded z from hz.1).mul hb.1))) = 0 := by
  refine ha.tag_off_orth hw h hsize hM d R _ ?_ z hz b hb
  intro u hu' v hv'
  obtain ⟨C,hC⟩ := w.duals_bdd d R u hu'
  obtain ⟨D,hD⟩ := w.duals_bdd d R v hv'
  obtain ⟨K,hK⟩ := ha.pair_mass
  let F (pq : ℕ × ℕ) (X : ℕ) (n : ℤ) := u.val X (pq.2*n) * v.val X (pq.1*n)
  have hf (pq : ℕ × ℕ) (X : ℕ) (n : ℤ) : |F pq X n| ≤ C * D := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hC X _) (hD X _) (abs_nonneg _) ((abs_nonneg _).trans (hC X 0))
  have hm : ∀ᶠ X in w.base, ∀ pq ∈ (A X).offDiag, 0 < pq.1*pq.2 ∧ pq.1*pq.2 ≤ M X ^ 2 := by
    filter_upwards [hM,ha.prime] with X hm hp pq hP
    obtain ⟨hp',hq',_⟩ := mem_offDiag.mp hP
    rw [sq]
    exact ⟨Nat.mul_pos (hp _ hp').pos (hp _ hq').pos,Nat.mul_le_mul (hm _ hp') (hm _ hq')⟩
  refine hw.slot_exchange h (fun X => (A X).offDiag) (fun pq => pq.1*pq.2) F hf
    hsize hm hK _ _ ?_ ?_
  · filter_upwards [ha.prime] with X hx n
    exact e396_tag_pair A X u.val v.val hx n
  · intro pq hpq
    refine hu.erase_two_probe hw h hU t d R hR (fun X => (pq X).1)
      (fun X => (pq X).2) ?_ u hu' v hv'
    filter_upwards [hpq,hM,hsub] with X hx hm hs
    obtain ⟨hp',hq',hne⟩ := mem_offDiag.mp hx
    exact ⟨hs hp',hs hq',hne,hm _ hp',hm _ hq'⟩

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_sample (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (hu : w.PrimeBand U) (hU : 0 < w.E (hu.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (t : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hzT : z ∈ w.tests d R)
    (b : w.A) (hbT : b ∈ w.tests d R) :
    w.E (hu.shiftNu hw h 1 t * ha.sample hw h z hz * b) =
      w.E (ha.sample hw h z hz * b) := by
  have he := ha.shiftNu_tag hw h hu hU hsub hsize hM d R hR t z hzT b hbT
  have hs : ha.sample hw h z hz = (w.E (ha.array hw h))⁻¹ • ha.tagSum hw h z hzT.1 := rfl
  apply sub_eq_zero.mp
  rw [← map_sub,← sub_mul,← sub_one_mul,hs,mul_smul_comm,smul_mul_assoc,map_smul,he,smul_zero]

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_off (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (hu : w.PrimeBand U) (hU : 0 < w.E (hu.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (t : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hzT : z ∈ w.tests d R) :
    w.E (hu.shiftNu hw h 2 t * ha.off hw h z hz) =
      w.E (ha.off hw h z hz) := by
  have he := ha.shiftNu_tag_pair hw h hu hU hsub hsize hM d R hR t z hzT z hzT
  have hb : w.bounded z := hzT.1
  have hs : ha.off hw h z hz = ((w.E (ha.array hw h))⁻¹)^2 •
      (ha.tagSum hw h z hb * ha.tagSum hw h z hb - ha.tagSum hw h (z*z) (hb.mul hb)) := by
    apply Subtype.ext
    ext X n
    rw [ha.off_apply,ha.sample_apply,ha.sample_apply,sq z]
    simp only [Subalgebra.coe_smul,Pi.smul_apply,smul_eq_mul,Subalgebra.coe_mul,
      Pi.mul_apply,Subalgebra.coe_sub,Pi.sub_apply,ha.tagSum_apply,e396_sampleRaw]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub,← sub_one_mul,hs,mul_smul_comm,map_smul,he,smul_zero]

end
end

                    
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mark (U : ℕ → Finset ℕ) (T : ℕ → ℕ → ℤ → ℝ)
    (X : ℕ) (n : ℤ) : ℝ :=
  ∑ p ∈ U X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_pick (U : ℕ → Finset ℕ) (T : ℕ → ℕ → ℤ → ℝ)
    (X : ℕ) (n : ℤ) : ℝ :=
  ∑ p ∈ U X, (p:ℝ)⁻¹ * T p X n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_markCut (T : ℕ → ℕ → ℤ → ℝ) (v : ℕ → ℤ → ℝ) (δ : ℝ)
    (p X : ℕ) (m : ℤ) : ℝ :=
  if (p:ℤ) ∣ m then 0 else min (δ⁻¹) (v X m) * T p X m

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_as_sum (U : ℕ → Finset ℕ) (X : ℕ) (n : ℤ) :
    (e396_pcount U X n:ℝ) = ∑ p ∈ U X, if (p:ℤ) ∣ n then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [e396_pcount]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut_scalar {δ x t : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (ht : 0 ≤ t ∧ t ≤ 1) :
    x*t ≤ min δ⁻¹ x * t + δ*x^2 := by
  rcases min_choice δ⁻¹ x with h|h
  · rw [h]
    by_cases hxt : x ≤ δ⁻¹
    · exact (mul_le_mul_of_nonneg_right hxt ht.1).trans (le_add_of_nonneg_right (by positivity))
    have hu := (inv_lt_iff_one_lt_mul₀ hd).mp (not_le.mp hxt)
    have hv : x ≤ δ*x^2 := by rw [sq,←mul_assoc]; exact le_mul_of_one_le_left hx (by rw [mul_comm]; exact hu.le)
    exact (mul_le_of_le_one_right hx ht.2).trans
      (hv.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) ht.1)))
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pick_cut (U : ℕ → Finset ℕ) (T : ℕ → ℕ → ℤ → ℝ)
    (v : ℕ → ℤ → ℝ) {δ : ℝ} (hd : 0 < δ) (X : ℕ) (n : ℤ)
    (hv : 0 ≤ v X n) (hT : ∀ p ∈ U X, 0 ≤ T p X n ∧ T p X n ≤ 1)
    (hg : ∀ p ∈ U X, (p:ℝ)⁻¹ * δ⁻¹ ≤ δ) :
    v X n * e396_pick U T X n ≤ e396_pick U (e396_markCut T v δ) X n +
      e396_pmass U X * (δ * v X n^2) + δ * (e396_pcount U X n:ℝ) := by
  rw [e396_pick,e396_pick,e396_pmass,e396_count_as_sum,mul_sum,sum_mul,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum ?_
  intro p hp
  have ht := hT p hp
  have hi : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (e396_cut_scalar hd hv ht) hi).trans ?_
  rw [mul_add,e396_markCut]
  by_cases hm : (p:ℤ) ∣ n
  · rw [ite_eq_left hm,ite_eq_left hm,mul_zero,zero_add,mul_one,add_comm _ δ]
    exact add_le_add (le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (le_min (by positivity) hv) ht.2).trans (min_le_left _ _)) hi)
      (hg _ hp)) le_rfl
  rw [ite_eq_right hm,ite_eq_right hm,mul_zero,add_zero]

variable {w : E396Window} {B : ℕ → ℕ} {U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.mark_cut (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M : ℕ) (T : ℕ → ℕ → ℤ → ℝ) (δ : ℝ) (X : ℕ) (n : ℤ)
    (hp : ∀ p ∈ U X, p.Prime) (hT : ∀ p ∈ U X, ∀ m, 0 ≤ T p X m) :
    e396_mark U (e396_markCut T (hu.nu hw h M).val δ) X n ≤
      (hu.shiftNu hw h 1 M).val X n * e396_mark U T X n := by
  unfold e396_mark
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p hpu
  by_cases hd : (p:ℤ) ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast (hp p hpu).ne_zero),e396_markCut]
    by_cases hm : (p:ℤ) ∣ m
    · rw [ite_eq_left hm]
      exact mul_nonneg ((show (0 : ℕ → ℤ → ℝ) ≤ (hu.shiftNu hw h 1 M).val
        from hu.shiftNu_nonneg hw h _ _) X _) (hT p hpu _)
    rw [ite_eq_right hm,hu.shiftNu_mul hw h M X p m hpu hp,e396_count_erase_of_not_dvd U X p m hm,
      ← hu.nu_apply hw h M X m]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hT p hpu _)
  rw [ite_eq_right hd,ite_eq_right hd,mul_zero]
end

                    
section
open Filter Topology Finset

variable {w : E396Window} {B L : ℕ → ℕ} {U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.pick_limit (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (T : ℕ → ℕ → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n : ℤ, |T p X n| ≤ C) :
    Tendsto (fun X => w.avg X (e396_pick U T X) - w.avg X (e396_mark U T X))
      w.base (𝓝 0) := by
  have ht := (hu.sample_change hw h T hC hT hsize hM).neg
  rw [neg_zero] at ht
  refine ht.congr (fun X => ?_)
  rw [neg_sub]
  have he : e396_pick U T X = ∑ p ∈ U X, (p:ℝ)⁻¹ • T p X := by
    funext n
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.mark_lower (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (M : ℕ) (T : ℕ → ℕ → ℤ → ℝ)
    (hT : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n, 0 ≤ T p X n ∧ T p X n ≤ 1) {a b : ℝ}
    (ha : Tendsto (fun X => w.avg X ((hu.nu hw h M).val X * e396_pick U T X)) w.base (𝓝 a))
    (hb : Tendsto (fun X => w.avg X ((hu.shiftNu hw h 1 M).val X * e396_mark U T X))
      w.base (𝓝 b)) : a ≤ b := by
  let v := hu.nu hw h M
  let A := hu.array hw h
  have hv : (0 : ℕ → ℤ → ℝ) ≤ v.val := hu.nu_nonneg hw h M
  let F : ℝ → ℝ := fun δ => b + w.E A * (δ * w.E (v^2)) + δ * w.E A
  have hf : ContinuousAt F 0 := by unfold F; fun_prop
  rw [show b = F 0 by simp [F]]
  apply ge_of_tendsto (hf.continuousWithinAt (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  let T' := e396_markCut T v.val δ
  have hh : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n : ℤ, |T' p X n| ≤ δ⁻¹ := by
    filter_upwards [hT] with X ht
    intro p hp n
    unfold T' e396_markCut
    split
    · simp [hd.le]
    have hu := ht p hp n
    have hm : 0 ≤ min δ⁻¹ (v.val X n) := le_min (by positivity) (hv X n)
    rw [abs_of_nonneg (mul_nonneg hm hu.1)]
    exact (mul_le_of_le_one_right hm hu.2).trans (min_le_left _ _)
  have he := hu.pick_limit hw h hsize hM T' (by positivity) hh
  have hl := (((he.add hb).add ((hu.mass_tendsto hw h).mul
    ((w.limit (v^2)).const_mul δ))).add ((w.limit A).const_mul δ))
  rw [zero_add] at hl
  obtain ⟨N,hN⟩ := exists_nat_gt (δ⁻¹ / δ)
  refine le_of_tendsto_of_tendsto ha hl ?_
  filter_upwards [hu.grow N,hu.prime,hT] with X hg hp ht
  have hg' : ∀ p ∈ U X, (p:ℝ)⁻¹ * δ⁻¹ ≤ δ := by
    intro p hpu
    have hh := hN.trans (show (N:ℝ) < p by exact_mod_cast hg _ hpu)
    rw [inv_mul_le_iff₀ (by exact_mod_cast (hp p hpu).pos)]
    exact ((div_lt_iff₀ hd).mp hh).le
  have hu' : v.val X * e396_pick U T X ≤
      e396_pick U T' X - e396_mark U T' X +
        ((hu.shiftNu hw h 1 M).val X * e396_mark U T X) +
        e396_pmass U X • (δ • (v^2).val X) + δ • A.val X := by
    intro n
    have hu1 := e396_pick_cut U T v.val hd X n (hv X n) (fun p h => ht _ h n) hg'
    have hu2 := hu.mark_cut hw h M T δ X n hp (fun p h n => (ht _ h n).1)
    change v.val X n * e396_pick U T X n ≤
      e396_pick U T' X n - e396_mark U T' X n +
        (hu.shiftNu hw h 1 M).val X n * e396_mark U T X n +
        e396_pmass U X * (δ * v.val X n^2) + δ * (e396_pcount U X n:ℝ)
    exact hu1.trans (add_le_add (add_le_add
      (by linarith only [show e396_mark U T' X n ≤
        (hu.shiftNu hw h 1 M).val X n * e396_mark U T X n from hu2]) le_rfl) le_rfl)
  have he' := w.mono X hu'
  rw [map_add,map_add,map_add,map_sub,map_smul,map_smul,map_smul] at he'
  exact he'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.mark_exact (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h))
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (M : ℕ) (T : ℕ → ℕ → ℤ → ℝ)
    (hT : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n, 0 ≤ T p X n ∧ T p X n ≤ 1) {a b : ℝ}
    (ha : Tendsto (fun X => w.avg X ((hu.nu hw h M).val X * e396_pick U T X)) w.base (𝓝 a))
    (hb : Tendsto (fun X => w.avg X ((hu.shiftNu hw h 1 M).val X * e396_mark U T X))
      w.base (𝓝 b)) : a = b := by
  refine le_antisymm (hu.mark_lower hw h hsize hM M T hT ha hb) ?_
  let T' := fun p X n => 1 - T p X n
  let m := w.E (hu.array hw h)
  let v := hu.nu hw h M
  let D := hu.shiftNu hw h 1 M
  have ht : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n, 0 ≤ T' p X n ∧ T' p X n ≤ 1 := by
    filter_upwards [hT] with X ht
    exact fun p hp n => ⟨sub_nonneg.mpr (ht p hp n).2,sub_le_self _ (ht p hp n).1⟩
  have ha' : Tendsto (fun X => w.avg X (v.val X * e396_pick U T' X)) w.base (𝓝 (m-a)) := by
    have hu' := ((hu.mass_tendsto hw h).mul (w.limit v)).sub ha
    rw [show w.E v = 1 from hu.E_nu hw h hU M,mul_one] at hu'
    refine hu'.congr (fun X => ?_)
    rw [← smul_eq_mul,←map_smul,←map_sub]
    congr 1
    funext n
    simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,e396_pick,T',mul_sub,
      sum_sub_distrib,mul_one,e396_pmass]
    rw [mul_comm (v.val X n) (∑ p ∈ U X, (p:ℝ)⁻¹)]
  have hb' : Tendsto (fun X => w.avg X (D.val X * e396_mark U T' X)) w.base (𝓝 (m-b)) := by
    have hu' := (w.limit (D * hu.array hw h)).sub hb
    rw [show w.E (D * hu.array hw h) = m by
      unfold D m
      rw [hu.shiftNu_step hw h hU,map_smul,hu.E_nu hw h hU,smul_eq_mul,mul_one]] at hu'
    refine hu'.congr (fun X => ?_)
    rw [← map_sub]
    congr 1
    funext n
    change D.val X n * (e396_pcount U X n:ℝ) - D.val X n * e396_mark U T X n =
      D.val X n * e396_mark U T' X n
    rw [← mul_sub,e396_count_as_sum,e396_mark,e396_mark,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro p _
    split <;> simp [T']
  linarith only [hu.mark_lower hw h hsize hM M T' ht ha' hb']
end

                    
section
open Filter Topology Finset

variable {w : E396Window} {B L : ℕ → ℕ} {U A : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_shiftNu_sample (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (ha : w.PrimeBand A)
    (hA : 0 < w.E (ha.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (M : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) :
    w.E (hu.shiftNu hw h 1 M * ha.sample hw h z hz) = w.E (hu.nu hw h M * z) := by
  let T := fun p X n => if p ∈ A X then z.val X n else 0
  let v := hu.nu hw h M
  let D := hu.shiftNu hw h 1 M
  have ht : ∀ᶠ X in w.base, ∀ p ∈ U X, ∀ n, 0 ≤ T p X n ∧ T p X n ≤ 1 := by
    filter_upwards with X p _ n
    unfold T
    split
    · exact ⟨(show (0 : ℕ → ℤ → ℝ) ≤ z.val from hz.1) X n,
        (show z.val ≤ (1 : ℕ → ℤ → ℝ) from hz.2) X n⟩
    exact ⟨le_rfl,zero_le_one⟩
  have hf : ∀ᶠ X in w.base, (U X).filter (fun p => p ∈ A X) = A X := by
    filter_upwards [hsub] with X hX
    ext p
    rw [mem_filter,and_iff_right_of_imp (fun hp => hX hp)]
  have he : Tendsto (fun X => w.avg X (v.val X * e396_pick U T X))
      w.base (𝓝 (w.E (ha.array hw h) * w.E (v*z))) := by
    refine ((ha.mass_tendsto hw h).mul (w.limit (v*z))).congr' ?_
    filter_upwards [hf] with X hx
    rw [← smul_eq_mul,←map_smul]
    congr 1
    funext n
    change e396_pmass A X * (v.val X n * z.val X n) = v.val X n * e396_pick U T X n
    simp only [e396_pick,T,mul_ite,mul_zero,← sum_filter,hx,← sum_mul]
    rw [mul_left_comm,e396_pmass]
  have hb : Tendsto (fun X => w.avg X (D.val X * e396_mark U T X))
      w.base (𝓝 (w.E (D * ha.sampleRaw hw h z hz))) := by
    refine (w.limit _).congr' ?_
    filter_upwards [hf] with X hx
    congr 1
    funext n
    change D.val X n * e396_sampleRaw A z.val X n = D.val X n * e396_mark U T X n
    congr 1
    unfold e396_mark e396_sampleRaw
    conv_lhs => lhs; rw [← hx]
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro p _
    unfold T
    split_ifs <;> rfl
  have hh := hu.mark_exact hw h hU hsize hM M T ht he hb
  rw [PrimeBand.sample,mul_smul_comm,map_smul,smul_eq_mul,← hh,inv_mul_cancel_left₀ hA.ne']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_Y_shiftNu_sample (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (ha : w.PrimeBand A)
    (hA : 0 < w.E (ha.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (u M : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) :
    w.E (w.Y u * hu.shiftNu hw h 1 M * ha.sample hw h z hz) =
      w.E (w.Y u * hu.nu hw h M * z) := by
  have hyz : 0 ≤ w.Y u * z ∧ w.Y u * z ≤ 1 :=
    ⟨mul_nonneg (w.Y_unit u).1 hz.1,(mul_le_mul (w.Y_unit u).2 hz.2 hz.1 zero_le_one).trans
      (one_mul _).le⟩
  rw [mul_comm _ (hu.nu hw h M),mul_assoc (hu.nu hw h M),
    ← hu.E_shiftNu_sample hw h hU ha hA hsub hsize hM M (w.Y u * z) hyz]
  refine tendsto_nhds_unique ((hw.limit _).congr' ?_) (hw.limit _)
  filter_upwards [ha.prime,ha.small u] with X hpX hsX
  unfold lowDigitRAvg
  refine sum_congr rfl fun n _ => ?_
  simp only [Subalgebra.coe_mul,Pi.mul_apply,ha.sample_apply]
  rw [mul_comm ((w.Y u).val X n) _,mul_assoc,mul_left_comm ((w.Y u).val X n),mul_sum]
  congr 3
  refine sum_congr rfl fun p hP => ?_
  by_cases hd : (p:ℤ) ∣ (n:ℤ)
  · rw [ite_eq_left hd,ite_eq_left hd,w.Y_dvd (hpX p hP) (hsX p hP) hd]
  · rw [ite_eq_right hd,ite_eq_right hd,mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_one (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) :
    hu.sample hw h 1 ⟨zero_le_one,le_rfl⟩ = (w.E (hu.array hw h))⁻¹ • hu.array hw h := by
  apply Subtype.ext
  funext X n
  rw [hu.sample_apply]
  change _ = (w.E (hu.array hw h))⁻¹ * (e396_pcount U X n:ℝ)
  rw [e396_count_as_sum]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_Y_nu (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h))
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (u M : ℕ) :
    w.E (w.Y u * hu.nu hw h M) = w.E (w.Y u) := by
  induction M with
  | zero => rw [hu.nu_zero,mul_one]
  | succ M ih =>
    have hh := hu.E_Y_shiftNu_sample hw h hU hu hU (Eventually.of_forall (fun _ => Subset.rfl))
      hsize hM u M 1 ⟨zero_le_one,le_rfl⟩
    rw [mul_one,ih,hu.sample_one,mul_assoc,mul_smul_comm,hu.shiftNu_step hw h hU,
      inv_smul_smul₀ hU.ne'] at hh
    exact hh
end

                
section
open Filter Topology Finset

variable {w : E396Window} {B L K : ℕ → ℕ} {A U : ℕ → Finset ℕ}

                                                                     
                                                                    
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.marked_test (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (ha : w.PrimeBand A)
    (hA : 0 < w.E (ha.array hw h)) (hsub : ∀ᶠ X in w.base, A X ⊆ U X)
    (hsizeU : Tendsto (fun X => Real.log ((K X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hK : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ K X)
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hL : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ L X)
    (M : ℕ) (hM : 2 ≤ M) (d : ℕ) [NeZero d] [Nontrivial (Fin d)]
    (R T : (ℕ → ℕ) → Prop)
    (hR : ∀ r, R r → Tendsto (fun X => r X / L X) w.base atTop)
    (hT : ∀ t, T t → Tendsto (fun X => t X / L X) w.base atTop)
    (u : ℕ) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hzT : z ∈ w.tests d T)
    (b : w.A) (hb : b ∈ w.tests d R)
    (hproj : ∀ x ∈ w.tests d R, w.E ((ha.sample hw h z hz - b)*x) = 0)
    (hoff : w.E (ha.off hw h z hz) = w.E (b^2)) :
    |w.E (w.Y u * hu.nu hw h (M-1) * z) - w.E (w.Y u * hu.nu hw h M * b)| ^ 2 ≤
      w.E (hu.array hw h) / (M * w.E (ha.array hw h)) := by
  let G (t : ℕ → ℕ) := R t ∨ T t
  have hG : ∀ t, G t → Tendsto (fun X => t X / L X) w.base atTop :=
    fun t ht => ht.elim (hR t) (hT t)
  have hzG : z ∈ w.tests d G := w.tests_mono le_rfl (fun _ => Or.inr) hzT
  have hbG : b ∈ w.tests d G := w.tests_mono le_rfl (fun _ => Or.inl) hb
  have ht : ∀ r, R r → Tendsto r w.base atTop :=
    fun r hr => tendsto_atTop_mono (fun X => Nat.div_le_self (r X) (L X)) (hR r hr)
  refine hu.marked_bound hw h hU ha hA hsub hsize hL M hM d R ht u z hz b hb hproj hoff ?_
    (ha.shiftNu_sample hw h hu hU hsub hsize hL d G hG (M-1) z hz hzG b hbG)
    (ha.shiftNu_off hw h hu hU hsub hsize hL d G hG (M-2) z hz hzG)
    (hu.E_Y_shiftNu_sample hw h hU ha hA hsub hsizeU hK u (M-1) z hz)
  simpa only [mul_one] using ha.shiftNu_sample hw h hu hU hsub hsize hL d G hG (M-1)
    (z^2) (w.unit_sq z hz) ((w.tests d G).pow_mem hzG 2) 1 (w.tests d G).one_mem
end

                  
section
open Filter Topology Finset

section

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)

                                                                            
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.stationary_nu
    (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (u : ℕ) (H : ℕ → ℕ → ℕ)
    (hdiv : ∀ i, Tendsto (fun X => H i X / M X) w.base atTop)
    (nest : ∀ i, w.tests d (fun S => S = H (i+1)) ≤ w.tests d (fun S => S = H i))
    (hoff : ∀ i z, ∀ hz : w.isEstimator (w.tests d (fun S => S = H i)) z,
      ∀ b, w.isEstimator (w.tests d (fun S => S = H (i+1))) b →
        (∀ a ∈ w.tests d (fun S => S = H (i+1)), w.E ((hp.sample hw h z hz.2 - b)*a) = 0) →
          w.E (hp.off hw h z hz.2) = w.E (b^2)) :
    ∃ G, ∃ hG : w.isEstimator (w.tests d (fun S => S = H 0)) G,
      (∀ z ∈ w.tests d (fun S => S = H 0), Tendsto
        (fun n => w.E (w.Y u * w.nuAvg (hp.nu hw h) n * z)) w.base (𝓝 (w.E (G*z)))) ∧
      (∀ i, G ∈ w.tests d (fun S => S = H i)) ∧
        w.E (G * hp.sample hw h G hG.2) = w.E (G^2) := by
  let R (i : ℕ) (S : ℕ → ℕ) := S = H i
  have hr (i : ℕ) (S : ℕ → ℕ) (hS : R i S) : Tendsto (fun X => S X / M X) w.base atTop := by
    rw [show S = H i from hS]
    exact hdiv i
  have ht (S : ℕ → ℕ) (hS : R 0 S) : Tendsto S w.base atTop :=
    tendsto_atTop_mono (fun X => Nat.div_le_self _ _) (hr 0 S hS)
  have ho (m : ℕ) := hp.nu_orth hw h hL m d (R 0) ht
  have h1 := ho 1
  rw [E396Window.PrimeBand.nu,pow_one,hp.fall_one] at h1
  refine E396Window.stationary_weak (fun i => w.tests d (R i))
    (fun i => w.test_closed _ (w.duals_bdd d (R i))) (fun _ _ hz => hz.1) nest
    (w.Y u) (w.Y_unit u) (hp.nu hw h) (hp.nu_nonneg hw h) ho hp hw h hL hsize hM h1 ?_
  intro i z hz b hb hproj m hm
  have hs : ∀ᶠ X in w.base, P X ⊆ P X := Eventually.of_forall fun _ => Subset.rfl
  have hu := hp.marked_test hw h hL hp hL hs hsize hM hsize hM m hm d
    (R (i+1)) (R i) (hr (i+1)) (hr i) u z hz.2 hz.1 b hb.1 hproj (hoff i z hz b hb hproj)
  exact hu.trans_eq (by field_simp)

end
end

               
section
open Filter Topology Finset

                                                                         
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.affineNull (w : E396Window) (d : ℕ) (stable orth : w.A → Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ι → w.A) (a : ι → ℕ) (b : ι → ℤ),
    Fintype.card ι ≤ d → (∀ i, 0 < a i) → (∀ i, b i ≠ 0) →
    (∀ i j, b i * (a j:ℤ) = b j * (a i:ℤ) → i = j) →
    (∀ i X n, |(g i).val X n| ≤ 1) → (∀ i, stable (g i)) → (∃ i, orth (g i)) →
      Tendsto (fun X => w.avg X (fun n => ∏ i, (g i).val X ((a i:ℤ) * n + b i)))
        w.base (𝓝 0)
end

                  
section
open Finset Filter Topology

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthSingleton (a b c d : ℕ) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
    (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthNullAlong (l : Filter ℕ) (A B : ℕ → ℕ) (p₀ : ℕ) (V : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d : ℕ, (a.Prime ∧ p₀ < a) → (b.Prime ∧ p₀ < b) →
    (c.Prime ∧ p₀ < c) → (d.Prime ∧ p₀ < d) → fourthSingleton a b c d →
    Tendsto (fun X => lowDigitRAvg (A X) (B X)
      (fun n => V a X n * V b X n * (V c X n * V d X n))) l (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthBoundAlong (l : Filter ℕ) (A B : ℕ → ℕ) (p₀ : ℕ) (V : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p₀ < p →
    ∀ᶠ X in l, ∀ n ∈ Ico (A X) (B X), |V p X n| ≤ 1

                                                                        
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthPhaseFormAlong (l : Filter ℕ) (A B : ℕ → ℕ) (p₀ m : ℕ) (V : ℕ → ℕ → ℕ → ℝ)
    (z : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p₀ < p) →
    ∀ᶠ X in l, ∀ n ∈ Ico (A X) (B X), 0 < n →
      ∃ t : Finset ℕ, ∃ w : ℕ → ℂ, t.card ≤ m ∧ (∀ j ∈ t, ‖w j‖ ≤ 1) ∧
        ∀ p ∈ S, z p X n = (∑ j ∈ t, w j ^ p) * (V p X n : ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthPairs (S : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun ij => ij.1 + ij.2 = d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourthCoeff (S : Finset ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ ij ∈ fourthPairs S d, u ij.1 * u ij.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourthEnergy (C : ℕ) (S : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  (4 * C : ℝ) * ∑ d ∈ range (4*C), (fourthCoeff S u d)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthPairs_card {C : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p < 2 * C) (d : ℕ) :
    (fourthPairs S d).card ≤ 2 * C := by
  rw [← card_range (2 * C)]
  apply card_le_card_of_injOn Prod.fst
  · intro ij hij
    exact mem_range.mpr (hS ij.1 (mem_product.mp (mem_filter.mp hij).1).1)
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have hu := (mem_filter.mp hij).2
    have hv := (mem_filter.mp hkl).2
    simp only [Prod.mk.injEq] at *
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_square {C : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p < 2 * C)
    (u : ℕ → ℝ) (z : ℂ) :
    (∑ p ∈ S, z ^ p * (u p : ℂ)) ^ 2 =
      ∑ d ∈ range (4*C), z ^ d * (fourthCoeff S u d : ℂ) := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  simp only [fourthCoeff, fourthPairs, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hd : i+j ∈ range (4*C) := mem_range.mpr (by have := hS i hi; have := hS j hj; omega)
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hd, pow_add]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_uniform {C : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p < 2 * C)
    (u : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ p ∈ S, z ^ p * (u p : ℂ)‖ ^ 4 ≤ fourthEnergy C S u := by
  have h : ‖(∑ p ∈ S, z ^ p * (u p : ℂ)) ^ 2‖ ≤
      ∑ d ∈ range (4*C), |fourthCoeff S u d| := by
    rw [fourth_square S hS u z]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  rw [norm_pow] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (4*C)) (fun _ => (1:ℝ))
    (fun d => |fourthCoeff S u d|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_range,
    Nat.cast_mul, Nat.cast_ofNat, mul_one, sq_abs] at hcs
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans hcs


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_singleton_of_ne (i j : ℕ × ℕ) (he : i.1 + i.2 = j.1 + j.2)
    (hu : i ≠ j) (hv : i.swap ≠ j) :
    fourthSingleton i.1 i.2 j.1 j.2 := by
  have h₁ : ¬ (i.1 = j.1 ∧ i.2 = j.2) := fun h => hu (Prod.ext h.1 h.2)
  have h₂ : ¬ (i.2 = j.1 ∧ i.1 = j.2) := fun h => hv (Prod.ext h.1 h.2)
  unfold fourthSingleton
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_ravg_sum {ι : Type*} (A B : ℕ) (s : Finset ι) (V : ι → ℕ → ℝ) :
    lowDigitRAvg A B (fun n => ∑ i ∈ s, V i n) = ∑ i ∈ s, lowDigitRAvg A B (V i) := by
  simp only [lowDigitRAvg, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_ravg_mul (A B : ℕ) (c : ℝ) (V : ℕ → ℝ) :
    lowDigitRAvg A B (fun n => c * V n) = c * lowDigitRAvg A B V := by
  simp only [lowDigitRAvg, Finset.mul_sum, mul_left_comm c]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_ravg_mono {A B : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ico A B, f n ≤ g n) :
    lowDigitRAvg A B f ≤ lowDigitRAvg A B g :=
  Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn)
    (lowDigitWeightAB_nonneg A B n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_ravg_sq {A B : ℕ} (h : 0 < lowDigitHarm A B) (g : ℕ → ℝ) :
    (lowDigitRAvg A B g)^2 ≤ lowDigitRAvg A B (fun n => (g n)^2) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq (Ico A B)
    (fun n => Real.sqrt (lowDigitWeightAB A B n))
    (fun n => Real.sqrt (lowDigitWeightAB A B n) * g n)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (lowDigitWeightAB_nonneg _ _ _),
    lowDigitWeightAB_sum h, one_mul] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourthU (C : ℕ) (V : ℕ → ℕ → ℕ → ℝ) (X n p : ℕ) : ℝ :=
  ((C:ℝ)/p) * V p X n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourthR (A B : ℕ → ℕ) (C : ℕ) (V : ℕ → ℕ → ℕ → ℝ)
    (X : ℕ) (i j : ℕ × ℕ) : ℝ :=
  lowDigitRAvg (A X) (B X) fun n =>
    fourthU C V X n i.1 * fourthU C V X n i.2 *
      (fourthU C V X n j.1 * fourthU C V X n j.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthR_null {l : Filter ℕ} {A B : ℕ → ℕ} {C p₀ : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    (hV : fourthNullAlong l A B p₀ V) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p)
    (d : ℕ) (i : ℕ × ℕ) (hi : i ∈ fourthPairs S d) (j : ℕ × ℕ) (hj : j ∈ fourthPairs S d)
    (hu : i ≠ j) (hv : i.swap ≠ j) :
    Tendsto (fun X => fourthR A B C V X i j) l (𝓝 0) := by
  obtain ⟨hi',hie⟩ := mem_filter.mp hi
  obtain ⟨hj',hje⟩ := mem_filter.mp hj
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi'
  obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj'
  have ht := hV _ _ _ _ (hS _ hi₁) (hS _ hi₂) (hS _ hj₁) (hS _ hj₂)
    (fourth_singleton_of_ne i j (hie.trans hje.symm) hu hv)
  let r := fun p : ℕ => (C:ℝ) / p
  let c := r i.1 * r i.2 * (r j.1 * r j.2)
  have he : (fun X => fourthR A B C V X i j) = fun X =>
      c * lowDigitRAvg (A X) (B X) (fun n =>
        V i.1 X n * V i.2 X n * (V j.1 X n * V j.2 X n)) := by
    funext X
    rw [← fourth_ravg_mul]
    unfold fourthR
    congr 1
    funext n
    dsimp [fourthU, c, r]
    ring
  rw [he]
  simpa only [mul_zero] using ht.const_mul c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_mul_one {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthR_le {l : Filter ℕ} {A B : ℕ → ℕ} {C p₀ : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p) (hC : ∀ p ∈ S, C ≤ p) (d : ℕ) :
    ∀ᶠ X in l, ∀ i ∈ fourthPairs S d, ∀ j ∈ fourthPairs S d, fourthR A B C V X i j ≤ 1 := by
  have he := (Finset.eventually_all S).mpr fun p hp => hV p (hS p hp).1 (hS p hp).2
  filter_upwards [hl₀ hL.pos,he] with X hX hu
  intro i hi j hj
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp (mem_filter.mp hi).1
  obtain ⟨hj₁,hj₂⟩ := mem_product.mp (mem_filter.mp hj).1
  unfold fourthR
  refine le_trans (fourth_ravg_mono (g:=fun _ => 1) ?_) ?_
  · intro n hn
    have h : ∀ p ∈ S, |fourthU C V X n p| ≤ 1 := by
      intro p hp
      dsimp [fourthU]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (C:ℝ) / p)]
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hS p hp).1.pos
      exact fourth_mul_one ((div_le_one hp0).mpr (by exact_mod_cast hC p hp))
        (abs_nonneg _) (hu p hp n hn)
    refine (le_abs_self _).trans ?_
    simp only [abs_mul]
    exact fourth_mul_one (fourth_mul_one (h _ hi₁) (abs_nonneg _) (h _ hi₂))
      (by positivity) (fourth_mul_one (h _ hj₁) (abs_nonneg _) (h _ hj₂))
  · simp only [lowDigitRAvg,mul_one,lowDigitWeightAB_sum hX,le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_coeff_sq {l : Filter ℕ} {A B : ℕ → ℕ} {C p₀ : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V) (hn : fourthNullAlong l A B p₀ V)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p) (hC : ∀ p ∈ S, C ≤ p) (d : ℕ) :
    ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
      (fun n => (fourthCoeff S (fourthU C V X n) d)^2) ≤ 2 * (fourthPairs S d).card + 1 := by
  let P := fourthPairs S d
  let T (X : ℕ) (i j : ℕ × ℕ) :=
    if i = j ∨ i.swap = j then 0 else fourthR A B C V X i j
  have ht : Tendsto (fun X => ∑ i ∈ P, ∑ j ∈ P, T X i j) l (𝓝 0) := by
    have hu : ∀ i ∈ P, Tendsto (fun X => ∑ j ∈ P, T X i j) l (𝓝 0) := by
      intro i hi
      have hh : ∀ j ∈ P, Tendsto (fun X => T X i j) l (𝓝 0) := by
        intro j hj
        by_cases hij : i = j ∨ i.swap = j
        · simp only [T,ite_eq_left hij]
          exact tendsto_const_nhds
        · simp only [T,ite_eq_right hij]
          exact fourthR_null hn S hS d i hi j hj (fun h => hij (.inl h)) (fun h => hij (.inr h))
      simpa using (tendsto_finsetSum (a:=fun _ => (0:ℝ)) P hh)
    simpa using (tendsto_finsetSum (a:=fun _ => (0:ℝ)) P hu)
  filter_upwards [fourthR_le hl₀ hL hV S hS hC d, ht.eventually (gt_mem_nhds zero_lt_one)]
    with X hXd hXt
  have he : lowDigitRAvg (A X) (B X) (fun n => (fourthCoeff S (fourthU C V X n) d)^2) =
      ∑ i ∈ P, ∑ j ∈ P, fourthR A B C V X i j := by
    simp_rw [fourthCoeff, sq, Finset.sum_mul_sum, fourth_ravg_sum]
    rfl
  rw [he]
  refine le_trans ?_ (add_le_add (le_refl _) (le_of_lt hXt))
  have he₂ : (2:ℝ) * (fourthPairs S d).card = ∑ _i ∈ P, (2:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [he₂, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  trans ∑ j ∈ P, (((if i = j then 1 else 0) + (if i.swap = j then 1 else 0)) + T X i j)
  · apply Finset.sum_le_sum
    intro j hj
    have h := hXd i hi j hj
    dsimp [T]
    split_ifs <;> first | linarith | tauto
  · rw [sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left hi]
    split_ifs <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_energy_bound {l : Filter ℕ} {A B : ℕ → ℕ} {C p₀ : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V) (hn : fourthNullAlong l A B p₀ V)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p)
    (hC : ∀ p ∈ S, C ≤ p) (hT : ∀ p ∈ S, p < 2 * C) (hc : 0 < C) :
    ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
      (fun n => fourthEnergy C S (fourthU C V X n)) ≤ 80 * (C : ℝ)^3 := by
  filter_upwards [(Finset.eventually_all (range (4*C))).mpr
    (fun d _ => fourth_coeff_sq hl₀ hL hV hn S hS hC d)] with X hX
  simp_rw [fourthEnergy, fourth_ravg_mul, fourth_ravg_sum]
  have hb : ∀ d ∈ range (4*C), lowDigitRAvg (A X) (B X)
      (fun n => (fourthCoeff S (fourthU C V X n) d)^2) ≤ 5 * C := by
    intro d hd
    refine (hX d hd).trans ?_
    have ht : (↑(fourthPairs S d).card : ℝ) ≤ 2 * C := by
      exact_mod_cast fourthPairs_card S hT d
    have : 1 ≤ (C:ℝ) := by exact_mod_cast hc
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity : 0 ≤ 4 * (C : ℝ))).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range]
  push_cast
  exact le_of_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_phase_bound {C m : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p < 2 * C)
    (u : ℕ → ℝ) (t : Finset ℕ) (w : ℕ → ℂ) (ht : t.card ≤ m)
    (hw : ∀ j ∈ t, ‖w j‖ ≤ 1) :
    ‖∑ j ∈ t, ∑ p ∈ S, w j ^ p * (u p : ℂ)‖ ^ 4 ≤ (m : ℝ)^4 * fourthEnergy C S u := by
  rcases t.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, norm_zero, zero_pow (by decide : 4 ≠ 0)]
    unfold fourthEnergy
    positivity
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image t
    (fun j => ‖∑ p ∈ S, w j ^ p * (u p : ℂ)‖) h
  have hb : ‖∑ j ∈ t, ∑ p ∈ S, w j ^ p * (u p : ℂ)‖ ≤
      (m : ℝ) * ‖∑ p ∈ S, w i ^ p * (u p : ℂ)‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hmax).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (fourth_uniform S hS u (hw i hi)) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_phase_scaled {C m X n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p < 2 * C)
    (V : ℕ → ℕ → ℕ → ℝ) (z : ℕ → ℕ → ℕ → ℂ)
    (hph : ∃ t : Finset ℕ, ∃ w : ℕ → ℂ, t.card ≤ m ∧ (∀ j ∈ t, ‖w j‖ ≤ 1) ∧
        ∀ p ∈ S, z p X n = (∑ j ∈ t, w j ^ p) * (V p X n : ℂ)) :
    ((C:ℝ) * ‖∑ p ∈ S, (p:ℂ)⁻¹ * z p X n‖)^4 ≤
      (m:ℝ)^4 * fourthEnergy C S (fourthU C V X n) := by
  obtain ⟨t,w,ht,hw,he⟩ := hph
  have hsum : (C:ℂ) * ∑ p ∈ S, (p:ℂ)⁻¹ * z p X n =
      ∑ j ∈ t, ∑ p ∈ S, w j ^ p * (fourthU C V X n p : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [he p hp, ← Finset.sum_mul]
    simp only [fourthU,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
    ring
  simpa only [← hsum,norm_mul,Complex.norm_natCast] using
    fourth_phase_bound S hS (fourthU C V X n) t w ht hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_ravg_power {A B : ℕ} (h : 0 < lowDigitHarm A B) (g : ℕ → ℝ) :
    (lowDigitRAvg A B g)^4 ≤ lowDigitRAvg A B (fun n => (g n)^4) := by
  simp only [show (4 : ℕ) = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (fourth_ravg_sq h g) 2).trans
    (fourth_ravg_sq h (fun n => (g n)^2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_band_moment {l : Filter ℕ} {A B : ℕ → ℕ} {C p₀ m : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    {z : ℕ → ℕ → ℕ → ℂ} (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V)
    (hn : fourthNullAlong l A B p₀ V) (hp : fourthPhaseFormAlong l A B p₀ m V z)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p)
    (hC : ∀ p ∈ S, C ≤ p) (hT : ∀ p ∈ S, p < 2*C) (hc : 0 < C) :
    ∀ᶠ X in l, ((C:ℝ) * lowDigitRAvg (A X) (B X)
      (fun n => ‖∑ p ∈ S, (p:ℂ)⁻¹ * z p X n‖))^4 ≤ (m:ℝ)^4 * (80 * (C:ℝ)^3) := by
  filter_upwards [hl₀ hL.pos,hp S hS,fourth_energy_bound hl₀ hL hV hn S hS hC hT hc] with X hX hu he
  rw [← fourth_ravg_mul]
  refine (fourth_ravg_power hX _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← fourth_ravg_mul]
  apply Finset.sum_le_sum
  intro n hn'
  by_cases hn0 : n = 0
  · simp [hn0, lowDigitWeightAB]
  exact mul_le_mul_of_nonneg_left (fourth_phase_scaled S hT V z (hu n hn' (Nat.pos_of_ne_zero hn0)))
    (lowDigitWeightAB_nonneg _ _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_moment_root (k m : ℕ) {x : ℝ}
    (h : (((2^k:ℕ):ℝ)*x)^4 ≤ (m:ℝ)^4 * (80 * ((2^k:ℕ):ℝ)^3)) :
    x ≤ 4 * (m:ℝ) * (9/10)^k := by
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  refine h.trans ?_
  have h₁ : (1:ℝ) ≤ (2 * (9/10:ℝ)^4)^k := one_le_pow₀ (by norm_num)
  rw [mul_pow, ← pow_mul, mul_comm 4 k, pow_mul] at h₁
  calc
    _ ≤ (m:ℝ)^4 * (256 * ((2:ℝ)^k)^3) := by gcongr; norm_num
    _ ≤ (m:ℝ)^4 * (256 * ((2:ℝ)^k)^3) * ((2:ℝ)^k * ((9/10:ℝ)^k)^4) :=
      le_mul_of_one_le_right (by positivity) h₁
    _ = _ := by ring

                                                                         
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_dyadic {l : Filter ℕ} {A B : ℕ → ℕ} {p₀ m : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    {z : ℕ → ℕ → ℕ → ℂ} (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V)
    (hn : fourthNullAlong l A B p₀ V) (hp : fourthPhaseFormAlong l A B p₀ m V z)
    (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p)
    (hC : ∀ p ∈ S, 2^k ≤ p) (hT : ∀ p ∈ S, p < 2^(k+1)) :
    ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
      (fun n => ‖∑ p ∈ S, (p:ℂ)⁻¹ * z p X n‖) ≤ 4 * (m:ℝ) * (9/10)^k := by
  simp only [pow_succ'] at hT
  filter_upwards [fourth_band_moment hl₀ hL hV hn hp S hS hC hT (by positivity)] with X ht
  exact fourth_moment_root k m ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_sum_cutoff {l : Filter ℕ} {A B : ℕ → ℕ} {p₀ m : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    {z : ℕ → ℕ → ℕ → ℂ} (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V)
    (hn : fourthNullAlong l A B p₀ V) (hp : fourthPhaseFormAlong l A B p₀ m V z)
    (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p₀ < p) (hT : ∀ p ∈ S, p < 2^k) :
    ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
      (fun n => ‖∑ p ∈ S, (p:ℂ)⁻¹ * z p X n‖) ≤ 40 * (m:ℝ) * (1-(9/10)^k) := by
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (Nat.not_lt_of_ge (hS p hp).1.pos) (hT p hp)
    simp [he, lowDigitRAvg]
  | succ k ih =>
    let f : ℕ → Prop := fun p => p < 2^k
    have hl := ih (S.filter f) (fun p h => hS p (mem_filter.mp h).1)
      (fun p h => (mem_filter.mp h).2)
    have hu := fourth_dyadic hl₀ hL hV hn hp k (S.filter (fun p => ¬f p))
      (fun p h => hS p (mem_filter.mp h).1)
      (fun p h => le_of_not_gt (mem_filter.mp h).2) (fun p h => hT p (mem_filter.mp h).1)
    filter_upwards [hl,hu] with X hlX huX
    refine le_trans ?_ ((add_le_add hlX huX).trans (le_of_eq ?_))
    · simp only [lowDigitRAvg, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (lowDigitWeightAB_nonneg _ _ _)
      rw [← Finset.sum_filter_add_sum_filter_not S f]
      exact norm_add_le _ _
    · rw [pow_succ]
      ring

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_insertion_bound_along {l : Filter ℕ} {A B : ℕ → ℕ} {p₀ m : ℕ} {V : ℕ → ℕ → ℕ → ℝ}
    {z : ℕ → ℕ → ℕ → ℂ} (hl₀ : l ≤ atTop) (hL : lowDigitLong A B) (hV : fourthBoundAlong l A B p₀ V)
    (hn : fourthNullAlong l A B p₀ V) (hp : fourthPhaseFormAlong l A B p₀ m V z) :
    ∃ K : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p₀ < p) →
      ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
        (fun n => ‖∑ p ∈ S, (p:ℂ)⁻¹ * z p X n‖) ≤ K := by
  refine ⟨40 * m, fun S hS => ?_⟩
  let k := S.sup id
  have ht : ∀ p ∈ S, p < 2^k := by
    intro p hp
    have h : p ≤ k := le_sup (f:=id) hp
    exact h.trans_lt Nat.lt_two_pow_self
  filter_upwards [fourth_sum_cutoff hl₀ hL hV hn hp k S hS ht] with X hX
  exact hX.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
end

                     
section
open Filter Topology Finset

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourthMult (a b c d p : ℕ) : ℕ :=
  (if p = a then 1 else 0) + (if p = b then 1 else 0) +
    ((if p = c then 1 else 0) + (if p = d then 1 else 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthMult_one {a b c d : ℕ} (h : fourthSingleton a b c d) :
    ∃ p ∈ ({a,b,c,d} : Finset ℕ), fourthMult a b c d p = 1 := by
  rcases h with ⟨hb,hc,hd⟩ | ⟨ha,hc,hd⟩ | ⟨ha,hb,hd⟩ | ⟨ha,hb,hc⟩
  · exact ⟨a, by simp, by simp [fourthMult,hb,hc,hd]⟩
  · exact ⟨b, by simp, by simp [fourthMult,ha,hc,hd]⟩
  · exact ⟨c, by simp, by simp [fourthMult,ha,hb,hd]⟩
  · exact ⟨d, by simp, by simp [fourthMult,ha,hb,hc]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthMult_le {a b c d p : ℕ} (hp : p ∈ ({a,b,c,d} : Finset ℕ)) :
    1 ≤ fourthMult a b c d p ∧ fourthMult a b c d p ≤ 4 := by
  simp only [mem_insert, mem_singleton] at hp
  unfold fourthMult
  split_ifs <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthMult_prod (a b c d : ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ ({a,b,c,d} : Finset ℕ), g p ^ fourthMult a b c d p =
      g a * g b * (g c * g d) := by
  have he (p q : ℕ) : g p ^ (if p = q then 1 else 0 : ℕ) = if p = q then g p else 1 := by
    split <;> simp
  simp only [fourthMult, pow_add, he, prod_mul_distrib, prod_ite_eq']
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourthMult_card (a b c d : ℕ) : ({a,b,c,d} : Finset ℕ).card ≤ 4 := by
  have ha := card_insert_le a ({b,c,d} : Finset ℕ)
  have hb := card_insert_le b ({c,d} : Finset ℕ)
  have hc := card_insert_le c ({d} : Finset ℕ)
  rw [card_singleton] at hc
  omega

                                                                    
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourth_prime_shift_eq {K j i i' p q : ℕ}
    (hj : j < K) (hi : i < K) (hi' : i ≠ j) (hp : p.Prime) (hq : q.Prime)
    (hK : K < p) (e : ((i:ℤ)-j) * q = ((i':ℤ)-j) * p) :
    p = q ∧ i = i' := by
  have hdiv : p ∣ ((i:ℤ)-j).natAbs * q := by
    have hu := congrArg Int.natAbs e
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at hu
    rw [hu]
    exact dvd_mul_left _ _
  have ep : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hdiv).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  subst q
  have he := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) e
  exact ⟨rfl,by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma E396Window.eval_pow (w : E396Window) (f : w.A) (r X : ℕ) (n : ℤ) :
    (f ^ r).val X n = f.val X n ^ r := map_pow (w.ev X n) f r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.nearby (w : E396Window) (I : Finset ℕ) (j : ℕ)
    (f : ℕ → w.A) (X n : ℕ) : ℝ :=
  ∏ i ∈ I, (f i).val X ((n:ℤ) + (i-j : ℤ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nearby_le {w : E396Window} {I : Finset ℕ} {j : ℕ} {f : ℕ → w.A}
    (hb : ∀ i ∈ I, ∀ X n, |(f i).val X n| ≤ 1) (X n : ℕ) :
    |w.nearby I j f X n| ≤ 1 := by
  unfold nearby
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => hb i hi X _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma E396Window.fourfold_product (w : E396Window) (I : Finset ℕ) (j : ℕ) (f : ℕ → w.A)
    (a b c d X n : ℕ) :
    (∏ x : ↥({a,b,c,d} : Finset ℕ) × ↥I,
      (f x.2 ^ fourthMult a b c d x.1).val X ((x.1.val:ℤ) * n + (x.2.val - j : ℤ))) =
    w.nearby I j f X (a*n) * w.nearby I j f X (b*n) *
      (w.nearby I j f X (c*n) * w.nearby I j f X (d*n)) := by
  rw [← fourthMult_prod a b c d (fun p => w.nearby I j f X (p*n)), Fintype.prod_prod_type]
  simp only [w.eval_pow, prod_pow, nearby, Nat.cast_mul]

  rw [← prod_coe_sort ({a,b,c,d} : Finset ℕ)]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [← prod_coe_sort I]

                                                                          
                                                                        
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.fourth {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    {d₀ : ℕ} {stable orth : w.A → Prop} (hl : w.affineNull d₀ stable orth)
    {K j : ℕ} (hj : j < K) {I : Finset ℕ} (hI : I ⊆ (range K).erase j) (hd₀ : 4 * I.card ≤ d₀)
    {f : ℕ → w.A} (hb : ∀ i ∈ I, ∀ X n, |(f i).val X n| ≤ 1)
    (hs : ∀ i ∈ I, ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (f i ^ r))
    (ho : ∃ i ∈ I, orth (f i)) :
    fourthNullAlong w.base id B K (fun p X n => w.nearby I j f X (p*n)) := by
  intro a b c d ha hb' hc hd hsingleton
  let P : Finset ℕ := {a,b,c,d}
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ K < p := by
    simp only [P,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  let ι := ↥P × ↥I
  let g (x : ι) := f x.2 ^ fourthMult a b c d x.1
  let A (x : ι) := x.1.val
  let C (x : ι) := (x.2.val:ℤ) - j
  have hcard : Fintype.card ι ≤ d₀ := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (fourthMult_card a b c d)).trans hd₀
  have hpos : ∀ x : ι, 0 < A x := fun x => (hP x.1 x.1.property).1.pos
  have hne : ∀ x : ι, C x ≠ 0 := by
    intro x
    have := (mem_erase.mp (hI x.2.property)).1
    unfold C
    omega
  have hinj : ∀ x y : ι, C x * (A y:ℤ) = C y * (A x:ℤ) → x = y := by
    intro x y he
    have xi := mem_erase.mp (hI x.2.property)
    obtain ⟨px,kx⟩ := hP x.1 x.1.property
    obtain ⟨ep,ei⟩ := fourth_prime_shift_eq hj (mem_range.mp xi.2) xi.1 px
      (hP y.1 y.1.property).1 kx (i':=y.2.val) he
    exact Prod.ext (Subtype.ext ep) (Subtype.ext ei)
  have hg : ∀ x X n, |(g x).val X n| ≤ 1 := by
    intro x X n
    unfold g
    rw [w.eval_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb _ x.2.property X n)
  have hg' : ∀ x, stable (g x) := by
    intro x
    have hm := fourthMult_le (a:=a) (b:=b) (c:=c) (d:=d) x.1.property
    exact hs _ x.2.property _ hm.1 hm.2
  have hgo : ∃ x, orth (g x) := by
    obtain ⟨i,hi,hoi⟩ := ho
    obtain ⟨p,hp,hm⟩ := fourthMult_one hsingleton
    refine ⟨(⟨p,hp⟩,⟨i,hi⟩), ?_⟩
    simpa only [g, hm, pow_one] using hoi
  refine (hl ι g A C hcard hpos hne hinj hg hg' hgo).congr' ?_
  filter_upwards [hw] with X hX
  rw [hX]
  exact congrArg (lowDigitRAvg X (B X)) (funext (w.fourfold_product I j f a b c d X))
end

                        
section
open Filter Topology Finset

                                                                      
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.smooth_expansion (w : E396Window) (K j u : ℕ) (hj : j ∈ range K)
    (F : w.A) :
    (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)) =
      ∑ S ∈ ((range K).erase j).powerset,
        w.T (j:ℤ) (w.Y u) * ∏ i ∈ (range K).erase j,
          w.T (i:ℤ) (if i ∈ S then w.Y u - F else F) := by
  let I := (range K).erase j
  let U (i : ℕ) := w.T (i:ℤ) (w.Y u - F)
  let P (i : ℕ) := w.T (i:ℤ) F
  have he (i : ℕ) : w.T (i:ℤ) (w.Y u) = U i + P i := by
    simp [U,P]
  rw [← mul_prod_erase (range K) _ hj, ← Finset.mul_sum]
  congr 1
  simp_rw [he]
  rw [Finset.prod_add]
  refine sum_congr rfl ?_
  intro S hS
  have hs : S ⊆ I := mem_powerset.mp hS
  have hprod := Finset.prod_piecewise I S U P
  rw [Finset.inter_eq_right.mpr hs] at hprod
  rw [← hprod]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hi : i ∈ S <;> simp [U,P, Finset.piecewise, hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.markerNull (w : E396Window) (B : ℕ → ℕ) (j v : ℕ) {L : ℕ}
    (a : Fin L → ℤ) (x : w.A) : Prop :=
  Tendsto (fun X => lowDigitAvg X (B X)
    (fun n => (x.val X (n:ℤ):ℂ) * lowDigitMarker v (n+j) a)) w.base (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.markerNull.sum {w : E396Window} {B : ℕ → ℕ} {j v L : ℕ}
    {a : Fin L → ℤ} {ι : Type} (s : Finset ι) (x : ι → w.A)
    (ht : ∀ i ∈ s, w.markerNull B j v a (x i)) :
    w.markerNull B j v a (∑ i ∈ s, x i) := by
  unfold markerNull at *
  have h := tendsto_finsetSum (a:=fun _ => (0:ℂ)) s ht
  simp only [sum_const_zero] at h
  refine h.congr' ?_
  filter_upwards with X
  have he (n : ℤ) : (∑ i ∈ s, x i).val X n = ∑ i ∈ s, (x i).val X n :=
    map_sum (w.ev X n) x s
  simp only [he, Complex.ofReal_sum, Finset.sum_mul,
    lowDigitAvg_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.markerNull.expand {w : E396Window} {B : ℕ → ℕ} {K j u v L : ℕ}
    {a : Fin L → ℤ} (hj : j ∈ range K) (F : w.A)
    (hp : w.markerNull B j v a (w.T (j:ℤ) (w.Y u) *
      ∏ i ∈ (range K).erase j, w.T (i:ℤ) F))
    (hu : ∀ f : ℕ → w.A, (∀ i ∈ (range K).erase j, f i = w.Y u - F ∨ f i = F) →
      (∃ i ∈ (range K).erase j, f i = w.Y u - F) →
      w.markerNull B j v a (w.T (j:ℤ) (w.Y u) *
        ∏ i ∈ (range K).erase j, w.T (i:ℤ) (f i))) :
    w.markerNull B j v a (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)) := by
  rw [w.smooth_expansion K j u hj F]
  refine E396Window.markerNull.sum _ _ ?_
  intro S hS
  rcases S.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simpa only [h, notMem_empty, ite_false] using hp
  · apply hu (fun i => if i ∈ S then w.Y u - F else F)
    · intro k _
      split <;> simp
    · exact ⟨i,mem_powerset.mp hS hi, ite_eq_left hi⟩
end
