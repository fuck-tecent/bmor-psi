import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainDefs

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold CMGold.BoxGrid Filter Finset
open scoped Classical
noncomputable section
namespace N23Main
variable {K : Type} [Field K] [NumberField K]

def Single (K : Type) [Field K] [NumberField K] (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
    ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d:ℝ) ≤ Real.log (X:ℝ)^B →
    ∀ (χ : QChar d) {g : Ideal (𝓞 K) → 𝓞 K}, MainGen g → ∀ F : Arch K → ℂ,
      (∀ z, Real.log (X:ℝ)^B < ‖z‖ → F z = 0) →
      (∀ z, ‖F z‖ ≤ Real.log (X:ℝ)^B) →
      (∀ z w, ‖F z - F w‖ ≤ Real.log (X:ℝ)^B * ‖z-w‖) →
      ‖∑ I ∈ (idealBall K Y).filter (fun I => I.IsPrincipal), mainSum κ χ g F I‖ ≤
        (Y:ℝ) / Real.log (X:ℝ)^A

variable [IsTotallyComplex K]

theorem discrete_bound {κ : ℝ} (hS : Single K κ) (c : ℤ) (D A B J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {P : ℕ}, 1 ≤ P →
    ∀ {h : Fr K}, near (scale A X) X h →
    ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d:ℝ) ≤ Real.log (X:ℝ)^J →
    ∀ (χ : QChar d) {g : Ideal (𝓞 K) → 𝓞 K}, MainGen g →
      ‖discretized c X P D h κ χ g‖ ≤
        (2*D*(D+1:ℝ)^deg K) * (X:ℝ)^deg K * ((P:ℝ)/ Real.log (X:ℝ)^B) := by
  let T := A + 1 + J
  filter_upwards [hS B T, Minor.log_ge 1, eventually_gt_atTop 0,
    Minor.log_ge (‖(archFw K).toContinuousLinearMap‖ + ‖(c:Arch K)‖),
    Minor.log_ge (2 * boxLip K * ((D:ℝ)+1))] with X hS' hL hX hR hC
  intro P hP h hh d hd hn χ g hg
  have hL0 := zero_lt_one.trans_le hL
  have hT : Real.log X ≤ Real.log X ^ T := le_self_pow₀ hL (by unfold T; omega)
  have hn' := hn.trans (pow_le_pow_right₀ hL (by unfold T; omega : J ≤ T))
  have hLip : boxLip K * ((scale A X:ℝ)+1) * ((D:ℝ)+1) ≤ Real.log X ^ T := by
    have h := boxLip_nonneg K
    have hu : (scale A X:ℝ)+1 ≤ 2 * Real.log X ^ A := by
      linarith only [Minor.scale_le A X, one_le_pow₀ (n:=A) hL]
    calc
      _ ≤ boxLip K * (2 * Real.log X ^ A) * ((D:ℝ)+1) := by gcongr
      _ = 2 * boxLip K * ((D:ℝ)+1) * Real.log X ^ A := by ring
      _ ≤ Real.log X * Real.log X ^ A := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = Real.log X ^ (A+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hL (by unfold T; omega)
  let W := ((D:ℝ)+1)^deg K * (X:ℝ)^deg K / Real.log X ^ B
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _i ∈ range (D*P), (W+W))
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hedge := edge_le hP hi'.le
    have hc (j : ℕ) (hj : j ≤ D*P) :
        ‖∑ I ∈ (idealBall K (cut K X P j)).filter (fun I => I.IsPrincipal),
          mainSum κ χ g (shellF c X P i h) I‖ ≤ W := by
      apply le_trans _ (div_le_div_of_nonneg_right (cut_le K hP X hj) (by positivity :
        0 ≤ Real.log X ^ B))
      apply hS' _ (cut_ge K hX P j) hd hn' χ hg
      · intro z hz
        by_contra he
        have he' : ‖edge P i • z‖ ≤ _ := boxWeight_support (c:=c) (X:=X) (h:=h) he
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (edge_pos _ _)] at he'
        exact hz.not_ge ((le_mul_of_one_le_left (norm_nonneg _) (edge_ge P i)).trans
          (he'.trans (hR.trans hT)))
      · intro z
        exact (norm_boxWeight _ _ _ _).trans (hL.trans hT)
      · intro z w
        refine (boxWeight_lipschitz hX hh c (edge P i • z) (edge P i • w)).trans ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (edge_pos _ _), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hedge (mul_nonneg (boxLip_nonneg K)
          (by positivity))).trans hLip
    have he (A B : Finset (Ideal (𝓞 K))) :
        (A \ B).filter (fun I => I.IsPrincipal) =
        A.filter (fun I => I.IsPrincipal) \ B.filter (fun I => I.IsPrincipal) := by
      ext I
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      tauto
    rw [shell, he, sum_sdiff_eq_sub (filter_subset_filter _
      (ball_mono (cut_mono K X P (Nat.le_succ i))))]
    exact (norm_sub_le _ _).trans (add_le_add (hc _ hi') (hc _ hi'.le))
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    unfold W
    exact le_of_eq (by ring)

private lemma box_log_balance {A B T S : ℕ} {L Q P C Y : ℝ}
    (hL : 1 ≤ L) (hq : Q ≤ L^A) (hp : L^(A+1+(B+1)) ≤ P) (hu : P ≤ L^S)
    (hC : 1 ≤ C) (hc : 3*C ≤ L) (hy : 0 ≤ Y) :
    C * Y * ((Q+1)*L/P + P^T / L^(S*T+(B+1))) ≤ Y / L^B := by
  have hq' : Q+1 ≤ 2 * L^A := by linarith only [hq, one_le_pow₀ (n := A) hL]
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h₁ : (Q+1)*L/P ≤ 2 / L^(B+1) := by
    calc
      _ ≤ 2*L^(A+1) / L^(A+1+(B+1)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hp
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [pow_add L (A+1)]; field_simp
  have h₂ : P^T / L^(S*T+(B+1)) ≤ 1 / L^(B+1) := by
    calc
      _ ≤ (L^S)^T / L^(S*T+(B+1)) := by gcongr
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  calc
    _ ≤ C * Y * (2 / L^(B+1) + 1 / L^(B+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = (3*C) * Y / L^(B+1) := by ring
    _ ≤ L * Y / L^(B+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem character_estimate {κ : ℝ} (hm : Single K κ) {c : ℤ} {D : ℕ}
    (hk : KernelEstimate K c κ D) {g : Ideal (𝓞 K) → 𝓞 K} (hg : MainGen g) (A B J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {h : Fr K}, near (scale A X) X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d : ℝ) ≤ Real.log (X:ℝ)^J →
      ∀ χ : QChar d, ‖boxCharError c X h κ χ‖ ≤ skipBound K B X := by
  obtain ⟨C, hC, he⟩ := hk
  let M := max C (2*D*(D+1:ℝ)^deg K)
  let S := A+1+(B+1)
  filter_upwards [eventually_gt_atTop 0, Minor.log_ge 1, Minor.log_ge (3*M),
    Minor.scale_large S 1, discrete_bound hm c D A ((S+1)*1+(B+1)) J] with X hX hl hcl hp hu
  rw [one_mul] at hp
  intro h hh d hd hn χ
  let P := scale (S+1) X
  have hP : 1 ≤ P := Minor.scale_pos _ hl
  have hm1 : 1 ≤ M := hC.trans (le_max_left _ _)
  apply le_trans _ (box_log_balance (T:=1) hl (Minor.scale_le A X) hp
    (Minor.scale_le (S+1) X) hm1 hcl (by positivity : 0 ≤ (X:ℝ)^deg K))
  rw [mul_add,pow_one]
  apply (norm_le_norm_sub_add (boxCharError c X h κ χ) (discretized c X P D h κ χ g)).trans
  apply add_le_add
  · apply (he hX hl hP hh hd χ hg).trans
    have hh' : 0 ≤ ((scale A X:ℝ)+1) * Real.log X / (P:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hh'
  · apply (hu hP hh hd hn χ hg).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (by positivity)

theorem finish {κ : ℝ} (hm : Single K κ) {c : ℤ} {D : ℕ}
    (hk : KernelEstimate K c κ D) {g : Ideal (𝓞 K) → 𝓞 K} (hg : MainGen g) :
    MajorEstimate K c κ := by
  intro A B
  let J := A * deg K
  filter_upwards [Minor.log_ge 3, character_estimate hm hk hg A (B+(J+1)) J] with X hL he
  intro r h hr hrA hh
  let q := addOrderOf r
  have hq : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hr.ne'
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [hL]
  have hqJ : (q:ℝ)^deg K ≤ Real.log (X:ℝ)^J := by
    rw [show J = A * deg K from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hrA).trans (Minor.scale_le A X)) _
  have hn : (nrm (q : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    rwa [nrm_natCast, Nat.cast_pow]
  have h1 : (nrm (1 : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    have heq : nrm (1 : 𝓞 K) = 1 := by simpa using nrm_natCast K 1
    simpa only [heq, Nat.cast_one] using (one_le_pow₀ (n := J) hl)
  have h0 : near (scale A X) X (0:Fr K) := by
    rw [near, width_zero]
    positivity
  have hq' : (q:ℝ)^deg K + 2 ≤ Real.log (X:ℝ)^(J+1) := by
    rw [pow_succ]
    have hp := one_le_pow₀ (n := J) hl
    linarith only [hqJ, hp, mul_le_mul_of_nonneg_left hL (zero_le_one.trans hp)]
  refine (box_major_reduction c X r h κ (q := q) rfl hr
    (Minor.skip_nonneg K (B+(J+1)) X) (he hh hq hn)
    (he h0 one_ne_zero h1 1) (he h0 hq hn 1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hq' (Minor.skip_nonneg _ _ _)).trans_eq
    (Minor.skip_mul K B (J+1) (zero_lt_one.trans_le hl))

end N23Main
end
