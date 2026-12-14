import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SignedWing

open Finset

namespace BilateralAnchor

private lemma joint_point {s a b c F Y D : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : 0 < F) (hy : 0 ≤ Y) (hd : c ≤ D)
    (hj : s ≤ Y ∨ a ≤ F ∨ b ≤ F ∨ c ≤ F) :
    s * (b * a * c) ≤ s * F * (a^2 + b^2 + c^2) + Y * D / F^2 * (a^2 * b^2) := by
  have hd' := hc.trans hd
  by_cases h : a ≤ F ∨ b ≤ F ∨ c ≤ F
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc s F]
    apply mul_le_mul_of_nonneg_left _ hs
    have ha2 := sq_nonneg a
    have hb2 := sq_nonneg b
    have hc2 := sq_nonneg c
    rcases h with h | h | h
    · rw [mul_comm b a, mul_assoc]
      exact mul_le_mul h (by nlinarith [sq_nonneg (b-c)]) (by positivity) hf.le
    · rw [mul_assoc]
      exact mul_le_mul h (by nlinarith [sq_nonneg (a-c)]) (by positivity) hf.le
    · rw [mul_comm _ c]
      exact mul_le_mul h (by nlinarith [sq_nonneg (a-b)]) (by positivity) hf.le
  have hs' := hj.resolve_right h
  push Not at h
  have hab : F^2 ≤ a * b := by rw [sq]; exact mul_le_mul h.1.le h.2.1.le hf.le ha
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ = s * c * (a * b) := by ring
    _ ≤ Y * D * (a * b) := by gcongr
    _ ≤ Y * D / F^2 * (a^2 * b^2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ Y * D * (a*b))).trans_eq ?_
      ring

private lemma joint_energy {L : ℕ} [NeZero L] (g : ZMod L → ℝ) (B : ℝ)
    (hg : ∀ x, |g x| ≤ B) :
    ∑ r, ‖ZMod.dft (fun z => (g z : ℂ)) r‖^2 ≤ (L : ℝ)^2 * B^2 := by
  rw [step_dft_energy]
  calc
    _ ≤ (L : ℝ) * ∑ _z : ZMod L, B^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (Nat.cast_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

private lemma joint_perm {L : ℕ} [NeZero L] (g : ZMod L → ℝ)
    (e : ZMod L → ZMod L) (he : Function.Injective e) :
    ∑ r, (g (e r))^2 = ∑ r, (g r)^2 :=
  Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp he))
    _ _ fun _ => rfl

private lemma joint_total {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (s a b c : ZMod L → ℝ) (F G D : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hs : ∀ r, 0 ≤ s r) (ha : ∑ r, a r ^ 2 ≤ D) (hb : ∑ r, b r ^ 2 ≤ D)
    (hc : ∑ r, c r ^ 2 ≤ D) :
    (∑ r, ∑ k, (s r * F * ((a (r / 6 - 2*k))^2 + (b k)^2 + (c (k-r/6))^2) +
      G * ((a (r / 6 - 2*k))^2 * (b k)^2))) ≤
    (∑ r, s r) * F * (3 * D) + G * (D * D) := by
  have hsmall {n : ℕ} (hn : 0 < n) (hnL : n < L) : (n : ZMod L) ≠ 0 := by
    intro he
    exact hnL.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n L).mp he))
  have h2 : (2 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 2 by decide) (by omega)
  have h3 : (3 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 3 by decide) hL
  have h6 : (6 : ZMod L) ≠ 0 := by
    rw [show (6 : ZMod L) = 2 * 3 by ring]
    exact mul_ne_zero h2 h3
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_mul, sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib,
      joint_perm a (fun k => r / 6 - 2*k)
        (fun _ _ he => mul_left_cancel₀ h2 (sub_right_injective he)),
      joint_perm c (fun k => k - r/6) (fun _ _ he => sub_left_injective he)]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hs r) hF)
  · rw [sum_comm]
    simp_rw [← mul_sum, ← sum_mul]
    apply mul_le_mul_of_nonneg_left _ hG
    calc
      _ ≤ ∑ k, D * (b k)^2 := by
        refine sum_le_sum fun k _ => ?_
        rw [joint_perm a (fun r => r / 6 - 2*k) (by
          intro x y he
          exact (div_left_inj₀ h6).mp (sub_left_injective he))]
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb hD

private theorem joint_expand {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) :
    (L : ℝ)^2 * |tri f a b c| ≤
      ∑ r, ∑ k, ‖ZMod.dft (fun z => (f z : ℂ)) r‖ *
        (‖ZMod.dft (fun z => (b z : ℂ)) k‖ *
          ‖ZMod.dft (fun z => (a z : ℂ)) (r / 6 - 2*k)‖ *
          ‖ZMod.dft (fun z => (c z : ℂ)) (k-r/6)‖) := by
  let f' := fun z => (f z : ℂ)
  let a' := fun z => (a z : ℂ)
  let b' := fun z => (b z : ℂ)
  let c' := fun z => (c z : ℂ)
  calc
    _ = ‖(L : ℂ) * ((L : ℂ) *
        (∑ x, ∑ v, f' v * a' x * b' (x - 6*v) * c' (x + 6*v)))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, sq, mul_assoc]
      simp only [tri, f', a', b', c', ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      rw [kernel_expand, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [mul_left_comm, stepTri_spectrum hL, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      simp only [norm_mul]
      exact le_rfl

/-- The four frequencies cannot all be large at a common pair of indices.
When the coefficient of the step is the small one, sum the two remaining
large spectra in independent coordinates. -/
theorem joint_kernel {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) (F Y B : ℝ) (hF : 0 < F) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (ha : ∀ x, |a x| ≤ B) (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B)
    (hj : ∀ r k : ZMod L, ‖ZMod.dft (fun z => (f z : ℂ)) r‖ ≤ Y ∨
      ‖ZMod.dft (fun z => (a z : ℂ)) (r / 6 - 2 * k)‖ ≤ F ∨
      ‖ZMod.dft (fun z => (b z : ℂ)) k‖ ≤ F ∨
      ‖ZMod.dft (fun z => (c z : ℂ)) (k - r / 6)‖ ≤ F) :
    |tri f a b c| ≤ 3 * kernelMass f * F * L * B ^ 2 + Y * (L : ℝ)^3 * B^5 / F^2 := by
  let s := fun g : ZMod L → ℝ => fun r => ‖ZMod.dft (fun z => (g z : ℂ)) r‖
  have hcl : ∀ j, s c j ≤ (L : ℝ)*B := by
    intro j
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow]
    exact (single_le_sum (s := univ) (f := fun r => s c r^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans (joint_energy c B hc)
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have ht := joint_total hL (s f) (s a) (s b) (s c) F (Y * ((L : ℝ)*B) / F^2)
    ((L : ℝ)^2 * B^2) hF.le (by positivity) (by positivity) (fun _ => norm_nonneg _)
    (joint_energy a B ha) (joint_energy b B hb) (joint_energy c B hc)
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  refine (joint_expand hL f a b c).trans ((le_trans ?_ ht).trans_eq ?_)
  · refine sum_le_sum fun r _ => sum_le_sum fun k _ => ?_
    exact joint_point (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hF hY (hcl _) (hj r k)
  · unfold kernelMass s
    field_simp

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem near_band {h L : ℕ} [NeZero L] (hL : 2*h < L)
    (r : ZMod L) (f : ℕ → ℝ) :
    ZMod.dft (fun z => (onBand h L f z : ℂ)) r = arcSum (-r) f (h+1) (2*h) := by
  let S := Icc (h+1) (2*h)
  let V := S.image (fun n : ℕ => (n : ZMod L))
  have hval (n : ℕ) (hn : n ∈ S) : (n : ZMod L).val = n :=
    ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hL)
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod L)) (S : Set ℕ) := by
    intro n hn m hm he
    exact (hval _ hn).symm.trans ((congrArg ZMod.val he).trans (hval _ hm))
  rw [ZMod.dft_apply]
  rw [← sum_subset (subset_univ V) (by
    intro z _ hz
    have h0 : onBand h L f z = 0 := by
      apply ite_eq_right
      intro he
      exact hz (mem_image.mpr ⟨z.val, mem_Icc.mpr he, ZMod.natCast_zmod_val z⟩)
    rw [h0, Complex.ofReal_zero, smul_zero])]
  unfold V arcSum
  rw [sum_image hi]
  refine sum_congr rfl fun n hn => ?_
  rw [onBand, hval n hn, ite_eq_left (show h < n ∧ n ≤ 2*h from mem_Icc.mp hn),
    smul_eq_mul, mul_neg, mul_comm]

private lemma near_combo {L : ℕ} [NeZero L] {ι : Type*} (r : ZMod L)
    (s : Finset ι) (c : ι → ℝ) (f : ι → ℕ → ℝ) (a b : ℕ)
    (A B : ℝ) (ha : 0 ≤ A) (hc : ∀ i ∈ s, |c i| ≤ A)
    (hf : ∀ i ∈ s, ‖arcSum r (f i) a b‖ ≤ B) :
    ‖arcSum r (fun n => ∑ i ∈ s, c i * f i n) a b‖ ≤ (s.card : ℝ) * (A * B) := by
  have he : arcSum r (fun n => ∑ i ∈ s, c i * f i n) a b =
      ∑ i ∈ s, (c i : ℂ) * arcSum r (f i) a b := by
    simp only [arcSum, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hc i hi) (hf i hi) (norm_nonneg _) ha

private theorem near_atom {R L : ℕ} [NeZero L]
    (T : ℝ) (r : ZMod L) (D : ℝ) (hd : 0 < D)
    (hfar : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ T →
      D ≤ ‖1 - ZMod.stdAddChar (r * (d : ZMod L))‖)
    (U : Finset ℕ) (hu : U ⊆ primesTo R) (hsmall : (∏ p ∈ U, (p : ℝ)) ≤ T)
    (a b : ℕ) : ‖arcSum (-r) (atomTerm U) a b‖ ≤ T * (2 / D) := by
  let c := fun V : Finset ℕ => ∏ p ∈ U \ V, -(1 / (p : ℝ))
  let f := fun (V : Finset ℕ) (n : ℕ) => if (∏ p ∈ V, p) ∣ n then (1 : ℝ) else 0
  have hp (p : ℕ) (h : p ∈ U) : (2 : ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp (hu h)).2.two_le
  have hc (V : Finset ℕ) (_ : V ∈ U.powerset) : |c V| ≤ 1 := by
    unfold c
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p h
    have h2 := hp p (mem_sdiff.mp h).1
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hf (V : Finset ℕ) (hv : V ∈ U.powerset) : ‖arcSum (-r) (f V) a b‖ ≤ 2 / D := by
    let d := ∏ p ∈ V, p
    have hV := mem_powerset.mp hv
    have hpos : 0 < d := prod_pos fun p h => (mem_filter.mp (hu (hV h))).2.pos
    have hle : (d : ℝ) ≤ T := by
      rw [show d = ∏ p ∈ V, p from rfl, Nat.cast_prod]
      exact (prod_le_prod_of_subset_of_one_le₀ hV (fun _ _ => Nat.cast_nonneg _)
        (fun p h _ => one_le_two.trans (hp p h))).trans hsmall
    have hz : D ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * -r)‖ := by
      have hconj (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
        simpa only [map_sub, map_one] using Complex.norm_conj (1 - z)
      rw [mul_neg, AddChar.map_neg_eq_conj, hconj, mul_comm]
      exact hfar d hpos hle
    refine le_trans (le_of_eq (congrArg norm ?_)) (far_divisor (-r) D hd d hpos hz a b)
    rw [arcSum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hh : d ∣ n <;> simp [f, ← show d = ∏ p ∈ V, p from rfl, hh]
  have hcard : (U.powerset.card : ℝ) ≤ T := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← prod_const]
    exact (prod_le_prod₀ (by intros; norm_num) hp).trans hsmall
  have he : atomTerm U = fun n => ∑ V ∈ U.powerset, c V * f V n :=
    funext (atomTerm_expand U hu)
  rw [he]
  refine (near_combo (-r) U.powerset c f a b 1 (2 / D) zero_le_one hc hf).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem far_step {R k h L : ℕ} [Fact L.Prime] (hL : 25 * h < L)
    (T : ℝ) (ht : 1 ≤ T) (r : ZMod L) (D : ℝ) (hd : 0 < D)
    (hfar : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ T →
      D ≤ ‖1 - ZMod.stdAddChar (r * (d : ZMod L))‖) :
    ‖ZMod.dft (fun z => (onBand h L (atomSmall R k T) z : ℂ)) r‖ ≤
      T^2 * (scaleM R)^2 * (2 / D) := by
  let S := (atomSets R k).filter (fun U : Finset ℕ => (∏ p ∈ U, (p : ℝ)) ≤ T)
  have hs : S ⊆ (primesTo R).powerset := fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1
  have hsmall (U : Finset ℕ) (hu : U ∈ S) : (∏ p ∈ U, (p : ℝ)) ≤ T := (mem_filter.mp hu).2
  have hc (U : Finset ℕ) (hu : U ∈ S) : |atomCoeff R k U| ≤ (scaleM R)^2 :=
    atomCoeff_bound R k (mem_filter.mp hu).1
  rw [near_band (show 2*h < L by omega)]
  refine (near_combo (-r) S (atomCoeff R k) atomTerm (h+1) (2*h)
    ((scaleM R)^2) (T * (2 / D)) (sq_nonneg _) hc (fun U hu =>
      near_atom T r D hd hfar U (mem_powerset.mp (hs hu)) (hsmall U hu) _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (atomSmall_card S hs T ht hsmall) (by positivity :
    0 ≤ (scaleM R)^2 * (T * (2 / D)))).trans_eq ?_
  ring

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

/-- Keep the prime weight on rows whose reflected centers belong to selected blocks. -/
noncomputable def selectRows (N : ℕ) (S : Finset ℕ) (u : ℕ) : ℝ :=
  if (N-u) / H N ∈ S then w u else 0

theorem selectRows_le (N : ℕ) (S : Finset ℕ) (u : ℕ) :
    0 ≤ selectRows N S u ∧ selectRows N S u ≤ w u := by
  unfold selectRows
  split <;> simp [w_nonneg]

theorem center_select {N L : ℕ} [NeZero L] (hh : 1 ≤ H N) (S : Finset ℕ) (t : ℕ) :
    center N L t (selectRows N S) = if t ∈ S then center N L t w else 0 := by
  funext z
  rw [ite_apply, Pi.zero_apply]
  unfold center
  split
  next h =>
    obtain ⟨hl, hr, hmax, _⟩ := h
    have he : t * H N + z.val - 12 * H N = H N * t + (z.val - 12 * H N) := by
      rw [Nat.mul_comm (H N) t]
      omega
    unfold selectRows
    rw [Nat.sub_sub_self hmax, he, Nat.mul_add_div hh,
      Nat.div_eq_of_lt (by omega : z.val - 12 * H N < H N), add_zero]
  next => simp

/-- Enlarge the weight from a reduced residue class to every prime in the
selected rows. All other factors of the sum are nonnegative. -/
theorem select_lower {C c : ℝ} (hc : 0 < C) (hms : WindowMS C) (hpos : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (L : ℕ) [Fact L.Prime],
      25 * H N < L → L ≤ 50 * H N →
      ∀ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N →
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        c/64 * (N : ℝ) * H N ≤ boxSum N (roughWeight (expCut N)) (selectRows N S)
          (roughWeight (expCut N)) w := by
  filter_upwards [wing_mass hc hms hpos, mixed_lower hc hms hpos, expCut_three]
    with N hm hl hR
  intro he L _ hL hu S hs hsize hblocks
  obtain ⟨a, ha, ha', hmass⟩ := hm he L hL hu S hs hsize hblocks
  have hax (u : ℕ) (h : u ≤ N) : 0 ≤ a u ∧ a u ≤ Real.log N := by
    refine ⟨(ha u).1, (ha u).2.trans ?_⟩
    unfold w
    split
    next hp => exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
    next => exact Real.log_natCast_nonneg _
  refine (hl L hL hu a hax (fun u h hn => (ha' u h hn).2) hmass).trans ?_
  refine sum_le_sum fun u h => sum_le_sum fun v _ => ?_
  have hau : a u ≤ selectRows N S u := by
    by_cases hn : a u = 0
    · rw [hn]
      exact (selectRows_le N S u).1
    · rw [selectRows, ite_eq_left (ha' u h hn).1]
      exact (ha u).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hau (roughWeight_nonneg hR v))
    (roughWeight_nonneg hR _)) (w_nonneg _)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

private theorem joint_depth :
    ∀ᶠ N : ℕ in atTop, 100000 * (expCut N : ℝ)^3 * (Real.log N)^207 ≤
      (2 : ℝ)^(mixDepth N) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2000 by norm_num)
  filter_upwards [expCut_bounds_strong, ht.eventually_ge_atTop 1,
    (hp.comp ht).eventually_ge_atTop 100000, ht.eventually hsmall]
    with N hR hx hy hsm
  let X := Real.log N
  let Y := X^(1/10 : ℝ)
  let k := 8 * ⌊Y⌋₊
  change 1 ≤ X at hx
  change 100000 ≤ Y at hy
  have hX : 0 < X := by linarith
  have hxy : Real.log X ≤ 1 / 2000 * Y := by
    change ‖Real.log X‖ ≤ 1 / 2000 * ‖Y‖ at hsm
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg (by linarith : 0 ≤ Y)] using hsm
  have hklo : 8 * Y < (k : ℝ) + 8 := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one Y]
  have hpow : 100000 * X^207 ≤ (2 : ℝ)^k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      linarith
    have ht' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)
    linarith only [ht',hy,hxy,hklo,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
  have hR' : (expCut N : ℝ)^3 ≤ (2 : ℝ)^k := by
    refine le_trans ?_ hR.2.1
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (expCut N : ℝ)^3)
      (by norm_num : (1 : ℝ) ≤ 128)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  calc
    _ = 100000 * X^207 * (expCut N : ℝ)^3 := by unfold X; ring
    _ ≤ (2 : ℝ)^k * 2^k := mul_le_mul hpow hR' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by change k+k ≤ 3*k+1; omega)

theorem joint_overhead (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let M := expCut N
      let k := mixDepth N
      (Real.log N)^207 * overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N)
        C (arcWidth N) (scaleM M) ((M : ℝ)^3 / 2^k) (arcRadius N) ≤ (N : ℝ) / 2 := by
  filter_upwards [eventually_height, mix_sizes, joint_depth, scale_bounds,
    scale_tendsto.eventually_ge_atTop 1000, scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C),
    log_power_le_arcBudget 207]
    with N hn hs hl hb ht hc hhx
  let T := arcScale N
  let M := expCut N
  let k := mixDepth N
  let D := M^k
  obtain ⟨_, hj, _, hx, hx', _, hvb, _, _, _, hh, hs', hj', hqn⟩ := hb
  have hv := one_le_pow₀ hx (n := 207)
  have hv' := hhx.trans hvb
  have hm : 3 ≤ M := hs.1
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from Nat.one_le_pow _ _ (by omega))
  have hdt : (D : ℝ) ≤ T := by
    have h : 6 * (M : ℝ)^k ≤ T := hs.2.2.1
    unfold D
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 6)).trans h
  have hd₂ : (D : ℝ) ≤ T^4 := hdt.trans (le_self_pow₀ (hd.trans hdt) (by decide))
  have hm' : (M : ℝ) ≤ T := by
    refine le_trans ?_ hdt
    exact_mod_cast (show M ≤ M^k from le_self_pow₀ (by omega) (by unfold k mixDepth; omega))
  have hhm : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by have := hn.1; omega)
  have hmp : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h₁ := pay_packet ht hhm hh (zero_le_one.trans hd) hd₂ (by positivity) hqn hx hx'
    (Nat.cast_pos.mpr hj) hj' hs' hc hv hv'
  have hg : (Real.log N)^207 * ((M : ℝ)^3 / 2^k) ≤ 1/100000 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    change 100000 * (M : ℝ)^3 * (Real.log N)^207 ≤ (2 : ℝ)^k at hl
    linarith only [hl]
  have h₂ := pay_fixed ht hhm hh hd hd₂ (by positivity) hqn hmp hm'
    (zero_le_one.trans (scaleM_bound M hm).1) (scaleM_bound M hm).2 (by positivity) hg hv hv'
  dsimp only [overhead, arcRadius]
  rw [mul_add ((Real.log N)^207), ← mul_assoc ((Real.log N)^207)]
  exact (add_le_add h₁ h₂).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

set_option maxRecDepth 16384 in
theorem step_cost (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      let X := Real.log N
      let F := (H N : ℝ) / (4 * X^207)
      let D := X^630 / (H N : ℝ)
      let Y := (X^100)^2 * (scaleM (expCut N))^2 * (2 / D)
      ((N / H N + 1 : ℕ) : ℝ) * (Y * (L : ℝ)^3 * X^5 / F^2) ≤
        ε * N * (H N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_bounds, cap_expCut, expCut_three, eventually_height,
    ht.eventually_ge_atTop (8000000 / ε)] with N hscale hcap hR hh hbig
  intro L _ _ hL
  dsimp only
  let X := Real.log N
  let F := (H N : ℝ) / (4 * X^207)
  let D := X^630 / (H N : ℝ)
  let Q := ((N / H N + 1 : ℕ) : ℝ)
  obtain ⟨_, _, _, hx, _, _, _, _, _, _, _, _, _, hq⟩ := hscale
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hh' : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh.2.2
  have hd : 0 < D := by unfold D; positivity
  have hs : 0 ≤ scaleM (expCut N) := zero_le_one.trans (scaleM_bound _ hR).1
  have hs' : scaleM (expCut N) ≤ X := (le_max_right _ _).trans_eq hcap
  have hl : (L : ℝ) ≤ 50 * (H N : ℝ) := by exact_mod_cast hL
  have he' : 8000000 / X^9 ≤ ε := by
    rw [div_le_iff₀' (by positivity)]
    exact (div_le_iff₀ he).mp (hbig.trans (le_self_pow₀ hx (by decide : 9 ≠ 0)))
  calc
    _ ≤ Q * (((X^100)^2 * X^2 * (2 / D)) * (50 * (H N : ℝ))^3 * X^5 / F^2) := by
      have hy : (X^100)^2 * (scaleM (expCut N))^2 * (2 / D) ≤
          (X^100)^2 * X^2 * (2 / D) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) (sq_nonneg _)) (by positivity)
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx'.le 5)) (sq_nonneg F)) (Nat.cast_nonneg _)
      exact mul_le_mul hy (pow_le_pow_left₀ (Nat.cast_nonneg L) hl 3)
        (by positivity) (by positivity)
    _ = Q * (H N : ℝ) * (4000000 / X^9 * (H N : ℝ)) := by
      unfold F D
      field_simp
      ring
    _ ≤ (2 * (N : ℝ)) * (4000000 / X^9 * (H N : ℝ)) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ = (8000000 / X^9) * (N : ℝ) * (H N : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg N)) (Nat.cast_nonneg _)

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def leftPart (N t : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ t * H N - 5 * H N then b n else 0

noncomputable def rightPart (N t : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if t * H N + 6 * H N ≤ n ∧ n ≤ t * H N + 13 * H N then b n else 0

/-- On the support of the center and step, the two translates lie on
opposite sides of the block with no wraparound in the cyclic group. -/
theorem tri_clip (N L t : ℕ) [NeZero L] (hl : 25 * H N < L) (hn : 36 * H N + 6 ≤ N)
    (f a b c : ℕ → ℝ) :
    tri (onBand (H N) L f) (center N L t a) (wing N L t b) (wing N L t c) =
      tri (onBand (H N) L f) (center N L t a)
        (wing N L t (leftPart N t b)) (wing N L t (rightPart N t c)) := by
  refine sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
  by_cases hv : H N < v.val ∧ v.val ≤ 2 * H N
  · obtain ⟨hv₁, hv₂⟩ := hv
    unfold center
    split
    next h =>
      obtain ⟨hz₁, hz₂, hmax, hrow⟩ := h
      have hmin := (mem_Icc.mp hrow).1
      have hm : z - 6 * v = ((z.val - 6 * v.val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hp : z + 6 * v = ((z.val + 6 * v.val : ℕ) : ZMod L) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hm, hp]
      unfold wing leftPart rightPart
      rw [ZMod.val_natCast_of_lt (show z.val - 6 * v.val < L by omega),
        ZMod.val_natCast_of_lt (show z.val + 6 * v.val < L by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
    next => simp
  · simp [onBand, hv]

end BilateralAnchor

open Finset
namespace BilateralAnchor

theorem left_sub (N L t : ℕ) [NeZero L] (f g : ℕ → ℝ) :
    wing N L t (leftPart N t (fun n => f n - g n)) =
      wing N L t (leftPart N t f) - wing N L t (leftPart N t g) := by
  funext z
  simp only [Pi.sub_apply, wing, leftPart]
  split <;> simp

theorem left_sum_bound (N L t : ℕ) [NeZero L] (r : ZMod L) (f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (h₀ : f 0 = 0) (hN : f N = 0)
    (hb : ∀ a b, Icc a b ⊆ outerWindow N L t →
      ‖∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * (-r))‖ ≤ B) :
    ‖ZMod.dft (fun z => (wing N L t (leftPart N t f) z : ℂ)) r‖ ≤ B := by
  apply wing_sum_bound N L t r _ B hB (by simp [leftPart, h₀]) (by simp [leftPart, hN])
  intro a b hs
  let m := t * H N - 5 * H N
  have he : (Icc a b).filter (fun n => n ≤ m) = Icc a (min b m) := by
    ext n
    simp only [mem_Icc, mem_filter, le_min_iff, and_assoc]
  have hh := hb a (min b m) (by
    rw [← he]
    exact (filter_subset _ _).trans hs)
  rw [← he, sum_filter] at hh
  simpa only [leftPart, m, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
    zero_mul] using hh

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def peakSize (N : ℕ) : ℝ := (H N : ℝ) / (4 * (Real.log N)^207)

def stepArc (N : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (Real.log N)^100 ∧
    ‖1 - ZMod.stdAddChar (r * (d : ZMod L))‖ < (Real.log N)^630 / (H N : ℝ)

/-- The two large coefficients that can interact with the frequency k.
All spectra here and in the resonance predicate below use primes alone. -/
def pairedPeaks (N t : ℕ) {L : ℕ} [Fact L.Prime] (k : ZMod L) : Prop :=
  ∃ r : ZMod L, stepArc N r ∧
    peakSize N < ‖ZMod.dft (fun z => (center N L t w z : ℂ)) (r / 6 - 2 * k)‖ ∧
    peakSize N < ‖ZMod.dft (fun z => (wing N L t (rightPart N t w) z : ℂ)) (k - r / 6)‖

def Resonant (N L t : ℕ) [Fact L.Prime] : Prop :=
  ∃ k : ZMod L, Far (expCut N) (mixDepth N) k (arcRadius N) ∧
    pairedPeaks N t k ∧ peakSize N < ‖ZMod.dft (fun z => (wing N L t (leftPart N t w) z : ℂ)) k‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem joint_transfer (N L : ℕ) [Fact L.Prime] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (hX : 1 ≤ Real.log N)
    (hR : 3 ≤ expCut N) (hcap : cap N (expCut N) = Real.log N)
    (S : Finset ℕ) (J : ℕ → ℝ) (hJ : ∀ t, peakSize N ≤ J t)
    (hj : ∀ t (k : ZMod L), t ∈ S ∧ pairedPeaks N t k →
      ‖ZMod.dft (fun z => ((wing N L t (leftPart N t w) z -
        wing N L t (leftPart N t (roughWeight (expCut N))) z : ℝ) : ℂ)) k‖ ≤ J t) :
    let X := Real.log N
    let f := atomSmall (expCut N) (8 * ⌊X^(1/10 : ℝ)⌋₊) (X^100)
    let g := roughWeight (expCut N)
    let a := selectRows N S
    let D := X^630 / (H N : ℝ)
    let Y := (X^100)^2 * (scaleM (expCut N))^2 * (2 / D)
    |boxSum N f a w w - boxSum N f a g w| ≤
      3 * kernelMass (onBand (H N) L f) * (∑ t ∈ range (N / H N + 1), J t) * L * X^2 +
      ((N / H N + 1 : ℕ) : ℝ) * (Y * (L : ℝ)^3 * X^5 / (peakSize N)^2) := by
  intro X f g a D Y
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hH : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh
  have hF : 0 < peakSize N := div_pos hH (mul_pos (by norm_num) (pow_pos hx _))
  have hD : 0 < D := div_pos (pow_pos hx _) hH
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hw (x : ℕ) (hx' : x ≤ N) : w x ≤ X := by
    unfold w
    split
    next hp => exact Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr hx')
    next => exact hx.le
  have hg (x : ℕ) : 0 ≤ g x ∧ g x ≤ X := by
    refine ⟨roughWeight_nonneg hR x, ?_⟩
    unfold g roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact hx.le
  have ha (t : ℕ) (z : ZMod L) : |center N L t a z| ≤ X := by
    unfold center
    split
    · exact (abs_of_nonneg (selectRows_le N S _).1).le.trans
        ((selectRows_le N S _).2.trans (hw _ (Nat.sub_le _ _)))
    · rw [abs_zero]; exact hx.le
  have hc (t : ℕ) (z : ZMod L) : |wing N L t (rightPart N t w) z| ≤ X := by
    unfold wing rightPart
    split
    · rw [abs_of_nonneg (w_nonneg _)]
      exact hw _ (min_le_left ..)
    · rw [abs_zero]; exact hx.le
  have hb (t : ℕ) (z : ZMod L) : |(wing N L t (leftPart N t w) -
      wing N L t (leftPart N t g)) z| ≤ X := by
    rw [Pi.sub_apply]
    unfold wing leftPart
    split
    · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg _).1).trans (hw _ (min_le_left ..)),
        (sub_le_self _ (w_nonneg _)).trans (hg _).2⟩
    · simpa using hx.le
  rw [boxSum_eq N L hL hn hh, boxSum_eq N L hL hn hh, ← sum_sub_distrib,
    mul_sum, sum_mul, sum_mul, ← card_range (N / H N + 1), ← nsmul_eq_mul, ← sum_const,
    card_range, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  have ht := hJ t
  have hp := hF.trans_le ht
  have he : tri (onBand (H N) L f) (center N L t a) (wing N L t w) (wing N L t w) -
      tri (onBand (H N) L f) (center N L t a) (wing N L t g) (wing N L t w) =
      tri (onBand (H N) L f) (center N L t a)
        (wing N L t (leftPart N t w) - wing N L t (leftPart N t g))
        (wing N L t (rightPart N t w)) := by
    rw [tri_clip N L t hL hn f a w w, tri_clip N L t hL hn f a g w]
    simp only [tri, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
  rw [he]
  refine le_trans (joint_kernel (by omega : 3 < L) _ _ _ _ (J t) Y X hp hY hx.le
    (ha t) (hb t) (hc t) ?_) (add_le_add le_rfl ?_)
  swap
  · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hF 2)
      (pow_le_pow_left₀ hF.le ht _)
  intro r k
  by_cases hr : stepArc N r
  · right
    rw [show a = selectRows N S by rfl, center_select hh]
    by_cases hs : t ∈ S
    · rw [ite_eq_left hs]
      by_cases h₁ : ‖ZMod.dft (fun z => (center N L t w z : ℂ)) (r / 6 - 2 * k)‖ ≤ J t
      · exact Or.inl h₁
      by_cases h₂ : ‖ZMod.dft (fun z => (wing N L t (rightPart N t w) z : ℂ)) (k - r / 6)‖ ≤ J t
      · exact Or.inr (Or.inr h₂)
      exact Or.inr (Or.inl (hj t k ⟨hs, r, hr, ht.trans_lt (lt_of_not_ge h₁),
        ht.trans_lt (lt_of_not_ge h₂)⟩))
    · left
      rw [ite_eq_right hs]
      simp only [Pi.zero_apply, Complex.ofReal_zero]
      change ‖ZMod.dft (0 : ZMod L → ℂ) _‖ ≤ J t
      simpa using hp.le
  · left
    refine far_step hL _ (one_le_pow₀ hX) r D hD ?_
    exact fun d hd hd' => le_of_not_gt (fun h => hr ⟨d, hd, hd', h⟩)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- A positive proportion of middle blocks without a triple of matching
large coefficients at a minor frequency suffices. -/
def ClearBlocks : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (L : ℕ) (_ : Fact L.Prime), 25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N ∧
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) ∧
        ∀ t ∈ S, ¬ Resonant N L t

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem clear_lower {C c : ℝ} (hc : 0 < C) (hms : WindowMS C) (hpos : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (L : ℕ) [Fact L.Prime],
      25 * H N < L → L ≤ 50 * H N →
      ∀ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N →
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        (∀ t ∈ S, ¬ Resonant N L t) →
        c/512 * (N:ℝ) * H N ≤ total N := by
  let ε := c / 512
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [select_lower hc hms hpos, mixed_pass ε hε, atom_wing_kernel ε hε,
    step_cost ε hε, joint_overhead C, cap_expCut, mix_sizes, scale_bounds, eventually_height,
    scale_tendsto.eventually_gt_atTop 0] with N hlow hp hk hstep ho hcap hm hs hh ht
  intro he L hprime hl hu S hs' hcard hr hf
  obtain ⟨_,hj,hj',hX,_,_,_,_,_,_,_,_,_,hq⟩ := hs
  obtain ⟨hR,_,_,hd,_⟩ := hm
  let R := expCut N
  let g := roughWeight R
  let a := selectRows N S
  let B := (Real.log N)^207
  let F := fun _ : ℕ => peakSize N
  have hB : 0 < B := pow_pos (zero_lt_one.trans_le hX) 207
  have hF : ∀ t, 0 ≤ F t := fun _ => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hB.le)
  have hδ : 0 < arcRadius N := div_pos (pow_pos ht _) (Nat.cast_pos.mpr hh.2.2)
  have hsum : B * (∑ t ∈ range (N / H N + 1), F t) ≤ (N : ℝ) / 2 := by
    simp only [F, peakSize, sum_const, card_range, nsmul_eq_mul]
    change B * (((N / H N + 1 : ℕ) : ℝ) * ((H N : ℝ) / (4 * B))) ≤ _
    rw [show B * (((N / H N + 1 : ℕ) : ℝ) * ((H N : ℝ) / (4 * B))) =
        ((N / H N + 1 : ℕ) : ℝ) * (H N : ℝ) / 4 by field_simp]
    linarith only [hq]
  let P := fun t (k : ZMod L) => t ∈ S ∧ pairedPeaks N t k
  obtain ⟨J,hJ,hcost,hfreq⟩ := wing_on_frequencies N L R (mixDepth N) (arcWidth N)
    hu hh.1 hh.2.2 he hR (by change 6 * R ^ mixDepth N ≤ N at hd; omega) hj hj'
    C hc hms (arcRadius N) hδ F hF (fun t b => wing N L t (leftPart N t b))
    (fun t => left_sub N L t) (fun t => left_sum_bound N L t) P (fun t k h hfar =>
      le_of_not_gt (fun h' => hf t h.1 ⟨k,hfar,h.2,h'⟩))
  have hjp : ∀ t, 0 ≤ J t := fun t => (hF t).trans (hJ t)
  have hsumJ : (Real.log N)^206 * (∑ t ∈ range (N / H N + 1), J t) ≤ (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by decide : 206 ≤ 207))
      (sum_nonneg fun t _ => hjp t)).trans ?_
    refine (mul_le_mul_of_nonneg_left hcost hB.le).trans ?_
    rw [mul_add]
    exact (add_le_add hsum ho).trans_eq (by ring)
  have hmain := hlow he L hl hu S hs' hcard hr
  have htri := joint_transfer N L hl hh.1 hh.2.2 hX hR hcap S J hJ hfreq
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have ha : ∀ x ≤ N, |a x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (selectRows_le N S x).1]
    exact (selectRows_le N S x).2.trans ((le_abs_self _).trans (hw x hx))
  have hg : ∀ x ≤ N, |g x| ≤ Real.log N := by
    intro x _
    rw [abs_of_nonneg (roughWeight_nonneg hR _)]
    unfold roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact Real.log_natCast_nonneg _
  have h₁ := (abs_le.mp (hp a w w ha hw hw).1).1
  have h₂ := (abs_le.mp (hp a w w ha hw hw).2).1
  have h₃ := (abs_le.mp htri).1
  have h₄ := (abs_le.mp (hp a g w ha hg hw).2).2
  have h₅ := hk L hl hu J hjp hsumJ
  have h₆ := hstep L hl hu
  have hle := dominated_box N a (selectRows_le N S)
  have hz : 0 ≤ ε * (N:ℝ) * H N := by positivity
  dsimp only [g, R, a, ε, peakSize] at hmain h₁ h₂ h₃ h₄ h₅ h₆ hle hz ⊢
  linarith only [hmain,h₁,h₂,h₃,h₄,h₅,h₆,hle,hz]

theorem clear_reduction {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (hgood : ClearBlocks) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N → c * (N : ℝ) * (H N : ℝ) ≤ total N := by
  obtain ⟨c,hpos,ht⟩ := hgood
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.and (clear_lower hc hms hpos))
  refine ⟨c/512, by positivity, max 4 n, le_max_left .., ?_⟩
  intro N hN he
  obtain ⟨hg,hl⟩ := hn N (by omega)
  obtain ⟨L,hp,hL,hu,S,hs,hcard,hrow,hfreq⟩ := hg he
  exact hl he L hL hu S hs hcard hrow hfreq

end BilateralAnchor
