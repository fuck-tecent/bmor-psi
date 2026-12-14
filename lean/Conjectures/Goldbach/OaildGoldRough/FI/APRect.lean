import Conjectures.Goldbach.OaildGoldRough.FI.APCommonDefs
import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APRect.lean, Apache-2.0. -/

/-!
# From moving residue rectangles to the common bilinear estimate

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 010 and 011 (Apache-2.0). The scale bounds use the top H of the
dyadic interval. The retained cell gives the sharper product cutoff
at L. Coprimality of the rightmost factor is imposed on its coefficient.
-/

noncomputable section
namespace FIGold
open Filter Finset ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace Rect

private lemma factor {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ} (h : APFactor J k x α β) :
    FactorPair J k x α β := by
  refine ⟨h.1, fun n => ⟨(h.2 n).1, fun hn => (h.2 n).2 ?_⟩⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (53 : ℝ) / 100 - x ≤ 14 / 25 - x by linarith))).trans_lt hn

private lemma rmax {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : APFactor J k x α β)
    (hn : r4Sum k (Q,D,R) piece α β u v ≠ 0) :
    (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) := by
  unfold r4Sum hbTest at hn
  obtain ⟨p, hsl, hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp, htag⟩ := mem_filter.mp hsl
  have hb := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hh := (mem_Ioc.mp hb).1
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta, he] at hw
  obtain ⟨hd, _, ht, _, _⟩ := r3_factors (2^k) hh
  obtain ⟨_, h₆, _⟩ := r4_dyad_range ht
  simp only [r4Tag, Prod.mk.injEq] at htag
  rw [← htag.2.2]
  exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
    (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))

private lemma bound {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
      ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : APFactor J k x α β)
    (u v : ℕ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v‖ ≤
      ((k:ℝ)+1)^3 * C := by
  rw [r4_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r4Sum k t piece α β u v‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r4Sum k (Q,D,R) piece α β u v = 0
    · rwa [hn, norm_zero]
    have hs := r4_scale_of_ne (factor hf) hn
    obtain ⟨h₁, h₂⟩ := r4_coefficients (D := D) (R := R) (factor hf) hu hv
    rw [r4_form_eq (factor hf) hs]
    exact h Q D R hs (rmax hf hn) _ _ (fun q _ d _ => h₁ q d) h₂
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered L h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      APTest J k L x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk L x F hf α β hα u v hu hv
  have := Real.log_natCast_nonneg (2^k)
  exact (bound (by positivity) hf α β hα u v hu hv).trans hk

private lemma inside {d H L P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping H P univ p t j) (hH : 1 < H)
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    (f g : Fin d → ℕ → ℝ) :
    Inside L (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  let s : Finset (Fin d) := univ
  have hs : t ⊆ s := hg.sub
  have ha (i : Fin d) :
      R3Band H (P+2) 1 (r3SBase H (P+2) p i) (r3Smooth H (P+2) (p i).1 (f i)) :=
    r3_smooth_band hH _ _ _
  have hb (i : Fin d) :
      R3Band H (P+2) 1 (r3TBase H (P+2) p i) (r3Rough H (P+2) (p i).2 (g i)) :=
    r3_rough_band hH _ _ _
  have hn := r3_band_prod t (fun i _ => hb i)
  have hm := (r3_band_prod s (fun i _ => ha i)).mul (r3_band_prod (s \ t) (fun i _ => hb i))
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hs,two_mul]
  have hmn : (m:ℝ)*n < L := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc]
    have he := r3_group_product hs (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hcut
  exact_mod_cast hmn

private def rightMask (L : ℕ) (ell : ℕ → ℕ → ℂ) (d r : ℕ) :=
  if L.Coprime r then ell d r else 0

private lemma mask_weight {J D R H : ℕ} (L : ℕ) {ell : ℕ → ℕ → ℂ}
    (he : R4Lambda J D R H ell) : R4Lambda J D R H (rightMask L ell) := by
  intro d hd r hr
  unfold rightMask
  split
  · exact he d hd r hr
  · rw [norm_zero]
    positivity

private lemma mask_units (L : ℕ) (ell : ℕ → ℕ → ℂ) : RightUnits L (rightMask L ell) := by
  intro d r h
  by_contra hn
  exact h (ite_eq_right hn)

private lemma cut (H L Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (F : ArithmeticFunction ℝ) :
    r4Form H Q D R γ ell (fun r => apCentered L r F) =
      moveForm H L Q D R γ (rightMask L ell) (fun r => hbCentered L r F) := by
  unfold r4Form moveForm qBand dBand
  simp only [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Nat.Coprime L q
  · rw [ite_eq_left hq]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Nat.Coprime L d
    · rw [ite_eq_left hd]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : Nat.Coprime L r
      · have hc : Nat.Coprime L (q*(d*r)) := Nat.coprime_mul_iff_right.mpr
          ⟨hq,Nat.coprime_mul_iff_right.mpr ⟨hd,hr⟩⟩
        simp only [rightMask,apCentered,apKernel,hbCentered,ite_eq_left hr,ite_eq_left hc]
      · have hc : ¬ Nat.Coprime L (q*(d*r)) := fun h =>
          hr (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp h).2).2
        simp [rightMask,apCentered,apKernel,hc,hr]
    rw [ite_eq_right hd]
    refine sum_eq_zero fun r _ => ?_
    simp [apCentered,apKernel,Nat.coprime_mul_iff_right,hd]
  rw [ite_eq_right hq]
  refine sum_eq_zero fun d _ => sum_eq_zero fun r _ => ?_
  simp [apCentered,apKernel,Nat.coprime_mul_iff_right,hq]

private lemma form_eq {H L P M N : ℕ} {B A : ArithmeticFunction ℝ}
    (hHL : H ≤ 2*L) (h₂ : 2 ∈ r3Primes H)
    (hp : R4Physical H P M N B A) (hi : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    r4Form H Q D R γ ell (fun r => apCentered L r (B*A)) =
      moveForm H L Q D R γ (rightMask L ell) (r4Rect L M N B A) := by
  have hM : 4*M ≤ H :=
    (Nat.mul_le_mul_right _ hp.short).trans ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 4*N ≤ H := (Nat.mul_le_mul_left _ hp.order).trans hM
  have ho : ∀ n, A n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  rw [cut]
  exact congrArg (moveForm H L Q D R γ (rightMask L ell))
    (funext (r4_rect_eq (by omega : 2*M ≤ L) (by omega : 2*N ≤ L) hp.right hp.left ho hi))

end Rect

/-- One moving residue estimate controls both retained convolutions. -/
theorem ap_common_of_move (h : MoveW) : APCommon := by
  intro hgrh J P a
  obtain ⟨Good, hgood, hw⟩ := h hgrh J P (a+4)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hw, Rect.collect J a, hp.eventually hgood, hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with k hw hc hv h₂ hh hl
  intro L heven hlo hhi
  dsimp only [APCommonAt]
  intro d _ p t j hg hcut f g hf hg'
  apply hc
  intro Q D R hs hR γ ell hγ he
  have hphys := hg.physical hh hl hf hg'
  have hi := Rect.inside hg hh hcut f g
  have hshort := hv d P p t j hg g hg'
  rw [Rect.form_eq hlo h₂ hphys hi Q D R γ ell]
  exact hw L heven hlo hhi _ _ _ _ hphys hi hshort Q D R hs hR γ _
    hγ (Rect.mask_weight L he) (Rect.mask_units L ell)

end FIGold
