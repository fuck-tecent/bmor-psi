import Conjectures.Goldbach.Ogp14SixEnergy.Part8Small
import Conjectures.Goldbach.Ogp14SixEnergy.Part7Weights

open FiniteLevel Artin Real Filter Finset SixShift
open scoped Classical
noncomputable section
namespace SixEnergy

lemma w_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ w p :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)

lemma pole {l : ℕ} (hl : l.Prime) :
    exp (2 * (4 * log l)) / mult l ≤ 2 * ((l:ℝ)+1) := by
  have h : 2 ≤ (l:ℝ) := by exact_mod_cast hl.two_le
  have h' : (0:ℝ) < l := by linarith
  rw [show 2 * (4 * log l) = (8:ℕ) * log l by push_cast; ring, ← log_pow, exp_log (by positivity),
    div_le_iff₀ (mult_pos hl), mult]
  have hsq : (l:ℝ)^2 ≤ 2*((l:ℝ)+1)*(l-1) := by nlinarith
  convert mul_le_mul_of_nonneg_right hsq (pow_nonneg h'.le 6) using 1 <;> ring

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
  (P : Fin 6 → (Curve W).Point) (hi : Free P)
include hi

theorem central {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    Selected P x H A S f →
    (∑ p ∈ S, w p * scale f p ^ (-2 : ℝ)) ≤ (sharp+ε)*H := by
  obtain ⟨u,hu,_,hneg⟩ := negative_moment ha he
  obtain ⟨C,hC,L,h⟩ := test_sum P hi u hu
  filter_upwards [hneg (3*C) (max (exp (1/u)) L)] with H hH
  filter_upwards [hH, eventually_ge_atTop (H+L+4*A+1)] with x hx hx'
  intro S f hs
  have hm (p) (hp : p ∈ S) : w p * scale f p ^ (-2:ℝ) = SixShift.mass p (f p) := by
    obtain ⟨hp',_,_,hl,_⟩ := hs.1 p hp
    rw [mass_eq hp'.pos hl.pos, Real.rpow_neg (by unfold scale; positivity), Real.rpow_two]
    rfl
  rw [sum_congr rfl hm]
  apply hx S f hs.1
  intro l hl hle
  obtain ⟨hlog,hL⟩ := max_le_iff.mp hle
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have ht : 1 ≤ u * (4*log l) := by
    have h1 := (le_log_iff_exp_le hl0).mpr hlog
    rw [mul_comm, ← div_le_iff₀ hu]
    linarith [div_pos zero_lt_one hu]
  apply (h l hl (by exact_mod_cast hL) _ ht _ ?_).trans
  · have hb := mul_le_mul_of_nonneg_left (pole hl) hC.le
    rw [← mul_div_assoc] at hb
    linarith only [hb]
  intro p hp
  obtain ⟨hS,heq⟩ := mem_filter.mp hp
  obtain ⟨hp',ha',_,_,he⟩ := hs.1 p hS
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  refine ⟨hp',by exact_mod_cast (show (L:ℝ) ≤ p by linarith [log_le_sub_one_of_pos hp0]),
    ?_,heq ▸ hs.2 p hS⟩
  intro eq
  rw [heq,eq] at he
  rw [eq] at ha'
  linarith [(abs_le.mp he).1, Nat.cast_nonneg (α := ℝ) L]

omit hi [(Rational W).IsElliptic] in
lemma clip_negative {A x H : ℝ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧
      ¬ Cutoff.ok P (f p) p ∧ exp (-A) ≤ scale f p) :
    let T := S.filter fun p => scale f p ≤ exp A
    Selected P x H A T f ∧
      (∑ p ∈ S, w p * (min (scale f p) (exp A)) ^ (-2:ℝ)) ≤
        (∑ p ∈ T, w p * scale f p ^ (-2:ℝ)) +
        (∑ p ∈ band (x-H) x, w p) * (exp A)^(-2:ℝ) := by
  intro T
  have sub : S ⊆ band (x-H) x := by
    intro p hp
    obtain ⟨hp',hl,hr,_⟩ := hs p hp
    exact mem_band.mpr ⟨hp',hl,hr⟩
  constructor
  · refine ⟨?_,fun p hp => (hs p (mem_filter.mp hp).1).2.2.2.2.1⟩
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp',hl,hr,hf,_,ha⟩ := hs p hp
    refine ⟨hp',hl,hr,hf,?_⟩
    have h1 := log_le_log (exp_pos _) ha
    have h2 := log_le_log ((exp_pos _).trans_le ha) hb
    have eq : log (scale f p) = log (f p) - (1:ℝ)/4 * log p := by
      have hpp : (0:ℝ) < p := by exact_mod_cast hp'.pos
      have hff : (0:ℝ) < f p := by exact_mod_cast hf.pos
      rw [scale,log_div hff.ne' (by positivity),log_rpow hpp]
    rw [eq,log_exp] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => w_nonneg (mem_band.mp hp).1))
    (Real.rpow_nonneg (exp_pos _).le (-2:ℝ))))
  unfold T
  rw [sum_filter, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  split
  next h =>
    rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (w_nonneg (hs p hp).1) (by positivity))
  next h => rw [min_eq_right (le_of_not_ge h), zero_add]

theorem negative (_hj : NonCM W) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧
      ¬ Cutoff.ok P (f p) p ∧ exp (-A) ≤ scale f p) →
    (∑ p ∈ S, w p * (min (scale f p) (exp A)) ^ (-2:ℝ)) ≤ (sharp+ε)*H := by
  have ht : Tendsto (fun a : ℝ => (exp a)^(-2:ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp tendsto_exp_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)),
    eventually_ge_atTop 0] with A hA ha
  filter_upwards [central P hi ha (half_pos he),band_cap,eventually_ge_atTop 0] with H hc hb hH
  filter_upwards [hc,hb] with x hx hband
  intro S f hs
  obtain ⟨hT,hclip⟩ := clip_negative P S f hs
  apply hclip.trans
  refine (add_le_add (hx _ _ hT) (mul_le_mul_of_nonneg_right hband (by positivity))).trans ?_
  change exp A ^ (-2:ℝ) < ε/4 at hA
  linarith only [mul_le_mul_of_nonneg_left hA.le hH]

end SixEnergy
