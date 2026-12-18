import Mathlib

open Filter Finset
namespace AP11
noncomputable def band (K : ℕ) (α β : ℝ) : Finset ℕ :=
  ⌊β*K⌋₊.primesLE \ ⌊α*K⌋₊.primesLE

lemma band_mem {K p : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : p ∈ band K α β) :
    α*K < p ∧ (p:ℝ) ≤ β*K ∧ p.Prime := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp h
  obtain ⟨hpu,hp⟩ := Nat.mem_primesLE.mp hu
  have hpl : ⌊α*K⌋₊ < p := lt_of_not_ge (fun h' => hl (Nat.mem_primesLE.mpr ⟨h', hp⟩))
  exact ⟨(Nat.floor_lt (by positivity)).mp hpl,
    (Nat.le_floor_iff (by positivity)).mp hpu,hp⟩

lemma count : ∃ N : ℕ, 4 ≤ N ∧ ∀ K : ℕ, N ≤ K →
    ∀ α β : ℝ, 1/2 ≤ α → β ≤ 1 → 1/8 ≤ β-α →
    1/1000*(K:ℝ)/Real.log K ≤ (band K α β).card := by
  have he := Chebyshev.tendsto_theta_div_atTop
  have hlim : ∀ᶠ x : ℝ in atTop, 99/100 < Chebyshev.theta x / x ∧
      Chebyshev.theta x / x < 101/100 :=
    (he.eventually (lt_mem_nhds (by norm_num : (99:ℝ)/100 < 1))).and
      (he.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 101/100)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hlim
  refine ⟨max 4 ⌈2*T⌉₊, le_max_left _ _, ?_⟩
  intro K hK α β hα hβ hg
  obtain ⟨h4,hKT⟩ := max_le_iff.mp hK
  have hK4 : (4:ℝ) ≤ K := by exact_mod_cast h4
  have hKT' : 2*T ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.mpr hKT)
  have ha : 0 < α := by linarith
  have hb : 0 < β := by linarith
  have hk : 0 < (K:ℝ) := by linarith
  have hgap := mul_le_mul_of_nonneg_right hg hk.le
  have hu := mul_le_mul_of_nonneg_right hβ hk.le
  have hl := mul_le_mul_of_nonneg_right hα hk.le
  have hA := (div_lt_iff₀ (show 0 < α*K by positivity)).mp (hT (α*K) (by linarith)).2
  have hB := (lt_div_iff₀ (show 0 < β*K by positivity)).mp (hT (β*K) (by linarith)).1
  have htheta : 1/1000*(K:ℝ) ≤ Chebyshev.theta (β*K)-Chebyshev.theta (α*K) := by
    linarith only [hA,hB,hgap,hu,hk]
  have hsub : ⌊α*K⌋₊.primesLE ⊆ ⌊β*K⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith : α*K ≤ β*K))
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff_eq_sub hsub] at htheta
  have hc := sum_le_card_nsmul (band K α β) (fun p => Real.log (p:ℝ)) (Real.log K)
    (fun p hp => by
      obtain ⟨_, hp', hpr⟩ := band_mem ha hb hp
      have hpos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact Real.log_le_log hpos (hp'.trans (by linarith)))
  rw [nsmul_eq_mul] at hc
  exact (div_le_iff₀ (Real.log_pos (by linarith))).mpr (htheta.trans hc)

noncomputable def mode (h u : ℝ) : ℂ :=
  if h = 0 then Complex.I * u else (Complex.exp (Complex.I * ((h*u:ℝ):ℂ))-1)/(h:ℂ)

lemma modes (h u : ℝ) (hh : |h| ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u/2 ≤ ‖mode h u‖ ∧ ‖mode h u‖ ≤ u := by
  by_cases h0 : h = 0
  · simp only [mode, h0, ↓reduceIte, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hu, one_mul]
    constructor <;> linarith
  rw [mode, ite_eq_right h0, norm_div, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hab : |h*u/2| = |h| * u/2 := by rw [abs_div, abs_mul, abs_of_nonneg hu, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hup : |h*u/2| ≤ Real.pi/2 := by
    rw [hab]
    linarith [mul_le_mul_of_nonneg_right hh hu, Real.pi_gt_three]
  have hpi : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hlo := (mul_le_mul_of_nonneg_right hpi (abs_nonneg _)).trans (Real.mul_abs_le_abs_sin hup)
  have hhi : |Real.sin (h*u/2)| ≤ |h*u/2| := Real.abs_sin_le_abs
  exact ⟨(le_div_iff₀ (abs_pos.mpr h0)).mpr (by linarith only [hab,hlo]),
    (div_le_iff₀ (abs_pos.mpr h0)).mpr (by linarith only [hab,hhi])⟩
end AP11

open AP11
theorem Conjectures.TriangleLogSaving.Am11 : (open MeasureTheory in
open scoped Classical in
let E := fun r : ℝ => Complex.exp (Complex.I * r)

∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ K : ℕ, N ≤ K →
∀ (h : ℝ), |h| ≤ 1 → ∀ a b : ℂ, ‖a‖ + ‖b‖ = 1 →
let P := (Finset.Ioc (K/2) K).filter Nat.Prime
let u := fun p : ℕ => Real.log ((K:ℝ) / p)
let D := fun p => if h = 0 then Complex.I * u p else (E (h*u p)-1)/(h:ℂ)
κ * K / Real.log K ≤ ((P.filter (fun p => κ ≤ ‖a+b*D p‖)).card : ℝ)) := by
  intro E
  obtain ⟨N, hN, hcnt⟩ := AP11.count
  refine ⟨1/1000, by norm_num, N, hN, ?_⟩
  intro K hK h hh a b hab P u D
  have hk4 : (4:ℝ) ≤ K := by exact_mod_cast (hN.trans hK)
  have hk0 : 0 < (K:ℝ) := by linarith
  have good : ∀ α β : ℝ, 1/2 ≤ α → β ≤ 1 → 1/8 ≤ β-α →
      (∀ p : ℕ, 0 < (p:ℝ) → α*K < p → (p:ℝ) ≤ β*K →
        u p/2 ≤ ‖D p‖ → ‖D p‖ ≤ u p → 1/1000 ≤ ‖a+b*D p‖) →
      1/1000 * (K:ℝ) / Real.log K ≤
        ((P.filter (fun p => (1:ℝ)/1000 ≤ ‖a+b*D p‖)).card : ℝ) := by
    intro α β ha hb hg ht
    refine (hcnt K hK α β ha hb hg).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro p hpm
    obtain ⟨hlo,hhi,hpr⟩ := band_mem (by linarith) (by linarith) hpm
    have hp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hp1 : (p:ℝ) ≤ K := hhi.trans (by linarith [mul_le_mul_of_nonneg_right hb hk0.le])
    have hp2 : (K:ℝ) < p*2 := by linarith [mul_le_mul_of_nonneg_right ha hk0.le]
    have hpu : p ≤ K := by exact_mod_cast hp1
    have hpl : K/2 < p := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by exact_mod_cast hp2)
    have hup : u p ≤ 1 := by
      have hu : (K:ℝ)/p ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
      exact (Real.log_le_sub_one_of_pos (by positivity : 0 < (K:ℝ)/p)).trans (by linarith)
    have hlow : 0 ≤ u p := Real.log_nonneg ((one_le_div hp).mpr hp1)
    obtain ⟨h1,h2⟩ := modes h (u p) hh hlow hup
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpl,hpu⟩, hpr⟩, ht p hp hlo hhi h1 h2⟩
  by_cases lhs : ‖a‖ ≤ ‖b‖/6
  · apply good (1/2) (5/8) le_rfl (by norm_num) (by norm_num)
    intro p hp _ hp' hlo _
    have hlu : 3/8 ≤ u p := by
      have h1 : ((K:ℝ)/p)⁻¹ ≤ 5/8 := by
        rw [inv_div]
        exact (div_le_iff₀ hk0).mpr hp'
      exact le_trans (by linarith) (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (K:ℝ)/p))
    have hh1 := norm_sub_norm_le (b*D p) (-a)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul] at hh1
    have hh2 := mul_le_mul_of_nonneg_left (show 3/16 ≤ ‖D p‖ by linarith) (norm_nonneg b)
    linarith only [hh1,hh2,lhs,hab]
  · apply good (7/8) 1 (by norm_num) le_rfl (by norm_num)
    intro p hp hp' _ _ hhi
    have hlu : u p ≤ 1/7 := by
      have h1 : (K:ℝ)/p ≤ 8/7 := (div_le_iff₀ hp).mpr (by linarith)
      exact (Real.log_le_sub_one_of_pos (by positivity : 0 < (K:ℝ)/p)).trans (by linarith)
    have hh1 := norm_sub_norm_le a (-(b*D p))
    rw [sub_neg_eq_add, norm_neg, norm_mul] at hh1
    have hh2 := mul_le_mul_of_nonneg_left (hhi.trans hlu) (norm_nonneg b)
    linarith only [hh1,hh2,lhs,hab]
