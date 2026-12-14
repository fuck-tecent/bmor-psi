import Conjectures.Goldbach.BwSphereMeanSquare.Prime.ArcsProduct

namespace SpBWA
open Finset SpBW Real
namespace Farey

variable {C X H : ℝ} (f : Frame C X H)
include f

theorem omitted {I J : Finset ℕ} (hi : OK C X H I) (hj : OK C X H J)
    {q : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H / √X) (hg : Q H < q) (β : ℝ) :
    ‖model I q β * model J q β‖ ≤ cap C X ^ 2 * H * √H := by
  have hc := f.cp
  have hh := f.hp
  have hl := f.lo
  have hq' : √H ≤ (q:ℝ)^2 := by
    rw [← f.powD]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (show Q H + 1 ≤ q from hg))) 2
  have ht := f.c_bound' hp (hq.trans f.uh)
  have hs : (|c q| * C * √H)^2 ≤ cap C X ^ 2 * √H := by
    calc
      _ = |c q| ^ 2 * C ^ 2 * H := by rw [mul_pow,mul_pow,sq_sqrt hh.le]
      _ ≤ |c q| ^ 2 * C ^ 2 * ((q:ℝ)^2 * √H) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_self_sqrt hh.le).symm.le.trans (mul_le_mul_of_nonneg_right hq' (sqrt_nonneg _))
      _ = (|c q| * q)^2 * C^2 * √H := by ring
      _ ≤ (16 * log X)^2 * C^2 * √H := by gcongr ?_ ^ 2 * C^2 * √H; linarith only [ht,hl]
      _ = cap C X ^ 2 * √H := by rw [cap]; ring
  rw [model,model,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (|c q| * (C * H)) * (|c q| * (C * H)) := by
      gcongr
      · exact v_le hi _
      · exact v_le hj _
    _ = (|c q| * C * √H)^2 * H := by rw [mul_pow, sq_sqrt hh.le]; ring
    _ ≤ (cap C X ^ 2 * √H) * H := mul_le_mul_of_nonneg_right hs hh.le
    _ = _ := by ring

theorem remainder {I J : Finset ℕ} (hi : OK C X H I) (hj : OK C X H J)
    {x : ℝ} {q a : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H / √X) (haq : a ∈ R q)
    {β : ℝ} {k : ℤ} (he : x = (a:ℝ)/q + β + k)
    (hs : |β| * q * (H / √X) ≤ 1) :
    ‖model I q β * model J q β - M H I J x‖ ≤
      cap C X ^ 2 * H * √H + (cap C X ^ 2 * H * √H + cap C X ^ 2 * H * √X) := by
  have hh := f.hp
  have htail := tail_bound f hi hj hq haq he hs
  rw [mod_sum]
  by_cases h : q ≤ Q H
  · have hin : (⟨q,a⟩ : Point) ∈ W H := memW.mpr ⟨⟨hp,h⟩,haq⟩
    rw [← add_sum_erase _ _ hin, part_eq he, sub_add_cancel_left, norm_neg]
    exact htail.trans (le_add_of_nonneg_left (by positivity))
  · have hout : (⟨q,a⟩ : Point) ∉ W H := fun hh => h (memW.mp hh).1.2
    rw [erase_eq_of_notMem hout] at htail
    exact (norm_sub_le ..).trans (add_le_add (omitted f hi hj hp hq (lt_of_not_ge h) β) htail)

theorem remainder_le :
    cap C X ^ 2 * H * √H + (cap C X ^ 2 * H * √H + cap C X ^ 2 * H * √X)
    ≤ ((16*C)^2 * (2*C+1)) * log X ^ 6 * H * √X := by
  have hc := f.cp
  have hh := f.hp
  have hl := f.lo
  calc
    _ ≤ cap C X ^ 2 * H * (C * √X) +
      (cap C X ^ 2 * H * (C * √X) + cap C X ^ 2 * H * √X) := by
        gcongr <;> exact f.ds
    _ = ((16*C)^2 * (2*C+1)) * log X ^ 2 * H * √X := by rw [cap]; ring
    _ ≤ _ := by gcongr; norm_num

end Farey
open Farey

theorem arcs (C K : ℝ) (hc : 4 ≤ C) (hk : 1 ≤ K) (ha : Approx C K) :
  ∃ L X₀ : ℝ, 0 < L ∧ 16 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
    ∀ I J : Finset ℕ, OK C X H I → OK C X H J → ∀ x : ℝ,
      ‖P I x * P J x - M H I J x‖ ≤ L * Real.log X ^ 6 * H * Real.sqrt X := by
  refine ⟨(4 * K ^ 2 + 32 * K * C) + ((16*C)^2 * (2*C+1)), max 16 (C+3),
    by positivity, le_max_left .., ?_⟩
  intro X H hx hs hh I J hi hj x
  have f : Frame C X H := ⟨hc,(max_le_iff.mp hx).1,(max_le_iff.mp hx).2,hs,hh⟩
  obtain ⟨q,a,hp,hq,haq,β,k,he,hb,ht⟩ := approximate x _ f.uo
  have p := product_bound f hk ha hi hj hp hq haq he hb ht
  have t := (remainder f hi hj hp hq haq he ht).trans (remainder_le f)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (model I q β * model J q β) _).trans
    ((add_le_add p t).trans_eq (by ring))

end SpBWA
