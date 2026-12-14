import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitCost

/-! The pair estimate for distinct short variables without large common or square factors. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


open ArithmeticFunction
variable {b : ℕ} {S r : ℝ}

theorem total_abs (p : Pad x M N Q c b a) (ht : ‖majorHat 0‖ ≤ L x) (hm : Short N c a m) :
    ‖total M Q c b n m a S r‖ ≤ M*L x^4 := by
  have hE : ∀ u ∈ units Q c b n m a, eligible Q n m a u := by
    intro u hu
    obtain ⟨h,h1,h2,_,_,h3,_⟩ := mem_filter.mp hu
    exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,h1,h2,
      h3.of_dvd_left (Nat.gcd_dvd_left _ _)⟩
  unfold total
  refine (norm_sum_le _ _).trans ?_
  simpa using cost_left (S:=S) (r:=r) p ht hm hE (k:=1) (by decide) (fun _ _ => one_dvd _)

private theorem save_cost {A R U : ℝ} {k : ℕ} (hu : 100 ≤ U) (hi : U < k) (hR : 0 ≤ R)
    (h : 0 < k → A ≤ R/k) : A ≤ R/U := by
  have hp : 0 < U := by linarith
  exact (h (Nat.cast_pos.mp (hp.trans hi))).trans (div_le_div_of_nonneg_left hR hp hi.le)

theorem large_factor (p : Pad x M N Q c b a) (ht : ‖majorHat 0‖ ≤ L x)
    (hn : Short N c a n) (hm : Short N c a m) (hg : g.Coprime a.natAbs)
    (hl : W x < (g:ℝ) ∨ W x < (e:ℝ) ∨ W x < (f:ℝ)) :
    ‖mass M Q c b n m g e f a S r‖ ≤ M*L x^4/W x := by
  have hE : ∀ u ∈ pairs Q c b n m g e f, eligible Q n m a u := by
    intro u hu
    obtain ⟨h,h0,h1,h2,_⟩ := mem_filter.mp hu
    exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,h1,h2,h0.symm ▸ hg⟩
  unfold mass
  refine (norm_sum_le _ _).trans ?_
  have hu := p.wlo
  generalize W x = U at hu hl ⊢
  rcases hl with h|h|h
  · refine save_cost (k:=g) hu h (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans p.lone) 4)) fun hk => cost_left p ht hm hE hk ?_
    intro u hu
    rw [← (mem_filter.mp hu).2.1]
    exact Nat.gcd_dvd_left _ _
  · refine save_cost (k:=e) hu h (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans p.lone) 4)) fun hk => cost_left p ht hm hE hk ?_
    intro u hu
    obtain ⟨_,hg',_,_,_,_,he,_⟩ := mem_filter.mp hu
    exact he.trans (Nat.div_dvd_of_dvd (hg' ▸ Nat.gcd_dvd_left u.1 u.2))
  · refine save_cost (k:=f) hu h (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans p.lone) 4)) fun hk => cost_right p ht hn hE hk ?_
    intro u hu
    obtain ⟨_,hg',_,_,_,_,_,hf⟩ := mem_filter.mp hu
    exact hf.trans (Nat.div_dvd_of_dvd (hg' ▸ Nat.gcd_dvd_right u.1 u.2))
private theorem neat {T U : ℝ} (h : 1 ≤ T) (hU : U = T^10000) :
    (M:ℝ) / U^17000 ≤ M*T^4/U := by
  have hu : 1 ≤ U := hU.symm ▸ one_le_pow₀ h
  refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity)
      (le_self_pow₀ hu (by decide : 17000 ≠ 0))) ?_
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg M)
      (one_le_pow₀ h)) (by positivity)

private theorem mob_norm (e : ℕ) : ‖(moebius e:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n:=e)

private theorem count_save {α : Type*} {A : Finset α} {f : α → ℂ} {T R : ℝ}
    (ha : (A.card:ℝ) ≤ T) (hr : 0 ≤ R) (h : ∀ u ∈ A, ‖f u‖ ≤ R) :
    ‖∑ u ∈ A, f u‖ ≤ T * R := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hr

private theorem pay {T U : ℝ} (h : 1 ≤ T) (hU : U = T^10000) :
    T*(T*(T*(M*T^4/U))) ≤ M / T^9993 := by
  subst U
  rw [show 10000 = 7+9993 from rfl,pow_add]
  have hp := zero_lt_one.trans_le h
  field_simp
  exact le_rfl

theorem total_save : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b n m : ℕ} {a : ℤ},
    Pad x M N Q c b a → Short N c a n → Short N c a m → n ≠ m →
    clear x n → (n.gcd m:ℝ) ≤ W x → ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    ‖total M Q c b n m a S r‖ ≤ M / L x ^ 9993 := by
  filter_upwards [small_factors,tendsto_L.eventually (eventually_ge_atTop ‖majorHat 0‖)] with x hx ht
  intro M N Q c b n m a p hn hm hne hsq hgc S r hs hs' hr
  have hu := p.lone
  have hux : N ≤ x := (Nat.le_mul_of_pos_left _ p.box.hm).trans p.box.hi
  have hau := p.tau _ (p.asq.trans (Nat.pow_le_pow_right
      (show 0 < x by have := p.box.hx;omega) (by decide : 2 ≤ 10)))
  have hdu : delta n m ≤ x^10 := by
    have hd : delta n m ≤ N := by
      unfold delta
      have := hn.hi
      have := hm.hi
      omega
    exact hd.trans (hux.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
  have hcost : 0 ≤ (M:ℝ)*L x^4/W x :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hu) 4))
      ((by norm_num : (0:ℝ) ≤ 100).trans p.wlo)
  rw [by_gcd p.qpos hne]
  refine le_trans ?_ (pay (M:=M) (U:=W x) hu rfl)
  have hL := zero_le_one.trans hu
  refine count_save ((Nat.cast_le.mpr (card_filter_le _ _)).trans (p.tau _ hdu))
    (mul_nonneg hL (mul_nonneg hL hcost)) ?_
  intro g hg
  obtain ⟨hg',hga⟩ := mem_filter.mp hg
  rw [expansion p.basic.ha hga]
  refine count_save hau (mul_nonneg hL hcost) (fun e he => count_save hau hcost fun f hf => ?_)
  rw [norm_mul,norm_mul]
  have hh : ‖(moebius e:ℂ)‖ * ‖(moebius f:ℂ)‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (mob_norm e)).trans (mob_norm f)
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  by_cases h : W x < (g:ℝ) ∨ W x < (e:ℝ) ∨ W x < (f:ℝ)
  · exact large_factor p ht hn hm hga h
  push Not at h
  have hg₀ := Nat.pos_of_mem_divisors hg'
  have hgd : (g:ℤ) ∣ (n:ℤ)-m := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hg')
  exact (hx p hn hm hne hsq hgc hgd hg₀ h.1 he hf h.2.1 h.2.2 hs hs' hr).trans
    (neat hu rfl)

end Frame

end TDAP.Complete
end
