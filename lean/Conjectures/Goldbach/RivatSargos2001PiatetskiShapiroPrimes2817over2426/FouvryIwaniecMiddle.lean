import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FouvryIwaniecCut
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.LiuMiddleRange

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

private theorem fi_four_terms {x n h γ δ : ℝ} (hx : 1<x) (hδ : 0<δ)
    (hγ : γ≤1) (hmargin : 100*δ≤20*γ-17) (hh : h≤1-γ+δ)
    (hn : 1/2≤n) (hn' : n≤3*γ-2-16*δ) :
    fiFourth (x^n) (x^(h+1-n)) (x^(h+γ-n)) ≤ 4*x^(4*(1-2*δ)) := by
  have hp := zero_lt_one.trans hx
  have hs := four_term_middle_saving hδ hmargin hγ hh hn hn'
  have hv (i : Fin 4) := Real.rpow_le_rpow_of_exponent_le hx.le
    (mul_le_mul_of_nonneg_left (hs i) (by norm_num : (0:ℝ)≤4))
  have he : fiFourth (x^n) (x^(h+1-n)) (x^(h+γ-n)) =
      x^(4*fouvryIwaniecExponent γ h n 1) + x^(4*fouvryIwaniecExponent γ h n 0) +
      x^(4*fouvryIwaniecExponent γ h n 2) + x^(4*fouvryIwaniecExponent γ h n 3) := by
    simp only [fiFourth,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp,← Real.rpow_sub hp]
    apply congrArg₂ (·+·)
    · apply congrArg₂ (·+·)
      · apply congrArg₂ (·+·)
        · apply congrArg (fun r : ℝ => x^r)
          change _ = 4*(1+h-3*n/10)
          ring
        · apply congrArg (fun r : ℝ => x^r)
          change _ = 4*(h+(3+γ-n)/4)
          ring
      · apply congrArg (fun r : ℝ => x^r)
        change _ = 4*(3/4+3*h/4+n/4)
        ring
    · apply congrArg (fun r : ℝ => x^r)
      change _ = 4*(1+(3*h-γ)/4+n/10)
      ring
  rw [he]
  linarith only [hv 0,hv 1,hv 2,hv 3]

theorem fi_middle_rectangle {γ δ : ℝ} (hg : 0<γ) (hg1 : γ<1) (hδ : 0<δ)
    (hmargin : 100*δ≤20*γ-17) : ∃ C : ℝ, 0<C ∧ ∀ (M H N : ℕ),16≤M → 1≤H → 1≤N →
    let x := (M:ℝ)*N
    x^(1/2:ℝ)≤M → (M:ℝ)≤x^(3*γ-2-16*δ) → (H:ℝ)≤x^(1-γ+δ) →
    ∀ (a : ℕ → ℂ) (b : ℕ × ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖a m‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) → ‖fiSum γ M H N a b‖ ≤ C*x^(1-3*δ/2) := by
  obtain ⟨K,hK,h⟩ := fi_trilinear_fourth hg hg1
  let u := δ/8
  let B := 1+2/u
  have hu : 0<u := by dsimp [u]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  let C := 1+K*B^7*4
  have hC : 1≤C := by dsimp [C]; linarith only [show 0≤K*B^7*4 by positivity]
  refine ⟨C,by linarith,?_⟩
  intro M H N hM hH hN x hm hm' hh a b ha hb
  have hMp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have hHp : 0<(H:ℝ) := by exact_mod_cast hH
  have hNr : 1≤(N:ℝ) := by exact_mod_cast hN
  have hxM : (M:ℝ)≤x := le_mul_of_one_le_right hMp.le hNr
  have hx : 1<x := (by exact_mod_cast (by omega : 1<M) : (1:ℝ)<M).trans_le hxM
  have hp := zero_lt_one.trans hx
  let n := Real.logb x M
  let t := Real.logb x H
  have hxm : x^n = M := Real.rpow_logb hp hx.ne' hMp
  have hxh : x^t = H := Real.rpow_logb hp hx.ne' hHp
  have hxn : x^(1-n) = N := by rw [Real.rpow_sub hp,Real.rpow_one,hxm,div_eq_iff hMp.ne']; dsimp [x]; ring
  have hn₁ : 1/2≤n := (Real.le_logb_iff_rpow_le hx hMp).mpr hm
  have hn₂ : n≤3*γ-2-16*δ := (Real.logb_le_iff_le_rpow hx hMp).mpr hm'
  have ht : t≤1-γ+δ := (Real.logb_le_iff_le_rpow hx hHp).mpr hh
  have ht₀ : 0≤t := (Real.le_logb_iff_rpow_le hx hHp).mpr (by simpa using (show 1≤(H:ℝ) by exact_mod_cast hH))
  have hA : x^(t+1-n) = H*(N:ℝ) := by rw [show t+1-n=t+(1-n) by ring,Real.rpow_add hp,hxh,hxn]
  have hU : fiFrequency γ M H N = x^(t+γ-n) := by
    rw [fiFrequency,← hxm,← hxh,← hxn,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1; ring
  have hU₁ : 1≤fiFrequency γ M H N := hU ▸ Real.one_le_rpow hx.le (by linarith only [ht₀,hn₂,hg1,hδ])
  have Hbound := h M H N hM hH hN hU₁ a b ha hb
  have ht' : t≤1 := by linarith only [ht,hmargin,hg1,hg]
  have hHx : (H:ℝ)≤x := hxh ▸ (by simpa using Real.rpow_le_rpow_of_exponent_le hx.le ht')
  have hlog : 1+Real.log ((M:ℝ)*H*N) ≤ B*x^u := by
    have he : (M:ℝ)*H*N = x*(H:ℝ) := by dsimp [x]; ring
    rw [he,Real.log_mul hp.ne' hHp.ne']
    have hlog := Real.log_le_rpow_div hp.le hu
    have hx₁ := Real.one_le_rpow hx.le hu.le
    dsimp [B]
    rw [show (1+2/u)*x^u = x^u+2*(x^u/u) by ring]
    linarith only [hx₁,hlog,Real.log_le_log hHp hHx]
  have hlog₀ : 0≤1+Real.log ((M:ℝ)*H*N) := by
    have hh₁ : 1≤(H:ℝ) := by exact_mod_cast hH
    have hprod : x≤(M:ℝ)*H*N :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hMp.le hh₁) (Nat.cast_nonneg N)
    linarith only [Real.log_nonneg (hx.le.trans hprod)]
  have hfour := fi_four_terms hx hδ hg1.le hmargin ht hn₁ hn₂
  rw [hU,← hA] at Hbound
  have hfour' : fiFourth (M:ℝ) (x^(t+1-n)) (x^(t+γ-n)) ≤ 4*x^(4*(1-2*δ)) := hxm ▸ hfour
  have happ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog 7) hK.le)
    hfour' (by dsimp [fiFourth]; positivity) (by positivity)
  have hpow : K*(B*x^u)^7*(4*x^(4*(1-2*δ))) ≤ (C*x^(1-3*δ/2))^4 := by
    have he : K*(B*x^u)^7*(4*x^(4*(1-2*δ))) = (K*B^7*4)*x^(u*7+4*(1-2*δ)) := by
      rw [mul_pow,Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
      norm_num
      ring
    rw [he,mul_pow,← Real.rpow_mul_natCast hp.le]
    have hC₄ : C≤C^4 := le_self_pow₀ hC (by decide)
    apply mul_le_mul ((by dsimp [C]; linarith : K*B^7*4≤C).trans hC₄)
      (Real.rpow_le_rpow_of_exponent_le hx.le (by dsimp [u]; linarith)) (by positivity) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : 4≠0) (by positivity) (Hbound.trans (happ.trans hpow))

theorem fi_middle_product {γ δ : ℝ} (hg : 0<γ) (hg1 : γ<1) (hδ : 0<δ)
    (hmargin : 100*δ≤20*γ-17) : ∃ C : ℝ, 0<C ∧ ∀ (M H N lo hi : ℕ),16≤M → 1≤H → 1≤N →
    let x := (M:ℝ)*N
    x^(1/2:ℝ)≤M → (M:ℝ)≤x^(3*γ-2-16*δ) → (H:ℝ)≤x^(1-γ+δ) →
    ∀ (a c : ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖a m‖≤1) → (∀ n ∈ Ioc N (2*N), ‖c n‖≤1) →
    ∑ h ∈ Ico H (2*H), ‖∑ n ∈ Ioc N (2*N),c n*(∑ m ∈ Ioc M (2*M),
      if lo < m*n ∧ m*n ≤ hi then a m*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) else 0)‖ ≤ C*x^(1-δ) := by
  obtain ⟨K,hK,h⟩ := fi_middle_rectangle hg hg1 hδ hmargin
  let u := δ/2
  have hu : 0<u := by dsimp [u]; positivity
  refine ⟨(4+1/u)*K,by positivity,?_⟩
  intro M H N lo hi hM hH hN x hlo hhi hfreq a c ha hc
  have hMp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have hNr : 1≤(N:ℝ) := by exact_mod_cast hN
  have hxM : (M:ℝ)≤x := le_mul_of_one_le_right hMp.le hNr
  have hx : 1≤x := (by exact_mod_cast (by omega : 1≤M) : 1≤(M:ℝ)).trans hxM
  have hp := zero_lt_one.trans_le hx
  apply (fi_product_window γ M H N lo hi a c ha hc (by positivity : 0≤K*x^(1-3*δ/2)) (h M H N hM hH hN hlo hhi hfreq)).trans
  have hlog : 2+Real.log (2*(M:ℝ)+1) ≤ (4+1/u)*x^u := by
    have hz := Real.log_le_log (by positivity : 0<2*(M:ℝ)+1) (by linarith : 2*(M:ℝ)+1≤3*x)
    rw [Real.log_mul (by norm_num) hp.ne'] at hz
    rw [show (4+1/u)*x^u=4*x^u+x^u/u by ring]
    linarith only [hz,Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ)),Real.log_le_rpow_div hp.le hu,
      Real.one_le_rpow hx hu.le]
  apply (mul_le_mul_of_nonneg_right hlog (by positivity : 0≤K*x^(1-3*δ/2))).trans_eq
  rw [show 1-δ=u+(1-3*δ/2) by dsimp [u]; ring,Real.rpow_add hp]
  ring

/-- With the rank decomposition's admissible alpha, the longer-free-variable
    option clears the lower endpoint needed to swap the two factors. -/
theorem fi_rank_orientation_margin {γ α : ℝ} (hg : 2426/2817 < γ) (ha : α≤1/6) :
    ∃ δ : ℝ,0<δ ∧ 100*δ≤20*γ-17 ∧ 3*(1-γ)+20*δ < (1-α)/2 := by
  refine ⟨(γ-31/36)/100,by linarith,by linarith,by linarith⟩

end
end RivatSargos2001
