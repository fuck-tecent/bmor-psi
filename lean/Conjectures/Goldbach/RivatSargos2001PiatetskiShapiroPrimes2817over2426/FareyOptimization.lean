import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ClassicalGapBlock
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SharpRowTest
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DenominatorWeights

namespace RivatSargos2001
open Finset
open scoped Classical
noncomputable section

/-- The long fifth derivative test on the full stationary block, uniform in the
    rational slope and both of the Fourier heights. -/
theorem rs_sharp_gap_block {γ η : ℝ} (hg : 1/2 ≤ γ) (hg1 : γ < 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {H N h k a b : ℕ} {lo hi δ ξ M W : ℝ} {V : Set ℝ},
    let m := (a:ℝ)/b
    let U := δ*H*(N:ℝ)^γ
    let K := ((b:ℝ)/N)^5*(δ*H*(M*N)^γ)
    let weight := C*(2*(N:ℝ))^η*((rsLambdaConstant γ (γ/2) 528*K)^(7/192:ℝ) +
      ((b:ℝ)/N)*(rsLambdaConstant γ 2 (1/20)*K)^(-(77/192:ℝ)))
    0 < N → 0 < H → a.Coprime b → 0 < a → 0 < b → b ≤ N → 0 < M → 0 < W →
    M ≤ lo → hi ≤ 2*M → lo ≤ hi → Set.OrdConnected V → 0 < δ → δ ≤ 1 →
    h ∈ Ico H (2*H) → k ∈ Ico H (2*H) →
    33*δ < ε*m → |m-((h:ℝ)/k)^(1/γ)| < ε*δ/4 →
    (∀ v ∈ V, U ≤ v ∧ v ≤ W ∧ v ≤ 2*U) →
    ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W h k (fun v => v ∈ V)‖ ≤
      (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)*(198*δ*(N:ℝ)^2)*min 1 weight := by
  have hγ : 0 < γ := by linarith
  obtain ⟨ε,hε,hhalf,C,hC,htest⟩ := rs_mode_row_sharp hγ hg1 hη
  refine ⟨ε,hε,hhalf,C,hC,?_⟩
  intro H N h k a b lo hi δ ξ M W V m U K weight hN hH hab ha hb hbN hM hW hlo hhi hlh hV hδ hδ1 hh hk hthin hslope hband
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hU : 0 < U := by dsimp only [U]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  let upper := (rsLambdaConstant γ (γ/2) 528*K)^(7/192:ℝ)
  let lower := (rsLambdaConstant γ 2 (1/20)*K)^(-(77/192:ℝ))
  let len := (N:ℝ)/b
  have hlen : 1 ≤ len := (one_le_div hbr).mpr (by exact_mod_cast hbN)
  have hlarge := rs_lambda_constant_pos hγ hg1 (half_pos hγ) (by norm_num : 0 < (528:ℝ))
  have hsmall := rs_lambda_constant_pos hγ hg1 (by norm_num : 0 < (2:ℝ)) (by norm_num : 0 < (1:ℝ)/20)
  have hpos₀ := mul_pos hsmall hK
  have hup : 0 ≤ upper := (Real.rpow_pos_of_pos (mul_pos hlarge hK) _).le
  have hdown : 0 ≤ lower := (Real.rpow_pos_of_pos hpos₀ _).le
  have hhar : (H:ℝ) ≤ h := by exact_mod_cast (mem_Ico.mp hh).1
  have hhbr : (h:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hh).2.le
  have hkar : (H:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hkbr : (k:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hk).2.le
  have hnear : |m-((h:ℝ)/k)^(1/γ)| ≤ 1/8 := by
    have ht := mul_le_mul hhalf hδ1 hδ.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [ht,hslope]
  obtain ⟨hm,hm'⟩ := rs_approx_slope_range hg hHr hhar hhbr hkar hkbr hnear
  have hs : |m-((h:ℝ)/k)^(1/γ)| ≤ δ/8 := by
    linarith only [hslope,mul_le_mul_of_nonneg_right hhalf hδ.le]
  let F := (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)
  have hF : 0 ≤ F := by dsimp only [F,rsModeSumConstant]; positivity
  by_cases hweight : 1 ≤ weight
  · rw [min_eq_left hweight,mul_one]
    exact rs_trivial_gap_block hg hg1 hN hH hab hb hbN hM hW hlo hhi hlh hV hδ hh hk hs hband
  rw [min_eq_right (le_of_not_ge hweight)]
  let R := C*(2*(N:ℝ))^η*(2*len*upper+lower)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have block : ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W h k (fun v => v ∈ V)‖ ≤ F*(99*(b:ℝ)*δ*N*R) := by
    apply rs_dual_block_of_cuts (Ioc N (2*N)) h k (fun v => v ∈ V) hγ hg1 hU hM hW (by positivity) hlo hhi hlh hband
    intro ν _ q _
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    apply rs_good_cut_from_lines hN hH hab ha hb hg hg1 (hM.le.trans hlo) (hM.le.trans (hlo.trans hlh)) hV hR hε hhalf hδ hh hk hthin hslope
      (fun v hv => by simpa only [U,mul_assoc] using And.intro (hband v hv).1 (hband v hv).2.2)
    intro p l t r huv hmode hr₀ hr₁ hr hσ hτ hlt ht hlbox htbox
    obtain ⟨hu,_,hu'⟩ := hband (u p) huv
    have hfreq := rs_stationary_frequency_range hγ hg1 hU hM hu hu' hlo hhi hlh hmode
    have hνr : 0 < -(ν:ℝ) := (by positivity : 0 < γ*(U*M^(γ-1))/2).trans_le hfreq.1
    have hν : ν < 0 := by exact_mod_cast (neg_pos.mp hνr)
    have hbds := rs_row_lambda_bounds hγ hg1 (rfl : U=δ*H*(N:ℝ)^γ) hδ hHr hM hNr hbr hu hu' hlo hhi hlh hmode hkar hkbr hm hm' hr₀ hr₁
    let lam := rsRowLambda γ (rsModeCoefficient γ ν) k m N b r
    have hlow : lam^(-(77/192:ℝ)) ≤ lower :=
      Real.rpow_le_rpow_of_nonpos hpos₀ hbds.1 (by norm_num)
    have hhigh : lam^(7/192:ℝ) ≤ upper :=
      Real.rpow_le_rpow (hpos₀.trans_le hbds.1).le hbds.2 (by norm_num)
    let w : ℝ := (t:ℝ)-l+1
    have hNat : (l:ℝ) ≤ t := by exact_mod_cast hlt
    have hw0 : 0 ≤ w := by dsimp only [w]; linarith only [hNat]
    have htn : (t:ℝ) ≤ (N/b:ℕ) := by exact_mod_cast ht
    have htn' : (t:ℝ) ≤ len := htn.trans Nat.cast_div_le
    have hw : w ≤ 2*len := by dsimp only [w]; linarith only [htn',hlen,Nat.cast_nonneg (α := ℝ) l]
    have hle : len ≤ N := div_le_self hNr.le (by exact_mod_cast hb : (1:ℝ) ≤ b)
    have hpow := Real.rpow_le_rpow hw0 (hw.trans (mul_le_mul_of_nonneg_left hle (by norm_num))) hη.le
    have hrow := htest (ν := ν) p ξ (((h:ℝ)/k)^(1/γ)-m) ha hb (hH.trans_le (mem_Ico.mp hh).1)
      (hH.trans_le (mem_Ico.mp hk).1) hN hν hr (by rw [one_div]; ring) hσ hτ hlt hlbox htbox
    apply hrow.trans
    change C*w^η*(w*lam^(7/192:ℝ)+lam^(-(77/192:ℝ))) ≤ C*(2*(N:ℝ))^η*(2*len*upper+lower)
    have hlam : 0 < lam := hpos₀.trans_le hbds.1
    gcongr
  apply block.trans
  change F*(99*(b:ℝ)*δ*N*R) ≤ F*(198*δ*(N:ℝ)^2)*weight
  rw [mul_assoc F]
  apply mul_le_mul_of_nonneg_left _ hF
  dsimp only [R,len,weight]
  change 99*(b:ℝ)*δ*N*(C*(2*(N:ℝ))^η*(2*((N:ℝ)/b)*upper+lower)) ≤ 198*δ*(N:ℝ)^2*(C*(2*(N:ℝ))^η*(upper+((b:ℝ)/N)*lower))
  have hcancel : (b:ℝ)*((N:ℝ)/b)=N := by field_simp
  have hcancel' : (N:ℝ)*((b:ℝ)/N)=b := by field_simp
  let P := C*(2*(N:ℝ))^η
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  change 99*(b:ℝ)*δ*N*(P*(2*((N:ℝ)/b)*upper+lower)) ≤ 198*δ*(N:ℝ)^2*(P*(upper+((b:ℝ)/N)*lower))
  calc
    _ = 198*δ*(N:ℝ)*((b:ℝ)*((N:ℝ)/b))*P*upper + 99*δ*N*(b:ℝ)*P*lower := by ring
    _ ≤ 198*δ*(N:ℝ)*N*P*upper + 198*δ*N*(b:ℝ)*P*lower := by rw [hcancel]; gcongr; norm_num
    _ = 198*δ*(N:ℝ)*N*P*upper + 198*δ*N*((N:ℝ)*((b:ℝ)/N))*P*lower := by rw [hcancel']
    _ = _ := by ring

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
noncomputable section

/-- Round the optimizing gcd cutoff. This also covers heights below the
    square root of the number of cells. -/
theorem rs_farey_optimized {H K : ℕ} (hH : 0 < H) (hK : 0 < K) {c : ℝ}
    (hc : 1 ≤ c) (hc2 : c ≤ 2) (center β : Fin K → ℝ)
    (idx : ℕ × ℕ → Fin K) (hβ : ∀ i, β i ∈ Set.Icc 0 1)
    (hnear : ∀ p ∈ Ico H (2*H) ×ˢ Ico H (2*H), |fareySlope c p-center (idx p)| ≤ (4/(K:ℝ))/2) :
    (∑ p ∈ Ico H (2*H) ×ˢ Ico H (2*H), β (idx p)) ≤
      9*(H:ℝ)*Real.sqrt K + (64*(H:ℝ)^2/K)*∑ i, β i := by
  let S := Real.sqrt K
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hHr : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have hs : 0 < S := Real.sqrt_pos.mpr hKr
  have hss : S^2=K := Real.sq_sqrt hKr.le
  let D := ⌊(H:ℝ)/S⌋₊
  have hd₀ : (D:ℝ) ≤ (H:ℝ)/S := Nat.floor_le (div_nonneg hHr hs.le)
  have hd₁ : (H:ℝ)/S < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hl := (le_div_iff₀ hs).mp hd₀
  have hu := (div_lt_iff₀ hs).mp hd₁
  have h₁ : 8*(H:ℝ)^2/(D+1:ℕ) ≤ 8*H*S := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hu.le hHr]
  have h₂ : (D:ℝ)*K ≤ H*S := by
    rw [← hss]
    nlinarith only [mul_le_mul_of_nonneg_right hl hs.le]
  apply (rs_weighted_slope_cells (D := D) hH hc hc2 (by positivity) center β idx hβ hnear).trans
  have he : 16*(H:ℝ)^2*(4/K)=64*(H:ℝ)^2/K := by ring
  rw [he]
  dsimp only [S] at h₁ h₂
  linarith only [h₁,h₂]

theorem rs_natural_slope {r : ℚ} (hr : 0 < (r:ℝ)) :
    0 < r.num.natAbs ∧ r.num.natAbs.Coprime r.den ∧ (r.num.natAbs:ℝ)/r.den=r := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have hnum : 0 < (r.num:ℝ) := (div_pos_iff_of_pos_right hd).mp (by simpa only [Rat.cast_def] using hr)
  have hn : 0 < r.num := by exact_mod_cast hnum
  refine ⟨Int.natAbs_pos.mpr hn.ne',r.reduced,?_⟩
  rw [Rat.cast_def]
  congr 1
  have hz := congrArg (fun n : ℤ => (n:ℝ)) ((Int.natCast_natAbs r.num).trans (abs_of_pos hn))
  simpa only [Int.cast_natCast] using hz

theorem rs_exact_slope_range {γ H h k : ℝ} (hγ : 1/2 ≤ γ) (hH : 0 < H)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hk : H ≤ k) (hk' : k ≤ 2*H) :
    (h/k)^(1/γ) ∈ Set.Icc (1/4) 4 := by
  have hg : 0 < γ := by linarith
  have hk0 := hH.trans_le hk
  have he0 : 0 ≤ 1/γ := by positivity
  have he2 : 1/γ ≤ 2 := (div_le_iff₀ hg).mpr (by linarith)
  have hratlo : (1:ℝ)/2 ≤ h/k := (le_div_iff₀ hk0).mpr (by linarith)
  have hrathi : h/k ≤ 2 := (div_le_iff₀ hk0).mpr (by linarith)
  constructor
  · calc
      (1:ℝ)/4 = ((1:ℝ)/2)^(2:ℝ) := by norm_num
      _ ≤ ((1:ℝ)/2)^(1/γ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he2
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hratlo he0
  · calc
      _ ≤ (2:ℝ)^(1/γ) := Real.rpow_le_rpow (div_nonneg (hH.le.trans hh) hk0.le) hrathi he0
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he2
      _ = _ := by norm_num

end
end RivatSargos2001
