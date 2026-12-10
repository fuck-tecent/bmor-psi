import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RationalRows
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhysicalModeRow

namespace RivatSargos2001
noncomputable section

/-- In a thin positive gap band a sufficiently accurate rational slope
    makes both parameters in the normalized fifth derivative test small.
    The line intercept here is computed from the original lattice point. -/
theorem rs_good_row_parameters {N H δ γ h k m ε : ℝ} (hN : 0 < N) (hH : 0 < H)
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hg : 1/2 ≤ γ) (hg' : γ ≤ 1)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hk : H ≤ k) (hk' : k ≤ 2*H) (hm : 0 < m)
    (hthin : 33*δ < ε*m) (hslope : |m-(h/k)^(1/γ)| < ε*δ/4)
    (p : ℕ × ℕ) (ht : (p.1:ℝ) ≤ 2*N) (hy : N ≤ (p.2:ℝ))
    (hgap : δ*H*N^γ ≤ h*(p.1:ℝ)^γ-k*(p.2:ℝ)^γ)
    (hgap' : h*(p.1:ℝ)^γ-k*(p.2:ℝ)^γ ≤ 2*δ*H*N^γ) :
    let r := m*(p.1:ℝ)-p.2
    let θ := (h/k)^(1/γ)-m
    δ*N/4 ≤ r ∧ r ≤ 33*δ*N ∧ 0 < r ∧ r/(m*N) < ε ∧ |θ*N/r| < ε := by
  intro r θ
  obtain ⟨ht',hy',hv,hs,hl,hu⟩ := rs_dyadic_gap_coordinates hN hH hδ hg hh hh' hk hk' p ht hy hgap hgap'
  have hap : |m-(h/k)^(1/γ)| ≤ δ/8 := by
    nlinarith only [hslope,mul_le_mul_of_nonneg_right hε' hδ.le]
  have hint := normalized_intercept hg hg' hδ (div_nonneg (Nat.cast_nonneg p.1) hN.le)
    ht' hy' hv hs hl hu hap
  have hx : m*((p.1:ℝ)/N)-((p.2:ℝ)/N)=r/N := by dsimp only [r]; ring
  rw [hx] at hint
  have hl' := (le_div_iff₀ hN).mp hint.1
  have hu' := (div_le_iff₀ hN).mp hint.2
  have hr : 0 < r := lt_of_lt_of_le (by positivity : 0 < δ/4*N) hl'
  refine ⟨by linarith only [hl'],hu',hr,?_,?_⟩
  · apply (div_lt_iff₀ (mul_pos hm hN)).mpr
    nlinarith only [hu',mul_lt_mul_of_pos_right hthin hN]
  · rw [abs_div,abs_mul,abs_of_pos hN,abs_of_pos hr]
    apply (div_lt_iff₀ hr).mpr
    have hθ : |θ| < ε*δ/4 := by dsimp only [θ]; rw [abs_sub_comm]; exact hslope
    nlinarith only [mul_lt_mul_of_pos_right hθ hN,mul_le_mul_of_nonneg_left hl' hε.le]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
open scoped Classical
noncomputable section

def rsRowLambda (γ A k m N b r : ℝ) :=
  b^5*(|A| * (rowAmplitude γ k m N r)^(1-γ)⁻¹/N^5)*γ^(1-γ)⁻¹

private theorem row_lambda_monotone {γ A k m N b r s : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hk : 0 < k) (hm : 0 < m) (hN : 0 < N) (hb : 0 < b) (hr : 0 < r) (hrs : r ≤ s) :
    rsRowLambda γ A k m N b r ≤ rsRowLambda γ A k m N b s := by
  have ham : 0 < rowAmplitude γ k m N r := by unfold rowAmplitude; positivity
  have hcmp : rowAmplitude γ k m N r ≤ rowAmplitude γ k m N s := by
    unfold rowAmplitude
    gcongr
  unfold rsRowLambda
  have h := Real.rpow_le_rpow ham.le hcmp (inv_nonneg.mpr (sub_pos.mpr hg1).le)
  gcongr

/-- Reduce an upper cut of the planar strip to lattice intervals with
    explicit intercepts and the original stationary-mode condition. -/
theorem rs_good_cut_from_lines {H N h k a b : ℕ} {ν : ℤ} {γ ε lo hi cut δ C : ℝ} {V : Set ℝ}
    (hN : 0 < N) (hH : 0 < H) (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b)
    (hg : 1/2 ≤ γ) (hg1 : γ < 1) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hV : Set.OrdConnected V)
    (hC : 0 ≤ C) (hε : 0 < ε) (hhalf : ε ≤ 1/2) (hδ : 0 < δ)
    (hh : h ∈ Ico H (2*H)) (hk : k ∈ Ico H (2*H))
    (hthin : 33*δ < ε*((a:ℝ)/b)) (hslope : |(a:ℝ)/b-((h:ℝ)/k)^(1/γ)| < ε*δ/4)
    (hband : ∀ v ∈ V, δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ 2*δ*H*(N:ℝ)^γ)
    (z : ℕ × ℕ → ℂ) :
    let m := (a:ℝ)/b
    let θ := ((h:ℝ)/k)^(1/γ)-m
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    let s := modePairs (bandPairs (Ioc N (2*N)) γ h k (fun v => v ∈ V)) u γ lo hi ν
    (∀ (p : ℕ × ℕ) (l t : ℕ), let r := (rowIndex a b p:ℝ)/b
      u p ∈ V → ν ∈ stationaryModes γ (u p) lo hi → δ*N/4 ≤ r → r ≤ 33*δ*N → 0 < r →
      r/(m*N) < ε → |θ*N/r| < ε → l ≤ t → t ≤ N/b →
      (N:ℝ) ≤ p.1+b*(l:ℝ) → (p.1:ℝ)+b*(t:ℝ) ≤ 2*N →
      ‖∑ j ∈ Icc l t, z (rowPoint a b p j)‖ ≤ C) →
    ‖∑ p ∈ s.filter (fun p => cut ≤ u p), z p‖ ≤ 99*(b:ℝ)*δ*N*C := by
  intro m θ u s hline
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hm : 0 < m := div_pos (by exact_mod_cast ha) hbr
  apply modeCut_lattice_bound hN hH hab hb hg hg1 hlo hhi hV hC hδ hh hk
    (by nlinarith only [hslope,mul_le_mul_of_nonneg_right hhalf hδ.le]) hband
  intro d p hpm l t hlt ht hpoints
  have info (q : ℕ × ℕ) (hq : q ∈ modeRow N h k a b d ν γ lo hi cut V) :
      (q.1 ∈ Ioc N (2*N) ∧ q.2 ∈ Ioc N (2*N)) ∧ u q ∈ V ∧ ν ∈ stationaryModes γ (u q) lo hi := by
    obtain ⟨h1,_⟩ := mem_filter.mp hq
    obtain ⟨h2,hmode⟩ := mem_filter.mp h1
    obtain ⟨h3,h4⟩ := mem_filter.mp h2
    exact ⟨mem_product.mp h3,h4,hmode⟩
  obtain ⟨hpbox,hgap,hmode⟩ := info p hpm
  let r := (rowIndex a b p:ℝ)/b
  have hreq : m*(p.1:ℝ)-p.2=r := by dsimp only [m,r,rowIndex]; push_cast; field_simp
  have ht' := rs_good_row_parameters hNr (by exact_mod_cast hH) hδ hε hhalf hg hg1.le
    (hh := by exact_mod_cast (mem_Ico.mp hh).1) (hh' := by exact_mod_cast (mem_Ico.mp hh).2.le)
    (hk := by exact_mod_cast (mem_Ico.mp hk).1) (hk' := by exact_mod_cast (mem_Ico.mp hk).2.le)
    hm hthin hslope p (by exact_mod_cast (mem_Ioc.mp hpbox.1).2)
    (by exact_mod_cast (mem_Ioc.mp hpbox.2).1.le) (hband _ hgap).1 (hband _ hgap).2
  dsimp only at ht'
  rw [hreq] at ht'
  obtain ⟨hr₀,hr₁,hr,hσ,hτ⟩ := ht'
  have hbox (j : ℕ) (hj : j ∈ Icc l t) := (info _ (hpoints j hj)).1.1
  have hlbox := (mem_Ioc.mp (hbox l (mem_Icc.mpr ⟨le_rfl,hlt⟩))).1.le
  have htbox := (mem_Ioc.mp (hbox t (mem_Icc.mpr ⟨hlt,le_rfl⟩))).2
  exact hline p l t hgap hmode hr₀ hr₁ hr hσ hτ hlt ht
    (by dsimp only [rowPoint] at hlbox; exact_mod_cast hlbox)
    (by dsimp only [rowPoint] at htbox; exact_mod_cast htbox)

/-- On a good rational approximation, bound a true upper cut of a fixed
    stationary mode. The amplitude scales at both ends of the intercept
    interval cover all rational lines simultaneously. -/
theorem rs_good_mode_cut {γ : ℝ} (hg : 1/2 ≤ γ) (hg1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ {H N h k a b : ℕ} {ν : ℤ} {lo hi cut δ ξ : ℝ} {V : Set ℝ},
    let m := (a:ℝ)/b
    let A := rsModeCoefficient γ ν
    let l₀ := rsRowLambda γ A k m N b (δ*N/4)
    let l₁ := rsRowLambda γ A k m N b (33*δ*N)
    let len := (N:ℝ)/b
    0 < N → 0 < H → a.Coprime b → 0 < a → 0 < b → ν < 0 → 0 ≤ lo → 0 ≤ hi →
    Set.OrdConnected V → 0 < δ → h ∈ Ico H (2*H) → k ∈ Ico H (2*H) →
    33*δ < ε*m → |m-((h:ℝ)/k)^(1/γ)| < ε*δ/4 →
    (∀ v ∈ V, δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ 2*δ*H*(N:ℝ)^γ) →
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    let s := modePairs (bandPairs (Ioc N (2*N)) γ h k (fun v => v ∈ V)) u γ lo hi ν
    ‖∑ p ∈ s.filter (fun p => cut ≤ u p), modePhase γ (u p) ξ p ν‖ ≤
      99*(b:ℝ)*δ*N*(1+64*121*(len*l₁^(1/30:ℝ)+len^(7/8:ℝ)*l₀^(-(1/30:ℝ)))) := by
  have hγ : 0 < γ := by linarith
  obtain ⟨ε,hε,hhalf,htest⟩ := rs_mode_row_classical hγ hg1
  refine ⟨ε,hε,hhalf,?_⟩
  intro H N h k a b ν lo hi cut δ ξ V m A l₀ l₁ len hN hH hab ha hb hν hlo hhi hV hδ hh hk hthin hslope hband u s
  have hh0 := hH.trans_le (mem_Ico.mp hh).1
  have hk0 := hH.trans_le (mem_Ico.mp hk).1
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk0
  have hm : 0 < m := div_pos (by exact_mod_cast ha) hbr
  have hA : 0 < A := rs_mode_coefficient_positive hγ hg1 hν
  have hp (r : ℝ) (hr : 0 < r) : 0 < rsRowLambda γ A k m N b r := by
    unfold rsRowLambda rowAmplitude
    positivity
  have hlow : 0 < l₀ := hp _ (by positivity)
  have hhigh : 0 < l₁ := hp _ (by positivity)
  apply rs_good_cut_from_lines hN hH hab ha hb hg hg1 hlo hhi hV (by dsimp only [len]; positivity)
    hε hhalf hδ hh hk hthin hslope hband
  intro p l t r _ _ hr₀ hr₁ hr hσ hτ hlt ht hlbox htbox
  let θ := ((h:ℝ)/k)^(1/γ)-m
  have htw := htest (N := N) (l := l) (t := t) p ξ θ ha hb hh0 hk0 hN hν hr
    (by dsimp only [θ]; rw [one_div]; ring) hσ hτ hlt hlbox htbox
  apply htw.trans
  let lam := rsRowLambda γ A k m N b r
  have hscale₀ : l₀ ≤ lam := row_lambda_monotone hγ hg1 hkr hm hNr hbr (by positivity) hr₀
  have hscale₁ : lam ≤ l₁ := row_lambda_monotone hγ hg1 hkr hm hNr hbr hr hr₁
  have hlen : (t:ℝ)-l ≤ len := by
    have hi : (t:ℝ) ≤ (N/b:ℕ) := by exact_mod_cast ht
    have hj : ((N/b:ℕ):ℝ) ≤ (N:ℝ)/b := Nat.cast_div_le
    dsimp only [len]; linarith only [hi,hj,Nat.cast_nonneg (α := ℝ) l]
  have hlen₀ : 0 ≤ (t:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hlt)
  have hlm := hp r hr
  change 1+64*121*(((t:ℝ)-l)*lam^(1/30:ℝ)+((t:ℝ)-l)^(7/8:ℝ)*lam^(-(1/30:ℝ))) ≤ _
  have h1 := Real.rpow_le_rpow hlm.le hscale₁ (by norm_num : (0:ℝ) ≤ 1/30)
  have h2 := Real.rpow_le_rpow_of_nonpos hlow hscale₀ (by norm_num : -(1/30:ℝ) ≤ 0)
  have h3 := Real.rpow_le_rpow hlen₀ hlen (by norm_num : (0:ℝ) ≤ 7/8)
  gcongr

end
end RivatSargos2001
