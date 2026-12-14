import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale

namespace Goldbach.IsolatedLoggap

open Filter
open scoped Topology

private theorem tendsto_log_floor_mul_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => Real.log (⌊a*u⌋₊:ℝ)/Real.log u) atTop (𝓝 1) := by
  have hfloor := tendsto_nat_floor_mul_div_atTop ha.le
  have hlog : Tendsto (fun u : ℝ => Real.log ((⌊a*u⌋₊:ℝ)/u)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp hfloor
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hc.add (hlog.div_atTop Real.tendsto_log_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),hfloor.eventually_const_lt (half_lt_self ha)] with
    u hu hf
  change a/2 < (⌊a*u⌋₊:ℝ)/u at hf
  have hfu : 0 < (⌊a*u⌋₊:ℝ) :=
    (div_pos_iff_of_pos_right (show 0 < u by linarith)).1 ((half_pos ha).trans hf)
  have hlu := Real.log_pos hu
  rw [Real.log_div hfu.ne' (by linarith),sub_div,div_self hlu.ne']
  ring



theorem tendsto_modFour_window_density {ξ : ℝ} (hξ : 1 < ξ) {i : ℕ} (hi : i=1 ∨ i=3) :
    Tendsto (fun u : ℝ =>
      ((primeClass 4 i ⌊u/ξ⌋₊ ⌊u⌋₊).card:ℝ)*Real.log u/u) atTop (𝓝 ((1-1/ξ)/2)) := by
  obtain ⟨C₁,hC₁,hlower⟩ := exists_grhPrimeClassLower LFunction_eq_zero_re
  obtain ⟨C₂,hC₂,hupper⟩ := exists_grhPrimeClassUpper LFunction_eq_zero_re
  let b := (1-1/ξ)/2
  let D := 8*(C₁+C₂)+2
  let U := fun u : ℝ => ⌊u⌋₊
  let L := fun u : ℝ => ⌊u/ξ⌋₊
  let w := fun u : ℝ => ((U u:ℝ)-(L u:ℝ))/(2*u)
  let e := fun u : ℝ => D*(Real.log u)^2/u^(1/2:ℝ)
  have hξ₀ : 0 < ξ := by linarith
  have hL : Tendsto (fun u : ℝ => (L u:ℝ)/u) atTop (𝓝 (1/ξ)) := by
    simpa only [L,one_div,one_mul,mul_comm (ξ⁻¹),div_eq_mul_inv] using
      tendsto_nat_floor_mul_div_atTop (a := 1/ξ) (by positivity)
  have hw : Tendsto w atTop (𝓝 b) := by
    convert (tendsto_nat_floor_div_atTop.sub hL).div_const (2:ℝ) using 1
    funext u
    simp only [w,U]
    ring
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Real.rpow_two,mul_zero,mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero).const_mul D
  have hr : Tendsto (fun u : ℝ => Real.log (L u:ℝ)/Real.log u) atTop (𝓝 1) := by
    simpa only [L,one_div,one_mul,mul_comm (ξ⁻¹),div_eq_mul_inv] using
      tendsto_log_floor_mul_div (a := 1/ξ) (by positivity)
  have hLinf : Tendsto L atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hξ₀)
  have hphi : Nat.totient 4 = 2 := by decide
  have hic : Nat.Coprime i 4 := by rcases hi with rfl | rfl <;> decide
  have hbr : Tendsto (fun u => (w u+e u)/(Real.log (L u:ℝ)/Real.log u)) atTop (𝓝 b) := by
    change Tendsto ((fun u => w u+e u)/(fun u => Real.log (L u:ℝ)/Real.log u)) atTop (𝓝 b)
    simpa only [add_zero,div_one] using (hw.add he).div hr one_ne_zero
  have hbnd : ∀ᶠ u : ℝ in atTop,
      w u-e u ≤ ((primeClass 4 i (L u) (U u)).card:ℝ)*Real.log u/u ∧
        ((primeClass 4 i (L u) (U u)).card:ℝ)*Real.log u/u ≤
          (w u+e u)/(Real.log (L u:ℝ)/Real.log u) := by
    filter_upwards [eventually_ge_atTop (8:ℝ), hLinf.eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with u hu hl hlog
    have hu₀ : 0 < u := by linarith
    have huU : (U u:ℝ) ≤ u := Nat.floor_le hu₀.le
    have hlU : L u ≤ U u := Nat.floor_le_floor (div_le_self hu₀.le hξ.le)
    have hU₀ : 0 < (U u:ℝ) := by exact_mod_cast (show 0 < U u by omega)
    have hL₀ : 0 < Real.log (L u:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L u by omega))
    have hlogU := Real.log_le_log hU₀ huU
    have hlog8 : 0 ≤ Real.log (8*(U u:ℝ)) ∧ Real.log (8*(U u:ℝ)) ≤ 2*Real.log u := by
      refine ⟨Real.log_nonneg (by linarith [show (1:ℝ) ≤ U u by exact_mod_cast (show 1 ≤ U u by omega)]),?_⟩
      rw [Real.log_mul (by norm_num) hU₀.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 8) hu]
    let Q := primeClass 4 i (L u) (U u)
    have hA := hlower 4 i (L u) (U u) (by decide) hic hl hlU
    have hB := hupper 4 i (L u) (U u) (by decide) hic hl hlU
    rw [hphi] at hA hB
    norm_num only [Nat.cast_ofNat, show (2:ℝ)*4 = 8 by norm_num] at hA hB
    have hlogs : Real.log u ≤ (Real.log u)^2 := by nlinarith [sq_nonneg (Real.log u-1)]
    have hroot : Real.sqrt (U u:ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt huU
    have herr (C : ℝ) (hC : 0 ≤ C) (hCD : 8*C+2 ≤ D) :
        2*C*Real.sqrt (U u:ℝ)*Real.log (8*(U u:ℝ))^2+
          2*Real.sqrt (U u:ℝ)*Real.log (U u:ℝ) ≤ D*Real.sqrt u*(Real.log u)^2 := by
      calc
        _ ≤ 2*C*Real.sqrt u*(2*Real.log u)^2 + 2*Real.sqrt u*(Real.log u)^2 := by
          apply add_le_add
          · gcongr
            · exact hlog8.1
            · exact hlog8.2
          · apply mul_le_mul (by linarith only [hroot]) (hlogU.trans hlogs) (by positivity) (by positivity)
        _ = (8*C+2)*Real.sqrt u*(Real.log u)^2 := by ring
        _ ≤ _ := by gcongr
    have heq : e u*u = D*Real.sqrt u*(Real.log u)^2 := by
      have hp : 0 < u^(1/2:ℝ) := Real.rpow_pos_of_pos hu₀ _
      have hp2 : u^(1/2:ℝ)*u^(1/2:ℝ)=u := by rw [← Real.rpow_add hu₀]; norm_num
      dsimp only [e]
      calc
        _ = D*(Real.log u)^2/u^(1/2:ℝ)*(u^(1/2:ℝ)*u^(1/2:ℝ)) := by rw [hp2]
        _ = _ := by rw [Real.sqrt_eq_rpow]; field_simp
    have hwq : w u*u = ((U u:ℝ)-(L u:ℝ))/2 := by dsimp only [w]; field_simp
    have hA' := (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < U u by omega)))).1 hA
    have hC₁' : 8*C₁+2 ≤ D := by dsimp [D]; linarith
    have hC₂' : 8*C₂+2 ≤ D := by dsimp [D]; linarith
    constructor
    · rw [le_div_iff₀ hu₀, sub_mul, hwq, heq]
      linarith only [hA', herr C₁ hC₁.le hC₁',
        mul_le_mul_of_nonneg_left hlogU (show 0 ≤ (Q.card:ℝ) by positivity)]
    · have hp : 0 < Real.log (L u:ℝ)/Real.log u := div_pos hL₀ (by linarith)
      apply (le_div_iff₀ hp).2
      rw [show ((Q.card:ℝ)*Real.log u/u)*(Real.log (L u:ℝ)/Real.log u) =
        (Q.card:ℝ)*Real.log (L u:ℝ)/u by field_simp]
      rw [div_le_iff₀ hu₀, add_mul, hwq, heq]
      have hnonneg : 0 ≤ 2*Real.sqrt (U u:ℝ)*Real.log (U u:ℝ) := by
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ U u by omega)))
      linarith only [hB, herr C₂ hC₂.le hC₂', hnonneg]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hw.sub he) hbr (hbnd.mono (fun _ h => h.1))
    (hbnd.mono (fun _ h => h.2))



theorem eventually_cover_log_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x/Real.log x ≤ t → t ≤ 2*x*(Real.log x)^2 →
      |Real.log t/Real.log x-1| ≤ ε := by
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)/Real.log x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using (((isLittleO_log_rpow_rpow_atTop 1
      (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero).comp Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    ht.eventually_le_const (show (0:ℝ) < ε/3 by positivity)] with x hx hlog he
  intro t ht₁ ht₂
  have hlog₀ : 0 < Real.log x := by linarith
  have hx₀ : 0 < x := by linarith
  have ht₀ : 0 < t := (div_pos hx₀ hlog₀).trans_le ht₁
  have hlo := Real.log_le_log (div_pos hx₀ hlog₀) ht₁
  have hhi := Real.log_le_log ht₀ ht₂
  rw [Real.log_div hx₀.ne' hlog₀.ne'] at hlo
  rw [Real.log_mul (by positivity : (2*x:ℝ) ≠ 0) (by positivity), Real.log_mul (by norm_num) hx₀.ne',
    Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hhi
  have htwo := Real.log_le_log (by norm_num : (0:ℝ) < 2) hlog
  have he₁ := (div_le_iff₀ hlog₀).1 he
  rw [abs_le]
  constructor
  · have h := (le_div_iff₀ hlog₀).2 (show (1-ε)*Real.log x ≤ Real.log t by
      nlinarith only [hlo,he₁,mul_nonneg hlog₀.le hε.le])
    linarith
  · have h := (div_le_iff₀ hlog₀).2 (show Real.log t ≤ (1+ε)*Real.log x by
      linarith only [hhi,htwo,he₁])
    linarith

theorem eventually_cover_prime_class {ξ ε : ℝ} (hξ : 1 < ξ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (y H : ℝ) (i : ℕ), x ≤ y → y ≤ 2*x*Real.log x →
      1 ≤ H → H ≤ Real.log x → (i=1 ∨ i=3) →
      |((primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊).card:ℝ)*H*Real.log x/y - (1-1/ξ)/2| ≤ ε := by
  let b := (1-1/ξ)/2
  let τ := min (1/2) (ε/4)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have oneClass (i : ℕ) (hi : i=1 ∨ i=3) :
      ∀ᶠ u : ℝ in atTop,
      |((primeClass 4 i ⌊u/ξ⌋₊ ⌊u⌋₊).card:ℝ)*Real.log u/u-b| ≤ τ := by
    filter_upwards [(Metric.tendsto_nhds.1 (tendsto_modFour_window_density hξ hi)) τ hτ] with
      u hu
    exact (by simpa only [Real.dist_eq] using hu.le)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((oneClass 1 (Or.inl rfl)).and (oneClass 3 (Or.inr rfl)))
  have hlower : Tendsto (fun x : ℝ => x/Real.log x) atTop atTop := by
    have hh := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num)
    refine tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
    filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with x h hx
    have hlx := Real.log_pos hx
    apply (le_div_iff₀ hlx).2
    have hlog' : Real.log x ≤ Real.sqrt x := by
      simpa only [Real.rpow_one, Real.sqrt_eq_rpow, Real.norm_eq_abs,
        abs_of_pos hlx, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _),one_mul] using h
    nlinarith only [mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg x),
      Real.sq_sqrt (by linarith : 0 ≤ x)]
  filter_upwards [hlower.eventually_ge_atTop T, eventually_cover_log_ratio hτ,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_gt_atTop (1:ℝ)] with x hx hlog hl hx₀
  intro y H i hxy hy hH hH' hi
  let u := y/H
  let r := Real.log u/Real.log x
  let q := ((primeClass 4 i ⌊u/ξ⌋₊ ⌊u⌋₊).card:ℝ)
  have hH₀ : 0 < H := by linarith
  have hy₀ : 0 < y := by linarith
  have hu : 0 < u := div_pos hy₀ hH₀
  have hulow : x/Real.log x ≤ u :=
    (div_le_div_of_nonneg_left (by linarith) hH₀ hH').trans
      (div_le_div_of_nonneg_right hxy hH₀.le)
  have huhi : u ≤ 2*x*(Real.log x)^2 := by
    refine (div_le_self hy₀.le hH).trans (hy.trans ?_)
    gcongr
    nlinarith only [hl,sq_nonneg (Real.log x-1)]
  have hrabs := hlog u hulow huhi
  have hr : 1/2 ≤ r := by linarith [(abs_le.mp hrabs).1, min_le_left (1/2:ℝ) (ε/4)]
  have hr₀ : 0 < r := by linarith
  have hru : 0 < Real.log u :=
    (div_pos_iff_of_pos_right (by linarith : 0 < Real.log x)).1 hr₀
  have hqa : |q*Real.log u/u-b| ≤ τ := by
    rcases hi with rfl | rfl
    · exact (hT u (hx.trans hulow)).1
    · exact (hT u (hx.trans hulow)).2
  have hb₀ : 0 ≤ b := by
    have hh : (1:ℝ)/ξ ≤ 1 := (div_le_iff₀ (by linarith : 0 < ξ)).2 (by linarith)
    dsimp [b]; linarith
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith [show 0 ≤ (1:ℝ)/ξ by positivity]
  have hquot : (q*Real.log u/u)/r = q*H*Real.log x/y := by
    calc
      _ = q*Real.log x/u := by dsimp only [r]; field_simp [hru.ne']
      _ = _ := by dsimp only [u]; field_simp
  change |q*H*Real.log x/y-b| ≤ ε
  rw [show q*H*Real.log x/y-b = ((q*Real.log u/u-b)+b*(1-r))/r by
    rw [← hquot]; field_simp [hr₀.ne']; ring,
    abs_div,abs_of_pos hr₀]
  apply (div_le_iff₀ hr₀).2
  have habs : |1-r| ≤ τ := by rwa [abs_sub_comm]
  calc
    _ ≤ |q*Real.log u/u-b| + b*|1-r| := by
      simpa only [abs_mul,abs_of_nonneg hb₀] using abs_add_le (q*Real.log u/u-b) (b*(1-r))
    _ ≤ τ+τ := by
      linarith only [hqa, (mul_le_mul_of_nonneg_left habs hb₀).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hb₁) hτ.le] : b*τ ≤ τ)]
    _ ≤ _ := by
      linarith only [min_le_right (1/2:ℝ) (ε/4),
        mul_le_mul_of_nonneg_left hr hε.le]

end Goldbach.IsolatedLoggap
