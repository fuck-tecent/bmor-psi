import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough056
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs065
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Low068

-- Fixed-residue adaptation of RoughTypeII.
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

 
theorem typeII_of_highDyadic
    (high : ∀ (a : ℕ) (η : ℝ) (P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
      ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1/10000 ∧ 0 < δ ∧ HighDyadic a η ε δ P) :
    Pascal.Prime.TypeII := by
  intro a η A P ha hη hη₁
  obtain ⟨ε,D,hε,hε₁,hD,K₁,hHigh⟩ := high a η P ha hη hη₁
  let δ := min D (η/40)
  have hδ : 0 < δ := lt_min hD (by positivity)
  have hδD : δ ≤ D := min_le_left _ _
  have hδη : δ ≤ η/40 := min_le_right _ _
  obtain ⟨K₂,J₂,hCs⟩ := Pascal.rectangle_of_spectral (A+5) 1 2 ha
    (show 0 < η/4 by positivity) hδ
  obtain ⟨J₁,hLow⟩ := Pascal.Low.eventually_rectangles a (A+5) P 4 hε hε₁
  let K := max K₁ K₂
  let J := max J₁ J₂
  have hσ : 0 < δ/2 := by positivity
  have hσ₁ : δ/2 ≤ 1 := by linarith
  have hσ₂ : δ/2 ≤ η/12 := by linarith
  refine ⟨K,J,2,J,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hHigh K (le_max_left ..),hCs K (le_max_right ..),hLow,
    eventually_choose_smooth_cut K,eventually_rectangles_from_groups a A K hσ hσ₁,
    eventually_group_windows P hη hδη hσ₂,eventually_gt_atTop (1:ℕ),
    hlog.eventually_ge_atTop (1:ℝ)] with H hHigh hCs hLow hZ hRed hWin hH hL
  intro M N F B Q lam hM hN hNlo hNhi hMN hNM hB hF hSW hQ hlam
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  change 1 ≤ log (H:ℝ) at hL
  by_cases hQ₁ : 1 ≤ Q
  swap
  · have hempty : Pascal.Prime.sourceModuli a Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hQ₁ ((Nat.one_le_cast.mpr (source_pos hn)).trans (sourceModuli_cast_le hn))
    rw [hempty,sum_empty,abs_zero]
    positivity
  obtain ⟨U,V,W,hU,hV,hW,he,hU',hV',hW'⟩ :=
    analytic_capacities hH hNlo hNhi hQ₁ hQ hη hη₁
  obtain ⟨Z,hZ₂,hZ₁,hZhi⟩ := hZ
  have hQ' := hQ.trans (Real.rpow_le_rpow_of_exponent_le hx.le (show 5/8-η ≤ 5/8 by linarith))
  have hFshort : Pascal.ShortWeight H N K F :=
    ⟨fun n hn => (hF n hn).1,fun n hn => (hF n hn).2⟩
  have hSW₁ : Pascal.Prime.SW H N J₁ 2 J₁ F :=
    SW_mono hL (le_max_left ..) (le_max_left ..) hSW
  have hSW₂ : Pascal.Prime.SW H N J₂ 2 J₂ F :=
    SW_mono hL (le_max_right ..) (le_max_right ..) hSW
  refine hRed Z hZ₂ hZhi M N hMN B F hB hFshort.size Q U V W hQ' hU hV hW he lam hlam ?_
  intro β γ hβ hγ p hp
  let q₀ : ℕ := 2^p.1
  let r₀ : ℕ := 2^p.2.1
  let s₀ : ℕ := 2^p.2.2
  by_cases hCut : (H:ℝ)^(1/2-ε) ≤ ((8*q₀*r₀*s₀:ℕ):ℝ)
  swap
  · exact (groupError_le_cutoff a H Z (δ/2) Q U V W ((H:ℝ)^(1/2-ε))
      he (by omega) β γ (fun d => Pascal.Prime.rectangle a d M N B F) hβ hγ p
      (le_of_not_ge hCut)).trans (hLow M N B F hM hN hNlo hNhi hMN hNM hB hFshort.size hSW₁)
  obtain ⟨hq₀,hr₀,hs₀,ht₀,hη₀,hδ₀⟩ :=
    hWin a Z M N Q U V W hN hNhi hNM hQ he hU' hV' hW' p hp
  let S₁ := Pascal.Prime.sourceModuli a U
  let S₂ := Pascal.Prime.sourceModuli a V
  let S₃ := Pascal.Prime.sourceModuli a W
  let I := groupPairs H Z (δ/2) S₁ S₂ S₃ p
  let mods := rowMods S₁ p.1
  let coeff := fun uv => rowCoeff Z uv p.2.1 p.2.2 S₂ S₃ β γ
  let ρ := fun uv : ℕ×ℕ => rowFactor Z uv.1 p.2.1 S₂ β
  let σ := fun uv : ℕ×ℕ => rowFactor Z uv.2 p.2.2 S₃ γ
  have hIp (uv : ℕ×ℕ) (huv : uv ∈ I) : 0 < uv.1 ∧ 0 < uv.2 := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    exact ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hv).1⟩
  have hI : (I.card:ℝ) ≤ (H:ℝ)^(δ/2) :=
    groupPairs_card hH.le
  have hMods (uv : ℕ×ℕ) (huv : uv ∈ I) : mods uv ⊆ Icc q₀ (2*q₀) :=
    rowMods_in_window (hIp uv huv).1 (hIp uv huv).2 (fun _ hn => source_pos hn)
  have hQcop (uv : ℕ×ℕ) (huv : uv ∈ I) (q : ℕ) (hq : q ∈ mods uv) : q.Coprime a := by
    obtain ⟨hu,hv⟩ := groupPairs_coprime huv
    exact rowMods_coprime hu hv hq
  have hmult (q : ℕ) (hq : q ∈ Icc q₀ (2*q₀)) :
      ((I.filter (fun uv => q ∈ mods uv)).card:ℝ) ≤ (q.divisors.card:ℝ)^2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (groupPairs_multiplicity p
      (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le (mem_Icc.mp hq).1)))
  have hCoef (uv : ℕ×ℕ) (_huv : uv ∈ I) : Pascal.ColumnWeight H r₀ s₀ 1 K (coeff uv) :=
    rowCoeff_weight hZ₁ (fun _ hn => source_pos hn) (fun _ hn => source_pos hn) hβ hγ
  have hTcop (uv : ℕ×ℕ) (_huv : uv ∈ I) (t : ℕ) (_ht : t ∈ bulkT r₀ s₀)
      (h : coeff uv t ≠ 0) : t.Coprime a :=
    rowCoeff_coprime h
  change (∑ uv ∈ I,∑ q ∈ mods uv, ‖∑ t ∈ bulkT r₀ s₀,
    coeff uv t * (Pascal.Prime.rectangle a (q*t) M N B F:ℂ)‖) ≤ _
  refine hCs M N q₀ r₀ s₀ hM hN hMN (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    ht₀ hη₀ hδ₀ I mods hI hMods hQcop hmult coeff B F hCoef hTcop hB hFshort hSW₂ ?_
  intro uv huv
  have e : coeff uv = splitWeight r₀ s₀ (fun r s => (ρ uv r:ℂ)*(σ uv s:ℂ)) :=
    rowCoeff_eq_splitFactors
  have hSpectral := hHigh M N p.1 p.2.1 p.2.2 hM hN hNlo hNhi hMN hNM hq₀ hr₀ hs₀ hCut ht₀
    (mods uv) (hMods uv huv) (hQcop uv huv) (ρ uv) (σ uv) F
    (rowFactor_column hZ₂ hβ) (rowFactor_column hZ₂ hγ)
  change Pascal.ColumnWeight H r₀ s₀ 1 K (splitWeight r₀ s₀ _) → _ at hSpectral
  rw [← e] at hSpectral
  refine (hSpectral (hCoef uv huv) (hTcop uv huv) hFshort).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hδD) (Nat.cast_nonneg _)

end

end Pascal.Rough
