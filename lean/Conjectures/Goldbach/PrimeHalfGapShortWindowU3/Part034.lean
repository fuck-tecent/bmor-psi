import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CountingDensify
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.DenseModel
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part033

/- Dec12RowEdgeCut. Coordinate argument adapted from GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.RelativeSzemeredi. -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

private def edgeCoordCoeff (N : ℕ) (j : Fin 4) (i : Fin 3) : ZMod N :=
  ![![1,1,1],![1,-1,-2],![1,1,-1],![1,2,1]] j i

private theorem form_eq_sum {N : ℕ} (j : Fin 4) (x : Fin 4 → ZMod N) :
    gapForm j x = ∑ i : Fin 3, edgeCoordCoeff N j i * x (j.succAbove i) := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [gapForm,edgeCoordCoeff,Fin.succAbove,Fin.lt_def] <;> ring

variable {N : ℕ} [Fact N.Prime]

private theorem coeff_ne (hN : 2 < N) (j : Fin 4) (i : Fin 3) : edgeCoordCoeff N j i ≠ 0 := by
  have h2 : (2 : ZMod N) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hN
    intro h0
    change (2:ZMod N).val = 2 at h
    rw [h0,ZMod.val_zero] at h
    omega
  fin_cases j <;> fin_cases i <;> simp [edgeCoordCoeff,h2]

private def coord (hN : 2 < N) (j : Fin 4) :
    ZMod N × (Fin 3 → ZMod N) ≃ (Fin 4 → ZMod N) where
  toFun p := j.insertNth p.1 (fun i => (edgeCoordCoeff N j i)⁻¹ * p.2 i)
  invFun x := (x j,fun i => edgeCoordCoeff N j i * x (j.succAbove i))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      simp [mul_inv_cancel_left₀ (coeff_ne hN j i)]
  right_inv x := by
    funext m
    by_cases hm : m = j
    · simp [hm]
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hm
    simp [inv_mul_cancel_left₀ (coeff_ne hN j i)]

private theorem erase_prod (j : Fin 4) (v : Fin 4 → ℝ) :
    ∏ m ∈ univ.erase j, v m = ∏ i : Fin 3, v (j.succAbove i) := by
  symm
  refine prod_nbij j.succAbove (fun i _ => mem_erase.mpr ⟨Fin.succAbove_ne j i,mem_univ _⟩)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_ (fun _ _ => rfl)
  intro m hm
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hm).1
  exact ⟨i,mem_univ _,rfl⟩

private theorem corr_eq (hN : 2 < N) (j : Fin 4) (f : ZMod N → ℝ)
    (v : Fin 4 → (Fin 4 → ZMod N) → ℝ) (u : Fin 3 → (Fin 3 → ZMod N) → ℝ)
    (he : ∀ a y i, v (j.succAbove i) (coord hN j (a,y)) = u i y) :
    (∑ x : Fin 4 → ZMod N, f (gapForm j x) * ∏ m ∈ univ.erase j, v m x) / (N:ℝ)^4 =
      cutCorr 3 N f u := by
  have hform (a : ZMod N) (y : Fin 3 → ZMod N) :
      gapForm j (coord hN j (a,y)) = ∑ i, y i := by
    rw [form_eq_sum]
    exact sum_congr rfl fun i _ => by
      simp [coord,mul_inv_cancel_left₀ (coeff_ne hN j i)]
  rw [← Equiv.sum_comp (coord hN j),Fintype.sum_prod_type]
  simp_rw [hform,erase_prod,he]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,cutCorr]
  field_simp

theorem gapForm_cut_iff (hN : 2 < N) (j : Fin 4) (f : ZMod N → ℝ) (η : ℝ) :
    HCutSmall 4 N j (fun x => f (gapForm j x)) η ↔ CutSmall 3 N f η := by
  constructor
  · intro h u hu
    let v : Fin 4 → (Fin 4 → ZMod N) → ℝ :=
      j.insertNth (fun _ => 1) (fun i x => u i ((coord hN j).symm x).2)
    have hv (a y i) : v (j.succAbove i) (coord hN j (a,y)) = u i y := by
      simp [v]
    rw [← corr_eq hN j f v u hv]
    apply h v
    · intro m x
      by_cases hm : m = j
      · simp [v,hm]
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hm
      simpa only [v,Fin.insertNth_apply_succAbove] using hu.1 i ((coord hN j).symm x).2
    · intro m x y hxy
      by_cases hm : m = j
      · simp [v,hm]
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hm
      simp only [v,Fin.insertNth_apply_succAbove]
      apply hu.2 i
      intro l hl
      simp [coord,hxy (j.succAbove l) (fun h' => hl (Fin.succAbove_right_injective h'))]
    · intro m x y hxy
      by_cases hm : m = j
      · simp [v,hm]
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hm
      simp only [v,Fin.insertNth_apply_succAbove]
      congr 1
      funext l
      simp [coord,hxy (j.succAbove l) (Fin.succAbove_ne j l)]
  · intro h v hv hi hj
    let u (i : Fin 3) (y : Fin 3 → ZMod N) := v (j.succAbove i) (coord hN j (0,y))
    have he (a y i) : v (j.succAbove i) (coord hN j (a,y)) = u i y := by
      apply hj
      intro m hm
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hm
      simp [coord]
    rw [corr_eq hN j f v u he]
    refine h u ⟨fun i y => hv (j.succAbove i) _,?_⟩
    intro i x y hxy
    apply hi
    intro m hm
    by_cases hmj : m = j
    · simp [coord,hmj]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hmj
    simp [coord,hxy l (fun e => hm (by rw [e]))]

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12DenseTransfer.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

theorem hlf_restrict {k N : ℕ} [NeZero N] {ν : Fin k → (Fin k → ZMod N) → ℝ} {η : ℝ}
    (h : HLinearForms k N ν η) (P : Fin k → Prop) [DecidablePred P] :
    HLinearForms k N (fun j x => if P j then ν j x else 1) η := by
  refine ⟨?_,?_,?_⟩
  · intro j x
    dsimp only
    split
    · exact h.1 j x
    · exact zero_le_one
  · intro j x y hxy
    dsimp only
    rw [h.2.1 j x y hxy]
  · intro S hS
    have hh := h.2.2 (S.filter (fun s => P s.1)) (fun s hs => hS s (mem_filter.mp hs).1)
    simpa only [prod_filter] using hh

private theorem hlf_weaken {k N : ℕ} [NeZero N] {ν : Fin k → (Fin k → ZMod N) → ℝ}
    {η η' : ℝ} (h : HLinearForms k N ν η) (hle : η ≤ η') : HLinearForms k N ν η' :=
  ⟨h.1,h.2.1,fun S hS => (h.2.2 S hS).trans hle⟩

private noncomputable def gapAvg {N : ℕ} [NeZero N] (g l c u : ZMod N → ℝ) :=
  (∑ m : ZMod N, ∑ d : ZMod N, g d * l (m-d) * c m * u (m+d)) / (N:ℝ)^2

private theorem gapAvg_sub {N : ℕ} [NeZero N] (g r l c u : ZMod N → ℝ) :
    gapAvg g l c u - gapAvg r l c u =
      (∑ m : ZMod N, ∑ d : ZMod N, (g d - r d) * l (m-d) * c m * u (m+d)) / (N:ℝ)^2 := by
  simp only [gapAvg,sub_mul,sum_sub_distrib,sub_div]

theorem gap_dense_transfer_shared (γ : ℝ) (hγ : 0 < γ) :
    ∃ (ε η : ℝ) (N₁ : ℕ), 0 < ε ∧ 0 < η ∧
      ∀ (N : ℕ) [NeZero N], N₁ ≤ N → ∀ ν : Fin 4 → ZMod N → ℝ,
      HLinearForms 4 N (fun j x => ν j (gapForm j x)) η →
      ∀ g r l c u L U : ZMod N → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ ν 0 x) → (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      (∀ x, 0 ≤ l x ∧ l x ≤ ν 1 x) → (∀ x, 0 ≤ c x ∧ c x ≤ 1) →
      (∀ x, 0 ≤ u x ∧ u x ≤ ν 3 x) →
      (∀ x, 0 ≤ L x ∧ L x ≤ 1) → (∀ x, 0 ≤ U x ∧ U x ≤ 1) →
      HCutSmall 4 N 0 (fun x => g (gapForm 0 x) - r (gapForm 0 x)) ε →
      HCutSmall 4 N 1 (fun x => l (gapForm 1 x) - L (gapForm 1 x)) ε →
      HCutSmall 4 N 3 (fun x => u (gapForm 3 x) - U (gapForm 3 x)) ε →
      |(∑ m : ZMod N, ∑ d : ZMod N, (g d - r d) * l (m-d) * c m * u (m+d)) / (N:ℝ)^2| ≤ γ := by
  obtain ⟨ε,η,N₁,hε,hη,hcount⟩ := relative_counting 4 (by decide) (γ/2) (by positivity)
  refine ⟨ε,η,N₁,hε,hη,?_⟩
  intro N _ hN ν hν g r l c u L U hg hr hl hc hu hL hU hgcut hlcut hucut
  let D : Fin 4 → ZMod N → ℝ := ![r,L,c,U]
  have bd : ∀ j : Fin 4, ∀ t, 0 ≤ D j t ∧ D j t ≤ 1 := by
    intro j
    fin_cases j
    · exact hr
    · exact hL
    · exact hc
    · exact hU
  have compare (a : ZMod N → ℝ) (P : Fin 4 → Prop) [DecidablePred P]
      (ha : ∀ j : Fin 4, ∀ t, 0 ≤ ![a,l,c,u] j t ∧
        ![a,l,c,u] j t ≤ if P j then ν j t else 1)
      (hacut : HCutSmall 4 N 0 (fun x => a (gapForm 0 x) - r (gapForm 0 x)) ε) :
      |gapAvg a l c u - gapAvg r L c U| ≤ γ/2 := by
    let F : Fin 4 → ZMod N → ℝ := ![a,l,c,u]
    have cuts : ∀ j : Fin 4, HCutSmall 4 N j
        (fun x => F j (gapForm j x) - D j (gapForm j x)) ε := by
      intro j
      fin_cases j
      · exact hacut
      · exact hlcut
      · intro v _ _ _
        simp [D,F,hε.le]
      · exact hucut
    have hh := hcount N hN _ (fun j x => F j (gapForm j x))
      (fun j x => D j (gapForm j x)) (hlf_restrict hν P)
      (fun j => gapForm_indep j (F j)) (fun j => gapForm_indep j (D j))
      (fun j x => ha j (gapForm j x)) (fun j x => bd j (gapForm j x)) cuts
    rw [gapForm_average F,gapForm_average D] at hh
    exact hh
  have h₁ := compare g (fun j => j ≠ 2) (by
    intro j
    fin_cases j
    · exact hg
    · exact hl
    · exact hc
    · exact hu) hgcut
  have h₂ := compare r (fun j => j = 1 ∨ j = 3) (by
    intro j
    fin_cases j
    · exact hr
    · exact hl
    · exact hc
    · exact hu) (by intro v _ _ _; simp [hε.le])
  rw [← gapAvg_sub]
  have ht := abs_sub_le (gapAvg g l c u) (gapAvg r L c U) (gapAvg r l c u)
  rw [abs_sub_comm (gapAvg r L c U)] at ht
  linarith only [ht,h₁,h₂]

private theorem gapForm_transport {N : ℕ} [NeZero N] (hpn : N.Prime) (hn : 2 < N)
    (j : Fin 4) (f : ZMod N → ℝ) (η : ℝ) :
    HCutSmall 4 N j (fun x => f (gapForm j x)) η ↔ CutSmall 3 N f η :=
  @gapForm_cut_iff N ⟨hpn⟩ hn j f η

private theorem endpoint_model (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) [NeZero N], N.Prime → 2 < N →
      ∀ ν : Fin 4 → ZMod N → ℝ, HLinearForms 4 N (fun j x => ν j (gapForm j x)) η →
      ∀ j : Fin 4, ∀ f : ZMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν j x) →
      ∃ F : ZMod N → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
        HCutSmall 4 N j (fun x => f (gapForm j x) - F (gapForm j x)) ε := by
  obtain ⟨δ,hδ,hd⟩ := dense_model 3 (by decide) ε hε
  obtain ⟨η,hη,hc⟩ := hlf_cut_small 4 (by decide) δ hδ
  refine ⟨η,hη,?_⟩
  intro N _ hp hn ν hν j f hf
  have h : CutSmall 3 N (fun x => ν j x - 1) δ :=
    (gapForm_transport hp hn j (fun x => ν j x - 1) δ).mp
      (hc N (fun i x => ν i (gapForm i x)) hν j)
  obtain ⟨F,hF,hfF⟩ := hd N (ν j) f h hf
  exact ⟨F,hF,(gapForm_transport hp hn j (fun x => f x - F x) ε).mpr hfF⟩

theorem gap_dense_transfer (γ : ℝ) (hγ : 0 < γ) :
    ∃ (ε η : ℝ) (N₁ : ℕ), 0 < ε ∧ 0 < η ∧
      ∀ (N : ℕ) [NeZero N], N.Prime → N₁ ≤ N → ∀ ν : Fin 4 → ZMod N → ℝ,
      HLinearForms 4 N (fun j x => ν j (gapForm j x)) η →
      ∀ g r l c u : ZMod N → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ ν 0 x) → (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      (∀ x, 0 ≤ l x ∧ l x ≤ ν 1 x) → (∀ x, 0 ≤ c x ∧ c x ≤ 1) →
      (∀ x, 0 ≤ u x ∧ u x ≤ ν 3 x) →
      CutSmall 3 N (fun d => g d - r d) ε →
      |(∑ m : ZMod N, ∑ d : ZMod N, (g d - r d) * l (m-d) * c m * u (m+d)) / (N:ℝ)^2| ≤ γ := by
  obtain ⟨ε,η,N₁,hε,hη,hmain⟩ := gap_dense_transfer_shared γ hγ
  obtain ⟨η',hη',hm⟩ := endpoint_model ε hε
  refine ⟨ε,min η η',max 3 N₁,hε,lt_min hη hη',?_⟩
  intro N _ hpn hN ν hν g r l c u hg hr hl hc hu hgr
  have hn : 2 < N := (le_max_left 3 N₁).trans hN
  have hv := hm N hpn hn ν (hlf_weaken (ν:=fun j x => ν j (gapForm j x)) hν (min_le_right η η'))
  obtain ⟨L,hL,hLc⟩ := hv 1 l hl
  obtain ⟨U,hU,hUc⟩ := hv 3 u hu
  exact hmain N ((le_max_right 3 N₁).trans hN) ν (hlf_weaken (ν:=fun j x => ν j (gapForm j x)) hν (min_le_left η η'))
    g r l c u L U hg hr hl hc hu hL hU (gapForm_cut (f:=fun d => g d - r d) hgr) hLc hUc

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12RowTransfer.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

private theorem scale_cut {N : ℕ} [NeZero N] {g r : ZMod N → ℝ} {ε K : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (h : CutSmall 3 N (fun d => g d - r d) ε) :
    CutSmall 3 N (fun d => g d / K - r d / K) ε := by
  intro v hv
  have hp : 0 < K := zero_lt_one.trans_le hK
  have ht := h v hv
  unfold cutCorr at *
  simp only [← sub_div, div_mul_eq_mul_div, ← sum_div]
  rw [div_right_comm, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (ht.trans (le_mul_of_one_le_right hε hK))

private theorem scale_transfer {N : ℕ} [NeZero N] (g r l c u : ZMod N → ℝ) (K : ℝ) :
    (∑ m : ZMod N, ∑ d : ZMod N, (g d / K - r d / K) * (l (m-d)/K) * c m * (u (m+d)/K))
        / (N:ℝ)^2 =
      ((∑ m : ZMod N, ∑ d : ZMod N, (g d - r d) * l (m-d) * c m * u (m+d))
        / (N:ℝ)^2) / K^3 := by
  rw [div_right_comm _ ((N:ℝ)^2) (K^3)]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro m _
  rw [sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem gap_prime_transfer (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N],
      N.Prime → N₀ ≤ N → ∀ b : Fin 4 → ℕ, ∀ g r l c u : ZMod N → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ rowPrime w N (b 0) x) → (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      (∀ x, 0 ≤ l x ∧ l x ≤ rowPrime w N (b 1) x) → (∀ x, 0 ≤ c x ∧ c x ≤ 1) →
      (∀ x, 0 ≤ u x ∧ u x ≤ rowPrime w N (b 3) x) →
      CutSmall 3 N (fun d => g d - r d) ε →
      |(∑ m : ZMod N, ∑ d : ZMod N, (g d - r d) * l (m-d) * c m * u (m+d)) / (N:ℝ)^2| ≤ γ := by
  let K : ℝ := 4096
  have hK : 1 ≤ K := by norm_num [K]
  have hp : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨ε,η,N₁,hε,hη,hd⟩ := gap_dense_transfer (γ/K^3) (by positivity)
  obtain ⟨w₀,hw⟩ := half_gap_envelope η hη
  refine ⟨ε,hε,w₀,?_⟩
  intro w hw'
  obtain ⟨A,hA⟩ := hw w hw'
  refine ⟨max A N₁,?_⟩
  intro N _ hpr hN b g r l c u hg hr hl hc hu hcut
  obtain ⟨ν,hν,hdom⟩ := hA N hpr ((le_max_left ..).trans hN) b
  have bd (j : Fin 4) (f : ZMod N → ℝ)
      (hf : ∀ x, 0 ≤ f x ∧ f x ≤ rowPrime w N (b j) x) (x : ZMod N) :
      0 ≤ f x / K ∧ f x / K ≤ ν j x :=
    ⟨div_nonneg (hf x).1 hp.le, (div_le_iff₀ hp).mpr
      (((hf x).2.trans (hdom j x)).trans_eq (mul_comm _ _))⟩
  have h := hd N hpr ((le_max_right ..).trans hN) ν hν
    (fun x => g x/K) (fun x => r x/K) (fun x => l x/K) c (fun x => u x/K)
    (bd 0 g hg) (fun x => ⟨div_nonneg (hr x).1 hp.le,
      (div_le_one hp).mpr ((hr x).2.trans hK)⟩) (bd 1 l hl) hc (bd 3 u hu)
    (scale_cut hK hε.le hcut)
  rw [scale_transfer,abs_div,abs_of_pos (pow_pos hp 3)] at h
  exact (div_le_div_iff_of_pos_right (pow_pos hp 3)).mp h

private theorem absolute_of_tests {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (a : ℝ)
    (h : ∀ c : ZMod N → ℝ, (∀ m, 0 ≤ c m ∧ c m ≤ 1) → |∑ m, c m * f m| ≤ a) :
    ∑ m, |f m| ≤ 2*a := by
  let c (m : ZMod N) := if 0 ≤ f m then (1:ℝ) else 0
  have hc : ∀ m, 0 ≤ c m ∧ c m ≤ 1 := by intro m; unfold c; split <;> norm_num
  have hn : ∀ m, 0 ≤ 1-c m ∧ 1-c m ≤ 1 := by intro m; constructor <;> linarith [hc m]
  have he (m : ZMod N) : |f m| = c m * f m - (1 - c m) * f m := by
    unfold c
    split_ifs with hm
    · simp [abs_of_nonneg hm]
    · simp [abs_of_neg (lt_of_not_ge hm)]
  simp_rw [he,sum_sub_distrib]
  linarith only [(abs_le.mp (h c hc)).2, (abs_le.mp (h _ hn)).1]

theorem gap_prime_absolute (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N],
      N.Prime → N₀ ≤ N → ∀ b : Fin 4 → ℕ, ∀ g r l u : ZMod N → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ rowPrime w N (b 0) x) → (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      (∀ x, 0 ≤ l x ∧ l x ≤ rowPrime w N (b 1) x) →
      (∀ x, 0 ≤ u x ∧ u x ≤ rowPrime w N (b 3) x) →
      CutSmall 3 N (fun d => g d - r d) ε →
      ∑ m : ZMod N, |∑ d : ZMod N, (g d - r d) * l (m-d) * u (m+d)| ≤ γ*(N:ℝ)^2 := by
  obtain ⟨ε,hε,w₀,hw⟩ := gap_prime_transfer (γ/2) (by positivity)
  refine ⟨ε,hε,w₀,?_⟩
  intro w hw'
  obtain ⟨N₀,hN₀⟩ := hw w hw'
  refine ⟨N₀,?_⟩
  intro N _ hpr hN b g r l u hg hr hl hu hcut
  rw [show γ*(N:ℝ)^2 = 2*(γ/2 * (N:ℝ)^2) by ring]
  apply absolute_of_tests
  intro c hc
  have ht := hN₀ N hpr hN b g r l c u hg hr hl hc hu hcut
  have hp : (0:ℝ) < (N:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hpr.pos) _
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at ht
  convert ht using 2
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end PrimeHalfGap.Dispersion.RowForms
end
