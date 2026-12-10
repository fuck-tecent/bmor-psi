import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount

open Complex Filter Topology Set Real

namespace DirichletShortWindowZeroCoverageAux

private lemma nat_eq_of_norm_sub_lt_half {k m : ℕ}
    (h : ‖(k : ℂ) - (m : ℂ)‖ < 1 / 2) : k = m := by
  have habs : |(k : ℝ) - (m : ℝ)| < 1 / 2 := by
    have hcast : (k : ℂ) - (m : ℂ) = (((k : ℝ) - (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hlt := abs_lt.mp habs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkm | hmk
  · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith
  · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith

private lemma differentiable_gammaFactor_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (fun s : ℂ => (χ.gammaFactor s)⁻¹) := by
  by_cases he : χ.Even
  · intro s
    have h : (fun u : ℂ => (χ.gammaFactor u)⁻¹) = fun u => (Complex.Gammaℝ u)⁻¹ := by
      funext u
      rw [he.gammaFactor_def]
    rw [h]
    exact Complex.differentiable_Gammaℝ_inv s
  · intro s
    have h : (fun u : ℂ => (χ.gammaFactor u)⁻¹) = fun u => (Complex.Gammaℝ (u + 1))⁻¹ := by
      funext u
      simp only [DirichletCharacter.gammaFactor, he, ite_false]
    rw [h]
    exact DifferentiableAt.comp (g := fun z : ℂ => (Complex.Gammaℝ z)⁻¹)
      (f := fun u : ℂ => u + 1) s (Complex.differentiable_Gammaℝ_inv (s + 1))
      (differentiableAt_id.add_const (1 : ℂ))

private lemma gammaFactor_ne_zero_of_re_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {w : ℂ} (hw : 0 < w.re) : χ.gammaFactor w ≠ 0 := by
  by_cases he : χ.Even
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hw
  · simp only [DirichletCharacter.gammaFactor, he, ite_false]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma LFunction_eq_completed_mul_inv {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) :
    χ.LFunction = fun s : ℂ => χ.completedLFunction s * (χ.gammaFactor s)⁻¹ := by
  funext s
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr hq), div_eq_mul_inv]

private lemma LFunction_eq_zero_iff_completed {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    χ.LFunction w = 0 ↔ χ.completedLFunction w = 0 := by
  have hne : (χ.gammaFactor w)⁻¹ ≠ 0 := inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ hw)
  rw [congrFun (LFunction_eq_completed_mul_inv hq χ) w, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hne, Or.inl⟩

private lemma analyticOrderAt_LFunction_eq_completed {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {w : ℂ} (hw : 0 < w.re) :
    analyticOrderAt χ.LFunction w = analyticOrderAt χ.completedLFunction w := by
  have hF_an : AnalyticAt ℂ χ.completedLFunction w :=
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt w
  have hG_an : AnalyticAt ℂ (fun s : ℂ => (χ.gammaFactor s)⁻¹) w :=
    (differentiable_gammaFactor_inv χ).analyticAt w
  have hG_ne : (χ.gammaFactor w)⁻¹ ≠ 0 := inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ hw)
  rw [LFunction_eq_completed_mul_inv hq χ, analyticOrderAt_fun_mul hF_an hG_an,
    hG_an.analyticOrderAt_eq_zero.mpr hG_ne, add_zero]

private lemma analyticOrderAt_toNat_pos_of_zero {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F Set.univ) {w₀ w : ℂ} (hw₀ : F w₀ ≠ 0) (hw : F w = 0) :
    0 < (analyticOrderAt F w).toNat := by
  have hne_top : analyticOrderAt F w ≠ ⊤ := by
    apply hF_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ w₀) (Set.mem_univ w)
    rw [(hF_an w₀ (Set.mem_univ w₀)).analyticOrderAt_eq_zero.mpr hw₀]
    simp
  have hne_zero : analyticOrderAt F w ≠ 0 := fun h0 =>
    ((hF_an w (Set.mem_univ w)).analyticOrderAt_eq_zero.mp h0) hw
  refine Nat.pos_of_ne_zero fun h0 => hne_zero ?_
  rw [← ENat.natCast_toNat hne_top, h0]
  rfl

end DirichletShortWindowZeroCoverageAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletShortWindowZeroCoverage : (by
  classical
  exact
    let z := fun (x y : ℝ) => (x : ℂ)+(y : ℂ)*Complex.I
    let closed := fun (a b l h : ℝ) =>
      {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc l h}
    let inside := fun (a b l h : ℝ) =>
      {w : ℂ | w.re ∈ Set.Ioo a b ∧ w.im ∈ Set.Ioo l h}
    let logDer := fun (f : ℂ → ℂ) (w : ℂ) => deriv f w/f w
    let countIntegral := fun (f : ℂ → ℂ) (a b l h : ℝ) =>
      ((∫ x in a..b, logDer f (z x l))+
       Complex.I*(∫ y in l..h, logDer f (z b y))-
       (∫ x in a..b, logDer f (z x h))-
       Complex.I*(∫ y in l..h, logDer f (z a y)))/(2*(Real.pi : ℂ)*Complex.I)
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℂ),
      0 < w.re → w.re < 1 → χ.LFunction w = 0 → w.re = 1/2
    let line := fun (γ : ℝ) => z (1/2) γ
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (n : ℕ) (L H : ℝ) (lo hi : Fin n → ℝ) (mult : Fin n → ℕ), L < H →
        (∀ i, L ≤ lo i ∧ lo i < hi i ∧ hi i ≤ H) →
        (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
        let f := χ.LFunction
        let F := χ.completedLFunction
        let boundaryOK := fun l h : ℝ =>
          ∀ w ∈ closed (1/4) (3/4) l h, w ∉ inside (1/4) (3/4) l h → f w ≠ 0
        let approx := fun (l h : ℝ) (m : ℕ) =>
          ‖countIntegral f (1/4) (3/4) l h-(m : ℂ)‖ < 1/2
        let zeros := fun l h : ℝ => {γ : ℝ | γ ∈ Set.Ioo l h ∧ F (line γ) = 0}
        boundaryOK L H → approx L H (∑ i, mult i) →
        (∀ i, boundaryOK (lo i) (hi i) ∧ approx (lo i) (hi i) (mult i)) →
        (∀ i, ∃ ws : Finset ℝ, (↑ws : Set ℝ) = zeros (lo i) (hi i) ∧
          (∑ γ ∈ ws, (analyticOrderAt F (line γ)).toNat) = mult i) ∧
        (∀ γ ∈ Set.Icc L H, F (line γ) = 0 → ∃ i, γ ∈ Set.Ioo (lo i) (hi i))) := by
  classical
  intro z closed inside logDer countIntegral GRH line hGRH q _ hq χ hprim n L H lo hi mult hLH
    hsub hdisj f F boundaryOK approx zeros hbdy_big happrox_big hloc
  have hq1 : q ≠ 1 := by omega
  have hχ : χ ≠ 1 := by
    intro he
    have hh := hprim
    rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hh
    omega
  have hf_an : ∀ l h : ℝ, AnalyticOnNhd ℂ f (closed (1 / 4) (3 / 4) l h) := fun l h w _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun w _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt w
  have hline_re : ∀ γ : ℝ, (line γ).re = 1 / 2 := fun γ => by
    simp [line, z]
  have hline_im : ∀ γ : ℝ, (line γ).im = γ := fun γ => by
    simp [line, z]
  have hrect := Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount
  have hwindow : ∀ (l h : ℝ) (m : ℕ), l < h → boundaryOK l h → approx l h m →
      ∃ ws : Finset ℝ, (↑ws : Set ℝ) = zeros l h ∧
        (∑ γ ∈ ws, (analyticOrderAt F (line γ)).toNat) = m := by
    intro l h m hlh hbdy happrox
    obtain ⟨ws_c, hws_c_set, hws_c_eq⟩ :=
      hrect f (1 / 4) (3 / 4) l h (by norm_num) hlh (hf_an l h) hbdy
    have hws_c_mem : ∀ w ∈ ws_c, w ∈ inside (1 / 4) (3 / 4) l h ∧ f w = 0 := fun w hw => by
      have hmem : w ∈ (↑ws_c : Set ℂ) := hw
      rw [hws_c_set] at hmem
      exact hmem
    have hws_c_re : ∀ w ∈ ws_c, w.re = 1 / 2 := fun w hw => by
      obtain ⟨⟨hre, _⟩, hf0⟩ := hws_c_mem w hw
      exact hGRH q χ w (by linarith [hre.1]) (by linarith [hre.2]) hf0
    have hws_c_line : ∀ w ∈ ws_c, line w.im = w := fun w hw => by
      apply Complex.ext
      · rw [hline_re, hws_c_re w hw]
      · exact hline_im w.im
    have hK_eq_m : (∑ w ∈ ws_c, (analyticOrderAt f w).toNat) = m := by
      apply DirichletShortWindowZeroCoverageAux.nat_eq_of_norm_sub_lt_half
      have hcast : ((∑ w ∈ ws_c, (analyticOrderAt f w).toNat : ℕ) : ℂ) =
          countIntegral f (1 / 4) (3 / 4) l h := by
        rw [Nat.cast_sum]
        exact hws_c_eq.symm
      rw [hcast]
      exact happrox
    refine ⟨ws_c.image Complex.im, ?_, ?_⟩
    · ext γ
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨⟨hre, him⟩, hf0⟩ := hws_c_mem w hw
        refine ⟨him, ?_⟩
        rw [hws_c_line w hw]
        exact (DirichletShortWindowZeroCoverageAux.LFunction_eq_zero_iff_completed hq1 χ
          (by linarith [hre.1])).mp hf0
      · rintro ⟨hγ_Ioo, hF0⟩
        refine ⟨line γ, ?_, hline_im γ⟩
        have hmem_set : line γ ∈ {w ∈ inside (1 / 4) (3 / 4) l h | f w = 0} := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hline_re]; constructor <;> norm_num
          · rw [hline_im]; exact hγ_Ioo
          · exact (DirichletShortWindowZeroCoverageAux.LFunction_eq_zero_iff_completed hq1 χ
              (by rw [hline_re]; norm_num)).mpr hF0
        rw [← hws_c_set] at hmem_set
        exact hmem_set
    · have hinj : Set.InjOn Complex.im (↑ws_c : Set ℂ) := by
        intro w₁ hw₁ w₂ hw₂ him
        rw [← hws_c_line w₁ hw₁, ← hws_c_line w₂ hw₂, him]
      rw [Finset.sum_image hinj]
      have hsum_eq : (∑ w ∈ ws_c, (analyticOrderAt F (line w.im)).toNat) =
          ∑ w ∈ ws_c, (analyticOrderAt f w).toNat := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hre_pos : 0 < w.re := by rw [hws_c_re w hw]; norm_num
        rw [hws_c_line w hw,
          DirichletShortWindowZeroCoverageAux.analyticOrderAt_LFunction_eq_completed hq1 χ hχ hre_pos]
      rw [hsum_eq, hK_eq_m]
  have hlocal : ∀ i, ∃ ws : Finset ℝ, (↑ws : Set ℝ) = zeros (lo i) (hi i) ∧
      (∑ γ ∈ ws, (analyticOrderAt F (line γ)).toNat) = mult i := fun i =>
    hwindow (lo i) (hi i) (mult i) (hsub i).2.1 (hloc i).1 (hloc i).2
  refine ⟨hlocal, ?_⟩
  choose ws hws_set hws_sum using hlocal
  obtain ⟨ws_big, hbig_set, hbig_sum⟩ := hwindow L H (∑ i, mult i) hLH hbdy_big happrox_big
  let U : Finset ℝ := Finset.univ.biUnion ws
  have hU_sub : U ⊆ ws_big := by
    intro γ hγ
    obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.mp hγ
    have hmem : γ ∈ (↑(ws i) : Set ℝ) := hγi
    rw [hws_set i] at hmem
    have hbig_mem : γ ∈ zeros L H :=
      ⟨⟨lt_of_le_of_lt (hsub i).1 hmem.1.1, lt_of_lt_of_le hmem.1.2 (hsub i).2.2⟩, hmem.2⟩
    rw [← hbig_set] at hbig_mem
    exact hbig_mem
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) ws := by
    intro i _ j _ hij
    change Disjoint (ws i) (ws j)
    rw [Finset.disjoint_left]
    intro γ hγi hγj
    have hi_mem : γ ∈ (↑(ws i) : Set ℝ) := hγi
    have hj_mem : γ ∈ (↑(ws j) : Set ℝ) := hγj
    rw [hws_set i] at hi_mem
    rw [hws_set j] at hj_mem
    rcases hdisj i j hij with hle | hle <;> linarith [hi_mem.1.1, hi_mem.1.2, hj_mem.1.1, hj_mem.1.2]
  have hU_sum : (∑ γ ∈ U, (analyticOrderAt F (line γ)).toNat) =
      ∑ γ ∈ ws_big, (analyticOrderAt F (line γ)).toNat := by
    rw [Finset.sum_biUnion hpw]
    simp_rw [hws_sum]
    exact hbig_sum.symm
  have hsdiff_zero : (∑ γ ∈ ws_big \ U, (analyticOrderAt F (line γ)).toNat) = 0 := by
    have hadd := Finset.sum_sdiff (f := fun γ : ℝ => (analyticOrderAt F (line γ)).toNat) hU_sub
    omega
  have hF_w0_ne : F (z (1 / 4) L) ≠ 0 := by
    have hw0_closed : z (1 / 4) L ∈ closed (1 / 4) (3 / 4) L H := by
      refine ⟨?_, ?_⟩
      · simp [z]; norm_num
      · simp [z]; exact hLH.le
    have hw0_not_in : z (1 / 4) L ∉ inside (1 / 4) (3 / 4) L H := by
      intro hin
      have hlt : (1 / 4 : ℝ) < 1 / 4 := by simpa [z] using hin.1.1
      exact lt_irrefl _ hlt
    have hf_ne : f (z (1 / 4) L) ≠ 0 := hbdy_big (z (1 / 4) L) hw0_closed hw0_not_in
    exact mt (DirichletShortWindowZeroCoverageAux.LFunction_eq_zero_iff_completed hq1 χ
      (by simp [z])).mpr hf_ne
  intro γ hγ_Icc hFγ
  have hγ_Ioo : γ ∈ Set.Ioo L H := by
    refine ⟨lt_of_le_of_ne hγ_Icc.1 ?_, lt_of_le_of_ne hγ_Icc.2 ?_⟩
    · intro hEq
      rw [← hEq] at hFγ
      have hcl : line L ∈ closed (1 / 4) (3 / 4) L H := by
        refine ⟨?_, ?_⟩
        · rw [hline_re]; constructor <;> norm_num
        · rw [hline_im]; exact ⟨le_rfl, hLH.le⟩
      have hni : line L ∉ inside (1 / 4) (3 / 4) L H := by
        intro hin
        have hlt : L < L := by simpa [hline_im] using hin.2.1
        exact lt_irrefl _ hlt
      exact hbdy_big (line L) hcl hni
        ((DirichletShortWindowZeroCoverageAux.LFunction_eq_zero_iff_completed hq1 χ
          (by rw [hline_re]; norm_num)).mpr hFγ)
    · intro hEq
      rw [hEq] at hFγ
      have hcl : line H ∈ closed (1 / 4) (3 / 4) L H := by
        refine ⟨?_, ?_⟩
        · rw [hline_re]; constructor <;> norm_num
        · rw [hline_im]; exact ⟨hLH.le, le_rfl⟩
      have hni : line H ∉ inside (1 / 4) (3 / 4) L H := by
        intro hin
        have hlt : H < H := by simpa [hline_im] using hin.2.2
        exact lt_irrefl _ hlt
      exact hbdy_big (line H) hcl hni
        ((DirichletShortWindowZeroCoverageAux.LFunction_eq_zero_iff_completed hq1 χ
          (by rw [hline_re]; norm_num)).mpr hFγ)
  have hγ_big : γ ∈ ws_big := by
    have hmem : γ ∈ zeros L H := ⟨hγ_Ioo, hFγ⟩
    rw [← hbig_set] at hmem
    exact hmem
  have hγ_U : γ ∈ U := by
    by_contra hnotU
    have hmem_sdiff : γ ∈ ws_big \ U := Finset.mem_sdiff.mpr ⟨hγ_big, hnotU⟩
    have hord0 : (analyticOrderAt F (line γ)).toNat = 0 :=
      (Finset.sum_eq_zero_iff.mp hsdiff_zero) γ hmem_sdiff
    have hord_pos := DirichletShortWindowZeroCoverageAux.analyticOrderAt_toNat_pos_of_zero
      hF_an hF_w0_ne hFγ
    omega
  obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.mp hγ_U
  have hmem : γ ∈ (↑(ws i) : Set ℝ) := hγi
  rw [hws_set i] at hmem
  exact ⟨i, hmem.1⟩
