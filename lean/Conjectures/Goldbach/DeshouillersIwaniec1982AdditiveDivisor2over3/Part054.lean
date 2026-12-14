import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part053

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 800000 in
def MixedBound (F : ℝ → ℝ → ℂ) (D : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℂ,
    (∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, HasDerivAt (fun t => F t y) (X x y) x) ∧
    (∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, HasDerivAt (X x) (Y x y) y) ∧
    (∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, ‖Y x y‖ ≤ D)

set_option maxHeartbeats 800000 in
theorem mixedBound_cell {F : ℝ → ℝ → ℝ → ℂ} {t D H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    (i j : ℕ) (hi : (i:ℝ)+1 ≤ 2*H) (hj : (j:ℝ)+1 ≤ 2*K)
    (hF : MixedBound (fun x y => F x y t) D) :
    ‖cellDifference F (i/H) ((i+1:ℝ)/H) (j/K) ((j+1:ℝ)/K) t‖ ≤ D/(H*K) := by
  obtain ⟨X,Y,hx,hy,hY⟩ := hF
  have subbox (a : ℕ) {T : ℝ} (ht : 0 < T) (ha : (a:ℝ)+1 ≤ 2*T) :
      Icc ((a:ℝ)/T) (((a:ℝ)+1)/T) ⊆ Icc (0:ℝ) 2 :=
    Icc_subset_Icc (by positivity) ((div_le_iff₀ ht).mpr ha)
  have he := rectangle_difference (show (i:ℝ)/H ≤ ((i:ℝ)+1)/H by gcongr <;> linarith)
    (show (j:ℝ)/K ≤ ((j:ℝ)+1)/K by gcongr <;> linarith) (fun x y => F x y t) X Y
    (fun x h y h' => hx x (subbox i hH hi h) y (subbox j hK hj h'))
    (fun x h y h' => hy x (subbox i hH hi h) y (subbox j hK hj h'))
    (fun x h y h' => hY x (subbox i hH hi h) y (subbox j hK hj h'))
  unfold cellDifference
  convert he using 1 <;> congr 1 <;> ring

set_option maxHeartbeats 800000 in
def inJets (F : ℝ → ℝ → ℝ → ℂ) (j : ℕ) (x y t : ℝ) :=
  iteratedDeriv j (fun s => F x y s/(s:ℂ)) t
set_option maxHeartbeats 800000 in
def logJets (F : ℝ → ℝ → ℝ → ℂ) (j : ℕ) (x y u : ℝ) :=
  iteratedDeriv j (fun s => F x y (Real.exp s)) u

set_option maxHeartbeats 800000 in
theorem sampled_window_jets {τ H K D U : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hK : 0 < K)
    (F : ℝ → ℝ → ℝ → ℂ) (hf : ∀ x y, ContDiff ℝ ∞ (F x y))
    (hs : ∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) (N i j : ℕ)
    (hi : (i:ℝ)+1 ≤ 2*H) (hj : (j:ℝ)+1 ≤ 2*K)
    (hD : ∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun x y => inJets F l x y t) D)
    (hU : ∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) U) :
    let x₀ := (i:ℝ)/H
    let x₁ := ((i:ℝ)+1)/H
    let y₀ := (j:ℝ)/K
    let y₁ := ((j:ℝ)+1)/K
    let w := windowOfNormalized hτ (cellDifference F x₀ x₁ y₀ y₁) (cell_smooth hf _ _ _ _) (cell_support hs _ _ _ _)
    physicalJetBound w N (D/(H*K)) ∧ logJetBound w (U/(H*K)) := by
  dsimp only
  constructor
  · intro l hl t ht
    rw [windowOfNormalized_intrinsic]
    let A (x y s : ℝ) := F x y s/(s:ℂ)
    have hA (x y : ℝ) : ContDiff ℝ ∞ (A x y) := by
      have h := intrinsicWeight_smooth (τ:=1) one_pos (windowOfNormalized one_pos _ (hf x y) (hs x y))
      rwa [windowOfNormalized_intrinsic] at h
    have he : (fun s => cellDifference F (i/H) ((i+1:ℝ)/H) (j/K) ((j+1:ℝ)/K) s/(s:ℂ)) =
        cellDifference A (i/H) ((i+1:ℝ)/H) (j/K) ((j+1:ℝ)/K) := by
      funext s; dsimp [cellDifference,A]; ring
    rw [he,cell_iteratedDeriv hA]
    exact mixedBound_cell hH hK i j hi hj (F:=fun x y => iteratedDeriv l (A x y)) (hD l hl t ht)
  · intro u hu l hl
    let B (x y s : ℝ) := F x y (Real.exp s)
    have hB (x y : ℝ) : ContDiff ℝ ∞ (B x y) := (hf x y).comp Real.contDiff_exp
    change ‖iteratedDeriv l (fun z => cellDifference B (i/H) (((i:ℝ)+1)/H) (j/K) (((j:ℝ)+1)/K) (z-Real.log τ)) u‖ ≤ _
    rw [iteratedDeriv_comp_sub_const]
    dsimp only
    rw [cell_iteratedDeriv hB]
    have hlog : u-Real.log τ ∈ Icc (0:ℝ) (Real.log 8) := by
      rw [Real.log_mul (by norm_num) hτ.ne'] at hu
      constructor <;> linarith [hu.1,hu.2]
    exact mixedBound_cell hH hK i j hi hj (F:=fun x y => iteratedDeriv l (B x y)) (hU l hl _ hlog)
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
/-- Geometric estimate for one actual smooth function of three variables.
Only its two normalized frequency derivatives of each window jet are charged.
There is no sum of test-dependent constants or cost per lattice point. -/
theorem geometric_sieve_from_hessian {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q D U : ℝ) (N A B : ℕ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℝ → ℝ → ℝ → ℂ),
      (∀ x y, ContDiff ℝ ∞ (F x y)) → (∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) →
      (∀ y t, F 0 y t = 0) → (∀ x t, F x 0 t = 0) →
      0 < P → 0 < Q → (A:ℝ) ≤ 2*P → (B:ℝ) ≤ 2*Q →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      8*τ ≤ 1/100 → 2 ≤ N → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      0 ≤ D → 0 ≤ U →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun x y => inJets F l x y t) D) →
      (∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) U) →
      let Y := 8*|v*τ|
      ‖jointModulatedSum hτ v J M c d hJ hM (fun n m t => F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ))‖ ≤
        4*windowConstant D U*((2+Real.log (2/τ))/Y*
        Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε*∑ m ∈ M, ‖d m‖^2)*
        Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε*∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,H⟩ := joint_geometric_sieve he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q D U N A B J M c d hJ hM F hF hs h₁ h₂ hP hQ hA hB hJ' hM' hcut hN hz hab hD hU hphys hlog
  let S (n m : ℕ) (t : ℝ) := F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ)
  let g (i j : ℕ) := windowOfNormalized hτ
    (cellDifference F (i/P) (((i:ℝ)+1)/P) (j/Q) (((j:ℝ)+1)/Q)) (cell_smooth hF _ _ _ _) (cell_support hs _ _ _ _)
  have hg (i j : ℕ) : (g i j).physical = mixedStep S i j := by
    funext t
    change (windowOfNormalized _ _ _ _).physical _ = _
    rw [windowOfNormalized_physical]
    simp only [cellDifference,mixedStep,S,Nat.cast_add,Nat.cast_one]
  have hbound := H hτ v P Q N A B J M c d hJ hM S g (fun _ _ => D/(P*Q)) (fun _ _ => U/(P*Q))
    (by intro n t; simpa [S] using h₁ ((n:ℝ)/Q) (t/τ))
    (by intro n t; simpa [S] using h₂ ((n:ℝ)/P) (t/τ))
    (fun i _ j _ => hg i j) hJ' hM' hcut hN
    (fun i hi j hj => sampled_window_jets hτ hP hQ F hF hs N i j
      (le_trans (by exact_mod_cast hi : (i:ℝ)+1 ≤ A) hA)
      (le_trans (by exact_mod_cast hj : (j:ℝ)+1 ≤ B) hB) hphys hlog)
    hP hQ hz hab
    (fun n hn => (by exact_mod_cast hJ' n hn : (n.natAbs:ℝ) ≤ A).trans hA)
    (fun m hm => (by exact_mod_cast hM' m hm : (m.natAbs:ℝ) ≤ B).trans hB)
  dsimp only at hbound ⊢
  have hfactor : 0 ≤ (2+Real.log (2/τ))/(8*|v*τ|) := by
    have h : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
    positivity
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hfactor (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hwin := windowConstant_nonneg hD hU
  have hw : windowConstant (D/(P*Q)) (U/(P*Q)) = windowConstant D U/(P*Q) := by unfold windowConstant; ring
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hw]
  have hprod : (A:ℝ)*(B:ℝ) ≤ 4*(P*Q) := (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right hprod (div_nonneg hwin (mul_pos hP hQ).le)
  calc _ = ((A:ℝ)*(B:ℝ))*(windowConstant D U/(P*Q)) := by ring
       _ ≤ _ := hh
       _ = _ := by field_simp [hP.ne',hQ.ne']
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff
noncomputable section

theorem boundedCoordinate_range (s : ℝ) : boundedCoordinate s ∈ Icc (7/8:ℝ) 2 := by
  have hg : 0 ≤ coordinateGate s ∧ coordinateGate s ≤ 1 := by
    dsimp [coordinateGate,lowWindow];constructor <;> linarith [w0_le_one (2*(4*s-5/2)-5/2),w0_nonneg (2*(4*s-5/2)-5/2)]
  have hl₀ : 0 ≤ lowWindow (s-1/2) := w0_nonneg _
  have hl₁ : lowWindow (s-1/2) ≤ 1 := w0_le_one _
  let w := coordinateGate s*lowWindow (s-1/2)
  have hw₀ : 0 ≤ w := mul_nonneg hg.1 hl₀
  have hw₁ : w ≤ 1 := (mul_le_mul hg.2 hl₁ hl₀ zero_le_one).trans_eq (by norm_num)
  by_cases low : s ≤ 7/8
  · simp [boundedCoordinate,coordinateGate,lowWindow_one (show 4*s-5/2 ≤ 1 by linarith)];norm_num
  by_cases high : 2 ≤ s
  · rw [boundedCoordinate,lowWindow_zero (s:=s-1/2) (by linarith)];norm_num
  change 7/8 ≤ 1+w*(s-1) ∧ 1+w*(s-1) ≤ 2
  have mid₁ : 7/8 ≤ s := by linarith
  have mid₂ : s ≤ 2 := by linarith
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left mid₁ hw₀,mul_le_mul_of_nonneg_left mid₂ hw₀,hw₁]

theorem spectral_window_extended_support (W : ℝ → ℂ) (h g i : ℕ) (R x r₀ V α β : ℝ)
    {z : ℝ} (hz : z ∉ Icc (1:ℝ) 8) :
    divisorSpectralWindow W h g i R x r₀ V (boundedCoordinate α) (boundedCoordinate β) z = 0 := by
  have a := boundedCoordinate_range α
  have b := boundedCoordinate_range β
  let u := boundedCoordinate α
  let v := boundedCoordinate β
  have u0 : 0 ≤ u := by dsimp [u];linarith [a.1]
  have v0 : 0 ≤ v := by dsimp [v];linarith [b.1]
  have low : 7/8 ≤ Real.sqrt (u*v) := Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_le_mul a.1 b.1 (by norm_num : (0:ℝ) ≤ 7/8) u0])
  have high : Real.sqrt (u*v) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    nlinarith only [mul_le_mul a.2 b.2 v0 (by norm_num : (0:ℝ) ≤ 2)]⟩
  have ho : modulusRatio u v z ∉ Ioo (1/2:ℝ) (3/2) := by
    intro hin;by_cases hz0 : 0 < z
    · have h₁ := (lt_div_iff₀ hz0).mp hin.1
      have h₂ := (div_lt_iff₀ hz0).mp hin.2
      exact hz ⟨by linarith,by linarith⟩
    · have hn : modulusRatio u v z ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hz0)
      linarith [hin.1]
  have H (f : ℝ → ℝ) (L : ℝ) : spectralModulusWindow f L u v z = 0 := by
    simp [spectralModulusWindow,logWindow,radialTest,radialWindow_support _ ho]
  change divisorSpectralWindow W h g i R x r₀ V u v z = 0
  simp [divisorSpectralWindow,H]

def smoothBoxWindow (W : ℝ → ℂ) (h g i : ℕ) (R x p V α β z : ℝ) : ℂ :=
  ((coordinateGate α*coordinateGate β:ℝ):ℂ) *
    divisorSpectralWindow W h g i R x (p*Real.sqrt (boundedCoordinate β/boundedCoordinate α)) V
      (boundedCoordinate α) (boundedCoordinate β) z

theorem smoothBoxWindow_support (W : ℝ → ℂ) (h g i : ℕ) (R x p V α β : ℝ) {z : ℝ}
    (hz : z ∉ Icc (1:ℝ) 8) : smoothBoxWindow W h g i R x p V α β z = 0 := by
  simp [smoothBoxWindow,spectral_window_extended_support _ _ _ _ _ _ _ _ α β hz]

theorem smoothBoxWindow_axes (W : ℝ → ℂ) (h g i : ℕ) (R x p V s z : ℝ) :
    smoothBoxWindow W h g i R x p V 0 s z = 0 ∧ smoothBoxWindow W h g i R x p V s 0 z = 0 := by
  simp [smoothBoxWindow,coordinateGate_zero]

theorem smoothBoxWindow_on_band (W : ℝ → ℂ) (h g i u b : ℕ) {R x H K V z : ℝ}
    (hx : 0 ≤ x) (hH : 0 < H) (hK : 0 < K) (hg : 0 < g) (hb : 0 < b)
    (hU : (u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) (hB : (b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) :
    smoothBoxWindow W h g i R x (Real.sqrt (H*x/((g:ℝ)*K))/R) V ((b:ℝ)/K) ((u:ℝ)/H) z =
      divisorSpectralWindow W h g i R x (Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R) V ((b:ℝ)/K) ((u:ℝ)/H) z := by
  obtain ⟨h₁,h₂⟩ := boundedCoordinate_eq hB
  obtain ⟨h₃,h₄⟩ := boundedCoordinate_eq hU
  simp only [smoothBoxWindow,h₁,h₂,h₃,h₄,one_mul,Complex.ofReal_one]
  congr 1
  rw [div_mul_eq_mul_div,← Real.sqrt_mul (by positivity)]
  congr 2;field_simp <;> ring
end
end DiAdditiveResearch.Arithmetic
end
