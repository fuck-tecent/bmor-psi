import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridShell
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MobiusSeparation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SectionVolumePerturbation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ShortMinorMoment
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.DavenportMoment
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.CenteredEnergy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NormGrid

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridEnergy (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardGridMoment

open NumberField Filter Finset MaynardBilinear MaynardMaximal MaynardIntegralCoordinates
  MaynardMinorMobius MaynardArchIntersection MaynardArchDirection MaynardArchGrid
  MaynardGramStability MaynardKernelBoundary
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ : ℕ}
  (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
  (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

abbrev BoxPair (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

def columnLabel (H : ℕ) (A D : ℝ) (q : ℕ) (y : ↥I.val) : Label n q :=
  label ((H:ℝ)/A) H D q (coordinates hn E y.val)

def emitted (H : ℕ) (A C D : ℝ) (q : ℕ) : Finset (Label n q) :=
  (insideBall hn E I A C H).image (columnLabel hn E I H A D q)

def gridWeight (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (D : ℝ) (q : ℕ) (u : Label n q) : ℝ :=
  ∑ y ∈ insideBall hn E I A C H with columnLabel hn E I H A D q y = u, weight I T g y

def location (H : ℕ) (A D : ℝ) (w : ↥I.val × ↥I.val) : BoxPair n :=
  (grid ((H:ℝ)/A) H D (coordinates hn E w.1.val),
    grid ((H:ℝ)/A) H D (coordinates hn E w.2.val))

def qualifies (H : ℕ) (A C P D : ℝ) (t : BoxPair n) : Prop :=
  ∃ w ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H,
    location hn E I H A D w = t ∧
      ((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤
        (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ)

def retainedPairs (H : ℕ) (A C P D : ℝ) : Finset (↥I.val × ↥I.val) :=
  (insideBall hn E I A C H ×ˢ insideBall hn E I A C H).filter fun w =>
    qualifies hn E hkn I H A C P D (location hn E I H A D w)

def gridArch (H : ℕ) (A C P D : ℝ) (t : BoxPair n) : ℝ :=
  if h : qualifies hn E hkn I H A C P D t then archAt hn E hkn b I H A C h.choose else 0

def gridCoefficient (H : ℕ) (A C P D : ℝ) (r d : ℕ)
    (u v : Label n (kernelModulus hn E I * (r*d))) : ℝ :=
  localFactor hn E hkn I r d (u.2,v.2) * gridArch hn E hkn b I H A C P D (u.1,v.1)

def gridMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (M N P D : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
    let q := kernelModulus hn E I * (r*d)
    ∑ u ∈ emitted hn E I H A C D q, ∑ v ∈ emitted hn E I H A C D q,
      gridWeight hn E I H A C T g D q u * gridWeight hn E I H A C T g D q v *
        gridCoefficient hn E hkn b I H A C P D r d u v

theorem emitted_subset (H : ℕ) (A C D : ℝ) (q : ℕ) [NeZero q] (hH : 1 < H) (hA : 0 < A) :
    emitted hn E I H A C D q ⊆ labels n (columnScale n I C) H D q := by
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hH)
  exact label_mem (by positivity) hH D _ (inside_bound hn E I y hy)

theorem gridArch_bound (H : ℕ) (A C P D : ℝ) (t : BoxPair n)
    (h2 : 2*k < n) (hH : 1 < H) (hA : 0 < A) (hC : 0 < C) :
    |gridArch hn E hkn b I H A C P D t| ≤
      slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k) / (((H:ℝ)/A)^(2*k)/(Real.log H)^P) := by
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hl := Real.log_pos hH'
  have hL : 0 < ((H:ℝ)/A)^(2*k)/(Real.log H)^P := by positivity
  unfold gridArch
  split_ifs with h
  · let x := coordinates hn E h.choose.1.val
    let y := coordinates hn E h.choose.2.val
    have hm : ((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤ (maxMinor hkn θ x y:ℝ) :=
      h.choose_spec.2.2
    have hg := minorGcd_ne_of_maxMinor hkn θ x y (Nat.cast_pos.mp (hL.trans_le hm))
    obtain ⟨hlo,hhi⟩ := archFactor_bound hn hkn h2 θ b H (kernelModulus hn E I) A C x y
      (by positivity) hg hL (hm.trans (maxMinor_le_denominator hkn θ x y))
    exact (abs_of_nonneg hlo).trans_le hhi
  · rw [abs_zero]
    exact div_nonneg (mul_nonneg (slabConstant_nonneg _) (by positivity)) hL.le

theorem gridCoefficient_bound (H : ℕ) (A C P D : ℝ) (r d : ℕ)
    (u v : Label n (kernelModulus hn E I * (r*d)))
    (h2 : 2*k < n) (hH : 1 < H) (hA : 0 < A) (hC : 0 < C) :
    |gridCoefficient hn E hkn b I H A C P D r d u v| ≤
      (r:ℝ)*(kernelModulus hn E I:ℝ)^n *
        (slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k) / (((H:ℝ)/A)^(2*k)/(Real.log H)^P)) := by
  rw [gridCoefficient,abs_mul]
  exact mul_le_mul (localFactor_bound hn E hkn I r d _)
    (gridArch_bound hn E hkn b I H A C P D _ h2 hH hA hC) (abs_nonneg _) (by positivity)

theorem omitted_small (H : ℕ) (A C P D : ℝ)
    (w : ↥I.val × ↥I.val)
    (hw : w ∈ (insideBall hn E I A C H ×ˢ insideBall hn E I A C H) \
      retainedPairs hn E hkn I H A C P D) :
    (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ) ≤
      ((H:ℝ)/A)^(2*k)/(Real.log H)^P := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hw
  exact le_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁,w,h₁,rfl,h⟩)

end
end MaynardGridMoment

namespace MaynardArchGrid

open NumberField Filter Finset MaynardBilinear MaynardMaximal MaynardIntegralCoordinates
  MaynardMinorMobius MaynardArchIntersection MaynardArchDirection MaynardGridMoment
  MaynardShortMinor MaynardReducedKernel MaynardMinorRight
open scoped Classical nonZeroDivisors

noncomputable section

variable {n k m θ H Q : ℕ} {A B C W P L D F Z : ℝ}

def gridDepth (P L : ℝ) : ℝ := max (max P 0) (max P 0 + max P 0 + L) + 1

theorem gridDepth_pos (P L : ℝ) : 0 < gridDepth P L := add_pos_of_nonneg_of_pos
  ((le_max_right P 0).trans (le_max_left ..)) zero_lt_one

private theorem absorb (c : ℝ) (h : P < D) :
    ∀ᶠ H : ℕ in atTop, c*(Real.log H)^P ≤ (Real.log H)^D := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp hl
  filter_upwards [hl.eventually_gt_atTop 0, ht.eventually_ge_atTop c] with H hH hu
  change 0 < Real.log H at hH
  change c ≤ (Real.log H)^(D-P) at hu
  rw [Real.rpow_sub hH] at hu
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hH _)).mp hu

private theorem minor_transfer (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (hB : 0 < B) (hW : 0 < W) (hF : 0 < F) (hZ : 0 < Z) (hnZ : (n:ℝ) ≤ Z)
    (hbudget : 2*variation k θ W*n*F ≤ Z)
    {x y x' y' : Fin n → ℤ} (hx : ‖euclidean x‖ ≤ W*B) (hy : ‖euclidean y‖ ≤ W*B)
    (hdx : ‖euclidean x - euclidean x'‖ ≤ (n:ℝ)*(B/Z))
    (hdy : ‖euclidean y - euclidean y'‖ ≤ (n:ℝ)*(B/Z))
    (hm : B^(2*k)/F ≤ (maxMinor hkn θ x y:ℝ)) :
    (1/2)*B^(2*k)/F ≤ (maxMinor hkn θ x' y':ℝ) := by
  have hpos : 0 < maxMinor hkn θ x y := Nat.cast_pos.mp ((by positivity : 0 < B^(2*k)/F).trans_le hm)
  obtain ⟨j,_,_⟩ := Finset.lt_sup_iff.mp hpos
  obtain ⟨t,heq⟩ := maxMinor_attained hkn θ x y j
  have hsm : (n:ℝ)*(B/Z) ≤ B := by
    rw [←mul_div_assoc,div_le_iff₀ hZ,mul_comm]
    exact mul_le_mul_of_nonneg_left hnZ hB.le
  have hcap : variation k θ W*((n:ℝ)*(B/Z)) ≤ (1/F/2)*B := by
    field_simp
    linarith only [hbudget]
  have hx' : ‖(B/B) • euclidean x - euclidean x'‖ ≤ (n:ℝ)*(B/Z) := by
    rwa [div_self hB.ne',one_smul]
  have hy' : ‖(B/B) • euclidean y - euclidean y'‖ ≤ (n:ℝ)*(B/Z) := by
    rwa [div_self hB.ne',one_smul]
  rw [heq,div_eq_inv_mul,←one_div] at hm
  have hu := (scaled_minor_lower hk hkn θ t hB hB hW hx hy hm hx' hy' hsm hcap).2.2
  exact (show (1/2)*B^(2*k)/F = (1/F/2)*B^(2*k) by ring).trans_le
    (hu.trans (minor_le_max hkn θ x' y' t))

private theorem error_scale (n k θ : ℕ) (A B W C c d r F Z : ℝ) :
    archFactorError n k θ A (W*B) C (c/F) (n/Z) (d*(F/Z)) (r*(F/Z)) =
      archFactorError n k θ 1 W C c n d r * (F^2/Z) * (A^(n-2*k)/B^(2*k)) := by
  unfold archFactorError sectionVolumeError
  simp only [mul_one,mul_pow,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow]
  ring

private def minorScale (k : ℕ) (W : ℝ) : ℝ := (1/2)/W^(2*k)

private def transferScale (n k θ : ℕ) (W : ℝ) : ℝ :=
  rightConstant n k θ * differenceConstant n k θ * n / minorScale k W

private def stripScale (n k θ : ℕ) (W C : ℝ) : ℝ :=
  let d := transferScale n k θ W
  (n:ℝ)*d + (n:ℝ)*max 1 (θ:ℝ)*W*(n+d)*((n:ℝ)*C)

private def errorScale (n k θ : ℕ) (W C : ℝ) : ℝ :=
  archFactorError n k θ 1 W C (minorScale k W) n (transferScale n k θ W) (stripScale n k θ W C)

private structure Budget (n k θ : ℕ) (W C P L D : ℝ) (H : ℕ) : Prop where
  large : 1 < H
  log_large : 1 ≤ Real.log H
  grid_size : (n:ℝ) ≤ (Real.log H)^D
  minor : 2*variation k θ W*n*(Real.log H)^P ≤ (Real.log H)^D
  strip : 2*stripScale n k θ W C*(Real.log H)^(max P 0) ≤ (Real.log H)^D
  error : errorScale n k θ W C*((Real.log H)^(max P 0))^2*(Real.log H)^L ≤ (Real.log H)^D

private theorem eventually_budget (n k θ : ℕ) (W C : ℝ) (hD : gridDepth P L ≤ D) :
    ∀ᶠ H : ℕ in atTop, Budget n k θ W C P L D H := by
  have hD₀ := (gridDepth_pos P L).trans_le hD
  have hmax : max (max P 0) (max P 0 + max P 0 + L) < D :=
    (lt_add_one _).trans_le hD
  have hP : max P 0 < D := (le_max_left ..).trans_lt hmax
  have hL : max P 0 + max P 0 + L < D := (le_max_right ..).trans_lt hmax
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1, hl.eventually_ge_atTop 1,
    absorb n hD₀, absorb (2*variation k θ W*n) ((le_max_left ..).trans_lt hP),
    absorb (2*stripScale n k θ W C) hP, absorb (errorScale n k θ W C) hL] with
      H hH hlog hn hminor hstrip herr
  change 1 ≤ Real.log H at hlog
  have hl' := zero_lt_one.trans_le hlog
  rw [Real.rpow_zero,mul_one] at hn
  rw [Real.rpow_add hl',Real.rpow_add hl',←sq,←mul_assoc] at herr
  exact ⟨hH,hlog,hn,hminor,hstrip,herr⟩

private theorem strip_control (hn : 0 < n) (hk : 0 < k) (θ : ℕ)
    (b : Fin (n-k) → Fin m) (hb : ∀ i, 1 ≤ (b i).val) (hQ : 0 < Q)
    (hA : 0 < A) (hB : 0 < B) (hAB : B*A = (H:ℝ))
    (hW : 0 < W) (hC : 0 < C) (hF : 1 ≤ F) (hZ : 0 < Z)
    (hs : 2*stripScale n k θ W C * F ≤ Z) :
    let d := transferScale n k θ W
    let r := stripScale n k θ W C
    d*(F/Z) < 1 ∧ 0 ≤ r*(F/Z) ∧ r*(F/Z) ≤ 1/2 ∧
      facetControl (n:=n) (k:=k) θ b H Q A (W*B) C (n/Z) (d*(F/Z)) (r*(F/Z)) := by
  let d := transferScale n k θ W
  let r := stripScale n k θ W C
  have hd : 0 < d := by
    have h₁ := rightConstant_pos hn hk θ
    have h₂ := differenceConstant_pos hn hk θ
    unfold d transferScale minorScale
    positivity
  have hF' := zero_lt_one.trans_le hF
  have h₁ : (n:ℝ)*d ≤ r := le_add_of_nonneg_right (by positivity)
  have h₂ : (n:ℝ)*max 1 (θ:ℝ)*W*(n+d)*((n:ℝ)*C) ≤ r := le_add_of_nonneg_left (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hcoord : (n:ℝ)*(d*(F/Z)) ≤ r*(F/Z) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hr₀ : 0 ≤ r*(F/Z) := (by positivity : 0 ≤ (n:ℝ)*(d*(F/Z))).trans hcoord
  have hr : r*(F/Z) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hZ]
    change 2*r*F ≤ Z at hs
    linarith only [hs]
  have hd' : d*(F/Z) ≤ (n:ℝ)*(d*(F/Z)) := le_mul_of_one_le_left (by positivity) hn'
  refine ⟨(hd'.trans (hcoord.trans hr)).trans_lt (by norm_num),hr₀,hr,
    facetControl_of_positive θ b H Q hb hr₀ hcoord ?_⟩
  have hη : (n:ℝ)/Z ≤ n*(F/Z) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hF) hZ.le
  calc
    _ ≤ (n:ℝ)*max 1 (θ:ℝ)*(W*B)*(n*(F/Z)+d*(F/Z))*((n:ℝ)*C*A) := by gcongr
    _ = ((n:ℝ)*max 1 (θ:ℝ)*W*(n+d)*((n:ℝ)*C)) * (F/Z) * (H:ℝ) := by rw [←hAB]; ring
    _ ≤ r*(F/Z)*(H:ℝ) := by gcongr
    _ ≤ r*(F/Z)*((Q:ℝ)*H) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hQ)) hr₀

private theorem arch_bound (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    (b : Fin (n-k) → Fin m) (hb : ∀ i, 1 ≤ (b i).val) (hQ : 0 < Q)
    (hA : 0 < A) (hB : 0 < B) (hAB : B*A = (H:ℝ)) (hW : 1 ≤ W) (hC : 0 < C)
    (h : Budget n k θ W C P L D H)
    {x y x' y' : Fin n → ℤ} (hx : ‖euclidean x‖ ≤ W*B) (hy : ‖euclidean y‖ ≤ W*B)
    (hx' : ‖euclidean x'‖ ≤ W*B) (hy' : ‖euclidean y'‖ ≤ W*B)
    (hdx : grid B H D x = grid B H D x') (hdy : grid B H D y = grid B H D y')
    (hm : (1/2)*B^(2*k)/(Real.log H)^P ≤ (maxMinor hkn θ x y:ℝ))
    (hm' : (1/2)*B^(2*k)/(Real.log H)^P ≤ (maxMinor hkn θ x' y':ℝ)) :
    |archFactor hkn θ b H Q A C (fun i => (x i:ℝ)) (fun i => (y i:ℝ)) -
      archFactor hkn θ b H Q A C (fun i => (x' i:ℝ)) (fun i => (y' i:ℝ))| ≤
        A^(n-2*k)/B^(2*k)/(Real.log H)^L := by
  let F := (Real.log H)^(max P 0)
  let Z := (Real.log H)^D
  let c := minorScale k W
  let d := transferScale n k θ W
  let r := stripScale n k θ W C
  have hW' := zero_lt_one.trans_le hW
  have hl := zero_lt_one.trans_le h.log_large
  have hZ : 0 < Z := Real.rpow_pos_of_pos hl _
  have hF : 1 ≤ F := Real.one_le_rpow h.log_large (le_max_right ..)
  have hF' := zero_lt_one.trans_le hF
  have hc : 0 < c := by unfold c minorScale; positivity
  have hκ : c/F*(W*B)^(2*k) ≤ (1/2)*B^(2*k)/(Real.log H)^P := by
    calc
      _ = (1/2)*B^(2*k)/F := by unfold c minorScale; rw [mul_pow]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl _)
        (Real.rpow_le_rpow_of_exponent_le h.log_large (le_max_left ..))
  have hdist : (n:ℝ)*(B/(Real.log H)^D) ≤ n/Z*(W*B) := by
    calc
      _ = (n:ℝ)/Z*B := by unfold Z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB.le hW) (by positivity)
  have htrans : rightConstant n k θ * differenceConstant n k θ * ((n:ℝ)/Z) / (c/F) ≤ d*(F/Z) := by
    unfold d transferScale c
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  obtain ⟨hδ,hρ,hρ',hctrl⟩ := strip_control (hk.trans_le hkn) hk θ b hb hQ hA hB hAB
    hW' hC hF hZ h.strip
  have hv := archFactor_perturb hk hkn h2 θ b H Q x y x' y' hQ (mul_pos hC hA)
    (mul_pos hW' hB) (div_pos hc hF') hx hy hx' hy' (hκ.trans hm) (hκ.trans hm')
    ((grid_close hB h.large hdx).trans hdist) ((grid_close hB h.large hdy).trans hdist)
    htrans hδ hρ hρ' hctrl
  apply hv.trans
  rw [error_scale]
  have hL : 0 < (Real.log H)^L := Real.rpow_pos_of_pos hl _
  have hgoal : errorScale n k θ W C * (F^2/Z) ≤ 1/(Real.log H)^L := by
    rw [←mul_div_assoc,div_le_div_iff₀ hZ hL,one_mul]
    exact h.error
  exact (mul_le_mul_of_nonneg_right hgoal
    (by positivity : 0 ≤ A^(n-2*k)/B^(2*k))).trans_eq (by ring)

section ActualColumns

variable {K : Type} [Field K] [NumberField K]
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

private theorem qualifies_lower (hk : 0 < k) (hC : 1 ≤ C) (hA : 0 < A)
    (h : Budget n k θ (columnScale n I C) C P L D H) {w : ↥I.val × ↥I.val}
    (hw : qualifies hn E hkn I H A C P D (location hn E I H A D w)) :
    (1/2)*((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤
        (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ) ∧
      pairGcd hn E hkn I w ≠ 0 := by
  obtain ⟨w',hw',heq,hm⟩ := hw
  obtain ⟨hx,hy⟩ := mem_product.mp hw'
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans h.large)
  have hB := div_pos hH hA
  have hW := zero_lt_one.trans_le (columnScale_ge_one hn I hC)
  have hl := zero_lt_one.trans_le h.log_large
  have hm' := minor_transfer hk hkn θ hB hW (Real.rpow_pos_of_pos hl P)
    (Real.rpow_pos_of_pos hl D) h.grid_size h.minor
    (inside_bound hn E I _ hx) (inside_bound hn E I _ hy)
    (grid_close hB h.large (congrArg Prod.fst heq)) (grid_close hB h.large (congrArg Prod.snd heq)) hm
  have hpos : 0 < (1/2)*((H:ℝ)/A)^(2*k)/(Real.log H)^P := by positivity
  exact ⟨hm',minorGcd_ne_of_maxMinor hkn θ _ _ (Nat.cast_pos.mp (hpos.trans_le hm'))⟩

private theorem oscillation (hk : 0 < k) (h2 : 2*k < n)
    (hb : ∀ i, 1 ≤ (b i).val) (hC : 1 ≤ C) (hA : 0 < A)
    (h : Budget n k θ (columnScale n I C) C P L D H)
    {w w' : ↥I.val × ↥I.val}
    (hw : w ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hw' : w' ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (heq : location hn E I H A D w = location hn E I H A D w')
    (hq : qualifies hn E hkn I H A C P D (location hn E I H A D w)) :
    pairGcd hn E hkn I w ≠ 0 ∧
      |archAt hn E hkn b I H A C w - archAt hn E hkn b I H A C w'| ≤
        A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^L := by
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans h.large)
  obtain ⟨hm,hne⟩ := qualifies_lower hn E hkn I hk hC hA h hq
  rw [heq] at hq
  obtain ⟨hm',_⟩ := qualifies_lower hn E hkn I hk hC hA h hq
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  obtain ⟨hx',hy'⟩ := mem_product.mp hw'
  exact ⟨hne,arch_bound hk hkn h2 θ b hb (kernelModulus_pos hn E I) hA (div_pos hH hA)
    (div_mul_cancel₀ _ hA.ne') (columnScale_ge_one hn I hC) (zero_lt_one.trans_le hC) h
    (inside_bound hn E I _ hx) (inside_bound hn E I _ hy)
    (inside_bound hn E I _ hx') (inside_bound hn E I _ hy')
    (congrArg Prod.fst heq) (congrArg Prod.snd heq) hm hm'⟩

theorem retained_minor (hk : 0 < k) (hC : 1 ≤ C) (P L D : ℝ) (hD : gridDepth P L ≤ D) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ w ∈ retainedPairs hn E hkn I H A C P D,
      (1/2)*((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤
          (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ) ∧
        pairGcd hn E hkn I w ≠ 0 := by
  filter_upwards [eventually_budget n k θ (columnScale n I C) C hD] with H h
  exact fun _ hA _ hw => qualifies_lower hn E hkn I hk hC hA h (mem_filter.mp hw).2

theorem grid_oscillation (hk : 0 < k) (h2 : 2*k < n)
    (hb : ∀ i, 1 ≤ (b i).val) (hC : 1 ≤ C) (P L D : ℝ) (hD : gridDepth P L ≤ D) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ w ∈ retainedPairs hn E hkn I H A C P D,
      ∀ w' ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H,
        location hn E I H A D w = location hn E I H A D w' →
          pairGcd hn E hkn I w ≠ 0 ∧
            |archAt hn E hkn b I H A C w - archAt hn E hkn b I H A C w'| ≤
              A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^L := by
  filter_upwards [eventually_budget n k θ (columnScale n I C) C hD] with H h
  intro A hA w hw w' hw' heq
  obtain ⟨hw,hq⟩ := mem_filter.mp hw
  exact oscillation hn E hkn b I hk h2 hb hC hA h hw hw' heq hq

theorem grid_stability (hk : 0 < k) (h2 : 2*k < n)
    (hb : ∀ i, 1 ≤ (b i).val) (hC : 1 ≤ C) (P L D : ℝ) (hD : gridDepth P L ≤ D) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 0 < A →
      ∀ w ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H,
      ∀ w' ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H,
        location hn E I H A D w = location hn E I H A D w' →
        ((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤
          (maxMinor hkn θ (coordinates hn E w'.1.val) (coordinates hn E w'.2.val):ℝ) →
          pairGcd hn E hkn I w ≠ 0 ∧
            |archAt hn E hkn b I H A C w - archAt hn E hkn b I H A C w'| ≤
              A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^L := by
  filter_upwards [grid_oscillation hn E hkn b I hk h2 hb hC P L D hD] with H h
  intro A hA w hw w' hw' heq hm
  exact h A hA w (mem_filter.mpr ⟨hw,w',hw',heq.symm,hm⟩) w' hw' heq

end ActualColumns
end
end MaynardArchGrid

namespace MaynardMinorMobius

open Finset Filter NumberField MaynardMinorIndex MaynardArchIntersection MaynardBilinear
open MaynardMaximal MaynardIntegralCoordinates MaynardKernelReduction
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {n k θ m : ℕ} {a c C ε : ℝ}
variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

theorem add_two_losses {X L R : ℝ} (hX : 0 ≤ X) (hL : 2 ≤ L) :
    X/L^(R+1) + X/L^(R+1) ≤ X/L^R := by
  have hp : 0 < L := by linarith
  rw [Real.rpow_add_one hp.ne']
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hL hX]

theorem separated_log_saving (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ M N : ℝ, 0 < M ∧ M ≤ N ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, pairGcd hn E hkn I w ≠ 0) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S -
          separatedMoment hn E hkn b I H A C T (g j) S M N|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  obtain ⟨M,N,hM,hMN,h₁⟩ := mobius_truncation_arithmetic hn E hkn b I hk h4 hθ ha hband hC hε (P+1)
  obtain ⟨δ,hδ,h₂⟩ := davenport_power_saving hn E hkn b I hk h4 hθ ha hband hC hε
  refine ⟨M,N,hM,hMN,?_⟩
  let W := 4 * (kernelModulus hn E I:ℝ)^n
  have hW : 0 ≤ W := by unfold W; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₁,h₂,exp_absorb zero_lt_one hδ W (M+N+(P+1)),hl.eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℕ)] with H h₁H h₂H hpow hL hH
  intro A hA hlo hhi S hS hne J T g hw
  have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hH)
  have hp := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  rw [Real.rpow_one,Real.rpow_add hp] at hpow
  have hpow' : W * (H:ℝ)^(-δ) ≤ 1/((Real.log H)^(M+N)*(Real.log H)^(P+1)) := by
    rw [Real.rpow_def_of_pos hH₀,mul_comm _ (-δ)]
    exact hpow
  let X := (H:ℝ)^(2*(n-k))/A^n
  have hX : 0 ≤ X := by unfold X; positivity
  let u := fun j => mobiusMoment hn E hkn b I H A C T (g j) S M N (arithmeticRatio hn E hkn I)
  let v := fun j => separatedMoment hn E hkn b I H A C T (g j) S M N
  have he : (∑ j ∈ J, |u j - v j|) ≤ X/(Real.log H)^(P+1) := by
    apply (mobius_separation hn E hkn b I hH A C J T g S M N hS hne hw).trans
    apply (mul_le_mul_of_nonneg_left (h₂H A hA hhi S hS hne) (by positivity)).trans
    calc
      _ = W * (H:ℝ)^(-δ) * ((Real.log H)^(M+N)*X) := by unfold X W; ring
      _ ≤ 1/((Real.log H)^(M+N)*(Real.log H)^(P+1)) * ((Real.log H)^(M+N)*X) :=
        mul_le_mul_of_nonneg_right hpow' (by positivity)
      _ = _ := by field_simp
  apply le_trans _ ((add_le_add (h₁H A hA hlo S hS J T g hw) he).trans (add_two_losses hX hL))
  rw [←sum_add_distrib]
  exact sum_le_sum fun j _ => abs_sub_le _ (u j) _

theorem aggregate_bound {ι : Type*} {X U R : ℝ} (J : Finset ℕ) (S : Finset ι)
    (u : ι → ℝ) (f : ℕ → ι → ℝ) (hX : 0 ≤ X) (hU : 0 ≤ U) (hS : (S.card:ℝ) ≤ R)
    (hu : ∀ i ∈ S, |u i| ≤ U) (hf : ∀ i ∈ S, (∑ j ∈ J, |f j i|) ≤ X) :
    (∑ j ∈ J, |∑ i ∈ S, u i * f j i|) ≤ R * (U * X) := by
  apply (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, U * X := by
      apply sum_le_sum
      intro i hi
      simp only [abs_mul,←mul_sum]
      exact mul_le_mul (hu i hi) (hf i hi) (sum_nonneg fun _ _ => abs_nonneg _) hU
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (mul_nonneg hU hX)

theorem pairLabel_card (S : Finset (↥I.val × ↥I.val)) (q : ℕ) (hq : 0 < q) :
    (S.image (pairLabel hn E I q)).card ≤ q^(2*n) := by
  let : NeZero q := ⟨hq.ne'⟩
  apply (card_le_univ _).trans_eq
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_add,two_mul]

end
end MaynardMinorMobius

namespace MaynardMinorMobius

open Finset Filter NumberField MaynardMinorIndex MaynardArchIntersection MaynardBilinear
open MaynardMaximal MaynardIntegralCoordinates MaynardKernelReduction
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {n k θ m H : ℕ} {A C : ℝ}
variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

def frozenMoment (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ) (H : ℕ) (G : (↥I.val × ↥I.val) → ℝ) : ℝ :=
  ∑ D ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
    ∑ w ∈ S with D*d ∣ pairGcd hn E hkn I w,
      weight I T g w.1 * weight I T g w.2 * arithmeticAt hn E hkn I D w * G w

theorem two_ranges {L M N X : ℝ} (hL : 0 < L) (hX : 0 ≤ X)
    (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ D d : ℕ, 0 < D → (D:ℝ) ≤ L^M → 0 < d → (d:ℝ) ≤ L^N →
      (∑ j ∈ J, |f j D d|) ≤ X) :
    (∑ j ∈ J, |∑ D ∈ Icc 1 ⌊L^M⌋₊, ∑ d ∈ Icc 1 ⌊L^N⌋₊, (μ d:ℝ)*f j D d|) ≤
      L^(M+N)*X := by
  have hs (R : ℝ) : ((Icc 1 ⌊L^R⌋₊).card : ℝ) ≤ L^R := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hr {D : ℕ} {R : ℝ} (h : D ∈ Icc 1 ⌊L^R⌋₊) : 0 < D ∧ (D:ℝ) ≤ L^R :=
    ⟨(mem_Icc.mp h).1,(Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (by positivity))⟩
  have hu (d : ℕ) : |(μ d:ℝ)| ≤ 1 := by
    rw [←Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  have hd (D : ℕ) (hD : D ∈ Icc 1 ⌊L^M⌋₊) :
      (∑ j ∈ J, |∑ d ∈ Icc 1 ⌊L^N⌋₊, (μ d:ℝ)*f j D d|) ≤ L^N*X := by
    simpa only [one_mul] using aggregate_bound J _ (fun d => (μ d:ℝ)) (fun j d => f j D d)
      hX zero_le_one (hs N) (fun d _ => hu d)
      (fun d h => hf D d (hr hD).1 (hr hD).2 (hr h).1 (hr h).2)
  rw [Real.rpow_add hL,mul_assoc]
  simpa only [one_mul] using aggregate_bound J _ (fun _ => (1:ℝ))
    (fun j D => ∑ d ∈ Icc 1 ⌊L^N⌋₊, (μ d:ℝ)*f j D d)
    (by positivity : 0 ≤ L^N*X) zero_le_one (hs M) (fun _ _ => abs_one.le) hd

theorem insideBall_bound (hC : 1 ≤ C) (hB : 1 ≤ (H:ℝ)/A) :
    ((insideBall hn E I A C H).card:ℝ) ≤ (3*C*(I.val.absNorm:ℝ))^n * ((H:ℝ)/A)^n := by
  have hI : 1 ≤ (I.val.absNorm:ℝ) := by
    exact_mod_cast (show 1 ≤ I.val.absNorm from Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hs := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hI) hB
  unfold insideBall
  rw [mul_div_assoc]
  apply (Nat.cast_le.mpr (coordinateBall_bound hn E I _)).trans
  rw [Nat.cast_pow,←mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  push_cast
  linarith only [hs,Nat.floor_le (zero_le_one.trans hs)]

theorem moment_scale (h2 : 2*k ≤ n) (hA : 0 < A) (hB : 0 < (H:ℝ)/A) :
    (((H:ℝ)/A)^n * ((H:ℝ)/A)^n) * (A^(n-2*k)/((H:ℝ)/A)^(2*k)) =
      (H:ℝ)^(2*(n-k))/A^n := by
  have he := scale_identity h2 1 1 H A hA
  simp only [one_pow,one_mul] at he
  rw [←he,←sq ((H:ℝ)/A),←pow_mul,←pow_add]
  have hp : n+n = 2*k + 2*(n-k) := by omega
  rw [hp,pow_add]
  field_simp

theorem absorb_fixed {L F X R Q P : ℝ} (hL : 1 ≤ L) (hF : F ≤ L) (hX : 0 ≤ X)
    (hQ : R+P+1 ≤ Q) : F * L^R * (X/L^Q) ≤ X/L^P := by
  have hl := zero_lt_one.trans_le hL
  have hd : L^(R+P+1) ≤ L^Q := Real.rpow_le_rpow_of_exponent_le hL hQ
  calc
    _ ≤ L * L^R * (X/L^Q) := by gcongr
    _ ≤ L * L^R * (X/L^(R+P+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX (by positivity) hd) (by positivity)
    _ = _ := by rw [Real.rpow_add_one hl.ne',Real.rpow_add hl]; field_simp

theorem arithmeticAt_bound (D d : ℕ) (w : ↥I.val × ↥I.val) (hd : D*d ∣ pairGcd hn E hkn I w) :
    |arithmeticAt hn E hkn I D w| ≤ (D:ℝ)*(kernelModulus hn E I:ℝ)^n := by
  have h := localFactor_bound hn E hkn I D d (pairLabel hn E I _ w)
  rwa [localFactor_eval,ite_eq_left hd] at h

theorem frozen_log_saving (hC : 1 ≤ C) (h2 : 2*k < n) (M N P : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → 1 ≤ (H:ℝ)/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      ∀ G : (↥I.val × ↥I.val) → ℝ,
      (∀ w ∈ S, |archAt hn E hkn b I H A C w - G w| ≤
        A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^Q) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |separatedMoment hn E hkn b I H A C T (g j) S M N -
          frozenMoment hn E hkn I T (g j) S M N H G|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  let Q := max 1 (M+N+M+P+1)
  let W := (kernelModulus hn E I:ℝ)^n
  let Z := (3*C*(I.val.absNorm:ℝ))^n
  have hW : 0 ≤ W := by unfold W; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨Q,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (4*Z*Z*W)] with H hL hF
  intro A hA hB S hS G hG J T g hw
  let B := (H:ℝ)/A
  let L := Real.log H
  let Y := insideBall hn E I A C H
  let V := A^(n-2*k)/B^(2*k)/L^Q
  let e := fun w => archAt hn E hkn b I H A C w - G w
  let F := fun (j D d : ℕ) => ∑ w ∈ S with D*d ∣ pairGcd hn E hkn I w,
    weight I T (g j) w.1 * weight I T (g j) w.2 * (arithmeticAt hn E hkn I D w * e w)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hV : 0 ≤ V := by unfold V; positivity
  have hY : (Y.card:ℝ) ≤ Z*B^n := insideBall_bound hn E I hC hB
  have hbound (D d : ℕ) (_ : 0 < D) (hD : (D:ℝ) ≤ L^M) (_ : 0 < d) (_ : (d:ℝ) ≤ L^N) :
      (∑ j ∈ J, |F j D d|) ≤ 4 * (Z*B^n * (Z*B^n) * (L^M*W*V)) := by
    let U := S.filter fun w => D*d ∣ pairGcd hn E hkn I w
    have hU : U ⊆ Y ×ˢ Y := (filter_subset ..).trans hS
    have hcard : (U.card:ℝ) ≤ Z*B^n*(Z*B^n) := by
      apply (Nat.cast_le.mpr (card_le_card hU)).trans
      rw [card_product,Nat.cast_mul]
      exact mul_self_le_mul_self (Nat.cast_nonneg _) hY
    apply (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans
    apply (weighted_kernel_le hn E I J T g U hU hw
      (fun w => arithmeticAt hn E hkn I D w * e w)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ _w ∈ U, L^M*W*V := by
        apply sum_le_sum
        intro w h
        obtain ⟨hw',hd⟩ := mem_filter.mp h
        rw [abs_mul]
        exact mul_le_mul ((arithmeticAt_bound hn E hkn I D d w hd).trans
          (mul_le_mul_of_nonneg_right hD hW)) (hG w hw') (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have he (j : ℕ) :
      separatedMoment hn E hkn b I H A C T (g j) S M N -
        frozenMoment hn E hkn I T (g j) S M N H G =
      ∑ D ∈ Icc 1 ⌊L^M⌋₊, ∑ d ∈ Icc 1 ⌊L^N⌋₊, (μ d:ℝ)*F j D d := by
    simp only [separatedMoment,frozenMoment,F,e,L,←sum_sub_distrib,←mul_sub,mul_assoc]
  simp only [he]
  apply (two_ranges hL₀ (by positivity) J F hbound).trans
  apply le_trans _ (absorb_fixed hL hF (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)
    (le_max_right 1 (M+N+M+P+1)))
  rw [←moment_scale h2.le (zero_lt_one.trans_le hA) hB₀]
  change _ ≤ 4*Z*Z*W * L^(M+N+M) * ((B^n * B^n) * (A^(n-2*k)/B^(2*k))/L^Q)
  rw [Real.rpow_add hL₀ (M+N) M]
  unfold V
  exact le_of_eq (by ring)

end
end MaynardMinorMobius

namespace MaynardGridMoment

open NumberField Filter Finset MaynardBilinear MaynardMaximal MaynardIntegralCoordinates
  MaynardMinorMobius MaynardArchIntersection MaynardArchDirection MaynardArchGrid
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ : ℕ}
  (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
  (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

private theorem sum_label {α β : Type*} [DecidableEq β] (Y : Finset α) (p : α → β) (w : α → ℝ)
    (F : β → ℝ) :
    (∑ y ∈ Y, w y * F (p y)) =
      ∑ u ∈ Y.image p, (∑ y ∈ Y with p y = u, w y) * F u := by
  rw [←sum_fiberwise_of_maps_to (s:=Y) (t:=Y.image p) (g:=p)
    (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

theorem regroup_pairs {α β : Type*} [DecidableEq β] (Y : Finset α) (p : α → β) (w : α → ℝ)
    (F : β → β → ℝ) :
    (∑ t ∈ Y ×ˢ Y, w t.1 * w t.2 * F (p t.1) (p t.2)) =
      ∑ u ∈ Y.image p, ∑ v ∈ Y.image p,
        (∑ y ∈ Y with p y = u, w y) * (∑ y ∈ Y with p y = v, w y) * F u v := by
  rw [sum_product]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [sum_label Y p w (fun u => ∑ y ∈ Y, w y * F u (p y))]
  exact sum_congr rfl fun u _ => by rw [sum_label Y p w (F u)]

def frozenArch (H : ℕ) (A C P D : ℝ) (w : ↥I.val × ↥I.val) : ℝ :=
  gridArch hn E hkn b I H A C P D (location hn E I H A D w)

theorem gridCoefficient_eval (H : ℕ) (A C P D : ℝ) (r d : ℕ) (w : ↥I.val × ↥I.val) :
    let q := kernelModulus hn E I * (r*d)
    gridCoefficient hn E hkn b I H A C P D r d
      (columnLabel hn E I H A D q w.1) (columnLabel hn E I H A D q w.2) =
      (if r*d ∣ pairGcd hn E hkn I w then arithmeticAt hn E hkn I r w else 0) *
        frozenArch hn E hkn b I H A C P D w := by
  dsimp only
  rw [←localFactor_eval hn E hkn I r d w]
  rfl

theorem frozenArch_zero (H : ℕ) (A C P D : ℝ) (w : ↥I.val × ↥I.val)
    (hw : w ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (h : w ∉ retainedPairs hn E hkn I H A C P D) :
    frozenArch hn E hkn b I H A C P D w = 0 := by
  have ht : ¬qualifies hn E hkn I H A C P D (location hn E I H A D w) :=
    fun ht => h (mem_filter.mpr ⟨hw,ht⟩)
  simp [frozenArch,gridArch,ht]

theorem frozen_eq_grid (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (M N P D : ℝ) :
    frozenMoment hn E hkn I T g (retainedPairs hn E hkn I H A C P D) M N H
      (frozenArch hn E hkn b I H A C P D) = gridMoment hn E hkn b I H A C T g M N P D := by
  unfold frozenMoment gridMoment
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro d _
  congr 1
  let q := kernelModulus hn E I * (r*d)
  let Y := insideBall hn E I A C H
  let p := columnLabel hn E I H A D q
  let F := gridCoefficient hn E hkn b I H A C P D r d
  let U := fun w : ↥I.val × ↥I.val => weight I T g w.1 * weight I T g w.2 * F (p w.1) (p w.2)
  apply Eq.trans _ (regroup_pairs Y p (weight I T g) F)
  rw [sum_filter]
  apply Eq.trans _ (sum_subset (s₁:=retainedPairs hn E hkn I H A C P D) (s₂:=Y ×ˢ Y)
    (f:=U) (filter_subset ..) ?_)
  · apply sum_congr rfl
    intro w _
    unfold U F p q
    rw [gridCoefficient_eval]
    split_ifs <;> ring
  · intro w hw h
    unfold U F p q
    rw [gridCoefficient_eval,frozenArch_zero hn E hkn b I H A C P D w hw h,mul_zero,mul_zero]

end
end MaynardGridMoment

namespace MaynardGridMoment

open Finset Filter NumberField MaynardArchIntersection MaynardBilinear MaynardMaximal
open MaynardMinorMobius MaynardArchGrid MaynardKernelBoundary
open scoped Classical nonZeroDivisors

noncomputable section

variable {n k θ m H : ℕ} {A C D : ℝ}
variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

theorem label_cancellation {ι : Type*} {W X Y Z : ℝ} (J : Finset ℕ) (S : Finset ι)
    (w : ℕ → ι → ℝ) (f : ι → ι → ℝ) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hS : (S.card:ℝ) ≤ Z)
    (hw : ∀ u ∈ S, ∀ j ∈ J, |w j u| ≤ W)
    (hf : ∀ u v, |f u v| ≤ X)
    (ht : (∑ j ∈ J, ∑ v ∈ S, |w j v|) ≤ Y) :
    (∑ j ∈ J, |∑ u ∈ S, ∑ v ∈ S, w j u * w j v * f u v|) ≤ Z * (W*X*Y) := by
  apply (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ S, W*X*Y := by
      apply sum_le_sum
      intro u hu
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (mul_nonneg hW hX))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      apply (abs_sum_le_sum_abs ..).trans
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      rw [abs_mul,abs_mul]
      apply (mul_le_mul (mul_le_mul_of_nonneg_right (hw u hu j hj) (abs_nonneg _))
        (hf u v) (abs_nonneg _) (by positivity)).trans_eq
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)

theorem gridWeight_total (H : ℕ) (A C : ℝ) (J : Finset ℕ) (T : Finset (Ideal (𝓞 K)))
    (g : ℕ → Ideal (𝓞 K) → ℝ) (D : ℝ) (q : ℕ)
    (hw : ∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) :
    (∑ j ∈ J, ∑ v ∈ emitted hn E I H A C D q, |gridWeight hn E I H A C T (g j) D q v|) ≤
      ((insideBall hn E I A C H).card:ℝ)*2 := by
  let Y := insideBall hn E I A C H
  let l := columnLabel hn E I H A D q
  calc
    _ ≤ ∑ j ∈ J, ∑ y ∈ Y, |weight I T (g j) y| := by
      apply sum_le_sum
      intro j _
      rw [←sum_fiberwise_of_maps_to (s:=Y) (t:=Y.image l) (g:=l) (fun _ h => mem_image_of_mem _ h)]
      exact sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
    _ ≤ ∑ _y ∈ Y, (2:ℝ) := by rw [sum_comm]; exact sum_le_sum hw
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem grid_log_saving (hC : 1 ≤ C) (h2 : 2*k < n) (M N P : ℝ) (hD : 0 ≤ D) (L : ℝ) :
    ∃ U R : ℝ, 0 < U ∧ 0 < R ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → 1 ≤ (H:ℝ)/A →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^U →
        ∀ u ∈ emitted hn E I H A C D q, ∀ j ∈ J,
          |gridWeight hn E I H A C T (g j) D q u| ≤ ((H:ℝ)/A)^n/(Real.log H)^R) →
        (∑ j ∈ J, |gridMoment hn E hkn b I H A C T (g j) M N P D|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  let U := max 1 (M+N+1)
  let V := (D+U)*n
  let R := max 1 (M+N+V+M+P+L+1)
  let q₀ := kernelModulus hn E I
  let W := columnScale n I C
  let Y₀ := (3*C*(I.val.absNorm:ℝ))^n
  let Z₀ := (2*W+3)^n
  let T₀ := slabConstant (n-2*k)
  let F := Z₀*(q₀:ℝ)^n*T₀*((n:ℝ)*C)^(n-2*k)*Y₀*2
  have hq₀ : 0 < q₀ := kernelModulus_pos hn E I
  have hW : 0 ≤ W := zero_le_one.trans (columnScale_ge_one hn I hC)
  have hY₀ : 0 ≤ Y₀ := by unfold Y₀; positivity
  have hZ₀ : 0 ≤ Z₀ := by unfold Z₀; positivity
  have hT₀ : 0 ≤ T₀ := slabConstant_nonneg _
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨U,R,zero_lt_one.trans_le (le_max_left ..),zero_lt_one.trans_le (le_max_left ..),?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop F,hl.eventually_ge_atTop q₀,
    eventually_gt_atTop (1:ℕ)] with H hℓ hF hqH hH
  intro A hA hB J T g hw hs
  let B := (H:ℝ)/A
  let ℓ := Real.log H
  let X := T₀*((n:ℝ)*C*A)^(n-2*k)/(B^(2*k)/ℓ^P)
  let E₀ := Z₀ * ℓ^V * (B^n/ℓ^R * (ℓ^M*(q₀:ℝ)^n * X) * (Y₀*B^n*2))
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hX : 0 ≤ X := by unfold X; positivity
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  let w := fun j q => gridWeight hn E I H A C T (g j) D q
  let f := fun (j r d : ℕ) =>
    let q := q₀*(r*d)
    ∑ u ∈ emitted hn E I H A C D q, ∑ v ∈ emitted hn E I H A C D q,
      w j q u * w j q v * gridCoefficient hn E hkn b I H A C P D r d u v
  have hu (r d : ℕ) (hr₀ : 0 < r) (hr : (r:ℝ) ≤ ℓ^M) (hd₀ : 0 < d) (hd : (d:ℝ) ≤ ℓ^N) :
      (∑ j ∈ J, |f j r d|) ≤ E₀ := by
    let q := q₀*(r*d)
    have hq : 0 < q := by unfold q; positivity
    let : NeZero q := ⟨hq.ne'⟩
    have hq' : (q:ℝ) ≤ ℓ^U := by
      unfold q
      rw [Nat.cast_mul,Nat.cast_mul]
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right 1 (M+N+1)))
      change _ ≤ ℓ^(M+N+1)
      rw [Real.rpow_add_one hℓ₀.ne',Real.rpow_add hℓ₀,mul_comm _ ℓ]
      exact mul_le_mul hqH (mul_le_mul hr hd (by positivity) (by positivity)) (by positivity)
        (by positivity)
    have hsize : ((emitted hn E I H A C D q).card:ℝ) ≤ Z₀ * ℓ^V :=
      (Nat.cast_le.mpr (card_le_card (emitted_subset hn E I H A C D q hH hA₀))).trans
        (labels_card_polylog n hW hℓ hD hq')
    have ht := (gridWeight_total hn E I H A C J T g D q hw).trans
      (mul_le_mul_of_nonneg_right (insideBall_bound hn E I hC hB) (by norm_num))
    exact label_cancellation J _ (fun j => w j q) (gridCoefficient hn E hkn b I H A C P D r d)
      (by positivity : 0 ≤ B^n/ℓ^R) (by positivity : 0 ≤ ℓ^M*(q₀:ℝ)^n * X)
      (by positivity) hsize (hs q hq hq') (fun u v =>
        (gridCoefficient_bound hn E hkn b I H A C P D r d u v h2 hH hA₀ hC₀).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) hX)) ht
  apply (two_ranges hℓ₀ hE₀ J f hu).trans
  apply le_trans _ (absorb_fixed hℓ hF (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)
    (le_max_right 1 (M+N+V+M+P+L+1)))
  rw [←moment_scale h2.le hA₀ hB₀]
  change _ ≤ F * ℓ^(M+N+V+M+P) * ((B^n * B^n) * (A^(n-2*k)/B^(2*k))/ℓ^R)
  rw [Real.rpow_add hℓ₀ (M+N+V+M) P, Real.rpow_add hℓ₀ (M+N+V) M,Real.rpow_add hℓ₀ (M+N) V]
  unfold E₀ X F
  rw [mul_pow ((n:ℝ)*C) A]
  exact le_of_eq (by field_simp)

end
end MaynardGridMoment

namespace MaynardGridMoment

open NumberField Filter Finset MaynardBilinear MaynardMaximal MaynardIntegralCoordinates
  MaynardMinorMobius MaynardArchIntersection MaynardArchDirection MaynardArchGrid
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ : ℕ} {a c C ε : ℝ}
  (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
  (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

def StableAt (H : ℕ) (A C P Q D : ℝ) : Prop :=
  let U := insideBall hn E I A C H ×ˢ insideBall hn E I A C H
  ∀ w ∈ U, ∀ t ∈ U, location hn E I H A D w = location hn E I H A D t →
    ((H:ℝ)/A)^(2*k)/(Real.log H)^P ≤
      (maxMinor hkn θ (coordinates hn E t.1.val) (coordinates hn E t.2.val):ℝ) →
    pairGcd hn E hkn I w ≠ 0 ∧ |archAt hn E hkn b I H A C w - archAt hn E hkn b I H A C t| ≤
      A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^Q

theorem retained_stable {H : ℕ} {A P Q D : ℝ} (hs : StableAt hn E hkn b I H A C P Q D)
    (w : ↥I.val × ↥I.val) (hw : w ∈ retainedPairs hn E hkn I H A C P D) :
    pairGcd hn E hkn I w ≠ 0 ∧
      |archAt hn E hkn b I H A C w - frozenArch hn E hkn b I H A C P D w| ≤
        A^(n-2*k)/((H:ℝ)/A)^(2*k)/(Real.log H)^Q := by
  obtain ⟨hw',ht⟩ := mem_filter.mp hw
  unfold frozenArch gridArch
  rw [dite_eq_left ht]
  exact hs w hw' ht.choose ht.choose_spec.1 ht.choose_spec.2.1.symm ht.choose_spec.2.2

theorem remove_small (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (L : ℝ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ H : ℕ in atTop, ∀ A D : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |secondMoment hn E b H I A C T (g j) -
          partialSecondMoment hn E b I H A C T (g j) (retainedPairs hn E hkn I H A C P D)|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  obtain ⟨P,hP,hshort⟩ := small_minor_log_saving hn E hkn b I hk h4 hθ ha hband hC hε L
  refine ⟨P,hP,?_⟩
  filter_upwards [hshort] with H hs
  intro A D hA hlo J T g hw
  let Y := insideBall hn E I A C H
  let S := retainedPairs hn E hkn I H A C P D
  have hS : S ⊆ Y ×ˢ Y := filter_subset ..
  let W := (Y ×ˢ Y) \ S
  have hW : W ⊆ Y ×ˢ Y := sdiff_subset
  apply le_trans _ (hs A hA hlo W hW (omitted_small hn E hkn I H A C P D) J T g hw)
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  have h := secondMoment_remove hn E b I H A C T (g j) W hW
  unfold W at h
  rw [Finset.sdiff_sdiff_eq_self hS] at h
  exact congrArg abs h

theorem approximation_of_stability (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε)
    (hstable : ∀ P Q : ℝ, 1 ≤ P → 0 < Q → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → 1 ≤ (H:ℝ)/A → StableAt hn E hkn b I H A C P Q D)
    (L : ℝ) :
    ∃ M N P D₀ : ℝ, 0 < M ∧ M ≤ N ∧ 1 ≤ P ∧ 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |secondMoment hn E b H I A C T (g j) -
          gridMoment hn E hkn b I H A C T (g j) M N P D|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  obtain ⟨P,hP,hs⟩ := remove_small hn E hkn b I hk h4 hθ ha hband hC hε (L+1)
  obtain ⟨M,N,hM,hMN,ht⟩ := separated_log_saving hn E hkn b I hk h4 hθ ha hband hC hε (L+1+1)
  obtain ⟨Q,hQ,hu⟩ := frozen_log_saving hn E hkn b I hC (by omega) M N (L+1+1)
  obtain ⟨D₀,hD₀,hv⟩ := hstable P Q hP hQ
  refine ⟨M,N,P,D₀,hM,hMN,hP,hD₀,fun D hD => ?_⟩
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs,ht,hu,hv D hD,htop.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with H h₁ h₂ h₃ h₄ hl hH
  intro A hA hlo hhi J T g hw
  let S := retainedPairs hn E hkn I H A C P D
  have hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H := filter_subset ..
  have hB : 1 ≤ (H:ℝ)/A :=
    (Real.one_le_rpow (by exact_mod_cast hH : 1 ≤ (H:ℝ)) (by positivity)).trans hlo
  have hsame := retained_stable hn E hkn b I (h₄ A hA hB)
  have hsep := h₂ A hA hlo hhi S hS (fun w h => (hsame w h).1) J T g hw
  have hfr := h₃ A hA hB S hS (frozenArch hn E hkn b I H A C P D)
    (fun w h => (hsame w h).2) J T g hw
  have hx : 0 ≤ (H:ℝ)^(2*(n-k))/A^n := by positivity
  have htail := (add_le_add hsep hfr).trans (add_two_losses hx hl)
  apply le_trans _ ((add_le_add (h₁ A D hA hlo J T g hw) htail).trans (add_two_losses hx hl))
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← frozen_eq_grid hn E hkn b I H A C T (g j) M N P D]
  exact (abs_sub_le _ (partialSecondMoment hn E b I H A C T (g j) S) _).trans
    (add_le_add le_rfl (abs_sub_le _ (separatedMoment hn E hkn b I H A C T (g j) S M N) _))

end
end MaynardGridMoment

namespace MaynardGridMoment

open NumberField Filter Finset MaynardBilinear MaynardMaximal MaynardIntegralCoordinates
  MaynardMinorMobius MaynardArchIntersection MaynardArchDirection MaynardArchGrid
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ : ℕ} {a c C ε : ℝ}
  (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
  (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)
  (hk : 1 ≤ k) (h4 : 3*k < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
  (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
  (hb : ∀ i, 1 ≤ (b i).val) (hC : 1 ≤ C) (hε : 0 < ε)

include hkn hk h4 hθ ha hband hb hC hε

theorem approximation (L : ℝ) :
    ∃ M N P D₀ : ℝ, 0 < M ∧ M ≤ N ∧ 1 ≤ P ∧ 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |secondMoment hn E b H I A C T (g j) -
          gridMoment hn E hkn b I H A C T (g j) M N P D|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  refine approximation_of_stability hn E hkn b I hk h4 hθ ha hband hC hε ?_ L
  intro P Q _ _
  refine ⟨gridDepth P Q,gridDepth_pos P Q,fun D hD => ?_⟩
  filter_upwards [grid_stability hn E hkn b I hk (by omega) hb hC P Q D hD] with H h
  exact fun A hA _ => h A (zero_lt_one.trans_le hA)

theorem reduce_second_moment (L : ℝ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∃ U R : ℝ, 0 < U ∧ 0 < R ∧
      ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^U →
        ∀ u ∈ emitted hn E I H A C D q, ∀ j ∈ J,
          |gridWeight hn E I H A C T (g j) D q u| ≤ ((H:ℝ)/A)^n/(Real.log H)^R) →
        (∑ j ∈ J, |secondMoment hn E b H I A C T (g j)|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  obtain ⟨M,N,P,D₀,_,_,_,hD₀,happrox⟩ :=
    approximation hn E hkn b I hk h4 hθ ha hband hb hC hε (L+1)
  refine ⟨D₀,hD₀,fun D hD => ?_⟩
  obtain ⟨U,R,hU,hR,hgrid⟩ :=
    grid_log_saving hn E hkn b I hC (by omega) M N P (hD₀.le.trans hD) (L+1)
  refine ⟨U,R,hU,hR,?_⟩
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [happrox D hD,hgrid,htop.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with H he hg hl hH
  intro A hA hlo hhi J T g hw hu
  have hB : 1 ≤ (H:ℝ)/A :=
    (Real.one_le_rpow (by exact_mod_cast hH : 1 ≤ (H:ℝ)) (by positivity)).trans hlo
  have hx : 0 ≤ (H:ℝ)^(2*(n-k))/A^n := by positivity
  apply le_trans _ ((add_le_add (he A hA hlo hhi J T g hw)
    (hg A hA hB J T g hw hu)).trans (add_two_losses hx hl))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simpa only [sub_zero] using abs_sub_le (secondMoment hn E b H I A C T (g j))
    (gridMoment hn E hkn b I H A C T (g j) M N P D) 0

end
end MaynardGridMoment

namespace MaynardGridMoment

open NumberField Filter Finset CMGold MaynardBilinear MaynardMaximal MaynardComparison
  MaynardClassOrbit MaynardOrderPartition MaynardCell
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ : ℕ} {a c C ε : ℝ}
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

private theorem uniform_exponent {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ F : ℝ, 0 < F ∧ ∀ i, f i ≤ F := by
  have h : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => (hf i).le
  refine ⟨(∑ i, f i)+1,by positivity,fun i => ?_⟩
  exact (single_le_sum (f:=f) (fun j _ => (hf j).le) (mem_univ i)).trans
    (le_add_of_nonneg_right zero_le_one)

private theorem reduce_family {ι : Type*} [Fintype ι] (hkn : k ≤ n)
    (b : ι → Fin (n-k) → Fin m) (I : ι → (Ideal (𝓞 K))⁰)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : ∀ i, MaynardCell.inBand (n:=n) (k:=k) θ (b i) a c)
    (hb : ∀ i j, 1 ≤ (b i j).val) (hC : 1 ≤ C) (hε : 0 < ε) (L : ℝ) :
    ∃ D V R : ℝ, 0 < D ∧ 0 < V ∧ 0 < R ∧
      ∀ᶠ H : ℕ in atTop, ∀ i : ι, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E (I i) A C H, ∑ j ∈ J, |weight (I i) T (g j) y| ≤ 2) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
        ∀ u ∈ emitted hn E (I i) H A C D q, ∀ j ∈ J,
          |gridWeight hn E (I i) H A C T (g j) D q u| ≤ ((H:ℝ)/A)^n/(Real.log H)^R) →
        (∑ j ∈ J, |secondMoment hn E (b i) H (I i) A C T (g j)|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  choose d hd h using fun i => reduce_second_moment hn E hkn (b i) (I i) hk h4 hθ ha
    (hband i) (hb i) hC hε L
  obtain ⟨D,hD,hD'⟩ := uniform_exponent d hd
  choose v r hv hr hgrid using fun i => h i D (hD' i)
  obtain ⟨V,hV,hV'⟩ := uniform_exponent v hv
  obtain ⟨R,hR,hR'⟩ := uniform_exponent r hr
  refine ⟨D,V,R,hD,hV,hR,?_⟩
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_all.mpr hgrid,htop.eventually_ge_atTop 1] with H hh hl
  intro i A hA hlo hhi J T g hw hg
  apply hh i A hA hlo hhi J T g hw
  intro q hq hq' u hu j hj
  have hu' := hq'.trans (Real.rpow_le_rpow_of_exponent_le hl (hV' i))
  apply (hg q hq hu' u hu j hj).trans
  have hp : 0 < Real.log H := zero_lt_one.trans_le hl
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow_of_exponent_le hl (hR' i))

theorem reduce_all_classes (hkn : k ≤ n) (b : Fin (n-k) → Fin m)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hb : ∀ i, 1 ≤ (b i).val) (hC : 1 ≤ C) (hε : 0 < ε) (L : ℝ) :
    ∃ D V R : ℝ, 0 < D ∧ 0 < V ∧ 0 < R ∧
      ∀ᶠ H : ℕ in atTop, ∀ χ : ClassGroup (𝓞 K), ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E (representative K χ) A C H,
        ∑ j ∈ J, |weight (representative K χ) T (g j) y| ≤ 2) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
        ∀ u ∈ emitted hn E (representative K χ) H A C D q, ∀ j ∈ J,
          |gridWeight hn E (representative K χ) H A C T (g j) D q u| ≤
            ((H:ℝ)/A)^n/(Real.log H)^R) →
        (∑ j ∈ J, |secondMoment hn E b H (representative K χ) A C T (g j)|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L :=
  reduce_family hn E hkn (fun _ => b) (representative K) hk h4 hθ ha
    (fun _ => hband) (fun _ => hb) hC hε L

theorem centered_grid_bound (M k : ℕ) (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (ha : 0 < a)
    (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ D V R : ℝ, 0 < D ∧ 0 < V ∧ 0 < R ∧
      ∀ᶠ H : ℕ in atTop, ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      (∀ i, 1 ≤ (b i).val) → ∀ (Y : ℕ) (S T U : Finset (Ideal (𝓞 K)))
        (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → ℤ) (z : ℕ),
      (∀ F ∈ T, |g F| ≤ 1) → ∀ (i : ℕ) (χ : ClassGroup (𝓞 K)) (t : ℕ),
      (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t → (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
        ∀ u ∈ emitted hn E (representative K χ) H (2^t) C D q, ∀ j ∈ blocks (depth S T) i,
          |gridWeight hn E (representative K χ) H (2^t) C (idealBall K Y)
            (centered S T U (idealBall K Y) r g p z i j) D q u| ≤
            ((H:ℝ)/2^t)^n/(Real.log H)^R) →
      energy hn E b H Y C S T U r g p z i χ t ≤
        (H:ℝ)^(2*(n-k))/((2:ℝ)^t)^n/(Real.log H)^10 := by
  let Cell := {b : Fin (n-k) → Fin M // MaynardCell.inBand (n:=n) (k:=k) θ b a c ∧
    ∀ i, 1 ≤ (b i).val}
  let F : Cell × ClassGroup (𝓞 K) → Fin (n-k) → Fin M := fun t => t.1.val
  let I : Cell × ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun t => representative K t.2
  obtain ⟨D,V,R,hD,hV,hR,h⟩ := reduce_family hn E (by omega : k ≤ n) F I hk h4 hθ ha
    (fun t => t.1.property.1) (fun t => t.1.property.2) hC (half_pos hε) 10
  refine ⟨D,V,R,hD,hV,hR,?_⟩
  filter_upwards [h] with H hh
  intro b hband hb Y S T U r g p z hg i χ t hlo hhi hgrid
  let x : Cell × ClassGroup (𝓞 K) := (⟨b,hband,hb⟩,χ)
  have he := hh x (2^t) (one_le_pow₀ (by norm_num)) hlo hhi (blocks (depth S T) i)
    (idealBall K Y) (centered S T U (idealBall K Y) r g p z i)
    (fun y _ => centered_column_norm (representative K χ) S T U (idealBall K Y) r i z p g hg y)
    hgrid
  rw [Real.rpow_ofNat] at he
  exact (sum_le_sum fun _ _ => le_abs_self _).trans he

theorem ordered_grid_bound (M k : ℕ) (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∃ C D V R : ℝ, 1 ≤ C ∧ 0 < D ∧ 0 < V ∧ 0 < R ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      (∀ i, 1 ≤ (b i).val) →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
        (g : Ideal (𝓞 K) → ℝ) (w : ℝ) (z : ℕ),
      let Y := ⌊c*(H:ℝ)^n⌋₊
      let S' := relevantRows (window K n a c H) S T U r
      S ⊆ idealBall K Y → T ⊆ idealBall K (H^(2*n)) →
      (∀ F ∈ T, (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε)) →
      (∀ F ∈ T, |g F| ≤ 1) →
      (∀ i ∈ range (depth S' T+1), ∀ χ t,
        (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t →
        (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
          ∀ u ∈ emitted hn E (representative K χ) H (2^t) C D q, ∀ j ∈ blocks (depth S' T) i,
            |gridWeight hn E (representative K χ) H (2^t) C (idealBall K Y)
              (centered S' T U (idealBall K Y) r g (normCode w) z i j) D q u| ≤
              ((H:ℝ)/2^t)^n/(Real.log H)^R) →
      |orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H) -
        modelDifference hn E b H a c S' T U r g (normCode w) z| ≤ η*MaynardStatement.scale (n-k) H := by
  obtain ⟨C,hC,hdisp⟩ := centered_energy_bound hn E M k ha hac hε
  obtain ⟨D,V,R,hD,hV,hR,hgrid⟩ := centered_grid_bound (c:=c) hn E M k hk h4 hθ ha hC hε
  refine ⟨C,D,V,R,hC,hD,hV,hR,fun η hη => ?_⟩
  filter_upwards [hdisp η hη,hgrid] with H h₁ h₂
  intro b hband hb S T U r g w z Y S' hs ht hf hg h
  apply h₁ b hband S T U r g (normCode w) z hs ht hf
  intro i hi χ t hlo hhi
  exact h₂ b hband hb Y S' T U r g (normCode w) z hg i χ t hlo hhi (h i hi χ t hlo hhi)

end
end MaynardGridMoment
