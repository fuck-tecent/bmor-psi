import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchDoubleCount
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchDirectionSum

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ArchStep (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardArchRecurrence

open Filter MaynardKernelArch

noncomputable section

variable {k : ℕ} {δ κ K D Z Y B C : ℝ}

private theorem geometric_terms (hδ : 0 < δ) (hD : 1 ≤ D)
    (hZ : 1 ≤ Z) (hY : Z ≤ Y) (hB : Z ≤ B) (hC : B ≤ C)
    (hsmall : Z*Y ≤ D*(B*C)^(1-2*δ)) :
    4*(Z/B)+Z*Y/(B*C) ≤ 5*D*min 1 ((B*C)^(1/2-δ)/B) := by
  have hZ0 := zero_lt_one.trans_le hZ
  have hB0 := hZ0.trans_le hB
  have hC0 := hB0.trans_le hC
  have hD0 := zero_lt_one.trans_le hD
  have hBC := one_le_mul_of_one_le_of_one_le (hZ.trans hB) (hZ.trans (hB.trans hC))
  let R := (B*C)^(1/2-δ)
  have hR : 0 < R := Real.rpow_pos_of_pos (mul_pos hB0 hC0) _
  have hR₂ : R^2 = (B*C)^(1-2*δ) := by
    unfold R
    rw [←Real.rpow_mul_natCast (mul_pos hB0 hC0).le]
    congr 1
    push_cast
    ring
  have hs : Z*Y ≤ D*R^2 := by rwa [hR₂]
  have hRle : R^2 ≤ B*C := by
    rw [hR₂]
    exact (Real.rpow_le_rpow_of_exponent_le hBC (by linarith : 1-2*δ ≤ 1)).trans_eq (Real.rpow_one _)
  have hRC : R ≤ C := (sq_le_sq₀ hR.le hC0.le).mp
    (hRle.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hC hC0.le))
  have hZR : Z ≤ D*R := by
    apply (sq_le_sq₀ hZ0.le (mul_pos hD0 hR).le).mp
    rw [mul_pow,sq Z]
    exact (mul_le_mul_of_nonneg_left hY hZ0.le).trans (hs.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide : 2 ≠ 0)) (sq_nonneg _)))
  have h₁ : Z/B ≤ D * min 1 (R/B) := by
    rw [mul_min_of_nonneg _ _ hD0.le,mul_one,←mul_div_assoc]
    exact le_min (((div_le_one hB0).mpr hB).trans hD) (div_le_div_of_nonneg_right hZR hB0.le)
  have h₂ : Z*Y/(B*C) ≤ D * min 1 (R/B) := by
    rw [mul_min_of_nonneg _ _ hD0.le,mul_one,←mul_div_assoc]
    apply le_min
    · exact (div_le_iff₀ (mul_pos hB0 hC0)).mpr (hs.trans (mul_le_mul_of_nonneg_left hRle hD0.le))
    · rw [div_mul_eq_div_div_swap]
      apply div_le_div_of_nonneg_right _ hB0.le
      rw [div_le_iff₀ hC0, mul_assoc]
      apply hs.trans
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRC hR.le) hD0.le
  change _ ≤ 5*D*min 1 (R/B)
  linarith only [h₁,h₂]

private theorem minor_terms (hk : 0<k) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hZ : 1 ≤ Z) (hY : Z ≤ Y) (hK : (Z*Y)^(-(k:ℝ)) ≤ K) :
    Z/Y * min 1 ((κ/K)^(δ/(k:ℝ))) *
        (K^(δ/(k:ℝ)) + min 1 ((Z*Y)^(1/2-δ)/Z)) ≤ 2 * κ^(δ/(k:ℝ)) := by
  let p := δ/(k:ℝ)
  let W := Z*Y
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp := div_pos hδ hk0
  have hZ0 := zero_lt_one.trans_le hZ
  have hY0 := hZ0.trans_le hY
  have hW : 0 < W := mul_pos hZ0 hY0
  have hK0 := (Real.rpow_pos_of_pos hW (-(k:ℝ))).trans_le hK
  have hKp := Real.rpow_pos_of_pos hK0 p
  have hlow : W^(-δ) ≤ K^p := by
    have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos hW (-(k:ℝ))).le hK hp.le
    rw [←Real.rpow_mul hW.le,show -(k:ℝ)*(δ/k) = -δ by field_simp] at h
    exact h
  have hroot : W^(1/2:ℝ) ≤ Y := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left hY0.le).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right hY hY0.le)
  let S := min 1 (W^(1/2-δ)/Z)
  have hS : Z/Y*S ≤ K^p := by
    apply le_trans _ hlow
    calc
      _ ≤ Z/Y*(W^(1/2-δ)/Z) := mul_le_mul_of_nonneg_left (min_le_right ..) (div_pos hZ0 hY0).le
      _ = W^(1/2:ℝ) * W^(-δ) / Y := by
        rw [sub_eq_add_neg,Real.rpow_add hW]
        field_simp
      _ ≤ W^(-δ) := by
        rw [div_le_iff₀ hY0,mul_comm]
        exact mul_le_mul_of_nonneg_left hroot (by positivity)
  have h₁ : Z/Y * (K^p+S) ≤ 2*K^p := by
    rw [mul_add]
    have ht := mul_le_of_le_one_left hKp.le ((div_le_one hY0).mpr hY)
    linarith only [hS,ht]
  have hmin : 0 ≤ min 1 ((κ/K)^p) := le_min zero_le_one (Real.rpow_nonneg (div_nonneg hκ hK0.le) _)
  change Z/Y * min 1 ((κ/K)^p) * (K^p+S) ≤ 2 * κ^p
  rw [mul_comm (Z/Y),mul_assoc]
  calc
    _ ≤ min 1 ((κ/K)^p) * (2*K^p) := mul_le_mul_of_nonneg_left h₁ hmin
    _ ≤ (κ/K)^p * (2*K^p) := mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
    _ = _ := by rw [Real.div_rpow hκ hK0.le]; field_simp

def saving (k : ℕ) (δ κ B C : ℝ) : ℝ :=
  κ^(δ/(k:ℝ)) + min 1 ((B*C)^(1/2-δ)/B)

def lossConstant (D : ℝ) : ℝ := 5*D*(D+1)+2

theorem lossConstant_pos (hD : 1 ≤ D) : 0 < lossConstant D := by
  have hd := zero_lt_one.trans_le hD
  unfold lossConstant
  positivity

theorem saving_nonneg (k : ℕ) (δ : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ saving k δ κ B C := by
  exact add_nonneg (Real.rpow_nonneg hκ _) (le_min zero_le_one (by positivity))

theorem normalized_loss_bound (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hY : Z ≤ Y) (hB : Z ≤ B) (hC : B ≤ C)
    (hsmall : Z*Y ≤ D*(B*C)^(1-2*δ)) (hK : (Z*Y)^(-(k:ℝ)) ≤ K) (hK' : K ≤ D)
    (hκ : 0 ≤ κ) :
    normalizedLoss k δ κ K Z Y B C * saving k δ K Z Y ≤
      lossConstant D * saving k δ κ B C := by
  have hZ0 := zero_lt_one.trans_le hZ
  have hY0 := hZ0.trans_le hY
  have hB0 := hZ0.trans_le hB
  have hC0 := hB0.trans_le hC
  have hD0 := zero_lt_one.trans_le hD
  have hK0 := (Real.rpow_pos_of_pos (mul_pos hZ0 hY0) (-(k:ℝ))).trans_le hK
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hp : δ/(k:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hk')).mpr (by linarith)
  have hkp : K^(δ/(k:ℝ)) ≤ D :=
    (Real.rpow_le_rpow hK0.le hK' (by positivity : 0 ≤ δ/(k:ℝ))).trans
      ((Real.rpow_le_rpow_of_exponent_le hD hp).trans_eq (Real.rpow_one _))
  have hs : saving k δ K Z Y ≤ D + 1 := add_le_add hkp (min_le_left ..)
  have hsn := saving_nonneg k δ hK0.le hZ0.le hY0.le
  let L := min 1 ((B*C)^(1/2-δ)/B)
  have hL : 0 ≤ L := le_min zero_le_one (by positivity)
  have hgeom := geometric_terms hδ hD hZ hY hB hC hsmall
  have hminor := minor_terms hk hδ hκ hZ hY hK
  rw [normalizedLoss,add_mul]
  calc
    _ ≤ 5*D*L * (D+1) + 2*κ^(δ/(k:ℝ)) := by
      exact add_le_add (mul_le_mul hgeom hs hsn (by positivity)) hminor
    _ ≤ (5*D*(D+1)+2)*(κ^(δ/(k:ℝ)) + L) := by
      linarith only [show 0 ≤ 5*D*(D+1)*κ^(δ/(k:ℝ)) by positivity,hL]
    _ = _ := rfl

def loglog (x : ℝ) : ℝ := Real.log (max 1 (Real.log x))

def growth (G x : ℝ) : ℝ := Real.exp (G * loglog x ^ 2)

theorem loglog_nonneg (x : ℝ) : 0 ≤ loglog x := Real.log_nonneg (le_max_left ..)

theorem growth_ge_one {G : ℝ} (hG : 0 ≤ G) (x : ℝ) : 1 ≤ growth G x :=
  Real.one_le_exp_iff.mpr (mul_nonneg hG (sq_nonneg _))

theorem log_gap (hδ : 0 < δ) (hδ' : δ < 1/2) (hD : 1 ≤ D) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ D*x^(1-2*δ) →
      loglog y + δ ≤ loglog x := by
  have hd : 0 < 1-δ := by linarith
  have hD0 := zero_lt_one.trans_le hD
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (Real.log D / δ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1/(1-δ)),eventually_gt_atTop (0:ℝ)]
    with x hlog hbig hx
  intro y hy hxy
  have hlogD := (div_le_iff₀ hδ).mp hlog
  have hlogx := (div_le_iff₀ hd).mp hbig
  have hu := Real.log_le_log (zero_lt_one.trans_le hy) hxy
  rw [Real.log_mul hD0.ne' (Real.rpow_pos_of_pos hx _).ne',Real.log_rpow hx] at hu
  have h : max 1 (Real.log y) ≤ (1-δ)*max 1 (Real.log x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 1 _) hd.le)
    exact max_le (by linarith only [hlogx]) (by linarith only [hu,hlogD])
  have hlog' := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) h
  rw [Real.log_mul hd.ne' (zero_lt_one.trans_le (le_max_left 1 _)).ne'] at hlog'
  unfold loglog
  linarith only [hlog',Real.log_le_sub_one_of_pos hd]

theorem log_absorption {L G : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hD : 1 ≤ D)
    (c : ℕ) (hG : (c:ℝ)+1 ≤ G*δ) (hL : 0 < L) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ D*x^(1-2*δ) →
      L * (1+Real.log x)^c * growth G y ≤ growth G x := by
  have hG0 : 0 < G := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hG) hδ.le
  let Q := L*2^c
  have hQ : 0 < Q := by unfold Q; positivity
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [log_gap hδ hδ' hD,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (Real.log Q)] with x hgap hx hq
  intro y hy hxy
  have hd := hgap y hy hxy
  have hu := loglog_nonneg x
  have hv := loglog_nonneg y
  have hQx : Real.log Q ≤ loglog x := by
    rw [loglog,max_eq_right hx]
    exact hq
  have hdiff : δ * loglog x ≤ loglog x^2 - loglog y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hd hu,
      mul_le_mul_of_nonneg_right (by linarith only [hd,hδ] : loglog y ≤ loglog x) hv]
  have hpower : Real.log Q + (c:ℝ)*loglog x + G*loglog y^2 ≤ G*loglog x^2 := by
    linarith only [hQx,mul_le_mul_of_nonneg_right hG hu,mul_le_mul_of_nonneg_left hdiff hG0.le]
  have hexp : Real.exp (loglog x) = Real.log x := by
    rw [loglog,max_eq_right hx,Real.exp_log (zero_lt_one.trans_le hx)]
  calc
    _ ≤ L * (2*Real.log x)^c * growth G y := by
      have hg : 0 ≤ growth G y := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) _) hL.le) hg
    _ = Real.exp (Real.log Q + (c:ℝ)*loglog x + G*loglog y^2) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hQ,Real.exp_nat_mul,hexp,mul_pow]
      unfold Q growth
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hpower

theorem recurrence_step {L G : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hD : 1 ≤ D) (c : ℕ) (hG : (c:ℝ)+1 ≤ G*δ) (hL : 0 < L) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ B C Z Y κ K : ℝ, X₀ ≤ B*C →
      1 ≤ Z → Z ≤ Y → Z ≤ B → B ≤ C → Z*Y ≤ D*(B*C)^(1-2*δ) →
      (Z*Y)^(-(k:ℝ)) ≤ K → K ≤ D → 0 ≤ κ →
        Z*Y < B*C ∧
        L * (1+Real.log (B*C))^c * normalizedLoss k δ κ K Z Y B C *
          (saving k δ K Z Y * growth G (Z*Y)) ≤ saving k δ κ B C * growth G (B*C) := by
  have hc := lossConstant_pos hD
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    ((log_absorption hδ hδ' hD c hG (mul_pos hL hc)).and (log_gap hδ hδ' hD))
  refine ⟨max 1 X₀,le_max_left ..,?_⟩
  intro B C Z Y κ K hX hZ hY hB hC hsmall hK hK' hκ
  have hx := (le_max_left 1 X₀).trans hX
  have hy := one_le_mul_of_one_le_of_one_le hZ (hZ.trans hY)
  obtain ⟨habs,hgap⟩ := hX₀ _ ((le_max_right 1 X₀).trans hX)
  constructor
  · by_contra! h
    have hmono : loglog (B*C) ≤ loglog (Z*Y) := Real.log_le_log
      (zero_lt_one.trans_le (le_max_left ..))
      (max_le_max_left _ (Real.log_le_log (zero_lt_one.trans_le hx) h))
    linarith only [hmono,hgap _ hy hsmall,hδ]
  have hscale := normalized_loss_bound hk hδ hδ' hD hZ hY hB hC hsmall hK hK' hκ
  have hsave := saving_nonneg k δ hκ (zero_le_one.trans (hZ.trans hB))
    (zero_le_one.trans (hZ.trans (hB.trans hC)))
  have hg : 0 ≤ growth G (Z*Y) := (Real.exp_pos _).le
  have hlog := Real.log_nonneg hx
  calc
    _ = (L * (1+Real.log (B*C))^c * growth G (Z*Y)) *
        (normalizedLoss k δ κ K Z Y B C * saving k δ K Z Y) := by ring
    _ ≤ (L * (1+Real.log (B*C))^c * growth G (Z*Y)) * (lossConstant D * saving k δ κ B C) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = saving k δ κ B C * (L * lossConstant D * (1+Real.log (B*C))^c * growth G (Z*Y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (habs _ hy hsmall) hsave

end
end MaynardArchRecurrence

namespace MaynardArchInduction

open Filter Finset MaynardArchRecurrence MaynardKernelArch MaynardArchDoubleCount
open MaynardDoubleKernel MaynardReducedKernel
open scoped Classical

noncomputable section

variable {n k c : ℕ} {δ D L A B C Z Y κ K M : ℝ}

theorem floor_descent (hδ : 0 < δ) (D : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x y : ℝ, x₀ ≤ x → 1 ≤ y →
      y ≤ D*x^(1-2*δ) → ⌊y⌋₊ < ⌊x⌋₊ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < 2*δ)).eventually_ge_atTop (2*D))
  refine ⟨max 2 T,le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left ..),?_⟩
  intro x y hx hy hxy
  obtain ⟨hx2,hxt⟩ := max_le_iff.mp hx
  have hx0 : 0 < x := by linarith
  have hpow : 2*D ≤ x^(2*δ) := hT x hxt
  have hh : y ≤ x/2 := by
    apply hxy.trans
    rw [Real.rpow_sub hx0,Real.rpow_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hpow hx0.le]
  exact (Nat.floor_lt (zero_le_one.trans hy)).mpr (by linarith only [hh,hx2,Nat.lt_floor_add_one x])

theorem base_saving (k : ℕ) (hδ' : δ < 1/2) (hM : 1 ≤ M)
    (hB : 1 ≤ B) (hC : B ≤ C) (hκ : 0 ≤ κ) (hsmall : B*C ≤ M) :
    1/M ≤ saving k δ κ B C := by
  have hB0 := zero_lt_one.trans_le hB
  have hC1 := hB.trans hC
  have hM0 := zero_lt_one.trans_le hM
  have hBM : B ≤ M := (le_mul_of_one_le_right hB0.le hC1).trans hsmall
  have hpow := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hB hC1) (sub_nonneg.mpr hδ'.le)
  apply le_add_of_nonneg_of_le (Real.rpow_nonneg hκ _)
  exact le_min ((div_le_one hM0).mpr hM)
    ((one_div_le_one_div_of_le hB0 hBM).trans (div_le_div_of_nonneg_right hpow hB0.le))

def BoundedScales (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ R : ℝ, ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C →
    0 ≤ κ → B*C ≤ M → F A B C κ ≤ R

def Recurses (F : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℕ) (δ D L : ℝ) (c : ℕ) : Prop :=
  ∃ T : ℝ, ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C → 0 ≤ κ → T ≤ B*C → 0 < F A B C κ →
    ∀ ε : ℝ, 0 < ε → ∃ A' Z Y K : ℝ, 1 ≤ A' ∧ 1 ≤ Z ∧ Z ≤ Y ∧ Z ≤ B ∧
      Z*Y ≤ D*(B*C)^(1-2*δ) ∧ (Z*Y)^(-(k:ℝ)) ≤ K ∧ K ≤ D ∧
      F A B C κ ≤ L*(1+Real.log (B*C))^c * normalizedLoss k δ κ K Z Y B C * F A' Z Y K + ε

private theorem step_nonneg (k c : ℕ) (δ : ℝ) (hL : 0 < L) (hZ : 1 ≤ Z) (hY : Z ≤ Y)
    (hB : 1 ≤ B) (hC : B ≤ C) (hκ : 0 ≤ κ) (hK : 0 ≤ K) :
    0 ≤ L * (1+Real.log (B*C))^c * normalizedLoss k δ κ K Z Y B C := by
  have hz := zero_lt_one.trans_le hZ
  have hy := hz.trans_le hY
  have hb := zero_lt_one.trans_le hB
  have hc := hb.trans_le hC
  have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB (hB.trans hC))
  unfold normalizedLoss
  positivity

theorem family_bound (F : ℝ → ℝ → ℝ → ℝ → ℝ) (hk : 0 < k) (hδ : 0 < δ)
    (hδ' : δ < 1/2) (hD : 1 ≤ D) (hL : 0 < L) (c : ℕ)
    (hbase : BoundedScales F) (hstep : Recurses F k δ D L c) :
    ∃ C₀ G : ℝ, 0 < C₀ ∧ 0 < G ∧ ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C → 0 ≤ κ →
      F A B C κ ≤ C₀ * saving k δ κ B C * growth G (B*C) := by
  let G := ((c:ℝ)+1)/δ
  have hG : 0 < G := by unfold G; positivity
  have hG' : (c:ℝ)+1 ≤ G*δ := by unfold G; rw [div_mul_cancel₀ _ hδ.ne']
  obtain ⟨X₀,hX₀,habs⟩ := recurrence_step hk hδ hδ' hD c hG' hL
  obtain ⟨Y₀,_,hfloor⟩ := floor_descent hδ D
  obtain ⟨T,hrec⟩ := hstep
  let M := max X₀ (max Y₀ T)
  have hM : 1 ≤ M := hX₀.trans (le_max_left ..)
  have hM0 := zero_lt_one.trans_le hM
  obtain ⟨R,hR⟩ := hbase M hM
  let C₀ := max 1 R * M
  have hC₀ : 0 < C₀ := mul_pos (zero_lt_one.trans_le (le_max_left ..)) hM0
  have hproof (N : ℕ) : ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C → 0 ≤ κ → ⌊B*C⌋₊ = N →
      F A B C κ ≤ C₀ * saving k δ κ B C * growth G (B*C) := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro A B C κ hA hB hC hκ hN
      have hs := saving_nonneg k δ hκ (zero_le_one.trans hB) (zero_le_one.trans (hB.trans hC))
      have hg := growth_ge_one hG.le (B*C)
      by_cases hsmall : B*C ≤ M
      · have hmin := base_saving k hδ' hM hB hC hκ hsmall
        calc
          _ ≤ R := hR A B C κ hA hB hC hκ hsmall
          _ ≤ max 1 R := le_max_right ..
          _ = C₀ * (1/M) := by unfold C₀; field_simp
          _ ≤ C₀ * saving k δ κ B C := mul_le_mul_of_nonneg_left hmin hC₀.le
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC₀.le hs) hg
      by_cases hF : 0 < F A B C κ
      · have hlarge : max X₀ (max Y₀ T) ≤ B*C := (lt_of_not_ge hsmall).le
        obtain ⟨hx,hy,ht⟩ : X₀ ≤ B*C ∧ Y₀ ≤ B*C ∧ T ≤ B*C := by simpa [max_le_iff] using hlarge
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨A',Z,Y,K,hA',hZ,hY,hZB,hZY,hK,hKD,hrec'⟩ := hrec A B C κ hA hB hC hκ ht hF ε hε
        have hy1 := one_le_mul_of_one_le_of_one_le hZ (hZ.trans hY)
        have hK0 := (Real.rpow_nonneg (zero_le_one.trans hy1) (-(k:ℝ))).trans hK
        have hlt : ⌊Z*Y⌋₊ < N := (hfloor _ _ hy hy1 hZY).trans_eq hN
        have hih := ih _ hlt A' Z Y K hA' hZ hY hK0 rfl
        have hnorm := (habs B C Z Y κ K hx hZ hY hZB hC hZY hK hKD hκ).2
        apply hrec'.trans
        apply add_le_add _ le_rfl
        apply (mul_le_mul_of_nonneg_left hih (step_nonneg k c δ hL hZ hY hB hC hκ hK0)).trans
        rw [mul_assoc C₀,mul_left_comm _ C₀,mul_assoc C₀]
        exact mul_le_mul_of_nonneg_left hnorm hC₀.le
      · exact (not_lt.mp hF).trans (mul_nonneg (mul_nonneg hC₀.le hs) (zero_le_one.trans hg))
  exact ⟨C₀,G,hC₀,hG,fun A B C κ hA hB hC hκ => hproof _ A B C κ hA hB hC hκ rfl⟩

theorem induction_bound (F : ℝ → ℝ → ℝ → ℝ) (hk : 0 < k) (hδ : 0 < δ)
    (hδ' : δ < 1/2) (hD : 1 ≤ D) (hL : 0 < L) (c : ℕ)
    (hbase : ∀ M : ℝ, 1 ≤ M → ∃ R : ℝ, ∀ B C κ : ℝ,
      1 ≤ B → B ≤ C → 0 ≤ κ → B*C ≤ M → F B C κ ≤ R)
    (hstep : ∃ T : ℝ, ∀ B C κ : ℝ, 1 ≤ B → B ≤ C → 0 ≤ κ → T ≤ B*C → 0 < F B C κ →
      ∃ Z Y K : ℝ, 1 ≤ Z ∧ Z ≤ Y ∧ Z ≤ B ∧ Z*Y ≤ D*(B*C)^(1-2*δ) ∧
        (Z*Y)^(-(k:ℝ)) ≤ K ∧ K ≤ D ∧
        F B C κ ≤ L*(1+Real.log (B*C))^c * normalizedLoss k δ κ K Z Y B C * F Z Y K) :
    ∃ C₀ G : ℝ, 0 < C₀ ∧ 0 < G ∧ ∀ B C κ : ℝ, 1 ≤ B → B ≤ C → 0 ≤ κ →
      F B C κ ≤ C₀ * saving k δ κ B C * growth G (B*C) := by
  have hb : BoundedScales (fun _ => F) := by
    intro M hM
    obtain ⟨R,hR⟩ := hbase M hM
    exact ⟨R,fun _ B C κ _ => hR B C κ⟩
  have hs : Recurses (fun _ => F) k δ D L c := by
    obtain ⟨T,hT⟩ := hstep
    refine ⟨T,fun _ B C κ _ hB hC hκ hBC hF ε hε => ?_⟩
    obtain ⟨Z,Y,K,hZ,hY,hZB,hZY,hK,hKD,h⟩ := hT B C κ hB hC hκ hBC hF
    exact ⟨1,Z,Y,K,le_rfl,hZ,hY,hZB,hZY,hK,hKD,h.trans (le_add_of_nonneg_right hε.le)⟩
  obtain ⟨C₀,G,hC₀,hG,h⟩ := family_bound _ hk hδ hδ' hD hL c hb hs
  exact ⟨C₀,G,hC₀,hG,fun B C κ => h 1 B C κ le_rfl⟩

theorem finite_weighted_choice {ι : Type*} (S : Finset ι) (w f : ι → ℝ) {x L : ℝ}
    (hx : 0 < x) (hw : ∀ i ∈ S, 0 ≤ w i) (hL : ∑ i ∈ S, w i ≤ L)
    (h : x ≤ ∑ i ∈ S, w i * f i) :
    ∃ i ∈ S, x ≤ L * f i := by
  have hS : S.Nonempty := by
    by_contra! hzero
    exact hx.not_ge (by simpa [hzero] using h)
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image f hS
  have hb : x ≤ (∑ j ∈ S, w j) * f i := by
    rw [sum_mul]
    exact h.trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hw j hj))
  have hp := pos_of_mul_pos_right (hx.trans_le hb) (sum_nonneg hw)
  exact ⟨i,hi,hb.trans (mul_le_mul_of_nonneg_right hL hp.le)⟩

theorem finite_choice {ι : Type*} (S : Finset ι) (f : ι → ℝ) {x : ℝ}
    (hx : 0 < x) (h : x ≤ ∑ i ∈ S, f i) :
    ∃ i ∈ S, x ≤ (S.card:ℝ) * f i := by
  apply finite_weighted_choice S (fun _ => 1) f hx (fun _ _ => zero_le_one)
  · simp
  · simpa using h

def normalizedTriples (hkn : k ≤ n) (θ : ℕ) (A B C κ : ℝ) : ℝ :=
  ((triples hkn θ A B C (smallMinor hkn θ (κ*(B*C)^k))).card : ℝ) /
    (A^(n-2*k) * (B*C)^(n-k))

theorem vectors_mono (n : ℕ) {B M : ℝ} (h : B ≤ M) : vectors n B ⊆ vectors n M := by
  intro x hx
  obtain ⟨h0,hb⟩ := mem_vectors.mp hx
  exact mem_vectors.mpr ⟨h0,hb.trans h⟩

theorem triples_card_uniform (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hC : B ≤ C) (hM : B*C ≤ M) (P : Vec n × Vec n → Prop) :
    ((triples hkn θ A B C P).card:ℝ) ≤ ((vectors n M).card:ℝ)^2 *
      sideConstant (n-2*k)^(n-2*k) * A^(n-2*k) := by
  have hB0 := zero_le_one.trans hB
  have hC1 := hB.trans hC
  have hC0 := zero_le_one.trans hC1
  have hBM := (le_mul_of_one_le_right hB0 hC1).trans hM
  have hCM := (le_mul_of_one_le_left hC0 hB).trans hM
  have hside := sideConstant_pos (n-2*k)
  let S := eligiblePairs hkn θ B C P
  have hsub : S ⊆ vectors n M ×ˢ vectors n M := by
    intro w hw
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨vectors_mono n hBM hb,vectors_mono n hCM hc⟩
  have hcard : (S.card:ℝ) ≤ ((vectors n M).card:ℝ)^2 := by
    have he := card_le_card hsub
    rw [card_product,←sq] at he
    exact_mod_cast he
  rw [card_by_pair]
  calc
    _ ≤ ∑ _ ∈ S, (sideConstant (n-2*k)*A)^(n-2*k) := by
      apply sum_le_sum
      rintro ⟨b,c⟩ hbc
      obtain ⟨_,hb,_,hc,hg,_⟩ := (mem_eligiblePairs hkn θ P b c).mp hbc
      obtain ⟨v,_,_,_,_,hv,_,_,hcount⟩ := shortest_witness hkn hkn' θ b c hg hb hc
      exact (hcount A hA).trans (pow_le_pow_left₀ (by positivity)
        (div_le_self (mul_nonneg hside.le hA) hv) _)
    _ = (S.card:ℝ)*(sideConstant (n-2*k)*A)^(n-2*k) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by rw [mul_pow,mul_assoc])

theorem normalized_triples_bounded (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ) :
    BoundedScales (normalizedTriples hkn θ) := by
  intro M _
  let R := ((vectors n M).card:ℝ)^2 * sideConstant (n-2*k)^(n-2*k)
  have hR : 0 ≤ R := by have := sideConstant_pos (n-2*k); unfold R; positivity
  refine ⟨R, fun A B C κ hA hB hC _ hM => ?_⟩
  have hBC := one_le_mul_of_one_le_of_one_le hB (hB.trans hC)
  have hA0 := zero_lt_one.trans_le hA
  have hBC0 := zero_lt_one.trans_le hBC
  apply (div_le_iff₀ (mul_pos (pow_pos hA0 _) (pow_pos hBC0 _))).mpr
  apply (triples_card_uniform hkn hkn' θ hA0.le hB hC hM _).trans
  rw [← mul_assoc R]
  exact le_mul_of_one_le_right (mul_nonneg hR (pow_nonneg hA0.le _)) (one_le_pow₀ hBC)

theorem main_sum_of_step (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ < 1/2) (hD : 1 ≤ D) (hL : 0 < L) (c : ℕ)
    (hstep : Recurses (normalizedTriples hkn θ) k δ D L c) :
    ∃ C₀ G : ℝ, 0 < C₀ ∧ 0 < G ∧ ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C → 0 ≤ κ →
      ((triples hkn θ A B C (smallMinor hkn θ (κ*(B*C)^k))).card:ℝ) ≤
        C₀ * saving k δ κ B C * growth G (B*C) * (A^(n-2*k) * (B*C)^(n-k)) := by
  obtain ⟨C₀,G,hC₀,hG,h⟩ := family_bound _ hk hδ hδ' hD hL c
    (normalized_triples_bounded hkn hkn' θ) hstep
  refine ⟨C₀,G,hC₀,hG,fun A B C κ hA hB hC hκ => ?_⟩
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := hB0.trans_le hC
  exact (div_le_iff₀ (by positivity : 0 < A^(n-2*k)*(B*C)^(n-k))).mp (h A B C κ hA hB hC hκ)

end
end MaynardArchInduction

namespace MaynardArchDyadic

open MaynardKernelArch

theorem loss_compare {Z Y Z' Y' B C L K K' κ δ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hκ : 0 ≤ κ)
    (hB : 1 ≤ B) (hC : B ≤ C) (hL : 1 ≤ L) (hZ : 1 ≤ Z) (hY : Z ≤ Y)
    (hZ' : Z ≤ Z') (hY' : Y ≤ Y') (hle : Y' ≤ 2*L*Y)
    (hK : 0 < K) (hK' : 0 < K') (hrel : K' ≤ 2*K) :
    normalizedLoss k δ κ K Z Y B C ≤ (4*L) * normalizedLoss k δ κ K' Z' Y' B C := by
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := hB0.trans_le hC
  have hL0 := zero_lt_one.trans_le hL
  have hZ0 := zero_lt_one.trans_le hZ
  have hZ'0 := hZ0.trans_le hZ'
  have hY0 := hZ0.trans_le hY
  have hY'0 := hY0.trans_le hY'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let p := δ / (k:ℝ)
  have hp : 0 < p := div_pos hδ (zero_lt_one.trans_le hk')
  have hp' : p ≤ 1 := (div_le_one (zero_lt_one.trans_le hk')).mpr (hδ'.trans hk')
  have hratio : κ/K ≤ 2*(κ/K') := by
    rw [←mul_div_assoc,div_le_div_iff₀ hK hK']
    exact (mul_le_mul_of_nonneg_left hrel hκ).trans_eq (by ring)
  have hpow : (κ/K)^p ≤ 2 * (κ/K')^p := by
    apply (Real.rpow_le_rpow (div_nonneg hκ hK.le) hratio hp.le).trans
    rw [Real.mul_rpow (by norm_num) (div_nonneg hκ hK'.le)]
    have htwo : (2:ℝ)^p ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp').trans_eq (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_right htwo (by positivity)
  have hclip : min 1 ((κ/K)^p) ≤ 2 * min 1 ((κ/K')^p) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_one]
    exact le_min ((min_le_left ..).trans (by norm_num)) ((min_le_right ..).trans hpow)
  have hgeom : Z/Y ≤ (2*L)*(Z'/Y') := by
    rw [←mul_div_assoc,div_le_div_iff₀ hY0 hY'0]
    exact (mul_le_mul hZ' hle hY'0.le hZ'0.le).trans_eq (by ring)
  have hthird : (Z/Y)*min 1 ((κ/K)^p) ≤ 4*L*((Z'/Y')*min 1 ((κ/K')^p)) :=
    (mul_le_mul hgeom hclip (le_min zero_le_one (by positivity)) (by positivity)).trans_eq (by ring)
  have hfirst : 4*(Z/B)+Z*Y/(B*C) ≤ 4*L*(4*(Z'/B)+Z'*Y'/(B*C)) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4*L))
    exact add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hZ' hB0.le) (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul hZ' hY' hY0.le hZ'0.le) (mul_pos hB0 hC0).le)
  rw [normalizedLoss,normalizedLoss, mul_add (4*L)]
  exact add_le_add hfirst hthird

end MaynardArchDyadic

namespace MaynardArchDyadic

open Module Finset MaynardReducedKernel MaynardReducedBasis MaynardLattice
  MaynardManyDirections MaynardKernelArch MaynardArchDirection MaynardArchDoubleCount
  MaynardArchScales MaynardArchInduction
open scoped Classical

noncomputable section

abbrev Record (n : ℕ) := Vec n × Vec n × Vec n
abbrev Key := ℕ × ℕ × ℕ

variable {n k θ i : ℕ} {B C κ δ : ℝ}

def records (V : Finset (Vec n)) (x : Vec n → Vec n) (T : Vec n → Finset (Vec n)) :
    Finset (Record n) :=
  V.biUnion fun v => (T v).image (fun y => (v,x v,y))

theorem sum_records (V : Finset (Vec n)) (x : Vec n → Vec n) (T : Vec n → Finset (Vec n))
    (f : Record n → ℝ) :
    (∑ t ∈ records V x T, f t) = ∑ v ∈ V, ∑ y ∈ T v, f (v,x v,y) := by
  have hd : Set.PairwiseDisjoint (V : Set (Vec n))
      (fun v => (T v).image (fun y => (v,x v,y))) := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro t ht hw
    obtain ⟨y,_,hy⟩ := mem_image.mp ht
    obtain ⟨z,_,hz⟩ := mem_image.mp hw
    exact hne (congrArg Prod.fst (hy.trans hz.symm))
  rw [records,Finset.sum_biUnion hd]
  refine sum_congr rfl fun v _ => ?_
  exact sum_image (fun _ _ _ _ h => congrArg (fun t : Record n => t.2.2) h)

def index (s : ℝ) : ℕ := Nat.log 2 ⌊s⌋₊

theorem index_mono : Monotone index := fun _ _ h => Nat.log_mono_right (Nat.floor_mono h)

theorem index_bounds {s : ℝ} (hs : 1 ≤ s) :
    (2:ℝ)^index s ≤ s ∧ s < 2*(2:ℝ)^index s := by
  have hp : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
  have hl := (Nat.le_floor_iff (zero_le_one.trans hs)).mp (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hu := Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊s⌋₊)
  constructor
  · simpa only [index,Nat.cast_pow,Nat.cast_ofNat] using hl
  · simpa only [index,Nat.cast_pow,Nat.cast_ofNat,pow_succ',Nat.cast_mul] using hu

def firstLength (t : Record n) : ℝ := ‖euclidean t.2.1‖

def minorSize (hkn : k ≤ n) (θ : ℕ) (t : Record n) : ℝ :=
  maxMinor hkn θ t.2.1 t.2.2

def code (hkn : k ≤ n) (θ : ℕ) (Y : Vec n → ℝ) (t : Record n) : Key :=
  (index (firstLength t), index (Y t.1), index (minorSize hkn θ t))

def zTop (B : ℝ) (q : Key) : ℝ := min B (2*(2:ℝ)^q.1)
def yTop (k : ℕ) (q : Key) : ℝ := 2 * lengthConstant k * (2:ℝ)^q.2.1
def mTop (q : Key) : ℝ := 2 * (2:ℝ)^q.2.2
def kTop (k : ℕ) (B : ℝ) (q : Key) : ℝ := mTop q / (zTop B q * yTop k q)^k

def stepConstant (n k θ : ℕ) : ℝ :=
  max (dyadicConstant n k θ) (2 * scaleUpper k θ)

theorem stepConstant_ge_one (n k θ : ℕ) : 1 ≤ stepConstant n k θ :=
  (dyadicConstant_ge_one ..).trans (le_max_left ..)

structure Valid (hkn : k ≤ n) (θ i : ℕ) (B C Y : ℝ) (t : Record n) : Prop where
  one_le : 1 ≤ firstLength t
  ordered : firstLength t ≤ Y
  first_le : firstLength t ≤ B
  product_le : firstLength t * Y ≤ B*C
  contracted : firstLength t * Y ≤ scaleConstant n k θ * (B*C)^(1-2*scaleDelta n k)
  nonzero : 1 ≤ minorSize hkn θ t
  bounded : minorSize hkn θ t / (firstLength t * Y)^k ≤ scaleUpper k θ
  member : ∀ Z' Y' M' : ℝ, firstLength t ≤ Z' → lengthConstant k * Y ≤ Y' →
    minorSize hkn θ t ≤ M' →
    t ∈ triples hkn θ ((2:ℝ)^(i+1)) Z' Y' (smallMinor hkn θ M')

variable {Y : Vec n → ℝ} {S : Finset (Record n)} {q : Key} {t : Record n}

theorem box_dimensions {hkn : k ≤ n} (hv : Valid hkn θ i B C (Y t.1) t) (he : code hkn θ Y t = q) :
    firstLength t ≤ zTop B q ∧ zTop B q ≤ 2 * firstLength t ∧
    lengthConstant k * Y t.1 ≤ yTop k q ∧ yTop k q ≤ 2 * lengthConstant k * Y t.1 ∧
    minorSize hkn θ t ≤ mTop q ∧ mTop q ≤ 2 * minorSize hkn θ t ∧
    zTop B q ≤ yTop k q := by
  subst q
  have hz := index_bounds hv.one_le
  have hy := index_bounds (hv.one_le.trans hv.ordered)
  have hm := index_bounds hv.nonzero
  have hL := lengthConstant_ge_one k
  have hL0 := zero_le_one.trans hL
  have hzy := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (index_mono hv.ordered)
  simp only [code,zTop,yTop,mTop]
  refine ⟨le_min hv.first_le hz.2.le, (min_le_right ..).trans ?_, ?_, ?_, hm.2.le, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hz.1 (by norm_num)
  · rw [mul_comm 2 (lengthConstant k),mul_assoc]
    exact mul_le_mul_of_nonneg_left hy.2.le hL0
  · exact mul_le_mul_of_nonneg_left hy.1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hm.1 (by norm_num)
  · apply (min_le_right ..).trans
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num) hL) hzy (by positivity) (by positivity)

theorem box_card {hkn : k ≤ n} (hS : ∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) (q : Key) :
    (S.filter (fun t => code hkn θ Y t = q)).card ≤
    (triples hkn θ ((2:ℝ)^(i+1)) (zTop B q) (yTop k q) (smallMinor hkn θ (mTop q))).card := by
  apply card_le_card
  intro t ht
  obtain ⟨hmem,he⟩ := mem_filter.mp ht
  have hv := hS t hmem
  obtain ⟨hz,_,hy,_,hm,_⟩ := box_dimensions hv he
  exact hv.member _ _ _ hz hy hm

theorem code_card {hkn : k ≤ n} (hS : ∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) :
    ((S.image (code hkn θ Y)).card:ℝ) ≤
      ((index (B*C)+1:ℕ):ℝ)^2 * ((index (scaleUpper k θ*(B*C)^k)+1:ℕ):ℝ) := by
  let I := range (index (B*C)+1)
  let J := range (index (scaleUpper k θ*(B*C)^k)+1)
  have hsub : S.image (code hkn θ Y) ⊆ I ×ˢ (I ×ˢ J) := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    have hv := hS t ht
    have hZ := hv.one_le
    have hY := hv.one_le.trans hv.ordered
    have hzy := one_le_mul_of_one_le_of_one_le hZ hY
    have hy := (le_mul_of_one_le_left (zero_le_one.trans hY) hZ).trans hv.product_le
    have hz := hv.ordered.trans hy
    have hM := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hzy) k)).mp hv.bounded
    have hm := hM.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hzy) hv.product_le k)
      (zero_le_one.trans (scaleUpper_ge_one k θ)))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (index_mono hz)),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (index_mono hy)),
        mem_range.mpr (Nat.lt_succ_of_le (index_mono hm))⟩⟩
  have h := card_le_card hsub
  rw [card_product,card_product,←mul_assoc,←sq] at h
  simpa only [I,J,card_range,Nat.cast_mul,Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr h

theorem box_relative {hkn : k ≤ n} (hv : Valid hkn θ i B C (Y t.1) t) (he : code hkn θ Y t = q) :
    kTop k B q ≤ 2 * (minorSize hkn θ t / (firstLength t * Y t.1)^k) := by
  obtain ⟨hz,_,hy,_,_,hm',_⟩ := box_dimensions hv he
  have hz0 := zero_le_one.trans hv.one_le
  have hy0 := hz0.trans hv.ordered
  have hn : 0 < (firstLength t * Y t.1)^k :=
    pow_pos (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hv.one_le
      (hv.one_le.trans hv.ordered))) _
  have hden : firstLength t * Y t.1 ≤ zTop B q * yTop k q :=
    mul_le_mul hz ((le_mul_of_one_le_left hy0 (lengthConstant_ge_one k)).trans hy) hy0 (hz0.trans hz)
  rw [kTop,← mul_div_assoc]
  exact div_le_div₀ (by unfold minorSize;positivity) hm' hn
    (pow_le_pow_left₀ (mul_nonneg hz0 hy0) hden _)

theorem box_scales {hkn : k ≤ n} (hv : Valid hkn θ i B C (Y t.1) t) (he : code hkn θ Y t = q) :
    let Z := zTop B q
    let Y' := yTop k q
    let K := kTop k B q
    let D := stepConstant n k θ
    1 ≤ Z ∧ Z ≤ Y' ∧ Z ≤ B ∧ Z*Y' ≤ D*(B*C)^(1-2*scaleDelta n k) ∧
      (Z*Y')^(-(k:ℝ)) ≤ K ∧ K ≤ D := by
  intro Z Y' K D
  obtain ⟨hz,hz',_,hy',hm,_,hzy⟩ := box_dimensions hv he
  have hZ : 1 ≤ Z := hv.one_le.trans hz
  have hY : 1 ≤ Y' := hZ.trans hzy
  have hz0 := zero_le_one.trans hv.one_le
  have hm0 := one_le_mul_of_one_le_of_one_le hZ hY
  have hl := dyadic_scale hz0 hv.contracted hz' hy' (zero_le_one.trans hY)
  have hBC := (one_le_mul_of_one_le_of_one_le hv.one_le
    (hv.one_le.trans hv.ordered)).trans hv.product_le
  refine ⟨hZ,hzy,min_le_left ..,hl.trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg (zero_le_one.trans hBC) _)
  · change _ ≤ mTop q/(Z*Y')^k
    rw [Real.rpow_neg (zero_le_one.trans hm0),Real.rpow_natCast,←one_div]
    exact div_le_div_of_nonneg_right (hv.nonzero.trans hm) (pow_nonneg (zero_le_one.trans hm0) _)
  · exact (box_relative hv he).trans
      ((mul_le_mul_of_nonneg_left hv.bounded (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right ..))

def weight (hkn : k ≤ n) (θ : ℕ) (B C κ δ Y : ℝ) (t : Record n) : ℝ :=
  normalizedLoss k δ κ (directionScale hkn θ t.2.1 t.2.2 (firstLength t) Y)
    (firstLength t) Y B C / (firstLength t*Y)^(n-k)

def basisFactor (n k : ℕ) (B C : ℝ) : ℝ :=
  archConstant (n-k) k (directionConstant (n-k) k) B C

private theorem one_fiber (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (hB : 1 ≤ B) (hC : B ≤ C) (hκ : 0 ≤ κ)
    (hsmall : scaleConstant n k θ * (B*C)^(1-2*scaleDelta n k) ≤ B*C)
    (hi : (2:ℝ)^i ≤ vmax n k θ B C) {v : Vec n} (hv : v ∈ shell n i) :
    let hkn := (by omega : k ≤ n)
    ∃ (x : Vec n) (Y : ℝ) (T : Finset (Vec n)),
      (∀ y ∈ T, Valid hkn θ i B C Y (v,x,y)) ∧
      ((fiber hkn θ B C (smallMinor hkn θ (κ*(B*C)^k)) v).card : ℝ) ≤
        basisFactor n k B C * (B*C)^(n-k) *
          ∑ y ∈ T, weight hkn θ B C κ (scaleDelta n k) Y (v,x,y) := by
  intro hkn
  obtain ⟨hv0,_,hv₂⟩ := mem_shell.mp hv
  obtain ⟨b,hb,j,T,_,ht,hcount⟩ := tail_direction_sum hk hn hθ hv0
  let o : Fin (n-k) := ⟨0,by omega⟩
  let d : Fin (n-k) := ⟨k,by omega⟩
  let x := (b o).val
  let Z := basisLength b o
  let Y := basisLength b d
  have hZ : 1 ≤ Z := basisLength_ge_one b o
  by_cases hz : Z ≤ B
  · have hvB : ‖euclidean v‖ ≤ 2 * vmax n k θ B C := by
      rw [pow_succ'] at hv₂
      exact hv₂.trans (mul_le_mul_of_nonneg_left hi (by norm_num))
    obtain ⟨hzy,_,hbound⟩ := scale_bound hk hn hθ hv0 hb
      (zero_le_one.trans hB) (zero_le_one.trans (hB.trans hC)) hvB
    have hD : Z * Y ≤ B*C := hbound.trans hsmall
    refine ⟨x,Y,T,?_,?_⟩
    · intro y hy
      have h := ht y hy
      have h₁ : (1:ℝ) ≤ |(((pairRows hkn θ (x,y)).submatrix id j).det:ℝ)| := by
        exact_mod_cast Int.one_le_abs h.minor
      have hM := h₁.trans (minor_le_max hkn θ x y j)
      refine ⟨hZ,hzy,hz,hD,hbound,hM,(direction_properties h).2.2.1,?_⟩
      intro B' C' M' hB' hC' hM'
      exact direction_mem_triples h (mem_vectors.mpr ⟨hv0,hv₂⟩) hB' hC' hM'
    · obtain ⟨hδ,hδ₂⟩ := scaleDelta_bounds hk hn
      have hl := card_le_card (fiber_subset_smallPairs hkn θ B C (κ*(B*C)^k) v)
      have hu := hcount B C κ (scaleDelta n k) hz hC hD hκ hδ (by linarith)
      apply ((Nat.cast_le.mpr hl).trans hu).trans_eq
      let f := fun y => normalizedLoss k (scaleDelta n k) κ (directionScale hkn θ x y Z Y) Z Y B C
      change basisFactor n k B C * (B*C/(Z*Y))^(n-k) * (∑ y ∈ T, f y) =
        basisFactor n k B C * (B*C)^(n-k) * (∑ y ∈ T, f y/(Z*Y)^(n-k))
      rw [div_pow, ← sum_div]
      ring
  · refine ⟨x,Y,∅,by simp,?_⟩
    have hmin : ∀ w ∈ (MaynardLattice.tailRows hkn (θ:ℤ) v).mulVecLin.ker,
        w ≠ 0 → Z ≤ ‖euclidean w‖ := fun w hw hne =>
      hb.shortest o rfl ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h))
    rw [fiber_empty_of_short hkn θ B C _ v hmin (Or.inl (lt_of_not_ge hz)),
      card_empty,Nat.cast_zero,sum_empty,mul_zero]

theorem shell_records (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (hB : 1 ≤ B) (hC : B ≤ C) (hκ : 0 ≤ κ)
    (hsmall : scaleConstant n k θ * (B*C)^(1-2*scaleDelta n k) ≤ B*C)
    (hi : (2:ℝ)^i ≤ vmax n k θ B C) :
    let hkn := (by omega : k ≤ n)
    ∃ (Y : Vec n → ℝ) (S : Finset (Record n)), (∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) ∧
      (∑ v ∈ shell n i, ((fiber hkn θ B C (smallMinor hkn θ (κ*(B*C)^k)) v).card:ℝ)) ≤
        basisFactor n k B C * (B*C)^(n-k) *
          ∑ t ∈ S, weight hkn θ B C κ (scaleDelta n k) (Y t.1) t := by
  intro hkn
  choose! x Y T hT hf using fun v (hv : v ∈ shell n i) =>
    one_fiber hk hn hθ hB hC hκ hsmall hi hv
  refine ⟨Y,records (shell n i) x T,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,ht⟩ := mem_biUnion.mp ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact hT v hv y hy
  · rw [sum_records,Finset.mul_sum]
    exact sum_le_sum fun v hv => hf v hv

def boxConstant (n k : ℕ) : ℝ := (4*lengthConstant k)^(n-k+1) * 2^(n-2*k)

theorem boxConstant_pos (n k : ℕ) : 0 < boxConstant n k := by
  have hl := zero_lt_one.trans_le (lengthConstant_ge_one k)
  unfold boxConstant
  positivity

private theorem compare_denominators {r s d e L : ℝ} (m : ℕ)
    (hd : 0 < d) (he : 0 < e) (hL : 0 < L) (hs : 0 ≤ s)
    (hr : r ≤ L*s) (hle : e ≤ L*d) :
    r / d^m ≤ L^(m+1)*s / e^m := by
  rw [div_le_div_iff₀ (pow_pos hd _) (pow_pos he _)]
  calc
    _ ≤ L*s * (L*d)^m := mul_le_mul hr (pow_le_pow_left₀ he.le hle _)
      (pow_nonneg he.le _) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ]; ring

private theorem loss_nonneg {Z Y K : ℝ} (k : ℕ) (δ : ℝ) (hκ : 0 ≤ κ)
    (hB : 1 ≤ B) (hC : B ≤ C) (hZ : 1 ≤ Z) (hY : Z ≤ Y) (hK : 0 < K) :
    0 ≤ normalizedLoss k δ κ K Z Y B C := by
  have hz := zero_lt_one.trans_le hZ
  have hy := hz.trans_le hY
  have hb := zero_lt_one.trans_le hB
  have hc := hb.trans_le hC
  unfold normalizedLoss
  positivity

theorem weight_le {hkn : k ≤ n} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hC : B ≤ C)
    (hv : Valid hkn θ i B C (Y t.1) t) (he : code hkn θ Y t = q) :
    weight hkn θ B C κ δ (Y t.1) t ≤
      (4*lengthConstant k)^(n-k+1) *
      normalizedLoss k δ κ (kTop k B q) (zTop B q) (yTop k q) B C /
        (zTop B q * yTop k q)^(n-k) := by
  obtain ⟨hz,hz',hy,hy',hm,_,_⟩ := box_dimensions hv he
  obtain ⟨hZ,hY,_,_,hK,_⟩ := box_scales hv he
  have hZ' := zero_lt_one.trans_le hZ
  have hY' := hZ'.trans_le hY
  have hz0 := zero_lt_one.trans_le hv.one_le
  have hy0 := hz0.trans_le hv.ordered
  have hL := lengthConstant_ge_one k
  have hL0 := zero_lt_one.trans_le hL
  have hM0 := zero_lt_one.trans_le hv.nonzero
  have hp : 0 < minorSize hkn θ t / (firstLength t*Y t.1)^k := by positivity
  have hp' := (Real.rpow_pos_of_pos (mul_pos hZ' hY') _).trans_le hK
  have hcomp := loss_compare hk hδ hδ' hκ hB hC hL hv.one_le hv.ordered hz
    ((le_mul_of_one_le_left hy0.le hL).trans hy) hy' hp hp' (box_relative hv he)
  have hsize : zTop B q * yTop k q ≤ 4*lengthConstant k * (firstLength t * Y t.1) :=
    (mul_le_mul hz' hy' hY'.le (by positivity)).trans_eq (by ring)
  exact compare_denominators (n-k) (mul_pos hz0 hy0) (mul_pos hZ' hY') (by positivity)
    (loss_nonneg k δ hκ hB hC hZ hY hp') hcomp hsize

private theorem normalized_box_identity {Z Y' M R F : ℝ} (d m i : ℕ)
    (hZ : 0 < Z) (hY : 0 < Y') :
    ((2:ℝ)^(i*d))⁻¹ * (M * (R*F / (Z*Y')^m)) =
      (R * 2^d) * F * (M / (((2:ℝ)^(i+1))^d * (Z*Y')^m)) := by
  rw [pow_mul,pow_succ,mul_pow ((2:ℝ)^i) 2]
  field_simp

theorem box_weight_sum {hkn : k ≤ n} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hC : B ≤ C)
    (hS : ∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) (hq : q ∈ S.image (code hkn θ Y)) :
    let Z := zTop B q
    let Y' := yTop k q
    let K := kTop k B q
    ((2:ℝ)^(i*(n-2*k)))⁻¹ * (∑ t ∈ S with code hkn θ Y t = q,
       weight hkn θ B C κ δ (Y t.1) t) ≤
      boxConstant n k * normalizedLoss k δ κ K Z Y' B C *
        normalizedTriples hkn θ ((2:ℝ)^(i+1)) Z Y' K := by
  intro Z Y' K
  obtain ⟨t,ht,he⟩ := mem_image.mp hq
  obtain ⟨hz,hy,_,_,hk',_⟩ := box_scales (hS t ht) he
  have hZ : 0 < Z := zero_lt_one.trans_le hz
  have hY : 0 < Y' := hZ.trans_le hy
  have hK : 0 < K := (Real.rpow_pos_of_pos (mul_pos hZ hY) _).trans_le hk'
  let R := (4*lengthConstant k)^(n-k+1)
  let F := normalizedLoss k δ κ K Z Y' B C
  have hF : 0 ≤ F := loss_nonneg k δ hκ hB hC hz hy hK
  have hR : 0 ≤ R := pow_nonneg (mul_nonneg (by norm_num)
    (zero_le_one.trans (lengthConstant_ge_one k))) _
  have hE : K*(Z*Y')^k = mTop q := div_mul_cancel₀ _ (pow_pos (mul_pos hZ hY) _).ne'
  let Cnt := triples hkn θ ((2:ℝ)^(i+1)) Z Y' (smallMinor hkn θ (mTop q))
  have hsum :
      (∑ t ∈ S with code hkn θ Y t = q, weight hkn θ B C κ δ (Y t.1) t) ≤
      (Cnt.card:ℝ)*(R*F / (Z*Y')^(n-k)) := by
    have h := Finset.sum_le_card_nsmul (S.filter (fun t => code hkn θ Y t = q))
      (fun t => weight hkn θ B C κ δ (Y t.1) t) (R*F / (Z*Y')^(n-k))
      (fun t ht => weight_le hk hδ hδ' hκ hB hC (hS t (mem_filter.mp ht).1) (mem_filter.mp ht).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (box_card hS q)) (by positivity))
  apply (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ ((2:ℝ)^(i*(n-2*k)))⁻¹)).trans_eq
  rw [normalizedTriples,hE]
  exact normalized_box_identity (n-2*k) (n-k) i hZ hY

private theorem basisFactor_nonneg (n k : ℕ) (hB : 1 ≤ B) (hC : B ≤ C) :
    0 ≤ basisFactor n k B C :=
  archConstant_nonneg _ _ (directionConstant_ge_one ..) hB (hB.trans hC)

theorem layer_factors (hkn : k ≤ n) (θ : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ B C : ℝ, 1 ≤ B → B ≤ C → ∀ (i : ℕ)
      (Y : Vec n → ℝ) (S : Finset (Record n)), (∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) →
      ((S.image (code hkn θ Y)).card:ℝ) * (basisFactor n k B C * boxConstant n k) ≤
        L * (1+Real.log (B*C))^4 := by
  obtain ⟨D,hD,hd⟩ := layer_count k (scaleUpper_ge_one k θ)
  obtain ⟨L,hL,hl⟩ := archConstant_bound (n-k) k _ (directionConstant_ge_one (n-k) k)
  have hp := boxConstant_pos n k
  refine ⟨D*L*boxConstant n k,by positivity,fun B C hB hC i Y S hS => ?_⟩
  have hBC := one_le_mul_of_one_le_of_one_le hB (hB.trans hC)
  have hlog := Real.log_nonneg hBC
  have hcard := (code_card hS).trans (hd _ hBC)
  have hb : basisFactor n k B C ≤ L*(1+Real.log (B*C)) := hl B C hB hC
  exact (mul_le_mul hcard (mul_le_mul_of_nonneg_right hb hp.le)
    (mul_nonneg (basisFactor_nonneg n k hB hC) hp.le) (by positivity)).trans_eq (by ring)

private theorem regroup_weight {hkn : k ≤ n} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hC : B ≤ C)
    (hS : ∀ t ∈ S, Valid hkn θ i B C (Y t.1) t) :
    basisFactor n k B C * (((2:ℝ)^(i*(n-2*k)))⁻¹ *
      ∑ t ∈ S, weight hkn θ B C κ δ (Y t.1) t) ≤
      ∑ q ∈ S.image (code hkn θ Y), basisFactor n k B C * boxConstant n k *
        (normalizedLoss k δ κ (kTop k B q) (zTop B q) (yTop k q) B C *
         normalizedTriples hkn θ ((2:ℝ)^(i+1)) (zTop B q) (yTop k q) (kTop k B q)) := by
  have hmap : ∀ t ∈ S, code hkn θ Y t ∈ S.image (code hkn θ Y) :=
    fun _ ht => mem_image_of_mem _ ht
  rw [← Finset.sum_fiberwise_of_maps_to hmap,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  exact (mul_le_mul_of_nonneg_left (box_weight_sum hk hδ hδ' hκ hB hC hS hq)
    (basisFactor_nonneg n k hB hC)).trans_eq (by ring)

private theorem normalized_shell {M G W F : ℝ} (hM : 0 < M)
    (hF : F ≤ G*M*W) {r : ℝ} (hr : 0 ≤ r) :
    r*F/M ≤ G*(r*W) := by
  apply (div_le_iff₀ hM).mpr
  exact (mul_le_mul_of_nonneg_left hF hr).trans_eq (by ring)

theorem shell_step (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    let hkn := (by omega : k ≤ n)
    let δ := scaleDelta n k
    let D := stepConstant n k θ
    ∃ L : ℝ, 0 < L ∧ ∀ B C κ : ℝ, 1 ≤ B → B ≤ C → 0 ≤ κ →
      scaleConstant n k θ * (B*C)^(1-2*δ) ≤ B*C →
      ∀ i : ℕ, (2:ℝ)^i ≤ vmax n k θ B C →
      ∀ t : ℝ, 0 < t → t ≤ ((2:ℝ)^(i*(n-2*k)))⁻¹ *
        (∑ v ∈ shell n i, ((fiber hkn θ B C (smallMinor hkn θ (κ*(B*C)^k)) v).card:ℝ)) /
          (B*C)^(n-k) →
      ∃ A' Z Y K : ℝ, 1 ≤ A' ∧ 1 ≤ Z ∧ Z ≤ Y ∧ Z ≤ B ∧
        Z*Y ≤ D*(B*C)^(1-2*δ) ∧ (Z*Y)^(-(k:ℝ)) ≤ K ∧ K ≤ D ∧
        t ≤ L*(1+Real.log (B*C))^4 * normalizedLoss k δ κ K Z Y B C *
          normalizedTriples hkn θ A' Z Y K := by
  intro hkn δ D
  obtain ⟨L,hL,hlayers⟩ := layer_factors hkn θ
  obtain ⟨hδ,hδ'⟩ := scaleDelta_bounds hk hn
  refine ⟨L,hL,fun B C κ hB hC hκ hsmall i hi t ht ht' => ?_⟩
  obtain ⟨Y,S,hS,hmass⟩ := shell_records hk hn hθ hB hC hκ hsmall hi
  let Q := S.image (code hkn θ Y)
  let W := basisFactor n k B C * boxConstant n k
  let f : Key → ℝ := fun q =>
    normalizedLoss k δ κ (kTop k B q) (zTop B q) (yTop k q) B C *
      normalizedTriples hkn θ ((2:ℝ)^(i+1)) (zTop B q) (yTop k q) (kTop k B q)
  have hW : 0 ≤ W := mul_nonneg (basisFactor_nonneg n k hB hC) (boxConstant_pos n k).le
  have hsumW : (∑ _q ∈ Q, W) ≤ L*(1+Real.log (B*C))^4 := by
    rw [sum_const,nsmul_eq_mul]
    exact hlayers B C hB hC i Y S hS
  have hBC : 0 < (B*C)^(n-k) :=
    pow_pos (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hB (hB.trans hC))) _
  have hsum : t ≤ ∑ q ∈ Q, W*f q := by
    apply (ht'.trans (normalized_shell hBC hmass (by positivity))).trans
    exact regroup_weight hk hδ (by linarith) hκ hB hC hS
  obtain ⟨q,hq,hval⟩ := finite_weighted_choice Q (fun _ => W) f ht (fun _ _ => hW) hsumW hsum
  obtain ⟨s,hs,he⟩ := mem_image.mp hq
  obtain ⟨hz,hy,hzb,hsmall',hK,hKD⟩ := box_scales (hS s hs) he
  refine ⟨(2:ℝ)^(i+1),zTop B q,yTop k q,kTop k B q,one_le_pow₀ (by norm_num),
    hz,hy,hzb,hsmall',hK,hKD,?_⟩
  rw [mul_assoc (L*(1+Real.log (B*C))^4)]
  exact hval

end
end MaynardArchDyadic

namespace MaynardArchStep

open Finset Filter MaynardKernelArch MaynardArchRecurrence MaynardArchScales
open MaynardReducedKernel MaynardReducedBasis MaynardDoubleKernel MaynardArchDoubleCount
open MaynardArchInduction
open MaynardArchDyadic
open scoped Classical

noncomputable section

variable {n k θ : ℕ} {A B C κ : ℝ}

def shellMass (hkn : k ≤ n) (θ : ℕ) (B C κ : ℝ) (i : ℕ) : ℝ :=
  ((2:ℝ)^(i*(n-2*k)))⁻¹ *
    (∑ v ∈ shell n i, ((fiber hkn θ B C (smallMinor hkn θ (κ*(B*C)^k)) v).card:ℝ)) /
      (B*C)^(n-k)

theorem vmax_ge_one (hn : 0 < n) (k θ : ℕ) (hB : 1 ≤ B) (hC : B ≤ C) :
    1 ≤ vmax n k θ B C := by
  have hQ : 1 ≤ covolumeFactor n θ := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n from hn)) (le_max_left ..))
  have hD : 1 ≤ shortestFactor n θ := one_le_mul_of_one_le_of_one_le (reductionConstant_ge_one n) hQ
  have hX := one_le_mul_of_one_le_of_one_le hB (hB.trans hC)
  exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hX)) (by positivity)

theorem vmax_index (hn : 0 < n) (k θ : ℕ) (hB : 1 ≤ B) (hC : B ≤ C)
    {i : ℕ} (hi : i ∈ range (Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1)) :
    (2:ℝ)^i ≤ vmax n k θ B C := by
  have h := Nat.floor_pos.mpr (vmax_ge_one hn k θ hB hC)
  have hu := Nat.pow_le_of_le_log h.ne' (Nat.le_of_lt_succ (mem_range.mp hi))
  exact_mod_cast (Nat.le_floor_iff (zero_le_one.trans (vmax_ge_one hn k θ hB hC))).mp hu

theorem vmax_count (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ) :
    ∃ V : ℝ, 0 < V ∧ ∀ B C : ℝ, 1 ≤ B → B ≤ C →
      ((Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1:ℕ):ℝ) ≤ V * (1+Real.log (B*C)) := by
  let q := (shortestFactor n θ)^(((n-2*k:ℕ):ℝ)⁻¹)
  let D := max 1 q
  have hD : 1 ≤ D := le_max_left ..
  obtain ⟨V,hV,hcount⟩ := single_count 1 hD
  refine ⟨V,hV,fun B C hB hC => ?_⟩
  have hX := one_le_mul_of_one_le_of_one_le hB (hB.trans hC)
  have hδ := (scaleDelta_bounds hk hn).1
  have hv : vmax n k θ B C ≤ D*(B*C)^1 := by
    rw [vmax_eq hk hn θ (zero_le_one.trans hB) (zero_le_one.trans (hB.trans hC)),pow_one]
    have hpow : (B*C)^(1-2*scaleDelta n k) ≤ B*C :=
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith : 1-2*scaleDelta n k ≤ 1)).trans_eq
        (Real.rpow_one _)
    exact mul_le_mul (le_max_right 1 q) hpow
      (Real.rpow_nonneg (zero_le_one.trans hX) _) (zero_le_one.trans hD)
  apply le_trans _ (hcount (B*C) hX)
  exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hv)) _)

theorem normalized_dyadic_count (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : B ≤ C) (κ : ℝ) :
    normalizedTriples hkn θ A B C κ ≤
      ∑ i ∈ range (Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1),
        sideConstant (n-2*k)^(n-2*k) * shellMass hkn θ B C κ i := by
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := hB0.trans_le hC
  have h := dyadic_count hkn hkn' θ hA0.le B C (smallMinor hkn θ (κ*(B*C)^k))
  rw [normalizedTriples]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ A^(n-2*k)*(B*C)^(n-k))).trans_eq
  unfold shellMass
  rw [← Finset.mul_sum,← Finset.sum_div]
  field_simp

theorem exists_shell (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C →
      0 < normalizedTriples (by omega : k ≤ n) θ A B C κ →
      ∃ i : ℕ, (2:ℝ)^i ≤ vmax n k θ B C ∧
        0 < shellMass (by omega : k ≤ n) θ B C κ i ∧
        normalizedTriples (by omega : k ≤ n) θ A B C κ ≤
          Q * (1+Real.log (B*C)) * shellMass (by omega : k ≤ n) θ B C κ i := by
  obtain ⟨V,hV,hcount⟩ := vmax_count hk hn θ
  let hkn : k ≤ n := by omega
  let M := sideConstant (n-2*k)^(n-2*k)
  have hM : 0 < M := pow_pos (sideConstant_pos _) _
  refine ⟨M*V,mul_pos hM hV, fun A B C κ hA hB hC hF => ?_⟩
  let S := range (Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1)
  have hsum : ∑ _i ∈ S, M ≤ M*V*(1+Real.log (B*C)) := by
    rw [sum_const,nsmul_eq_mul,show S = range _ from rfl,card_range,mul_comm _ M,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcount B C hB hC) hM.le
  obtain ⟨i,hi,h⟩ := finite_weighted_choice S (fun _ => M) (shellMass hkn θ B C κ)
    hF (fun _ _ => hM.le) hsum (normalized_dyadic_count hkn (by omega) θ hA hB hC κ)
  have hL := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB (hB.trans hC))
  exact ⟨i,vmax_index (by omega) k θ hB hC hi,
    pos_of_mul_pos_right (hF.trans_le h) (by positivity),h⟩

theorem recurses_of_shell (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ) (D : ℝ)
    (hshell :
      ∃ L : ℝ, 0<L ∧ ∀ B C κ : ℝ, 1 ≤ B → B ≤ C → 0 ≤ κ →
        scaleConstant n k θ*(B*C)^(1-2*scaleDelta n k) ≤ B*C →
        ∀ i : ℕ, (2:ℝ)^i ≤ vmax n k θ B C → 0 < shellMass (by omega : k ≤ n) θ B C κ i →
        ∃ A' Z Y K : ℝ, 1 ≤ A' ∧ 1 ≤ Z ∧ Z ≤ Y ∧ Z ≤ B ∧
          Z*Y ≤ D*(B*C)^(1-2*scaleDelta n k) ∧ (Z*Y)^(-(k:ℝ)) ≤ K ∧ K ≤ D ∧
          shellMass (by omega : k ≤ n) θ B C κ i ≤
            L*(1+Real.log (B*C))^4 * normalizedLoss k (scaleDelta n k) κ K Z Y B C *
              normalizedTriples (by omega : k ≤ n) θ A' Z Y K) :
    ∃ L : ℝ, 0 < L ∧ Recurses (normalizedTriples (by omega : k ≤ n) θ) k (scaleDelta n k) D L 5 := by
  obtain ⟨Q,hQ,hchoose⟩ := exists_shell hk hn θ
  obtain ⟨L,hL,hstep⟩ := hshell
  obtain ⟨T,hT⟩ := eventually_atTop.mp (scale_eventually_lt hk hn (scaleConstant n k θ))
  refine ⟨Q*L,mul_pos hQ hL,T,?_⟩
  intro A B C κ hA hB hC hκ hBC hF ε hε
  obtain ⟨i,hi,ht,hbound⟩ := hchoose A B C κ hA hB hC hF
  obtain ⟨A',Z,Y,K,hA',hZ,hY,hZB,hZY,hK,hKD,hnext⟩ :=
    hstep B C κ hB hC hκ (hT _ hBC).le i hi ht
  refine ⟨A',Z,Y,K,hA',hZ,hY,hZB,hZY,hK,hKD,?_⟩
  have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB (hB.trans hC))
  apply hbound.trans
  apply (mul_le_mul_of_nonneg_left hnext (by positivity : 0 ≤ Q*(1+Real.log (B*C)))).trans
  apply le_add_of_le_of_nonneg _ hε.le
  exact le_of_eq (by ring)

theorem arch_recurses (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ L : ℝ, 0 < L ∧ Recurses (normalizedTriples (by omega : k ≤ n) θ)
      k (scaleDelta n k) (stepConstant n k θ) L 5 := by
  obtain ⟨L,hL,hstep⟩ := shell_step hk hn hθ
  apply recurses_of_shell hk hn θ
  exact ⟨L,hL,fun B C κ hB hC hκ hsmall i hi ht =>
    hstep B C κ hB hC hκ hsmall i hi _ ht le_rfl⟩

theorem main_sum (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C₀ G : ℝ, 0 < C₀ ∧ 0 < G ∧ ∀ A B C κ : ℝ, 1 ≤ A → 1 ≤ B → B ≤ C → 0 ≤ κ →
      let hkn := (by omega : k ≤ n)
      ((triples hkn θ A B C (smallMinor hkn θ (κ*(B*C)^k))).card:ℝ) ≤
        C₀ * saving k (scaleDelta n k) κ B C * growth G (B*C) * (A^(n-2*k) * (B*C)^(n-k)) := by
  obtain ⟨hδ,hδ'⟩ := scaleDelta_bounds hk hn
  obtain ⟨L,hL,hstep⟩ := arch_recurses hk hn hθ
  exact main_sum_of_step (by omega) (by omega) θ hk hδ hδ'
    (stepConstant_ge_one n k θ) hL 5 hstep

theorem growth_subpower {G ε : ℝ} (hG : 0 < G) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, growth G x ≤ x^ε := by
  have h := (Real.isLittleO_pow_log_id_atTop (n:=2)).bound (div_pos hε hG)
  filter_upwards [Real.tendsto_log_atTop.eventually h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with x hx hl hx0
  change ‖Real.log (Real.log x)^2‖ ≤ ε/G * ‖Real.log x‖ at hx
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (zero_le_one.trans hl)] at hx
  rw [growth,loglog,max_eq_right hl,Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left hx hG.le).trans_eq (by field_simp)

theorem saving_square_power {δ G a : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hG : 0 < G) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ B : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ B^(-a) →
      saving k δ κ B B * growth G (B*B) ≤ 2 * B^(-b) := by
  let b := min (a * (δ/k) / 2) δ
  have hp : 0 < δ/(k:ℝ) := div_pos hδ (by positivity)
  have hb : 0 < b := lt_min (half_pos (mul_pos ha hp)) hδ
  have hsmall : 2*b ≤ a * (δ/k) := by linarith only [show b ≤ a * (δ/k)/2 from min_le_left ..]
  have hδ' : b ≤ δ := min_le_right ..
  have ht : Tendsto (fun B : ℝ => B*B) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_id
  refine ⟨b,hb,?_⟩
  filter_upwards [ht.eventually (growth_subpower hG (half_pos hb)),eventually_ge_atTop (1:ℝ)]
    with B hg hB
  intro κ hκ hκ'
  have hB0 := zero_lt_one.trans_le hB
  have hg' : growth G (B*B) ≤ B^b := by
    apply hg.trans_eq
    change (B*B)^(b/2) = B^b
    rw [←sq,←Real.rpow_natCast_mul hB0.le]
    congr 1
    push_cast
    ring
  have h₁ : κ^(δ/(k:ℝ)) ≤ B^(-2*b) := by
    apply (Real.rpow_le_rpow hκ hκ' hp.le).trans
    rw [←Real.rpow_mul hB0.le]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hsmall])
  have h₂ : (B*B)^(1/2-δ)/B ≤ B^(-2*b) := by
    have he : (B*B)^(1/2-δ)/B = B^((-2)*δ) := by
      rw [← sq,←Real.rpow_natCast_mul hB0.le]
      rw [div_eq_iff hB0.ne',←Real.rpow_add_one hB0.ne']
      congr 1
      push_cast
      ring
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hsave : saving k δ κ B B ≤ 2*B^(-2*b) :=
    (add_le_add h₁ ((min_le_right ..).trans h₂)).trans_eq (two_mul _).symm
  apply (mul_le_mul hsave hg' (Real.exp_pos _).le (by positivity)).trans_eq
  rw [mul_assoc,←Real.rpow_add hB0]
  congr 2
  ring

theorem growth_for_square {b G r : ℝ} (hG : 0 < G) (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, ∀ B : ℝ, 1 ≤ B → B ≤ X^b →
      growth G (B*B) ≤ Real.exp ((Real.log X)^r) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 hr).bound (by positivity : (0:ℝ) < 1/(4*G))
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop (2*b),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with X h hx hl hx0
  intro B hB hBX
  have hB0 := zero_lt_one.trans_le hB
  have hl0 := zero_lt_one.trans_le hl
  have hlogB := Real.log_le_log hB0 hBX
  rw [Real.log_rpow hx0] at hlogB
  have hu : max 1 (Real.log (B*B)) ≤ (Real.log X)^2 := by
    rw [Real.log_mul hB0.ne' hB0.ne']
    apply max_le (one_le_pow₀ hl)
    linarith only [hlogB,mul_le_mul_of_nonneg_right hx hl0.le]
  have hh : loglog (B*B) ≤ 2*Real.log (Real.log X) := by
    have hh' := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hu
    rw [Real.log_pow,Nat.cast_ofNat] at hh'
    exact hh'
  change ‖(Real.log (Real.log X))^(2:ℝ)‖ ≤ 1/(4*G) * ‖(Real.log X)^r‖ at h
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (Real.rpow_nonneg hl0.le r)] at h
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ G * (2*Real.log (Real.log X))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (loglog_nonneg _) hh _) hG.le
    _ = (4*G) * Real.log (Real.log X)^2 := by ring
    _ ≤ (4*G) * (1/(4*G)*(Real.log X)^r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

private theorem square_size_decay {a δ s : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hs : s < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ B ε : ℝ, X^a ≤ B → Real.exp (-(Real.log X)^s) ≤ ε →
      B^(-2*δ) ≤ ε^8 := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (8/(2*a*δ)),eventually_gt_atTop (1:ℝ)] with X h hX
  intro B ε hB hε
  have hX0 := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  change 8/(2*a*δ) ≤ (Real.log X)^(1-s) at h
  have hpow : 8*(Real.log X)^s ≤ 2*a*δ*Real.log X := by
    have h' := (div_le_iff₀ (by positivity : 0 < 2*a*δ)).mp h
    apply (mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hlog.le s)).trans_eq
    rw [mul_comm _ (2*a*δ),mul_assoc,←Real.rpow_add hlog,sub_add_cancel,Real.rpow_one]
  apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX0 a) hB (by linarith : -2*δ ≤ 0)).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hε 8)
  rw [← Real.rpow_mul hX0.le,Real.rpow_def_of_pos hX0,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [hpow]

theorem saving_square_epsilon {δ G a b r s : ℝ} (hk : 0 < k)
    (hδ : 0 < δ) (hG : 0 < G) (ha : 0 < a) (hr : 0 < r) (hs : s < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ B ε κ : ℝ, X^a ≤ B → B ≤ X^b →
      Real.exp (-(Real.log X)^s) ≤ ε → ε ≤ Real.exp (-(Real.log X)^r) →
      0 ≤ κ → κ ≤ ε^(8*(k:ℝ)/δ) →
      saving k δ κ B B * growth G (B*B) ≤ 2*ε^7 := by
  filter_upwards [growth_for_square (b:=b) hG hr, square_size_decay hδ ha hs,
    eventually_ge_atTop (1:ℝ)] with X hg hd hX
  intro B ε κ hlo hhi he he' hκ hκ'
  have hB := (Real.one_le_rpow hX ha.le).trans hlo
  have hB0 := zero_lt_one.trans_le hB
  have he0 := (Real.exp_pos _).trans_le he
  have hk0 : (0:ℝ) < k := by positivity
  have heinv : growth G (B*B) ≤ ε⁻¹ := by
    apply (hg B hB hhi).trans
    rw [Real.exp_neg] at he'
    simpa only [inv_inv] using inv_anti₀ he0 he'
  have h₁ : κ^(δ/(k:ℝ)) ≤ ε^8 := by
    apply (Real.rpow_le_rpow hκ hκ' (div_pos hδ hk0).le).trans_eq
    rw [←Real.rpow_mul he0.le,show 8*(k:ℝ)/δ*(δ/k) = ((8:ℕ):ℝ) by push_cast; field_simp,
      Real.rpow_natCast]
  have h₂ : (B*B)^(1/2-δ)/B ≤ ε^8 := by
    apply le_trans _ (hd B ε hlo he)
    rw [←sq,←Real.rpow_natCast_mul hB0.le,div_le_iff₀ hB0,←Real.rpow_add_one hB0.ne']
    apply le_of_eq
    congr 1
    push_cast
    ring
  have hsave : saving k δ κ B B ≤ 2*ε^8 :=
    (add_le_add h₁ ((min_le_right ..).trans h₂)).trans_eq (two_mul _).symm
  exact (mul_le_mul hsave heinv (Real.exp_pos _).le (by positivity)).trans_eq (by field_simp)

theorem main_sum_power (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {a : ℝ} (ha : 0 < a) :
    ∃ C₀ b : ℝ, 0 < C₀ ∧ 0 < b ∧ ∀ᶠ B : ℝ in atTop, ∀ A κ : ℝ,
      1 ≤ A → 0 ≤ κ → κ ≤ B^(-a) →
      let hkn := (by omega : k ≤ n)
      ((triples hkn θ A B B (smallMinor hkn θ (κ*(B*B)^k))).card:ℝ) ≤
        C₀ * B^(-b) * (A^(n-2*k) * (B*B)^(n-k)) := by
  obtain ⟨C,G,hC,hG,h⟩ := main_sum hk hn hθ
  obtain ⟨b,hb,hs⟩ := saving_square_power hk (scaleDelta_bounds hk hn).1 hG ha
  refine ⟨C*2,b,by positivity,hb,?_⟩
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with B hsave hB
  intro A κ hA hκ hκ' hkn
  apply (h A B B κ hA hB le_rfl hκ).trans
  rw [mul_assoc C _ (growth G (B*B)), mul_assoc C 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsave κ hκ hκ') hC.le) (by positivity)

theorem main_sum_epsilon (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {a b r s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : s < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A B ε κ : ℝ,
      1 ≤ A → X^a ≤ B → B ≤ X^b →
      Real.exp (-(Real.log X)^s) ≤ ε → ε ≤ Real.exp (-(Real.log X)^r) →
      0 ≤ κ → κ ≤ ε^(8*(k:ℝ)/scaleDelta n k) →
      let hkn := (by omega : k ≤ n)
      ((triples hkn θ A B B (smallMinor hkn θ (κ*(B*B)^k))).card:ℝ) ≤
        C₀ * ε^7 * (A^(n-2*k) * (B*B)^(n-k)) := by
  obtain ⟨C,G,hC,hG,h⟩ := main_sum hk hn hθ
  have hsmall := saving_square_epsilon (b:=b) hk (scaleDelta_bounds hk hn).1 hG ha hr hs
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ)] with X hsave hX
  intro A B ε κ hA hlo hhi he he' hκ hκ' hkn
  have hB := (Real.one_le_rpow hX ha.le).trans hlo
  apply (h A B B κ hA hB le_rfl hκ).trans
  rw [mul_assoc C _ (growth G (B*B)), mul_assoc C 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsave B ε κ hlo hhi he he' hκ hκ') hC.le) (by positivity)

end
end MaynardArchStep
