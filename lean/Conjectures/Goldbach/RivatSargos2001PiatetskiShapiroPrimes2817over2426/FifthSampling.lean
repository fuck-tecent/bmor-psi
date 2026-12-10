import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertMaximalWindow
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.AveragedWeyl
import Mathlib.Analysis.MeanInequalities

/-! Sampling even quartic Weyl sums at the derivative pairs of a fifth-order phase. -/

namespace RivatSargos2001

open Finset
noncomputable section

/-- A sampling estimate using the second moment of the number of samples in each box.
The sixth moment on the right is taken once per box, even with repeated sample locations. -/
theorem sixth_sampling_energy {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (Q : Finset β) (box : ι → β) (hbox : ∀ m ∈ S, box m ∈ Q)
    (b : β → ℝ) (hb : ∀ q ∈ Q, 0 ≤ b q) :
    (∑ m ∈ S, b (box m))^6 ≤ (S.card:ℝ)^4 *
      (∑ q ∈ Q, ((S.filter (fun m => box m = q)).card:ℝ)^2) * ∑ q ∈ Q, b q^6 := by
  classical
  let c := fun q => ((S.filter (fun m => box m = q)).card:ℝ)
  have hp := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (p := (3:ℝ)) (by norm_num)
    (fun m hm => hb _ (hbox m hm))
  norm_num only [show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat] at hp
  have regroup : (∑ m ∈ S, b (box m)^3) = ∑ q ∈ Q, c q * b q^3 := by
    rw [← sum_fiberwise_of_maps_to hbox (fun m => b (box m)^3)]
    apply sum_congr rfl
    intro q _
    rw [← nsmul_eq_mul]
    apply Finset.sum_eq_card_nsmul
    intro m hm
    rw [(mem_filter.mp hm).2]
  rw [regroup] at hp
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Q c (fun q => b q^3)
  simp only [← pow_mul,show 3*2=6 by decide] at hc
  have hpos : 0 ≤ ∑ m ∈ S, b (box m) := sum_nonneg fun m hm => hb _ (hbox m hm)
  calc
    _ = ((∑ m ∈ S, b (box m))^3)^2 := by ring
    _ ≤ ((S.card:ℝ)^2 * ∑ q ∈ Q, c q * b q^3)^2 := by gcongr
    _ = (S.card:ℝ)^4 * (∑ q ∈ Q, c q*b q^3)^2 := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- A sum of squares of box populations is exactly the count of ordered colliding pairs. -/
theorem sampling_collision_count {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (Q : Finset β) (box : ι → β) (hbox : ∀ m ∈ S, box m ∈ Q) :
    ∑ q ∈ Q, ((S.filter (fun m => box m = q)).card)^2 =
      ((S ×ˢ S).filter (fun p => box p.1 = box p.2)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => box p.1 = box p.2)
  have hm (p : ι × ι) (hp : p ∈ P) : box p.1 ∈ Q :=
    hbox _ (Finset.mem_product.mp (mem_filter.mp hp).1).1
  calc
    _ = ∑ q ∈ Q, (P.filter (fun p => box p.1 = q)).card := by
      apply sum_congr rfl
      intro q _
      let F := S.filter (fun m => box m = q)
      have hF : P.filter (fun p => box p.1 = q) = F ×ˢ F := by
        ext ⟨i,j⟩
        simp only [P,F,mem_product,mem_filter]
        aesop
      rw [hF,card_product,pow_two]
    _ = _ := Finset.card_eq_sum_card_fiberwise hm |>.symm

/-- In a common quartic coefficient box, the positive separation of the sampling
arguments is at most 12 times the box width divided by the fifth derivative scale. -/
theorem quartic_box_separation {D : ℝ → ℝ} {x y lam step : ℝ}
    (hxy : x < y) (hlam : 0 < lam) (hstep : 0 < step)
    (hD : ∀ t ∈ Set.Icc x y, ∃ u, HasDerivAt D u t ∧ lam ≤ u)
    (hbox : ⌊D x / (12*step)⌋ = ⌊D y / (12*step)⌋) :
    y-x ≤ 12*step/lam := by
  have hD' (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt D (deriv D t) t := by
    obtain ⟨u,hu,_⟩ := hD t ht
    simpa [hu.deriv] using hu
  have hcont : ContinuousOn D (Set.Icc x y) := fun t ht => (hD' t ht).continuousAt.continuousWithinAt
  obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope D hxy hcont
    (fun t ht => (hD' t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨u,hu,hlu⟩ := hD c ⟨hc.1.le,hc.2.le⟩
  rw [hu.deriv] at heq
  have hlow : lam*(y-x) ≤ D y-D x := (le_div_iff₀ (sub_pos.mpr hxy)).mp (heq ▸ hlu)
  have h1 := Int.floor_le (D x/(12*step))
  have h2 := Int.lt_floor_add_one (D y/(12*step))
  rw [← hbox] at h2
  have hupp : D y/(12*step) < D x/(12*step)+1 := by linarith only [h1,h2]
  have h12 : 0 < 12*step := by positivity
  have hdiff : (D y-D x)/(12*step) < 1 := by rw [sub_div]; linarith only [hupp]
  exact (le_div_iff₀ hlam).mpr (by linarith only [hlow,(div_lt_iff₀ h12).mp hdiff])

/-- The second derivative of the difference of quadratic coefficients is on the
scale of the separation times the fifth derivative. -/
theorem quadratic_difference_curvature {D E : ℝ → ℝ} {x h lam A : ℝ}
    (hh : 0 < h)
    (hD : ∀ t ∈ Set.Icc x (x+h), HasDerivAt D (E t) t)
    (hE : ∀ t ∈ Set.Icc x (x+h), E t ∈ Set.Icc lam (A*lam)) :
    D (x+h)-D x ∈ Set.Icc (h*lam) (h*(A*lam)) := by
  have hxy : x < x+h := by linarith
  obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope D hxy
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hD c ⟨hc.1.le,hc.2.le⟩).deriv,add_sub_cancel_left] at heq
  have he := hE c ⟨hc.1.le,hc.2.le⟩
  rw [heq] at he
  constructor
  · linarith only [(le_div_iff₀ hh).mp he.1]
  · linarith only [(div_le_iff₀ hh).mp he.2]

/-- Sum the four terms of the sharp second-derivative lattice-point estimate over
the possible positive separations of the sampling points. -/
theorem sum_quadratic_strip_counts (J : ℕ) (hJ : 1 ≤ J) {M lam δ C : ℝ}
    (hM : 0 ≤ M) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (R : ℤ → ℝ) (hR : ∀ h ∈ Ico (1:ℤ) J,
      R h ≤ C*(M*((h:ℝ)*lam)^(1/3:ℝ)+M*δ+Real.sqrt (δ/((h:ℝ)*lam))+1)) :
    ∑ h ∈ Ico (1:ℤ) J, R h ≤
      C*((J:ℝ)*(M*((J:ℝ)*lam)^(1/3:ℝ)+M*δ+1)+
        2*Real.sqrt J*Real.sqrt (δ/lam)) := by
  let W := M*((J:ℝ)*lam)^(1/3:ℝ)+M*δ+1
  let D := Ico (1:ℤ) J
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hp (h : ℤ) (hh : h ∈ D) :
      R h ≤ C*(W+Real.sqrt (δ/lam)*shiftInvRoot h) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hh
    have hh0 : 0 ≤ (h:ℝ) := by exact_mod_cast (show (0:ℤ) ≤ h by omega)
    have hupper : (h:ℝ) ≤ J := by exact_mod_cast h2.le
    have hr := Real.rpow_le_rpow (mul_nonneg hh0 hlam.le)
      (mul_le_mul_of_nonneg_right hupper hlam.le) (show 0 ≤ (1/3:ℝ) by norm_num)
    have hfactor : Real.sqrt (δ/((h:ℝ)*lam)) =
        Real.sqrt (δ/lam)*shiftInvRoot h := by
      rw [show δ/((h:ℝ)*lam) = (δ/lam)/(h:ℝ) by ring,
        Real.sqrt_div (div_nonneg hδ hlam.le)]
      unfold shiftInvRoot
      ring
    apply (hR h hh).trans
    apply mul_le_mul_of_nonneg_left _ hC
    dsimp only [W]
    rw [hfactor]
    linarith only [mul_le_mul_of_nonneg_left hr hM]
  have hcard : (D.card:ℝ) ≤ J := by
    dsimp [D]
    rw [Int.card_Ico]
    exact_mod_cast (show ((J:ℤ)-1).toNat ≤ J by omega)
  have hmean := shiftMean_invRoot J hJ
  change (∑ h ∈ D, shiftInvRoot h)/(J:ℝ) ≤ _ at hmean
  have hinv : ∑ h ∈ D, shiftInvRoot h ≤ 2*Real.sqrt J := by
    apply ((div_le_iff₀ hJr).mp hmean).trans_eq
    have hJs : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJr
    field_simp
    nlinarith only [Real.sq_sqrt hJr.le]
  change ∑ h ∈ D, R h ≤ C*((J:ℝ)*W+2*Real.sqrt J*Real.sqrt (δ/lam))
  apply (sum_le_sum hp).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [mul_le_mul_of_nonneg_right hcard hW,
    mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg (δ/lam))]

/-- At the Sargos scale, the sum of the off-diagonal upper bounds is of order
the number of sample points. Here the long block has length T^7, the short
quartic sum has length T^3, and the fifth derivative has size T^(-16). -/
theorem critical_strip_sum (k : ℕ) (hk : 1 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (R : ℤ → ℝ) (hR : ∀ h ∈ Ico (1:ℤ) (k^4:ℕ),
     R h ≤ C*((k:ℝ)^7*((h:ℝ)*(1/(k:ℝ)^16))^(1/3:ℝ)+(k:ℝ)^7*(1/(k:ℝ)^6)+
        Real.sqrt ((1/(k:ℝ)^6)/((h:ℝ)*(1/(k:ℝ)^16)))+1)) :
    ∑ h ∈ Ico (1:ℤ) (k^4:ℕ), R h ≤ 5*C*(k:ℝ)^7 := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have h := sum_quadratic_strip_counts (k^4) (Nat.one_le_pow _ _ hk)
    (M := (k:ℝ)^7) (lam := 1/(k:ℝ)^16) (δ := 1/(k:ℝ)^6)
    (by positivity) (by positivity) (by positivity) hC R hR
  push_cast at h
  have hrad : ((k:ℝ)^4*(1/(k:ℝ)^16))^(1/3:ℝ) = 1/(k:ℝ)^4 := by
    rw [show (k:ℝ)^4*(1/(k:ℝ)^16) = (1/(k:ℝ)^4)^3 by field_simp,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hs1 : Real.sqrt ((k:ℝ)^4) = (k:ℝ)^2 := by
    rw [show (k:ℝ)^4 = ((k:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs2 : Real.sqrt ((1/(k:ℝ)^6)/(1/(k:ℝ)^16)) = (k:ℝ)^5 := by
    rw [show (1/(k:ℝ)^6)/(1/(k:ℝ)^16) = ((k:ℝ)^5)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  rw [hrad,hs1,hs2] at h
  apply h.trans
  have heq : (k:ℝ)^4*((k:ℝ)^7*(1/(k:ℝ)^4)+(k:ℝ)^7*(1/(k:ℝ)^6)+1)+
      2*(k:ℝ)^2*(k:ℝ)^5 = 3*(k:ℝ)^7+(k:ℝ)^5+(k:ℝ)^4 := by field_simp; ring
  rw [heq,show 5*C*(k:ℝ)^7=C*(5*(k:ℝ)^7) by ring]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [pow_le_pow_right₀ hk1 (show 5 ≤ 7 by decide),
    pow_le_pow_right₀ hk1 (show 4 ≤ 7 by decide)]

/-- Split an exponential sum by blocks, square each block sum without conjugation,
and regroup pairs by centre. Applying Hölder to these genuine pair sums gives a
twelfth-power bound involving just the box collision count and box sixth moment.
A centre can be the integer sum of the two indices, allowing half-integral midpoints. -/
theorem symmetric_sampling_bound {ι β κ ν : Type*} [DecidableEq β] [DecidableEq κ]
    [DecidableEq ν] (S : Finset ι) (J : Finset β) (block : ι → β)
    (hj : ∀ n ∈ S, block n ∈ J) (cent : ι × ι → κ) (centres : β → Finset κ)
    (hc : ∀ j ∈ J, ∀ a ∈ S, ∀ b ∈ S, block a = j → block b = j → cent (a,b) ∈ centres j)
    (Q : Finset ν) (box : ((_ : β) × κ) → ν)
    (hbox : ∀ r ∈ J.sigma centres, box r ∈ Q)
    (z : ι → ℂ) (B : ν → ℝ) (hB : ∀ q ∈ Q, 0 ≤ B q)
    (hrow : ∀ j ∈ J, ∀ r ∈ centres j, let F := S.filter (fun i => block i = j)
      ‖∑ p ∈ (F ×ˢ F).filter (fun p => cent p = r), z p.1 * z p.2‖ ≤ B (box ⟨j,r⟩)) :
    ‖∑ n ∈ S, z n‖^12 ≤ (J.card:ℝ)^6 * ((J.sigma centres).card:ℝ)^4 *
      (∑ q ∈ Q, (((J.sigma centres).filter (fun r => box r = q)).card:ℝ)^2) *
      ∑ q ∈ Q, B q^6 := by
  classical
  let F := fun j => S.filter (fun n => block n = j)
  let v := fun j => ∑ n ∈ F j, z n
  have hrow' (j : β) (hj' : j ∈ J) : ‖v j‖^2 ≤ ∑ r ∈ centres j, B (box ⟨j,r⟩) := by
    have hmap (p : ι × ι) (hp : p ∈ F j ×ˢ F j) : cent p ∈ centres j := by
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨ha',hai⟩ := mem_filter.mp ha
      obtain ⟨hb',hbi⟩ := mem_filter.mp hb
      exact hc j hj' _ ha' _ hb' hai hbi
    have hz : (v j)^2 = ∑ p ∈ F j ×ˢ F j, z p.1*z p.2 := by
      simp only [v,pow_two,sum_product,sum_mul_sum]
    rw [← norm_pow,hz,← sum_fiberwise_of_maps_to hmap (fun p : ι × ι => z p.1*z p.2)]
    exact (norm_sum_le _ _).trans (sum_le_sum (hrow j hj'))
  have hfirst : ‖∑ n ∈ S, z n‖^2 ≤ (J.card:ℝ)*∑ r ∈ J.sigma centres, B (box r) := by
    have hbase : (∑ n ∈ S, z n) = ∑ j ∈ J, v j := (sum_fiberwise_of_maps_to hj z).symm
    rw [hbase,sum_sigma]
    calc
      _ ≤ (∑ j ∈ J, ‖v j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J v) 2
      _ ≤ (J.card:ℝ)*∑ j ∈ J, ‖v j‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hrow') (Nat.cast_nonneg _)
  have h := sixth_sampling_energy (J.sigma centres) Q box hbox B hB
  calc
    _ = (‖∑ n ∈ S, z n‖^2)^6 := by ring
    _ ≤ ((J.card:ℝ)*∑ r ∈ J.sigma centres, B (box r))^6 := by gcongr
    _ = (J.card:ℝ)^6 * (∑ r ∈ J.sigma centres, B (box r))^6 := mul_pow _ _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0 ≤ (J.card:ℝ)^6 by positivity)

/-- Balance the twelfth moment at the critical block length. The exponent 7/192
comes from one twelfth of the long length exponent 7/16. -/
theorem symmetric_sampling_critical {M H S J R E B C₁ C₂ C₃ C₄ : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hS : 0 ≤ S) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (h1 : J ≤ C₁*M/H) (h2 : R ≤ C₂*M)
    (h3 : E ≤ C₃*M) (h4 : B ≤ C₄*H^6) (hs : S^12 ≤ J^6*R^4*E*B)
    {lam : ℝ} (hl : 0 < lam) (hscale : M = lam^(-(7/16:ℝ))) :
    S ≤ (C₁^6*C₂^4*C₃*C₄)^(1/12:ℝ) * M * lam^(7/192:ℝ) := by
  have hprod : J^6*R^4*E*B ≤ (C₁*M/H)^6*(C₂*M)^4*(C₃*M)*(C₄*H^6) := by
    have h3n := hE.trans h3
    gcongr
  have hmain : S^12 ≤ (C₁^6*C₂^4*C₃*C₄)*M^11 := by
    apply (hs.trans hprod).trans_eq
    field_simp
  have hC : 0 ≤ C₁^6*C₂^4*C₃*C₄ := by
    have h3' : 0 ≤ C₃ := nonneg_of_mul_nonneg_left (hE.trans h3) hM
    have h4' : 0 ≤ C₄ := nonneg_of_mul_nonneg_left (hB.trans h4) (by positivity : 0 < H^6)
    positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg hS 12) hmain (show 0 ≤ (1/12:ℝ) by norm_num)
  rw [Real.mul_rpow hC (pow_nonneg hM.le 11), ← Real.rpow_natCast_mul hS,
    ← Real.rpow_natCast_mul hM.le] at hroot
  norm_num at hroot
  have hm : M^(11/12:ℝ) = M*lam^(7/192:ℝ) := by
    rw [hscale,← Real.rpow_mul hl.le,← Real.rpow_add hl]
    norm_num
  calc
    _ ≤ _ := hroot
    _ = _ := by rw [hm]; ring

/-- A boxwise bound valid throughout each coefficient rectangle converts its
continuous sixth moment into the discrete box moment. At widths H⁻² and H⁻⁴
the reciprocal box measure is H⁶. -/
theorem sixth_moment_from_cells {X β : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Q : Finset β) (cell : β → Set X)
    (hcell : ∀ q ∈ Q, MeasurableSet (cell q))
    (hdis : Set.Pairwise (↑Q) (fun p q => Disjoint (cell p) (cell q)))
    {U : ℝ} (hU : 0 < U) (hμ : ∀ q ∈ Q, μ (cell q) ≠ ⊤)
    (hsize : ∀ q ∈ Q, 1/U ≤ μ.real (cell q)) (B : β → ℝ) (G : X → ℝ)
    (hint : ∀ q ∈ Q, MeasureTheory.IntegrableOn G (cell q) μ)
    (hG : ∀ q ∈ Q, ∀ x ∈ cell q, B q^6 ≤ G x) :
    ∑ q ∈ Q, B q^6 ≤ U * ∫ x in ⋃ q ∈ Q, cell q, G x ∂μ := by
  rw [MeasureTheory.integral_biUnion_finset Q hcell hdis hint,mul_sum]
  apply sum_le_sum
  intro q hq
  have hm := MeasureTheory.setIntegral_ge_of_const_le_real (hcell q hq) (hμ q hq)
    (hG q hq) (hint q hq)
  have hcount : 1 ≤ U*μ.real (cell q) := by
    linarith only [(div_le_iff₀ hU).mp (hsize q hq)]
  have hh := mul_le_mul_of_nonneg_left hm hU.le
  have hc := mul_le_mul_of_nonneg_left hcount (show 0 ≤ B q^6 by positivity)
  linarith only [hh,hc]

open MeasureTheory in
/-- Integrating the bound for sums up to a varying endpoint on each coefficient cell applies the fixed
Robert–Sargos sixth moment directly. The ambient coefficient coordinates are
ordered (quartic, quadratic), as in `rsMaxSixth`. -/
theorem sargos_sampled_sixth {β : Type*}
    (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (K : ℕ) {L : ℝ} (hL : 0 < L) (t : ℝ)
    (Q : Finset β) (cell : β → Set (ℝ × ℝ))
    (hc : ∀ q ∈ Q, MeasurableSet (cell q))
    (hd : Set.Pairwise (↑Q) (fun p q => Disjoint (cell p) (cell q)))
    (hsub : ∀ q ∈ Q, cell q ⊆ (Set.Ioc t (t+2*L)) ×ˢ (Set.Ioc 0 1))
    {U : ℝ} (hU : 0 < U) (hsize : ∀ q ∈ Q, 1/U ≤ volume.real (cell q))
    (B : β → ℝ) (hB : ∀ q ∈ Q, ∀ p ∈ cell q, B q^6 ≤ rsMaxSixth S a K p) :
    ∑ q ∈ Q, B q^6 ≤ U*(8*(K:ℝ)^6*∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) := by
  let G := rsMaxSixth S a K
  let W := (Set.Ioc t (t+2*L)) ×ˢ (Set.Ioc (0:ℝ) 1)
  let V := (Set.Icc t (t+2*L)) ×ˢ (Set.Icc (0:ℝ) 1)
  have hWV : W ⊆ V := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hV : IsCompact V := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn G W volume :=
    ((rs_max_sixth_continuous S a K).continuousOn.integrableOn_compact hV).mono_set hWV
  have hfin : volume W < ⊤ := lt_of_le_of_lt (measure_mono hWV) hV.measure_lt_top
  have hnon (p : ℝ × ℝ) : 0 ≤ G p := by
    unfold G rsMaxSixth
    apply (show 0 ≤ ‖rsPrefix S (rsWave a p) 0‖^6 by positivity).trans
    exact Finset.le_sup' (fun q => ‖rsPrefix S (rsWave a p) q‖^6) (mem_range.mpr (by positivity : 0 < 2^K))
  have hh := sixth_moment_from_cells volume Q cell hc hd hU
    (fun q hq => (lt_of_le_of_lt (measure_mono (hsub q hq)) hfin).ne)
    hsize B G (fun q hq => hi.mono_set (hsub q hq)) hB
  have hsubset : (⋃ q ∈ Q,cell q) ⊆ W := Set.iUnion₂_subset fun q hq => hsub q hq
  have hmono := setIntegral_mono_set hi (Filter.Eventually.of_forall fun p => hnon p)
    (Filter.Eventually.of_forall hsubset)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hU.le
  apply hmono.trans
  have hW : (∫ p in W, G p) = ∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, G (y,x) := by
    rw [intervalIntegral.integral_of_le (by linarith : t ≤ t+2*L)]
    simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact setIntegral_prod G hi
  rw [hW]
  exact rs_local_max_sixth S a ha K hL t

end
end RivatSargos2001
