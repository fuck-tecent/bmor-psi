import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack070
import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack078

section PartRawSpectralCell

open Finset Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment
open TwinSwitch.RChenETwo
open scoped SchwartzMap FourierTransform Classical

namespace Chen1715.Li
noncomputable section

private theorem fourier_translate (f : 𝓢(ℝ, ℂ)) (a y : ℝ) :
    (𝓕 (Poisson.translate f a)) y =
      Complex.exp (2 * Real.pi * Complex.I * (a*y : ℝ)) * (𝓕 f) y := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have he (g : ℝ → ℂ) (z : ℝ) :
      𝓕 g z = Fourier.fourierIntegral Real.fourierChar MeasureTheory.volume g z := by
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [he, he]
  have hh : (Poisson.translate f a : ℝ → ℂ) = f ∘ (fun x : ℝ => x + a) := by
    funext x
    simp [add_comm]
  rw [hh, Fourier.fourierIntegral_comp_add_right]
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

def rowPhase (e a : ℕ) (h : ℤ) : ℂ :=
  fourier h ((-(a:ℝ)/(e:ℝ) : ℝ) : UnitAddCircle)

theorem norm_rowPhase (e a : ℕ) (h : ℤ) : ‖rowPhase e a h‖ = 1 := by
  unfold rowPhase
  rw [fourier_apply, Circle.norm_coe]

def phaseRow (e a : ℕ) (he : 0 < e) : Row where
  e := e
  pos := he
  coeff h := rowPhase e a h / (2*(e:ℂ)^2)
  period h := by
    unfold rowPhase
    rw [fourier_add]
    have hz : (e:ℤ) • ((-(a:ℝ)/e : ℝ) : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨-(a:ℤ), ?_⟩
      simp only [zsmul_eq_mul, Int.cast_natCast, Int.cast_neg, mul_one]
      have he' : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
      field_simp
    rw [fourier_apply (n := (e:ℤ)), hz]
    simp
  small h := by
    rw [norm_div, norm_rowPhase, norm_mul, norm_pow]
    norm_num

private theorem unit_mul_inv {m : ℕ} {a b : ZMod m} (ha : IsUnit a) (hb : IsUnit b) :
    (a*b)⁻¹ = b⁻¹ * a⁻¹ := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  rw [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul,
    ZMod.inv_coe_unit, ZMod.inv_coe_unit]

private def cellArgument (e a m : ℕ) (t : ℤ) : ℤ :=
  (e:ℤ)*t-(a:ℤ)*m

private def cellSchwartz (N : ℝ) (a m : ℕ) : 𝓢(ℝ, ℂ) :=
  Poisson.translate (schwartzPhi order) (-((a:ℝ)*m)/N)

private theorem cellArgument_cast {N : ℝ} (hN : 0 < N) {e : ℕ} (he : 0 < e)
    (a m : ℕ) (t : ℤ) :
    cellSchwartz N a m ((t:ℝ)/(N/e)) =
      schwartzPhi order ((cellArgument e a m t : ℝ)/N) := by
  rw [cellSchwartz, Poisson.translate_apply]
  congr 1
  have he' : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  simp only [cellArgument, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

private theorem cell_index {e i v : ℕ} (he : 0 < e) (hve : v.Coprime e)
    (t : ℤ) (hj : 0 ≤ cellArgument e (shift e v) (i*v) t) :
    let j := (cellArgument e (shift e v) (i*v) t).toNat
    i % e = j % e ∧ (lift e i j v : ℤ) = t := by
  let j := (cellArgument e (shift e v) (i*v) t).toNat
  have hj' : (j:ℤ) = cellArgument e (shift e v) (i*v) t := Int.toNat_of_nonneg hj
  have hz : (j:ZMod e) = (i:ZMod e) := by
    rw [← Int.cast_natCast, hj']
    simp only [cellArgument, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_sub, Nat.cast_mul]
    rw [← mul_assoc, mul_right_comm (shift e v : ZMod e), shift_mul he hve, neg_mul, one_mul, neg_neg]
  have hij := (ZMod.natCast_eq_natCast_iff i j e).mp hz.symm
  refine ⟨hij, ?_⟩
  have hh : (e:ℤ)*(lift e i j v : ℤ) = (j:ℤ)+(shift e v:ℤ)*i*v := by
    exact_mod_cast lift_mul_eq he hve hij
  rw [hj'] at hh
  have ee : e ≠ 0 := he.ne'
  have ee' : (e:ℤ) ≠ 0 := by exact_mod_cast ee
  apply mul_left_cancel₀ ee'
  dsimp [cellArgument] at hh
  linear_combination hh

private theorem cell_index_inv {e i v j : ℕ} (he : 0 < e) (hve : v.Coprime e)
    (hj : i % e = j % e) :
    cellArgument e (shift e v) (i*v) (lift e i j v) = j := by
  have hh : (e:ℤ)*(lift e i j v : ℤ) = (j:ℤ)+(shift e v:ℤ)*i*v := by
    exact_mod_cast lift_mul_eq he hve hj
  unfold cellArgument
  push_cast
  rw [hh]
  ring

private theorem spectral_inner {e i v : ℕ} (he : 0 < e)
    (hve : v.Coprime e) [NeZero (i*v)] {N : ℝ} (hN : 0 < N) (u : ℕ) (w : ℤ) :
    (∑ j ∈ Icc 1 ⌈5*N⌉₊,
      if i % e = j % e ∧ (lift e i j v*u).Coprime (i*v) then
        (spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0) =
      ∑' t : ℤ, Kloosterman.reciprocalPhase (i*v) w ((t:ZMod (i*v))*(u:ZMod (i*v))) *
        cellSchwartz N (shift e v) (i*v) ((t:ℝ)/(N/e)) := by
  let J := (Icc 1 ⌈5*N⌉₊).filter (fun j => i % e = j % e)
  let l (j : ℕ) : ℤ := lift e i j v
  have inj : Set.InjOn l J := by
    intro j hj k hk eq
    have hj' := (mem_filter.mp (show j ∈ J from hj)).2
    have hk' := (mem_filter.mp (show k ∈ J from hk)).2
    have h := congrArg (cellArgument e (shift e v) (i*v)) eq
    change cellArgument e (shift e v) (i*v) (lift e i j v) =
      cellArgument e (shift e v) (i*v) (lift e i k v) at h
    rwa [cell_index_inv he hve hj', cell_index_inv he hve hk', Int.natCast_inj] at h
  rw [tsum_eq_sum (s := J.image l)]
  · rw [sum_image inj]
    have hf : (∑ j ∈ Icc 1 ⌈5*N⌉₊,
        if i % e = j % e ∧ (lift e i j v*u).Coprime (i*v) then
          (spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0) =
          ∑ j ∈ J, if (lift e i j v*u).Coprime (i*v) then
            (spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0 := by
      rw [show J = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : i % e = j % e <;> simp [hj]
    rw [hf]
    apply sum_congr rfl
    intro j hj
    rw [cellArgument_cast hN he, show l j = (lift e i j v:ℤ) from rfl,
      cell_index_inv he hve (mem_filter.mp hj).2, schwartzPhi_apply]
    have heq : ((lift e i j v:ℤ) : ZMod (i*v))*(u:ZMod (i*v)) =
        ((lift e i j v*u:ℕ):ZMod (i*v)) := by push_cast; rfl
    rw [heq, integralReciprocal]
    simp only [Int.cast_natCast, spectralWeight, mul_comm]
    split <;> simp
  · intro t ht
    rw [cellArgument_cast hN he]
    by_contra! hz
    have hn := (mul_ne_zero_iff.mp hz).2
    let j₀ := cellArgument e (shift e v) (i*v) t
    have hjpos : 0 < j₀ := by
      by_contra! h
      apply hn
      rw [schwartzPhi_apply, phi_eq_zero_left
        ((div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hN.le).trans (by norm_num)),
        Complex.ofReal_zero]
    have hjhi : j₀.toNat ≤ ⌈5*N⌉₊ := by
      by_contra! h
      apply hn
      have hjrr : (⌈5*N⌉₊ : ℝ) ≤ (j₀:ℝ) := by
        have hi' : (⌈5*N⌉₊:ℤ) ≤ j₀ := by omega
        exact_mod_cast hi'
      rw [schwartzPhi_apply, phi_eq_zero_right ((le_div_iff₀ hN).mpr ((Nat.le_ceil _).trans hjrr)),
        Complex.ofReal_zero]
    obtain ⟨hij, hj⟩ := cell_index he hve t hjpos.le
    exact ht (mem_image.mpr ⟨j₀.toNat,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hjhi⟩,hij⟩,hj⟩)

private theorem fourier_cellSchwartz {N : ℝ} (hN : 0 < N) {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) (a : ℕ) (h : ℤ) :
    (𝓕 (cellSchwartz N a m)) ((N/e/(m:ℝ))*h) =
      rowPhase e a h * (𝓕 (schwartzPhi order)) ((N/e/(m:ℝ))*h) := by
  rw [cellSchwartz, fourier_translate, rowPhase, fourier_coe_apply]
  congr 2
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  simp
  field_simp

private theorem spectral_inner_poisson {e i v : ℕ} (he : 0 < e) (hi : 0 < i)
    (hv : 0 < v) (hve : v.Coprime e) [NeZero (i*v)] {N : ℝ} (hN : 0 < N) (u : ℕ) (w : ℤ) :
    (∑ j ∈ Icc 1 ⌈5*N⌉₊,
      if i % e = j % e ∧ (lift e i j v*u).Coprime (i*v) then
        (spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0) =
      ∑' h : ℤ, rowPhase e (shift e v) h *
        (if u.Coprime (i*v) then
          (N/e/((i*v:ℕ):ℝ)) •
            ((𝓕 (schwartzPhi order)) ((N/e/((i*v:ℕ):ℝ))*h) *
              Kloosterman.sum (i*v) (h:ZMod (i*v)) ((w:ZMod (i*v))*(u:ZMod (i*v))⁻¹))
          else 0) := by
  let m := i*v
  letI : NeZero m := ⟨(Nat.mul_pos hi hv).ne'⟩
  rw [spectral_inner he hve hN]
  change (∑' t : ℤ, Kloosterman.reciprocalPhase m w ((t:ZMod m)*(u:ZMod m)) *
      cellSchwartz N (shift e v) m ((t:ℝ)/(N/e))) = _
  by_cases hu : u.Coprime m
  · have he' : 0 < (e:ℝ) := by exact_mod_cast he
    have h := DIPoisson.rescaled_reciprocal_poisson (q := m) (cellSchwartz N (shift e v) m)
      (div_pos hN he') ((w:ZMod m)*(u:ZMod m)⁻¹)
    have hfun (t : ℤ) : Kloosterman.reciprocalPhase m w ((t:ZMod m)*(u:ZMod m)) *
        cellSchwartz N (shift e v) m ((t:ℝ)/(N/e)) =
        if IsUnit (t:ZMod m) then
          ZMod.stdAddChar ((w:ZMod m)*(u:ZMod m)⁻¹*(t:ZMod m)⁻¹) *
            cellSchwartz N (shift e v) m ((t:ℝ)/(N/e)) else 0 := by
      have hu' : IsUnit (u : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hu
      have ht' := (Commute.all (t:ZMod m) (u:ZMod m)).isUnit_mul_iff
      simp only [Kloosterman.reciprocalPhase, ht', hu', and_true]
      by_cases ht : IsUnit (t:ZMod m)
      · simp [ht, unit_mul_inv ht hu', mul_left_comm, mul_comm]
      · simp [ht]
    simp_rw [hfun]
    rw [h, ← tsum_const_smul'']
    apply tsum_congr
    intro k
    rw [if_pos hu, fourier_cellSchwartz hN he (Nat.mul_pos hi hv)]
    simp only [m, Complex.real_smul]
    ring
  · have hu' : ¬IsUnit (u : ZMod m) := fun h => hu ((ZMod.isUnit_iff_coprime _ _).mp h)
    have hleft (t : ℤ) : Kloosterman.reciprocalPhase m w ((t:ZMod m)*(u:ZMod m)) = 0 := by
      simp [Kloosterman.reciprocalPhase, (Commute.all (t:ZMod m) (u:ZMod m)).isUnit_mul_iff, hu']
    simp [hleft, hu, m]

private def spectralFrequency (D : ℝ) (u m : ℕ) (hpos : 0 < m) (w h : ℤ) : ℂ :=
  haveI : NeZero m := ⟨hpos.ne'⟩
  if u.Coprime m then
    (D/(m:ℝ)) • ((𝓕 (schwartzPhi order)) ((D/(m:ℝ))*h) *
      Kloosterman.sum m (h:ZMod m) ((w:ZMod m)*(u:ZMod m)⁻¹)) else 0

theorem spectral_cellE {e : ℕ} (he : 0 < e) {N : ℝ} (hN : 0 < N)
    (u v : ℕ+) (w : ℤ) (hve : (v:ℕ).Coprime e) :
    kernel e N u v w =
      ∑ c ∈ typeISecondCompactPNats N, ∑' h : ℤ, rowPhase e (shift e v) h *
        DIPoisson.cellFrequency (schwartzPhi order) (schwartzPhi order) (N/e) N u v c w h := by
  rw [kernel,kernelWith,if_pos hve]
  let G (i : ℕ) : ℂ := if hi : 0 < i then
    ∑' h : ℤ, rowPhase e (shift e v) h * ((spectralWeight N i : ℂ) *
      spectralFrequency (N/e) u (i*(v:ℕ)) (Nat.mul_pos hi v.pos) w h)
    else 0
  have hS : (∑ c ∈ typeISecondCompactPNats N, ∑' h : ℤ, rowPhase e (shift e v) h *
      DIPoisson.cellFrequency (schwartzPhi order) (schwartzPhi order) (N/e) N u v c w h) =
      ∑ i ∈ Icc 1 ⌈5*N⌉₊, G i :=
    sumPNats _ (fun _ hn => (mem_Icc.mp hn).1) _ G (fun c => by
      simp only [G, dif_pos c.pos]
      apply tsum_congr
      intro h
      have hmod : DIPoisson.cellModulus v c = c.val*v.val := Nat.mul_comm _ _
      have hc : spectralFrequency (N/e) u (DIPoisson.cellModulus v c) (NeZero.pos _) w h =
          spectralFrequency (N/e) u (c.val*v.val) (Nat.mul_pos c.pos v.pos) w h := by
        congr 1
      rw [← hc]
      simp only [DIPoisson.cellFrequency, spectralFrequency, spectralWeight, schwartzPhi_apply]
      split_ifs <;> simp)
  refine Eq.trans ?_ hS.symm
  apply sum_congr rfl
  intro i hi
  have hip : 0 < i := (mem_Icc.mp hi).1
  letI : NeZero (i*(v:ℕ)) := ⟨(Nat.mul_pos hip v.pos).ne'⟩
  simp only [G,dif_pos hip, spectralFrequency]
  have hs (j : ℕ) :
      (if i % e = j % e ∧ (lift e i j v*u).Coprime (i*v) then
          (spectralWeight N i : ℂ)*(spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0) =
        (spectralWeight N i : ℂ) * (if i % e = j % e ∧ (lift e i j v*u).Coprime (i*v) then
          (spectralWeight N j : ℂ)*phaseInv (lift e i j v*u) (i*v) w else 0) := by
    split_ifs <;> ring
  simp_rw [hs]
  rw [← mul_sum, spectral_inner_poisson he (mem_Icc.mp hi).1 v.pos hve hN, ← tsum_mul_left]
  apply tsum_congr
  intro h
  split_ifs
  · simp only [Complex.real_smul]
    ring
  · simp

end
end Chen1715.Li

end PartRawSpectralCell

section PartRawSpectralBlock

open Finset Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment
open TwinSwitch.RChenETwo
open scoped SchwartzMap FourierTransform Classical

namespace Chen1715.Li
noncomputable section

def classWeight (e a : ℕ) (B : ℕ → ℕ → ℤ → ℂ) (u v : ℕ) (w : ℤ) : ℂ :=
  if v.Coprime e ∧ shift e v = a then B u v w else 0

theorem class_sum_kernel {e : ℕ} (he : 0 < e) (N : ℝ) (u v : ℕ) (w : ℤ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    B u v w * kernel e N u v w =
      ∑ a ∈ range e, classWeight e a B u v w * kernel e N u v w := by
  by_cases h : v.Coprime e
  · rw [← sum_mul]
    congr 1
    symm
    rw [sum_eq_single (shift e v)]
    · exact ite_eq_left ⟨h,rfl⟩
    · intro b _ hb
      exact ite_eq_right (fun hh => hb hh.2.symm)
    · exact fun ha => (ha (mem_range.mpr (shift_lt he v))).elim
  · simp [kernel,kernelWith,h,classWeight]

abbrev phaseBlock (e : ℕ) (N U V W : ℝ) (negative : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) (h : ℤ) : ℂ :=
  DIPoisson.blockFrequency (schwartzPhi order) (schwartzPhi order) (N/e) N
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
    (typeISecondCompactPNats N) (fun u v w => B u v w) h

theorem block_classE {e : ℕ} (he : 0 < e) {N : ℝ} (hN : 0 < N)
    (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) (a : ℕ) :
    (∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      classWeight e a B u v (diSign negative k) * kernel e N u v (diSign negative k)) =
      (2*(e:ℂ)^2) * ∑' h : ℤ,
        (phaseRow e a he).coeff h * phaseBlock e N U V W negative (classWeight e a B) h := by
  rw [← tsum_mul_left]
  have hcoef (h : ℤ) : (2*(e:ℂ)^2) * ((phaseRow e a he).coeff h *
      phaseBlock e N U V W negative (classWeight e a B) h) =
      rowPhase e a h * phaseBlock e N U V W negative (classWeight e a B) h := by
    change (2*(e:ℂ)^2) * ((rowPhase e a h / (2*(e:ℂ)^2)) * _) = _
    have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
  simp_rw [hcoef]
  have hD : 0 < N/(e:ℝ) := div_pos hN (by exact_mod_cast he)
  unfold phaseBlock DIPoisson.blockFrequency
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum]
  swap
  · intro c hc
    have hs := (DIPoisson.summable_norm_cellFrequency (schwartzPhi order) (schwartzPhi order)
      hD N c.1.1 c.1.2 c.2.2 c.2.1).of_norm.mul_left (classWeight e a B c.1.1 c.1.2 c.2.1)
    apply Summable.of_norm
    simpa only [norm_mul, norm_rowPhase, one_mul] using hs.norm
  simp only [DIPoisson.blockCells, sum_product]
  symm
  refine sumDiWindow U _ _ (fun u => ?_)
  refine sumDiWindow V _ _ (fun v => ?_)
  rw [sharedShortSignedWindow_sum]
  apply sum_congr rfl
  intro k hk
  let w := diSign negative k
  change (∑ c ∈ typeISecondCompactPNats N, ∑' h : ℤ, rowPhase e a h *
      (classWeight e a B u v w * DIPoisson.cellFrequency (schwartzPhi order) (schwartzPhi order)
        (N/e) N u v c w h)) = classWeight e a B u v w * kernel e N u v w
  by_cases hv : (v:ℕ).Coprime e ∧ shift e v = a
  · rw [spectral_cellE he hN u v w hv.1, mul_sum]
    apply sum_congr rfl
    intro c _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro h
    rw [hv.2]
    ring
  · simp [classWeight,hv]

theorem class_mass_le (e a : ℕ) (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negative W) (fun u v w => classWeight e a B u v w) ≤
      ∑ u ∈ diWindow U, ∑ v ∈ diWindow V,
        ∑ k ∈ diWindow W, ‖B u v (diSign negative k)‖^2 := by
  rw [spectral_mass]
  gcongr with u hu v hv k hk
  unfold classWeight
  split <;> simp

end
end Chen1715.Li

end PartRawSpectralBlock

section PartRawSpectral

open Finset Filter Real TwinSwitch.RChenETwo
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open scoped Classical

namespace Chen1715.Li
noncomputable section

private lemma window_boundE {x N V : ℝ} {e : ℕ} (hx : 1 ≤ x) (hN : 0 < N)
    (hV : 1 ≤ V) (he : 0 < e) (j : ℕ)
    (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N (N/e)) + 1)) :
    secondHWindowScale j ≤ 15 * (x ^ spectralLoss * e) * V := by
  let Y := completionHeight spectralLoss x V N (N/e)
  have hY : 1 ≤ Y :=
    (by norm_num : (1:ℝ) ≤ 2).trans (completionHeight_ge_two hx (by norm_num [spectralLoss]))
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hEnd : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hEnd).trans (secondHRoundHeight_bounds hY).2
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have heq : V*N/(N/e) = V*e := by
    have hs : (e:ℝ) ≠ 0 := by positivity
    field_simp
  have hYeq : Y = 10 * (x ^ spectralLoss * e) * V := by
    dsimp [Y, completionHeight]
    rw [heq, max_eq_right (one_le_mul_of_one_le_of_one_le hV he')]
    ring
  rw [hYeq] at h
  unfold secondHWindowScale
  linarith only [h]

private lemma eventual_power_coefficient (b c K : ℝ) (hbc : b < c) :
    ∀ᶠ x : ℝ in atTop, K * x ^ b ≤ x ^ c := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hbc)).eventually (eventually_ge_atTop K)] with x hx h
  change K ≤ x^(c-b) at h
  calc
    _ ≤ x^(c-b) * x^b := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

 
def PeriodicPhysicalBound : Prop :=
  ∀ (row : Row) {x U V D C Q : ℝ},
    (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x →
    1 < U → 1 ≤ V → 1 ≤ Q → Q ≤ U * V →
    1 ≤ D → D ≤ x ^ (3 : ℕ) → 1 ≤ C → C ≤ x ^ (3 : ℕ) →
    U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → Q ≤ x ^ (3 : ℕ) →
    4 * (U * V) ≤ x ^ (3 : ℕ) →
    ∀ (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
    (∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V) →
    (∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) →
    (∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ x ^ (3 : ℕ)) →
    ‖∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency
      (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order) D C
      (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative Q)
      (typeISecondCompactPNats C) (fun u v w => B u v w) h‖ ^ 2 ≤
    Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
      correctedKSq U V Q C D * DITail.coefficientMass (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negative Q) (fun u v w => B u v w)

private theorem spectral_sumE {e : ℕ} (he : 0 < e) {N : ℝ} (hN : 0 < N)
    (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a ∈ range e, ‖∑' k : ℤ, (phaseRow e a he).coeff k *
      phaseBlock e N U V W negative (classWeight e a B) k‖^2 ≤ K) :
    ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * kernel e N u v (diSign negative k)‖^2 ≤
      4*(e:ℝ)^6*K := by
  simp_rw [class_sum_kernel he N _ _ _ B]
  simp_rw [sum_comm (s := diWindow W) (t := range e), sum_comm (s := diWindow V) (t := range e),
    sum_comm (s := diWindow U) (t := range e)]
  calc
    _ ≤ (∑ a ∈ range e, ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      classWeight e a B u v (diSign negative k) * kernel e N u v (diSign negative k)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ ((e:ℝ)*(2*(e:ℝ)^2*Real.sqrt K))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ ∑ a ∈ range e, (2*(e:ℝ)^2*Real.sqrt K) := by
          apply sum_le_sum
          intro a ha
          rw [block_classE he hN, norm_mul, norm_mul, norm_pow]
          norm_num
          gcongr
          exact le_of_sq_le_sq ((h a ha).trans_eq (Real.sq_sqrt hK).symm) (Real.sqrt_nonneg K)
        _ = _ := by simp
    _ = _ := by rw [mul_pow (e:ℝ), mul_pow _ (Real.sqrt K), Real.sq_sqrt hK]; ring

set_option maxHeartbeats 800000 in
theorem spectralInput_of_classical (hp : PeriodicPhysicalBound) : SpectralInput := by
  let L₀ := max 1 Threshold.spectralConstant
  refine ⟨4*L₀, by dsimp [L₀]; linarith [le_max_left (1:ℝ) Threshold.spectralConstant], ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop ((ClassicalDI.M0 : ℝ) ^ (1/4:ℝ)),
    eventual_power_coefficient (spectralLoss+1/10^9) (3/10) (3200*Real.exp 6)
      (by norm_num [spectralLoss]),
    eventual_power_coefficient (spectralLoss+1/10^9) (1/10^8) 15
      (by norm_num [spectralLoss])] with x hx4 hx0 hxN hxU
  have hx : 1 ≤ x := by linarith
  have hxP : 0 < x := by linarith
  intro e he hex N hN hNx hNhi U V W negative B hV hW hW' hUx hUhi hVhi
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have heP : 0 < (e:ℝ) := zero_lt_one.trans_le he'
  let L := x ^ spectralLoss * e
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx (by norm_num [spectralLoss])) he'
  have hL' : L ≤ x ^ (spectralLoss+1/10^9) := by
    rw [Real.rpow_add hxP]
    exact mul_le_mul_of_nonneg_left hex (by positivity)
  have hNL : 3200*Real.exp 6*L ≤ N :=
    (mul_le_mul_of_nonneg_left hL' (by positivity)).trans (hxN.trans hNx)
  have hUL : 15*L ≤ U :=
    (mul_le_mul_of_nonneg_left hL' (by norm_num)).trans (hxU.trans hUx)
  have hU : 1 < U := by linarith
  have hx3 : x ≤ x^3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 3)
  have hlev : 4*(U*V) ≤ x^3 := by
    rw [show x^3 = x*(x*x) by ring]
    gcongr
  have hWx : W ≤ x^3 :=
    hW'.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hlev)
  have hDe : N/e ≤ N := div_le_self (by positivity) he'
  have hD₁ : 1 ≤ N/e := (le_div_iff₀ heP).mpr (by
    rw [one_mul]
    exact hex.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hNx))
  let Mass : ℝ := ∑ u ∈ diWindow U, ∑ v ∈ diWindow V,
    ∑ k ∈ diWindow W, ‖B u v (diSign negative k)‖^2
  let K := L₀*x^(1/10^12:ℝ)*diCost N U V W*Mass
  have hC : 0 ≤ correctedKSq U V W N (N/e) := correctedKSq_nonneg
    (by linarith) (by linarith) (by linarith) (by positivity) (by positivity)
  have hcost : correctedKSq U V W N (N/e) ≤ diCost N U V W := by
    rw [← spectralCost_eq]
    unfold correctedKSq
    gcongr
  have hK : 0 ≤ K := by
    have hL₀ : 1 ≤ L₀ := le_max_left _ _
    have hh : 0 ≤ diCost N U V W := hC.trans hcost
    unfold K Mass
    positivity
  have hs j (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N (N/e)) + 1)) :
      secondHWindowScale j ≤ U*V ∧
      100*Real.exp 6 ≤ sourceWindowY U V N (secondHWindowScale j) W ∧
      sourceWindowY U V N (secondHWindowScale j) W ≤ x^3 := by
    have hP' := window_boundE hx (show 0 < N by linarith) hV he j hj
    have hP := secondHWindowScale_one_le j
    exact ⟨hP'.trans (mul_le_mul_of_nonneg_right hUL (by linarith)),
      scale_lower hL hNL hU.le hV hW hP hW' hP',
      scale_upper hx hN.le hU.le hV hW hP hNhi hUhi hVhi⟩
  have hspec a (_ : a ∈ range e) : ‖∑' k : ℤ, (phaseRow e a he).coeff k *
      phaseBlock e N U V W negative (classWeight e a B) k‖^2 ≤ K := by
    have hb := hp (phaseRow e a he) hx0 hU hV hW hW' hD₁ (hDe.trans (hNhi.trans hx3))
      hN.le (hNhi.trans hx3) (hUhi.trans hx3) (hVhi.trans hx3) hWx hlev negative
      (classWeight e a B) (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.1)
      (fun j hj => (hs j hj).2.2)
    refine hb.trans ?_
    have hloss : 30 * IntervalMean.d + 10 * DITail.omega ≤ (1 / 10 ^ 12 : ℝ) := by
      norm_num [IntervalMean.d, DITail.omega]
    have hL₀ : 0 ≤ L₀ := zero_le_one.trans (le_max_left _ _)
    have hpw := Real.rpow_le_rpow_of_exponent_le hx hloss
    have hconst : Threshold.spectralConstant ≤ L₀ := le_max_right _ _
    have hAx := mul_le_mul hconst hpw (Real.rpow_nonneg hxP.le _) hL₀
    have hBx := mul_le_mul hAx hcost hC (by positivity)
    have hMx := DITail.coefficientMass_nonneg (typeISecondWindowPNats U)
      (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (fun u v w => classWeight e a B u v w)
    exact mul_le_mul hBx (class_mass_le e a U V W negative B) hMx
      (by positivity [hC.trans hcost])
  refine (spectral_sumE he (by linarith) U V W negative B hK hspec).trans_eq ?_
  unfold K
  ring

end
end Chen1715.Li

end PartRawSpectral
