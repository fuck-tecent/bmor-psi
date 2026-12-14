import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchFourier
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchCross
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartPascalKernel

open Filter Finset MeasureTheory Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

def reflectedShift (M : ℕ) (a : DispLabel) : ℝ := 3 + reciprocalShift M a

def reflectedCell (M : ℕ) (a : DispLabel) (s : ℕ) (h : ℤ) : ℂ :=
  let D := localModulus a s
  bumpHat ((h:ℝ)*M/D) * eC (((h:ℝ)*M/D)*reflectedShift M a)/(D:ℂ)

private theorem reflected_bump_vanish {d c u : ℝ} (hd : 1/2 ≤ d) (hd' : d ≤ 48)
    (hc : 3 ≤ c) (hc' : c ≤ 13/4) (hu : u ∉ transformWindow) :
    bumpC (c-d*u) = 0 := by
  unfold transformWindow at hu
  simp only [Set.mem_Icc,not_and_or,not_le] at hu
  unfold bumpC
  rcases hu with hu | hu
  · have h : d*u ≤ 48*(1/200:ℝ) :=
      (mul_le_mul_of_nonneg_left hu.le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hd' (by norm_num))
    exact_mod_cast bumpFun_eq_zero_of_ge (show 5/2 ≤ c-d*u by linarith)
  · have h : (1/2:ℝ)*6 ≤ d*u :=
      (mul_le_mul_of_nonneg_left hu.le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hd (by linarith))
    exact_mod_cast bumpFun_eq_zero_of_le (show c-d*u ≤ 1/2 by linarith)

 
theorem reflected_kernel {D D₀ M V x c : ℝ} (hD : 0 < D) (hD₀ : 0 < D₀)
    (hV : 0 < V) (hD' : D/D₀ = V*x) (hlo : (1/2:ℝ) ≤ D/D₀) (hhi : D/D₀ ≤ 48)
    (hc : 3 ≤ c) (hc' : c ≤ 13/4) (h : ℤ) :
    bumpHat ((h:ℝ)*M/D) * eC (((h:ℝ)*M/D)*c) / (D:ℂ) =
      (1/(D₀:ℂ)) * ∫ u in transformWindow,
        ∫ v : ℝ, (columnDensity (u*V) c v * eC (v*(-x))) * eC ((h:ℝ)*M*u/D₀) := by
  rw [mul_comm _ c,bumpHat_affine hD hD₀]
  congr 1
  let F (u : ℝ) := bumpC ((D/D₀)*u+c) * eC (-((D/D₀)*u*((h:ℝ)*M/D)))
  change (∫ u : ℝ, F u) = _
  calc
    _ = ∫ u : ℝ, F (-u) := by
      have hchange := Measure.integral_comp_mul_left F (-1:ℝ)
      simpa using hchange.symm
    _ = ∫ u in transformWindow, F (-u) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      dsimp [F]
      rw [show D/D₀*(-u)+c = c-(D/D₀)*u by ring,
        reflected_bump_vanish hlo hhi hc hc' hu,zero_mul]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have hu₀ : 0 < u := (by norm_num : (0:ℝ) < 1/200).trans_le hu.1
      have he : -((D/D₀)*(-u)*((h:ℝ)*M/D)) = (h:ℝ)*M*u/D₀ := by
        field_simp [hD.ne',hD₀.ne']
      dsimp [F]
      rw [he,integral_mul_const,hD',show (V*x)*(-u) = (u*V)*(-x) by ring,
        bumpFourier_affine (mul_pos hu₀ hV)]

theorem reflectedCell_integral {M N Q R S : ℕ} (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) {a : DispLabel} {s : ℕ}
    (ha : a ∈ DispLabel.window N Q R S) (hs : s ∈ Icc S (2*S)) (h : ℤ) :
    reflectedCell M a s h = (1/(baseModulus Q R S:ℂ)) *
      ∫ u in transformWindow, ∫ v : ℝ,
        (columnDensity (u*columnScale Q R S a) (reflectedShift M a) v *
          eC (v*(-((s:ℝ)/S)))) * eC ((h:ℝ)*M*u/baseModulus Q R S) := by
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  obtain ⟨hA,hB⟩ := columnScale_bounds hQ hR hS ha
  obtain ⟨hs₁,hs₂⟩ := dyad_ratio hS hs
  have hScale := modulus_scale hQ hR hS s (a := a)
  have hA' : (1/2:ℝ) ≤ localModulus a s / baseModulus Q R S := by
    rw [hScale]
    calc _ = (1/2:ℝ)*1 := by ring
         _ ≤ _ := by gcongr
  have hB' : localModulus a s / baseModulus Q R S ≤ 48 := by
    rw [hScale]
    calc _ ≤ (24:ℝ)*2 := by gcongr
         _ = _ := by norm_num
  have hd : 0 < localModulus a s :=
    (div_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hA')).elim And.left
      (fun hz => False.elim ((not_lt_of_ge hd₀.le) hz.2))
  have hi := (mem_Icc.mp (DispLabel.mem_window.mp ha).2.2.1).1
  have hM' : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hi' : (3:ℝ) ≤ a.i := by exact_mod_cast hN.trans hi
  have hShift : reciprocalShift M a ≤ 1/4 := by
    unfold reciprocalShift
    apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith only [mul_le_mul hM' hi' (by norm_num) (by linarith)]
  exact reflected_kernel hd hd₀ ((by norm_num : (0:ℝ)<1/2).trans_le hA)
    hScale hA' hB' (by unfold reflectedShift reciprocalShift; have hh : 0 ≤ 2/((M:ℝ)*a.i) := by positivity
                       linarith only [hh])
    (by unfold reflectedShift; linarith only [hShift]) h

end
end Chen1715.Pascadi

end PartPascalKernel

section PartPascalMoment

open Filter Finset MeasureTheory Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

def atomCoefficient (ω : DispLabel → ℂ) (σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) : ℂ :=
  ω a * σ s * cut h * phaseInv (a.b*s) a.c (2*h*a.f)

def weightedWord (M N Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ p ∈ atomSet N Q R S freq,
    atomCoefficient ω σ cut p.1 p.2.1 p.2.2 * reflectedCell M p.1 p.2.1 p.2.2

def weightedTransform (M N Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) : ℂ :=
  separated N Q R S freq
    (fun a => ω a * columnDensity (u*columnScale Q R S a) (reflectedShift M a) v)
    (fun s => σ s * eC (v*(-((s:ℝ)/S))))
    (fun h => cut h * eC ((h:ℝ)*M*u/baseModulus Q R S))

theorem sum_atoms {A : Type*} [AddCommMonoid A] (N Q R S : ℕ)
    (freq : Finset ℤ) (F : DispLabel → ℕ → ℤ → A) :
    (∑ p ∈ atomSet N Q R S freq, F p.1 p.2.1 p.2.2) =
      ∑ a ∈ DispLabel.window N Q R S, if a.b.Coprime a.c then
        ∑ s ∈ Icc S (2*S), if s.Coprime a.c then ∑ h ∈ freq,F a s h else 0
      else 0 := by
  simp only [atomSet,sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc]
      exact sum_congr rfl (fun _ _ => ite_eq_left (show a.b.Coprime a.c ∧ s.Coprime a.c from ⟨hb,hc⟩))
    · rw [ite_eq_right hc]
      exact sum_eq_zero (fun _ _ => ite_eq_right (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hc h.2))
  · rw [ite_eq_right hb]
    exact sum_eq_zero (fun s _ => sum_eq_zero (fun _ _ => ite_eq_right
      (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hb h.1)))

private def reflectedAtom (M Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) (u v : ℝ) : ℂ :=
  atomCoefficient ω σ cut a s h *
    (columnDensity (u*columnScale Q R S a) (reflectedShift M a) v * eC (v*(-((s:ℝ)/S)))) *
    eC ((h:ℝ)*M*u/baseModulus Q R S)

private theorem transform_atoms (M N Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) :
    weightedTransform M N Q R S ω σ freq cut u v =
      ∑ p ∈ atomSet N Q R S freq,
        reflectedAtom M Q R S ω σ cut p.1 p.2.1 p.2.2 u v := by
  rw [sum_atoms N Q R S freq (fun a s h => reflectedAtom M Q R S ω σ cut a s h u v),
    weightedTransform,separated]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [wFourInner,ite_eq_left hb,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold reflectedAtom atomCoefficient
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [wFourInner,hb]

theorem weightedWord_integral (M N Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) :
    weightedWord M N Q R S ω σ freq cut = (1/(baseModulus Q R S:ℂ)) *
      ∫ u in transformWindow, ∫ v : ℝ, weightedTransform M N Q R S ω σ freq cut u v := by
  let A := atomSet N Q R S freq
  let F (p : DispLabel × ℕ × ℤ) := reflectedAtom M Q R S ω σ cut p.1 p.2.1 p.2.2
  have hsc (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      0 < u*columnScale Q R S p.1 := by
    have ha := (mem_atomSet.mp hp).1
    exact mul_pos ((by norm_num : (0:ℝ) < 1/200).trans_le hu.1)
      ((by norm_num : (0:ℝ) < 1/2).trans_le (columnScale_bounds hQ hR hS ha).1)
  have hi (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      Integrable (F p u) :=
    ((columnDensity_integrable (hsc p hp u hu)).const_mul _).mul_const _
  have ho (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) :
      IntegrableOn (fun u => ∫ v : ℝ, F p u v) transformWindow := by
    let G (u : ℝ) := atomCoefficient ω σ cut p.1 p.2.1 p.2.2 *
        bumpC ((u*columnScale Q R S p.1)*(-((p.2.1:ℝ)/S)) + reflectedShift M p.1) *
        eC ((p.2.2:ℝ)*M*u/baseModulus Q R S)
    have hc : Continuous G := by
      unfold G eC
      have hb : Continuous bumpC := bumpC_contDiff.continuous
      fun_prop
    apply hc.integrableOn_Icc.congr_fun _ measurableSet_Icc
    intro u hu
    change G u = ∫ v : ℝ, reflectedAtom M Q R S ω σ cut p.1 p.2.1 p.2.2 u v
    unfold reflectedAtom G
    rw [integral_mul_const, integral_const_mul, ← bumpFourier_affine (hsc p hp u hu)]
  have hsum :
      (∫ u in transformWindow, ∫ v : ℝ, weightedTransform M N Q R S ω σ freq cut u v) =
        ∑ p ∈ A, ∫ u in transformWindow, ∫ v : ℝ, F p u v := by
    calc
      _ = ∫ u in transformWindow, ∑ p ∈ A, ∫ v : ℝ, F p u v := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [transform_atoms]
        exact integral_finsetSum _ (fun p hp => hi p hp u hu)
      _ = _ := integral_finsetSum _ ho
  rw [weightedWord,hsum,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hs,_⟩ := mem_atomSet.mp hp
  rw [reflectedCell_integral hM hN hQ hR hS ha hs]
  simp only [F,reflectedAtom,mul_assoc,integral_const_mul]
  ring

private theorem majorant_integrable : Integrable densityMajorant := by
  have hh := integrable_inv_one_add_sq
  refine hh.mono' (by unfold densityMajorant; fun_prop) ?_
  filter_upwards with v
  have h : 1+v^2 ≤ (1+|v|)^2 := by
    nlinarith only [sq_abs v, abs_nonneg v]
  have h' := inv_anti₀ (show 0 < 1+v^2 by positivity) h
  simpa [densityMajorant, Real.norm_of_nonneg (show 0 ≤ ((1+|v|)^2)⁻¹ by positivity)] using h'

theorem weightedWord_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N Q R S K : ℕ}
      {ω : DispLabel → ℂ} {σ : ℕ → ℂ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E : ℝ},
      3 ≤ M → 3 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ a ∈ DispLabel.window N Q R S, ‖ω a‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        wFour N Q R S freq (fun s => σ s * eC (v*(-((s:ℝ)/S))))
          (fun h => cut h * eC ((h:ℝ)*M*u/baseModulus Q R S)) ≤ E) →
      ‖weightedWord M N Q R S ω σ freq cut‖ ≤
        (C*D/baseModulus Q R S)*sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,hdec⟩ := columnDensity_decay (A := 1/400) (B := 144) (by norm_num) (by norm_num)
  let J := ∫ v : ℝ, densityMajorant v
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold densityMajorant; positivity
  refine ⟨6*C*(1+J),by positivity,?_⟩
  intro M N Q R S K ω σ freq cut D E hM hN hQ hR hS hD hE hw hdiv hFour
  let B := (96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E
  let G : ℝ := sqrt B*D*C
  have hBp : 0 ≤ B := by unfold B; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hi (u : ℝ) (hu : u ∈ transformWindow) : ‖∫ v : ℝ,
      weightedTransform M N Q R S ω σ freq cut u v‖ ≤ G*J := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (majorant_integrable.const_mul G) ?_
    filter_upwards with v
    have hMv : 0 ≤ densityMajorant v := by unfold densityMajorant; positivity
    have hden (a : DispLabel) (ha : a ∈ DispLabel.window N Q R S) :
        ‖ω a * columnDensity (u*columnScale Q R S a) (reflectedShift M a) v‖ ≤
          D*(C*densityMajorant v) := by
      obtain ⟨hlo,hhi⟩ := columnScale_bounds hQ hR hS ha
      have hlo' : (1/400:ℝ) ≤ u*columnScale Q R S a := by
        exact (show (1/400:ℝ) = (1/200)*(1/2) by norm_num).trans_le
          (mul_le_mul hu.1 hlo (by norm_num) (by linarith [hu.1]))
      have hhi' : u*columnScale Q R S a ≤ 144 := by
        exact (mul_le_mul hu.2 hhi (by linarith) (by norm_num)).trans_eq (by norm_num)
      rw [norm_mul]
      exact mul_le_mul (hw a ha)
        (by simpa only [densityMajorant,div_eq_mul_inv] using
          hdec hlo' hhi' (reflectedShift M a) v) (norm_nonneg _) hD
    have hh := separated_norm_sq_le (by omega : 1 ≤ N) hR hS freq
      (fun a => ω a * columnDensity (u*columnScale Q R S a) (reflectedShift M a) v)
      (fun s => σ s * eC (v*(-((s:ℝ)/S))))
      (fun h => cut h * eC ((h:ℝ)*M*u/baseModulus Q R S)) hden hdiv
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hFour u hu v) (by positivity))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hG hMv)).mp
    unfold weightedTransform
    refine hh'.trans_eq ?_
    unfold G
    simp only [mul_pow,sq_sqrt hBp]
    unfold B
    ring
  have ho : ‖∫ u in transformWindow, ∫ v : ℝ, weightedTransform M N Q R S ω σ freq cut u v‖ ≤
      (G*J)*(6-1/200) := by
    have hfinite : volume transformWindow < ⊤ := by unfold transformWindow; rw [Real.volume_Icc]; simp
    have hBound := norm_setIntegral_le_of_norm_le_const_ae'
      (f := fun u => ∫ v : ℝ, weightedTransform M N Q R S ω σ freq cut u v)
      hfinite (Filter.Eventually.of_forall hi)
    simpa only [transformWindow, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6:ℝ)-1/200)] using hBound
  rw [weightedWord_integral M N Q R S ω σ freq cut hM hN hQ hR hS,norm_mul,
    norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd₀.le]
  refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
  calc
    _ ≤ (1/baseModulus Q R S)*(G*(1+J)*6) := by gcongr <;> linarith
    _ = _ := by unfold G B; ring

end
end Chen1715.Pascadi

end PartPascalMoment

section PartPascalRaw

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

def pairKernel (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q i j t u : ℕ) : ℂ :=
  let D := (q:ℝ)*t*u
  ∑ h ∈ freq, cut h *
    (bumpHat ((h:ℝ)*M/D) * eC ((h:ℝ)*(3*(M:ℝ))/D) / (D:ℂ)) *
    jointPhase q t u i j h

def pairSum (R S : ℕ) (β : ℕ → ℂ) (g : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
    β t*conj (β u) * (if t.Coprime u ∧ i.Coprime t ∧ j.Coprime u then g t u else 0)

 
def rawCut (α β : ℕ → ℂ) (M N Q R S : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
    if pairCond q i j then bumpC ((q:ℝ)/Q)*α i*conj (α j) *
      pairSum R S β (pairKernel M freq cut q i j) i j else 0

theorem rawCut_eq_raw (α β : ℕ → ℂ) (M N Q R S H : ℕ) :
    rawCut α β M N Q R S (freqs H) (fun _ => 1) =
      raw α β M N Q R S H (-3*(M:ℝ)) := by
  unfold rawCut raw
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hp : pairCond q i j
  · simp only [ite_eq_left hp,bumpC]
    congr 1
    simp only [pairSum,bulkT,rawInner,sum_filter]
    apply sum_congr rfl
    intro t ht
    by_cases hto : Odd t
    · simp only [hto,ite_true]
      apply sum_congr rfl
      intro u hu
      by_cases huo : Odd u
      · simp only [huo,ite_true,modCond,hto,and_true,true_and]
        split_ifs <;> try simp_all
        simp only [pairKernel,sum_mul,mul_sum,smoothPhase,jointPhase,one_mul]
        apply sum_congr rfl
        intro h hh
        push_cast
        have he : -(h:ℝ)*(-(3*(M:ℝ)))/((q:ℝ)*t*u) =
            (h:ℝ)*(3*(M:ℝ))/((q:ℝ)*t*u) := by ring
        rw [he]
        ring
      · simp [modCond,huo]
    · simp [modCond,hto]
  · simp [hp]

private theorem coprime_of_pair {q i j : ℕ} (hij : i.Coprime j) (hm : i ≡ j [MOD q]) :
    i.Coprime q ∧ j.Coprime q := by
  have h (i j : ℕ) (hij : i.Coprime j) (hm : i ≡ j [MOD q]) : i.Coprime q := by
    let d := i.gcd q
    have hd : d ∣ i := Nat.gcd_dvd_left _ _
    have hq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.modEq_zero_iff_dvd.mp ((hm.of_dvd hq).symm.trans hd.modEq_zero_nat)
    have h1 : d ∣ 1 := by rw [← hij.gcd_eq_one]; exact Nat.dvd_gcd hd hdj
    exact Nat.dvd_one.mp h1
  exact ⟨h i j hij hm,h j i hij.symm hm.symm⟩

private theorem pairKernel_swap {q i j t u : ℕ} {M : ℕ} {freq : Finset ℤ} {cut : ℤ → ℂ}
    (hq : 0 < q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (hu : 0 < u)
    (hij : i.Coprime j) (hm : i ≡ j [MOD q])
    (h : t.Coprime u ∧ i.Coprime t ∧ j.Coprime u) :
    pairKernel M freq cut q i j t u = pairKernel M freq cut q j i u t := by
  obtain ⟨hiQ,hjQ⟩ := coprime_of_pair hij hm
  have hrep := jointPhase_swap hq ht hu hi hj hij h.1
    (Nat.coprime_mul_iff_right.mpr ⟨hiQ,h.2.1⟩)
    (Nat.coprime_mul_iff_right.mpr ⟨hjQ,h.2.2⟩) hm
  unfold pairKernel
  apply sum_congr rfl
  intro h hh
  rw [hrep]
  simp only [mul_right_comm (q:ℝ)]

def positiveCut (α β : ℕ → ℂ) (M N Q R S : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
    if j < i ∧ i ≡ j [MOD q] then
      if i.Coprime j then bumpC ((q:ℝ)/Q)*α i*conj (α j) *
        pairSum R S β (pairKernel M freq cut q i j) i j else 0
    else 0

theorem rawCut_orient (α β : ℕ → ℂ) {M N Q R S : ℕ} (hN : 0 < N)
    (hT : 0 < R*S) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    rawCut α β M N Q R S freq cut =
      positiveCut α β M N Q R S freq cut +
      positiveCut (fun i => conj (α i)) (fun t => conj (β t)) M N Q R S freq cut := by
  unfold rawCut positiveCut
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm (s := Icc N (2*N)) (t := Icc N (2*N))
    (f := fun i j => if j < i ∧ i ≡ j [MOD q] then
      if i.Coprime j then bumpC ((q:ℝ)/Q)*conj (α i)*conj (conj (α j)) *
        pairSum R S (fun t => conj (β t)) (pairKernel M freq cut q i j) i j else 0 else 0)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases hm : i ≡ j [MOD q]
  · by_cases hg : i.Coprime j
    · rcases lt_trichotomy i j with hij | rfl | hij
      · have hs : pairCond q i j := ⟨hij.ne,hg,hm⟩
        rw [ite_eq_left hs,ite_eq_right (fun h => hij.not_gt h.1),zero_add,ite_eq_left ⟨hij,hm.symm⟩,
          ite_eq_left hg.symm]
        have hswap :
            pairSum R S β (pairKernel M freq cut q i j) i j =
              pairSum R S (fun t => conj (β t)) (pairKernel M freq cut q j i) j i := by
          unfold pairSum
          conv_rhs => rw [sum_comm]
          apply sum_congr rfl
          intro t ht
          apply sum_congr rfl
          intro u hu
          simp only [starRingEnd_self_apply]
          by_cases hh : t.Coprime u ∧ i.Coprime t ∧ j.Coprime u
          · have h' : u.Coprime t ∧ j.Coprime u ∧ i.Coprime t := ⟨hh.1.symm,hh.2.2,hh.2.1⟩
            rw [ite_eq_left hh,ite_eq_left h',pairKernel_swap (mem_Icc.mp (mem_filter.mp hq).1).1
              (hN.trans_le (mem_Icc.mp hi).1) (hN.trans_le (mem_Icc.mp hj).1)
              (hT.trans_le (mem_Icc.mp (mem_filter.mp ht).1).1)
              (hT.trans_le (mem_Icc.mp (mem_filter.mp hu).1).1) hg hm hh,mul_comm (β t)]
          · have h' : ¬(u.Coprime t ∧ j.Coprime u ∧ i.Coprime t) :=
              fun h => hh ⟨h.1.symm,h.2.2,h.2.1⟩
            simp only [ite_eq_right hh,ite_eq_right h',mul_zero]
        rw [hswap]
        simp only [starRingEnd_self_apply]
        ring
      · simp [pairCond]
      · have hs : pairCond q i j := ⟨hij.ne',hg,hm⟩
        rw [ite_eq_left hs,ite_eq_left ⟨hij,hm⟩,ite_eq_left hg,ite_eq_right (fun h => hij.not_gt h.1),add_zero]
    · have hg' : ¬j.Coprime i := fun h => hg h.symm
      simp [pairCond,hg,hg']
  · have hm' : ¬ j ≡ i [MOD q] := fun h => hm h.symm
    simp [pairCond,show i % q ≠ j % q from hm,hm,hm']

end
end Chen1715.Pascadi

end PartPascalRaw

section PartPascalLabels

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

def labelWeight (α ρ σ : ℕ → ℂ) (Q : ℕ) (a : DispLabel) : ℂ :=
  if a.i.Coprime a.j then
    bumpC ((a.q:ℝ)/Q)*α a.i*conj (α a.j)*ρ a.r₁*conj (ρ a.r₂)*conj (σ a.s₂)
  else 0

private theorem pairKernel_label {M N Q R S : ℕ} (hM : 0 < M) (hN : 1 ≤ N)
    (hR : 0 < R) (hS : 0 < S) {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    {s : ℕ} (hs : s ∈ Icc S (2*S)) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    pairKernel M freq cut a.q a.i a.j (a.r₁*s) (a.r₂*a.s₂) =
      ∑ h ∈ freq, cut h * phaseInv (a.b*s) a.c (2*h*a.f) * reflectedCell M a s h := by
  have haa := DispLabel.mem_window.mp ha
  have hqi := (mem_Icc.mp (mem_filter.mp haa.1).1).1
  have hi := hN.trans (mem_Icc.mp haa.2.2.1).1
  have hr₁ := hR.trans_le (mem_Icc.mp haa.2.2.2.1).1
  have hr₂ := hR.trans_le (mem_Icc.mp haa.2.2.2.2.1).1
  have hs₂ := hS.trans_le (mem_Icc.mp haa.2.2.2.2.2.1).1
  have hs₁ := hS.trans_le (mem_Icc.mp hs).1
  have hD : 0 < localModulus a s := by
    unfold localModulus
    exact mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hqi) (Nat.cast_pos.mpr hr₁))
      (Nat.cast_pos.mpr hs₁)) (Nat.cast_pos.mpr hr₂)) (Nat.cast_pos.mpr hs₂)
  have hD' : (a.q:ℝ)*(a.r₁*s:ℕ)*(a.r₂*a.s₂:ℕ) = localModulus a s := by
    unfold localModulus
    push_cast
    ring
  unfold pairKernel
  refine sum_congr rfl fun h _ => ?_
  simp only [jointPhase,compDiv_label hN ha,reflectedCell,hD']
  have hmod : a.j*(a.r₁*s) = a.b*s := by unfold DispLabel.b; ring
  have hmod' : a.i*(a.r₂*a.s₂) = a.c := by unfold DispLabel.c; ring
  rw [hmod,hmod']
  have he : (h:ℝ)*M/localModulus a s * reflectedShift M a =
      (h:ℝ)*(3*(M:ℝ))/localModulus a s + 2*(h:ℝ)/(localModulus a s*a.i) := by
    have hM' : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hi' : (a.i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (show a.i ≠ 0 by omega)
    unfold reflectedShift reciprocalShift
    field_simp [hM',hi',hD.ne']
  rw [he,eC_add]
  ring

private theorem pairSum_factors {R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (g : ℕ → ℕ → ℂ) :
    pairSum R S (splitWeight R S (fun r s => ρ r*σ s)) g i j =
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), ∑ s₁ ∈ Icc S (2*S),
        (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
          (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
            g (r₁*s₁) (r₂*s₂) else 0) := by
  let β := splitWeight R S (fun r s => ρ r*σ s)
  let G (t u : ℕ) := if t.Coprime u ∧ i.Coprime t ∧ j.Coprime u then g t u else 0
  calc
    _ = ∑ t ∈ bulkT R S, β t * ∑ u ∈ bulkT R S, conj (β u)*G t u := by
      simp only [pairSum,mul_sum,← mul_assoc,β,G]
    _ = ∑ r₁ ∈ Icc R (2*R), ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁) *
        ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), conj (ρ r₂*σ s₂) * G (r₁*s₁) (r₂*s₂) := by
      unfold β
      rw [splitWeight_bulk_sum hρ hσ]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
        congrArg _ (splitWeight_bulk_conj_sum hρ hσ (G (r*s)))
    _ = _ := by
      refine sum_congr rfl fun r₁ _ => ?_
      simp only [mul_sum,← mul_assoc,G]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

private def expandedLabel (α ρ σ : ℕ → ℂ) (M Q S : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ)
    (q i j r₁ r₂ s₂ : ℕ) : ℂ :=
  if i.Coprime j then bumpC ((q:ℝ)/Q)*α i*conj (α j) *
    ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
      (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂)
       then pairKernel M freq cut q i j (r₁*s₁) (r₂*s₂) else 0)
  else 0

private theorem positiveCut_factors {M N Q R S : ℕ} {α ρ σ : ℕ → ℂ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    positiveCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S freq cut =
      ∑ a ∈ DispLabel.window N Q R S,
        expandedLabel α ρ σ M Q S freq cut a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  rw [← DispLabel.sum_positive_eq hN hQ,positiveCut]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j < i ∧ i ≡ j [MOD q]
  · simp only [ite_eq_left h, expandedLabel]
    by_cases hc : i.Coprime j
    · rw [ite_eq_left hc,pairSum_factors hρ hσ]
      simp only [ite_eq_left hc,mul_sum]
    · simp [hc]
  · simp [h]

theorem positiveCut_word {M N Q R S : ℕ} {α ρ σ : ℕ → ℂ}
    (hM : 0 < M) (hN : 1 ≤ N) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    positiveCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S freq cut =
      weightedWord M N Q R S (labelWeight α ρ σ Q) σ freq cut := by
  rw [positiveCut_factors hN hQ hρ hσ, weightedWord,
    sum_atoms N Q R S freq (fun a s h =>
      atomCoefficient (labelWeight α ρ σ Q) σ cut a s h * reflectedCell M a s h)]
  apply sum_congr rfl
  intro a ha
  by_cases hi : a.i.Coprime a.j
  · rw [expandedLabel,ite_eq_left hi]
    have he (s : ℕ) :
        (a.r₁*s).Coprime (a.r₂*a.s₂) ∧ a.i.Coprime (a.r₁*s) ∧ a.j.Coprime (a.r₂*a.s₂) ↔
          a.b.Coprime a.c ∧ s.Coprime a.c := coprime_label hi
    by_cases hb : a.b.Coprime a.c
    · rw [ite_eq_left hb,mul_sum]
      apply sum_congr rfl
      intro s hs
      by_cases hc : s.Coprime a.c
      · rw [ite_eq_left hc,ite_eq_left ((he s).mpr ⟨hb,hc⟩),pairKernel_label hM hN hR hS ha hs,
          mul_assoc]
        simp only [mul_sum]
        apply sum_congr rfl
        intro h hh
        simp only [atomCoefficient,labelWeight,ite_eq_left hi,map_mul]
        ring
      · rw [ite_eq_right hc,ite_eq_right (fun h => hc ((he s).mp h).2),mul_zero,mul_zero]
    · rw [ite_eq_right hb]
      have hno (s : ℕ) : ¬ ((a.r₁*s).Coprime (a.r₂*a.s₂) ∧
          a.i.Coprime (a.r₁*s) ∧ a.j.Coprime (a.r₂*a.s₂)) := fun h => hb ((he s).mp h).1
      simp [hno]
  · simp [expandedLabel,atomCoefficient,labelWeight,hi]

theorem rawCut_words (α ρ σ : ℕ → ℂ) {M N Q R S : ℕ}
    (hM : 0 < M) (hN : 1 ≤ N) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    rawCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S freq cut =
      weightedWord M N Q R S (labelWeight α ρ σ Q) σ freq cut +
        weightedWord M N Q R S (labelWeight (fun n => conj (α n))
          (fun r => conj (ρ r)) (fun s => conj (σ s)) Q) (fun s => conj (σ s)) freq cut := by
  rw [rawCut_orient _ _ hN (Nat.mul_pos hR hS)]
  rw [positiveCut_word hM hN hQ hR hS hρ hσ]
  rw [splitWeight_conj]
  exact congrArg _ (positiveCut_word hM hN hQ hR hS
    (fun r hr => by simp [hρ r hr]) (fun s hs => by simp [hσ s hs]) freq cut)

end
end Chen1715.Pascadi

end PartPascalLabels

section PartPascalBand

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

private theorem labelWeight_norm {N Q R S : ℕ} {α ρ σ : ℕ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hα : ∀ i ∈ Icc N (2*N), ‖α i‖ ≤ K)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ K)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ K)
    (a : DispLabel) (ha : a ∈ DispLabel.window N Q R S) :
    ‖labelWeight α ρ σ Q a‖ ≤ K^5 := by
  obtain ⟨_,_,hi,hr₁,hr₂,hs,hj⟩ := DispLabel.mem_window.mp ha
  have hj' : a.j ∈ Icc N (2*N) :=
    mem_Icc.mpr ⟨hj,(Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
  unfold labelWeight
  split_ifs
  · simp only [bumpC,norm_mul,RCLike.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (bumpFun_nonneg _)]
    calc
      _ ≤ 1*K*K*K*K*K := by
        gcongr
        exacts [bumpFun_le_one _,hα a.i hi,hα a.j hj',hρ a.r₁ hr₁,hρ a.r₂ hr₂,hσ a.s₂ hs]
      _ = _ := by ring
  · simpa using pow_nonneg hK 5

private theorem weightedWord_union (M N Q R S : ℕ) (ω : DispLabel → ℂ) (σ : ℕ → ℂ)
    {F G : Finset ℤ} (hFG : Disjoint F G) (cut : ℤ → ℂ) :
    weightedWord M N Q R S ω σ (F∪G) cut =
      weightedWord M N Q R S ω σ F cut + weightedWord M N Q R S ω σ G cut := by
  let W := fun a s h => atomCoefficient ω σ cut a s h * reflectedCell M a s h
  unfold weightedWord
  rw [sum_atoms N Q R S (F∪G) W, sum_atoms N Q R S F W, sum_atoms N Q R S G W]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb,ite_eq_left hb,ite_eq_left hb,← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,ite_eq_left hc,sum_union hFG]
    · simp [hc]
  · simp [hb]

theorem oneBand_weightedWord_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N Q R S H K : ℕ} {ω : DispLabel → ℂ} {σ : ℕ → ℂ} {D E : ℝ},
      3 ≤ M → 3 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ a ∈ DispLabel.window N Q R S, ‖ω a‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        wFour N Q R S (positiveFreq H) (fun s => σ s*eC (v*(-((s:ℝ)/S))))
          (positiveFreqWeight H ((M:ℝ)*u/baseModulus Q R S)) ≤ E ∧
        wFour N Q R S (positiveFreq H) (fun s => conj (σ s*eC (v*(-((s:ℝ)/S)))))
          (positiveFreqWeight H ((M:ℝ)*u/baseModulus Q R S)) ≤ E) →
      ‖weightedWord M N Q R S ω σ (freqs (2*H)) (freqCut H)‖ ≤
        (C*D/baseModulus Q R S)*sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,hBound⟩ := weightedWord_norm_le
  refine ⟨2*C,by positivity,?_⟩
  intro M N Q R S H K ω σ D E hM hN hQ hR hS hD hE hW hDiv hFour
  have hphase (u : ℝ) (h : ℤ) :
      (h:ℝ)*M*u/baseModulus Q R S = (h:ℝ)*((M:ℝ)*u/baseModulus Q R S) := by ring
  have hp := hBound (freq := positiveFreq H) (cut := freqCut H)
    hM hN hQ hR hS hD hE hW hDiv (fun u hu v => by
      simp only [hphase]
      exact (hFour u hu v).1)
  have hn := hBound (freq := negFreq H) (cut := freqCut H)
    hM hN hQ hR hS hD hE hW hDiv (fun u hu v => by
      simp only [hphase,wFour_negative]
      exact (hFour u hu v).2)
  rw [freq_partition,weightedWord_union M N Q R S ω σ (freq_partition_disjoint H)]
  exact (norm_add_le _ _).trans ((add_le_add hp hn).trans_eq (by ring))

theorem eventually_rawBand_power {margin u : ℝ}
    (hm₀ : (1/10^8:ℝ) ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {t q r s : ℝ} {M Ma N Q R S H K : ℕ} {α ρ σ : ℕ → ℂ},
        28/100 ≤ t → t ≤ 44/100 → ChenTriangle.TripleShape margin t q r s →
        x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*Ma → (N:ℝ)*Ma ≤ 2*x →
        (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
        x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
        3 ≤ M → M ≤ Ma → 3 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ H →
        (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/Ma →
        1 ≤ K → (K:ℝ)^10*x^(-(margin/40)) ≤ x^(-dispDelta margin u) →
        (∀ i ∈ Icc N (2*N), ‖α i‖ ≤ K) →
        (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ K) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ K) →
        (∀ r, ¬ Odd r → ρ r = 0) → (∀ s, ¬ Odd s → σ s = 0) →
        (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
        ‖rawCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S (freqs (2*H)) (freqCut H)‖ ≤
          C*((N:ℝ)^2/Q)*x^(-(margin/40)) := by
  obtain ⟨W,hW,hFour⟩ := ChenTriangle.wFour_input margin hm₀ hm₁
  obtain ⟨C,hC,hBand⟩ := oneBand_weightedWord_norm
  refine ⟨2*C*sqrt (96*W),by positivity,?_⟩
  filter_upwards [hFour,eventually_ge_atTop (1:ℝ)] with x hFour hx
  intro t q r s M Ma N Q R S H K α ρ σ ht ht' hshape hNlo hNhi hNMl hNMu hQa hRa hSa hLarge
    hM hMa hN hQ hR hS hH hHcap hK hPower hα hρ hσ hoρ hoσ hDiv
  let E := W*(K:ℝ)^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10))
  have hX : 0 ≤ x := zero_le_one.trans hx
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hBase : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hY : 0 ≤ dispY x margin := by unfold dispY; positivity
  have hHcap' : (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M :=
    hHcap.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hMa))
  have hω (v : ℝ) (hv : v ∈ transformWindow) :
      |(M:ℝ)*v/baseModulus Q R S| *(H:ℝ) ≤ 12*dispY x margin := by
    have hv₀ : 0 ≤ v := (by norm_num : (0:ℝ)≤1/200).trans hv.1
    have hnon : 0 ≤ (M:ℝ)*v/baseModulus Q R S := by positivity
    rw [abs_of_nonneg hnon]
    refine (mul_le_mul_of_nonneg_left hHcap' hnon).trans ?_
    calc
      _ = 2*dispY x margin*v := by field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hv.2 hY]
  have hGen (a b c : ℕ → ℂ)
      (ha : ∀ i ∈ Icc N (2*N), ‖a i‖ ≤ K)
      (hb : ∀ r ∈ Icc R (2*R), ‖b r‖ ≤ K) (hc : ∀ s ∈ Icc S (2*S), ‖c s‖ ≤ K) :
      ‖weightedWord M N Q R S (labelWeight a b c Q) c (freqs (2*H)) (freqCut H)‖ ≤
        (N:ℝ)^2/Q*(C*sqrt (96*W))*x^(-(margin/40)) := by
    have hh := hBand (ω := labelWeight a b c Q) (σ := c) (H := H) (D := (K:ℝ)^5) (E := E)
      hM hN hQ hR hS (by positivity) (by unfold E; positivity)
      (labelWeight_norm (by positivity) ha hb hc) hDiv (fun v hv w => by
        let g (s : ℕ) := c s * eC (w*(-((s:ℝ)/S)))
        have hg (s : ℕ) (hs : s ∈ Icc S (2*S)) : ‖g s‖ ≤ K := by
          simpa only [g,norm_mul,norm_eC,mul_one] using hc s hs
        have hApp := hFour ht ht' hshape hNlo hNhi hNMl hNMu hQa hRa hSa hLarge
          (by omega : 1 ≤ Ma) (by omega : 1 ≤ N) hQ hR hS hH hHcap
        exact ⟨hApp g K _ (by positivity) hg (hω v hv),
          hApp (fun s => conj (g s)) K _ (by positivity)
            (fun s hs => by simpa only [RCLike.norm_conj] using hg s hs) (hω v hv)⟩)
    have hPay := ChenTriangle.band_payment (C := C) (W := W) (N := N) hx hC.le hW.le hK' hQ hR hS hPower
    have hP : x^(-dispDelta margin u) ≤ 1 := by
      apply rpow_le_one_of_one_le_of_nonpos hx
      have hd : 0 ≤ dispDelta margin u := le_min (by positivity) (by positivity)
      linarith
    refine hh.trans ?_
    calc
      _ = (K:ℝ)^2*((C*(K:ℝ)^3/baseModulus Q R S)*
          sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)) := by ring
      _ ≤ _ := hPay
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity :
            0 ≤ (N:ℝ)^2/Q*(C*sqrt (96*W)))) (by positivity : 0 ≤ x^(-(margin/40)))
  rw [rawCut_words α ρ σ (by omega : 0 < M) (by omega : 1 ≤ N) hQ hR hS hoρ hoσ]
  refine (norm_add_le _ _).trans ((add_le_add (hGen α ρ σ hα hρ hσ)
    (hGen _ _ _ (fun i hi => by simpa only [RCLike.norm_conj] using hα i hi)
      (fun r hr => by simpa only [RCLike.norm_conj] using hρ r hr)
      (fun s hs => by simpa only [RCLike.norm_conj] using hσ s hs))).trans_eq ?_)
  ring

end
end Chen1715.Pascadi

end PartPascalBand
