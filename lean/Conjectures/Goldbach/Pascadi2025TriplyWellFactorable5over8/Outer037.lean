import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson036

-- Fixed-residue adaptation of OuterDefs, OuterKernel, OuterRelabel, OuterColumns, OuterOpen, OuterExact, OuterNorm.
section SourceOuterDefs

/-! Complementary-factor labels and the unseparated positive orientation.
Adapted from the DistributionSwitch DispFourier labels and raw sum, Apache-2.0. -/

open Finset SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

structure DispLabel where
  q : ℕ
  f : ℕ
  i : ℕ
  r₁ : ℕ
  r₂ : ℕ
  s₂ : ℕ
  deriving DecidableEq

namespace DispLabel

def j (a : DispLabel) : ℕ := a.i - a.f*a.q

def b (a : DispLabel) : ℕ := a.j*a.r₁

def c (a : DispLabel) : ℕ := a.i*a.r₂*a.s₂

def key (a : DispLabel) : ℕ × ℕ × ℕ := (a.f,a.b,a.c)

private def tupleEmbedding : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ DispLabel where
  toFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩
  inj' := by
    rintro ⟨q,f,i,r₁,r₂,s₂⟩ ⟨q',f',i',r₁',r₂',s₂'⟩ h
    simpa only [DispLabel.mk.injEq, Prod.mk.injEq] using h

def window (N Q R S : ℕ) : Finset DispLabel :=
  let P := Icc Q (2*Q) ×ˢ
    (Icc 1 (2*N/Q) ×ˢ (Icc N (2*N) ×ˢ (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))
  (P.map tupleEmbedding).filter (fun a => N ≤ a.j)

lemma mem_window {N Q R S : ℕ} {a : DispLabel} :
    a ∈ window N Q R S ↔ a.q ∈ Icc Q (2*Q) ∧
      a.f ∈ Icc 1 (2*N/Q) ∧ a.i ∈ Icc N (2*N) ∧
      a.r₁ ∈ Icc R (2*R) ∧ a.r₂ ∈ Icc R (2*R) ∧
      a.s₂ ∈ Icc S (2*S) ∧ N ≤ a.j := by
  rcases a with ⟨q,f,i,r₁,r₂,s₂⟩
  simp only [window, mem_filter, mem_map, mem_product]
  constructor
  · rintro ⟨⟨⟨q',f',i',r₁',r₂',s₂'⟩,h,h'⟩,hj⟩
    change DispLabel.mk q' f' i' r₁' r₂' s₂' = _ at h'
    cases h'
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,hj⟩
  · rintro ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩
    refine ⟨⟨(q,f,i,r₁,r₂,s₂),?_,rfl⟩,hj⟩
    simpa only [mem_product] using And.intro hq (And.intro hf (And.intro hi (And.intro hr₁ (And.intro hr₂ hs₂))))

abbrev keyWindow := DistributionSwitch.DispLabel.keyWindow

end DispLabel

noncomputable section

def origWeight (N : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (a : DispLabel) : ℂ :=
  if a.i ∈ Ioc N (2*N) ∧ a.j ∈ Ioc N (2*N) ∧ Odd a.b ∧ Odd a.c then
    γ a.q * (F a.i:ℂ) * (F a.j:ℂ) * ρ a.r₁ * conj (ρ a.r₂) * conj (σ a.s₂)
  else 0

def localModulus (a : DispLabel) (s₁ : ℕ) : ℝ :=
  (a.q:ℝ)*a.r₁*s₁*a.r₂*a.s₂

def poissonCell (M : ℕ) (a : DispLabel) (s₁ : ℕ) (h : ℤ) : ℂ :=
  let D := localModulus a s₁
  bumpHat ((h:ℝ)*M/D) / (D:ℂ)

def wordRaw (a₀ M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ a ∈ DispLabel.window N Q R S,
    if a.b.Coprime a.c then origWeight N γ ρ σ F a *
      ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
        σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
          phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f)
      else 0
    else 0

lemma odd_of_origWeight {N : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {a : DispLabel}
    (h : origWeight N γ ρ σ F a ≠ 0) : Odd a.b ∧ Odd a.c := by
  unfold origWeight at h
  split at h
  · exact (by assumption : a.i ∈ Ioc N (2*N) ∧ a.j ∈ Ioc N (2*N) ∧ Odd a.b ∧ Odd a.c).2.2
  · contradiction

end
end Pascal.Outer

end SourceOuterDefs

section SourceOuterKernel

/-! Replace the complementary factor by its label inside the inverse phase.
Adapted from the DistributionSwitch DispFourier label computation, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma compDiv_label {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S) :
    compDiv a.q a.i a.j = (a.f:ℤ) := by
  obtain ⟨hq,_,_,_,_,_,hj⟩ := DispLabel.mem_window.mp ha
  have hq' : 0 < a.q := hQ.trans_le (mem_Icc.mp hq).1
  have hx : a.i-a.j = a.f*a.q := by
    unfold DispLabel.j at hj ⊢
    omega
  have hji : a.j ≤ a.i := Nat.sub_le _ _
  rw [compDiv,← Int.ofNat_sub hji,hx,Nat.cast_mul]
  exact Int.mul_ediv_cancel _ (by positivity)

lemma cutJointNZ_label {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (a₀ M s₁ : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    Poisson.cutJointNZ a₀ M freq cut a.q (a.r₁*s₁) (a.r₂*a.s₂) a.i a.j =
      ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
        phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f) := by
  refine sum_congr rfl fun h _ => ?_
  simp only [poissonCell,localModulus,compDiv_label hN hQ ha,
    DispLabel.b,DispLabel.c,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  ring

lemma origWeight_apply {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (hi : a.i ∈ Ioc N (2*N)) (hj : a.j ∈ Ioc N (2*N)) (γ : ℕ → ℂ) :
    origWeight N γ ρ σ F a =
      γ a.q * (F a.i:ℂ) * (F a.j:ℂ) * ρ a.r₁ * conj (ρ a.r₂) * conj (σ a.s₂) := by
  obtain ⟨_,_,_,hr₁,hr₂,hs₂,_⟩ := DispLabel.mem_window.mp ha
  by_cases h₁ : F a.i = 0
  · simp [origWeight,h₁]
  by_cases h₂ : F a.j = 0
  · simp [origWeight,h₂]
  by_cases h₃ : ρ a.r₁ = 0
  · simp [origWeight,h₃]
  by_cases h₄ : ρ a.r₂ = 0
  · simp [origWeight,h₄]
  by_cases h₅ : σ a.s₂ = 0
  · simp [origWeight,h₅]
  have hb : Odd a.b := (hF _ hj h₂).mul (hρ _ hr₁ h₃)
  have hc : Odd a.c := ((hF _ hi h₁).mul (hρ _ hr₂ h₄)).mul (hσ _ hs₂ h₅)
  exact ite_eq_left ⟨hi,hj,hb,hc⟩

end Pascal.Outer
end

end SourceOuterKernel

section SourceOuterRelabel

/-! Adapted from the DistributionSwitch DispFourier complementary-factor argument, Apache-2.0. -/

open Finset
open scoped Classical
namespace Pascal.Outer.DispLabel

private def pairWindow (N Q R S : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc Q (2*Q) ×ˢ (Icc N (2*N) ×ˢ (Icc N (2*N) ×ˢ
    (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))).filter
    (fun v => v.2.2.1 < v.2.1 ∧ v.2.1 ≡ v.2.2.1 [MOD v.1])

private def labelOfPair (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : DispLabel :=
  ⟨v.1,(v.2.1-v.2.2.1)/v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩

private def pairOfLabel (a : DispLabel) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (a.q,a.i,a.j,a.r₁,a.r₂,a.s₂)

private lemma labelOfPair_mem {N Q R S : ℕ} (hQ : 0 < Q)
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    labelOfPair v ∈ window N Q R S := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  simp only [pairWindow, mem_filter, mem_product] at hv
  obtain ⟨⟨hq,hi,hj,hr₁,hr₂,hs₂⟩,hji,hmod⟩ := hv
  have hq' : Q ≤ 2*q := (mem_Icc.mp hq).1.trans (by omega)
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  have hf : 1 ≤ (i-j)/q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,zero_mul] at he
    omega
  have hf' : (i-j)/q ≤ 2*N/Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    calc
      _ ≤ (i-j)/q*(2*q) := Nat.mul_le_mul_left _ hq'
      _ = 2*(i-j) := by rw [show (i-j)/q*(2*q) = 2*(((i-j)/q)*q) by ring, he]
      _ ≤ 2*N := by
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).1
        omega
  exact mem_window.mpr ⟨hq,mem_Icc.mpr ⟨hf,hf'⟩,hi,hr₁,hr₂,hs₂,
    by simpa only [labelOfPair,DispLabel.j,hj'] using (mem_Icc.mp hj).1⟩

private lemma pairOfLabel_mem {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q) {a : DispLabel}
    (ha : a ∈ window N Q R S) : pairOfLabel a ∈ pairWindow N Q R S := by
  obtain ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  have hq₀ : 0 < a.q := hQ.trans_le (mem_Icc.mp hq).1
  have hf₀ : 0 < a.f := (mem_Icc.mp hf).1
  have hp := Nat.mul_pos hf₀ hq₀
  have ha' : a.j < a.i := by
    unfold j at hj ⊢
    omega
  have hj' : a.j ∈ Icc N (2*N) :=
    mem_Icc.mpr ⟨hj, (Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
  have hmod : a.i ≡ a.j [MOD a.q] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' ha'.le).mpr
    exact ⟨a.f, by unfold j at hj ⊢; rw [Nat.mul_comm a.q]; omega⟩
  simp only [pairWindow,pairOfLabel,mem_filter,mem_product]
  exact ⟨⟨hq,hi,hj',hr₁,hr₂,hs₂⟩,ha',hmod⟩

private lemma pairOfLabel_labelOfPair {N Q R S : ℕ}
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    pairOfLabel (labelOfPair v) = v := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  obtain ⟨hji,hmod⟩ := (mem_filter.mp hv).2
  change j < i at hji
  change i ≡ j [MOD q] at hmod
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  simp only [pairOfLabel,labelOfPair,DispLabel.j,hj']

private lemma labelOfPair_pairOfLabel {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q) {a : DispLabel}
    (ha : a ∈ window N Q R S) : labelOfPair (pairOfLabel a) = a := by
  have ha' := mem_window.mp ha
  have hq : 0 < a.q := hQ.trans_le (mem_Icc.mp ha'.1).1
  have hj : 0 < a.j := hN.trans ha'.2.2.2.2.2.2
  have hh : a.i-a.j = a.f*a.q := by
    unfold j at hj ⊢
    omega
  simp only [labelOfPair,pairOfLabel,hh,Nat.mul_div_cancel _ hq]

 
theorem sum_positive_eq {A : Type*} [AddCommMonoid A] {N Q R S : ℕ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A) :
    (∑ q ∈ Icc Q (2*Q), ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
      if j < i ∧ i ≡ j [MOD q] then
        ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), G q i j r₁ r₂ s₂
      else 0) =
    ∑ a ∈ window N Q R S, G a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  calc
    _ = ∑ v ∈ pairWindow N Q R S,
        G v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 := by
      simp only [pairWindow, sum_filter, sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    _ = _ := by
      apply sum_nbij' labelOfPair pairOfLabel (fun _ => labelOfPair_mem hQ)
        (fun _ => pairOfLabel_mem hN hQ)
        (fun _ => pairOfLabel_labelOfPair) (fun _ => labelOfPair_pairOfLabel hN hQ)
      intro v hv
      have h := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1)
        (pairOfLabel_labelOfPair hv)
      simpa only [pairOfLabel,labelOfPair] using congrArg
        (fun j => G v.1 v.2.1 j v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) h.symm

end Pascal.Outer.DispLabel

end SourceOuterRelabel

section SourceOuterColumns

/-! Expand both secondary columns in the positive orientation.
Adapted from DistributionSwitch DispFourier, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma splitWeight_bulk_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), (ρ r*σ s) * g (r*s) := by
  simp only [splitWeight, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  by_cases hro : Odd r
  · by_cases hso : Odd s
    · have hrs : r*s ∈ bulkT R S := by
        obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
        obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
          (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩,hro.mul hso⟩
      rw [sum_eq_single_of_mem (r*s) hrs]
      · simp
      · intro t _ hne
        simp [hne]
    · simp [not_ne_iff.mp (mt (hσ s hs) hso)]
  · simp [not_ne_iff.mp (mt (hρ r hr) hro)]

lemma splitWeight_bulk_conj_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, conj (splitWeight R S (fun r s => ρ r*σ s) t) * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), conj (ρ r*σ s) * g (r*s) := by
  have he := splitWeight_bulk_sum (R:=R) (S:=S) hρ hσ (fun t => conj (g t))
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) he

lemma positivePair_unfold {R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (g : ℕ → ℕ → ℂ) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if modCond i j t u then
      splitWeight R S (fun r s => ρ r*σ s) t *
        conj (splitWeight R S (fun r s => ρ r*σ s) u) * g t u else 0) =
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), ∑ s₁ ∈ Icc S (2*S),
        (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
          (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
            g (r₁*s₁) (r₂*s₂) else 0) := by
  let β := splitWeight R S (fun r s => ρ r*σ s)
  let G (t u : ℕ) := if t.Coprime u ∧ i.Coprime t ∧ j.Coprime u then g t u else 0
  calc
    _ = ∑ t ∈ bulkT R S, β t * ∑ u ∈ bulkT R S, conj (β u)*G t u := by
      refine sum_congr rfl fun t ht => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      simp only [modCond,(mem_filter.mp ht).2,(mem_filter.mp hu).2,true_and,G]
      split <;> simp [β,mul_assoc]
    _ = ∑ r₁ ∈ Icc R (2*R), ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁) *
        ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S),
          conj (ρ r₂*σ s₂) * G (r₁*s₁) (r₂*s₂) := by
      unfold β
      rw [splitWeight_bulk_sum hρ hσ]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
        congrArg _ (splitWeight_bulk_conj_sum hρ hσ (G (r*s)))
    _ = _ := by
      refine sum_congr rfl fun r₁ _ => ?_
      simp only [mul_sum,← mul_assoc, G]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

end Pascal.Outer
end

end SourceOuterColumns

section SourceOuterOpen

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

def labelledTerm (N S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (q i j r₁ r₂ s₂ : ℕ) : ℂ :=
  if i ∈ Ioc N (2*N) ∧ j ∈ Ioc N (2*N) ∧ i.Coprime j then
    γ q * ((F i:ℂ)*(F j:ℂ) * ∑ s₁ ∈ Icc S (2*S),
      (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
      (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
        g q (r₁*s₁) (r₂*s₂) i j else 0))
  else 0

lemma open_pair {N R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hi : i ∈ Ioc N (2*N)) (hj : j ∈ Ioc N (2*N))
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (γ : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (q : ℕ) :
    γ q * (if pairCond q i j then
      (F i:ℂ)*(F j:ℂ)*∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if modCond i j t u then
        splitWeight R S (fun r s => ρ r*σ s) t * conj (splitWeight R S (fun r s => ρ r*σ s) u) *
          (if j < i then g q t u i j else 0) else 0
      else 0) =
    if j < i ∧ i ≡ j [MOD q] then
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S),
        labelledTerm N S γ ρ σ F g q i j r₁ r₂ s₂
    else 0 := by
  by_cases hji : j < i
  · simp only [hji,ite_true,true_and,pairCond,Nat.ModEq,labelledTerm,hi,hj]
    by_cases hij : i.Coprime j
    · by_cases he : i % q = j % q
      · rw [ite_eq_left (show i ≠ j ∧ i.Coprime j ∧ i % q = j % q from ⟨hji.ne',hij,he⟩),ite_eq_left he]
        simp only [ite_eq_left hij]
        rw [positivePair_unfold hρ hσ]
        simp only [mul_sum]
      · simp [he]
    · simp [hij]
  · simp [hji]

theorem open_positive {N Q R S : ℕ} {ρ σ : ℕ → ℂ} (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (γ : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc Q (2*Q), γ q * weightedPairs N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q
        (fun q t u i j => if j < i then g q t u i j else 0)) =
      ∑ a ∈ DispLabel.window N Q R S,
        labelledTerm N S γ ρ σ F g a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  have hI : Ioc N (2*N) ⊆ Icc N (2*N) := Ioc_subset_Icc_self
  rw [← DispLabel.sum_positive_eq hN hQ]
  refine sum_congr rfl fun q _ => ?_
  rw [weightedPairs,mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
  · intro i hi
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
    · exact fun j hj => open_pair hi hj hρ hσ γ F g q
    · intro j _ hj
      simp [labelledTerm,hj]
  · intro i _ hi
    simp [labelledTerm,hi]

end Pascal.Outer
end

end SourceOuterOpen

section SourceOuterExact

/-! The positive orientation of the Poisson pair sum as a complementary-factor sum.
Adapted from the DistributionSwitch DispFourier positive orientation, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma labelledTerm_eq {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (a₀ M : ℕ) (γ : ℕ → ℂ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    labelledTerm N S γ ρ σ F (Poisson.cutJointNZ a₀ M freq cut) a.q a.i a.j a.r₁ a.r₂ a.s₂ =
      if a.b.Coprime a.c then origWeight N γ ρ σ F a *
        ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
          σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
            phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f)
        else 0
      else 0 := by
  by_cases hi : a.i ∈ Ioc N (2*N)
  · by_cases hj : a.j ∈ Ioc N (2*N)
    · by_cases hc : a.i.Coprime a.j
      · have he (s₁ : ℕ) :
            (a.r₁*s₁).Coprime (a.r₂*a.s₂) ∧ a.i.Coprime (a.r₁*s₁) ∧ a.j.Coprime (a.r₂*a.s₂) ↔
              a.b.Coprime a.c ∧ s₁.Coprime a.c := DistributionSwitch.coprime_label hc
        rw [labelledTerm,ite_eq_left ⟨hi,hj,hc⟩,origWeight_apply hρ hσ hF ha hi hj γ]
        by_cases hbc : a.b.Coprime a.c
        · rw [ite_eq_left hbc,mul_sum,mul_sum,mul_sum]
          refine sum_congr rfl fun s₁ _ => ?_
          by_cases hsc : s₁.Coprime a.c
          · rw [ite_eq_left ((he s₁).mpr ⟨hbc,hsc⟩),ite_eq_left hsc,
              cutJointNZ_label hN hQ ha,map_mul]
            ring
          · rw [ite_eq_right (fun h => hsc ((he s₁).mp h).2),ite_eq_right hsc]
            simp
        · rw [ite_eq_right hbc]
          have hz (s₁ : ℕ) := fun h => hbc ((he s₁).mp h).1
          simp only [ite_eq_right (hz _),mul_zero,sum_const_zero]
      · have hbc : ¬ a.b.Coprime a.c := fun h => hc (h.symm.of_dvd
          ((dvd_mul_right a.i a.r₂).trans (dvd_mul_right _ a.s₂)) (dvd_mul_right a.j a.r₁))
        simp [labelledTerm,hc,hbc]
    · simp [labelledTerm,origWeight,hj]
  · simp [labelledTerm,origWeight,hi]

theorem weightedPairs_eq_wordRaw {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M : ℕ) (γ : ℕ → ℂ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    (∑ q ∈ U, γ q * weightedPairs N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q
        (fun q t u i j => if j < i then Poisson.cutJointNZ a₀ M freq cut q t u i j else 0)) =
      wordRaw a₀ M N Q R S (fun q => if q ∈ U then γ q else 0) ρ σ F freq cut := by
  have he := open_positive hN hQ hρ hσ (fun q => if q ∈ U then γ q else 0)
    F (Poisson.cutJointNZ a₀ M freq cut)
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hU] at he
  rw [he,wordRaw]
  exact sum_congr rfl fun _ ha => labelledTerm_eq hN hQ hρ hσ hF ha a₀ M _ freq cut

theorem orientedRaw_eq_wordRaw {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M H : ℕ) (γ : ℕ → ℂ) :
    (∑ q ∈ U, γ q * Poisson.orientedRaw a₀ M H N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q) =
      wordRaw a₀ M N Q R S (fun q => if q ∈ U then γ q else 0) ρ σ F (freqs (2*H))
        (DistributionSwitch.cutoffWeight H) :=
  weightedPairs_eq_wordRaw hN hQ hρ hσ hF hU a₀ M γ _ _

end Pascal.Outer
end

end SourceOuterExact

section SourceOuterNorm

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical
namespace Pascal.Outer

lemma sum_norm_eq_phase (U : Finset ℕ) (g : ℕ → ℂ) :
    ∃ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧ (∑ q ∈ U, ‖g q‖) = ‖∑ q ∈ U, γ q * g q‖ := by
  let γ : ℕ → ℂ := fun q => (‖g q‖:ℂ) / g q
  have he (q : ℕ) : γ q * g q = (‖g q‖:ℂ) := by
    by_cases h : g q = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  refine ⟨γ,?_,?_⟩
  · intro q
    by_cases h : g q = 0
    · simp [γ,h]
    · simp only [γ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr le_rfl
  · simp_rw [he]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

theorem orientedRaw_norm_le {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M H : ℕ) {D : ℝ}
    (hw : ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*H)) (DistributionSwitch.cutoffWeight H)‖ ≤ D) :
    (∑ q ∈ U, ‖Poisson.orientedRaw a₀ M H N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q‖) ≤ D := by
  obtain ⟨γ,hγ,he⟩ := sum_norm_eq_phase U (Poisson.orientedRaw a₀ M H N (bulkT R S)
    (splitWeight R S (fun r s => ρ r*σ s)) F)
  rw [he,orientedRaw_eq_wordRaw hN hQ hρ hσ hF hU]
  apply hw
  intro q
  split
  · exact hγ q
  · simp

lemma odd_of_shortWeight {N X K : ℕ} {F : ℕ → ℝ} (hF : ShortWeight X N K F)
    (hK : 2 < Real.log X ^ K) : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i := by
  intro i hi hfi
  refine Nat.not_even_iff_odd.mp fun he => ?_
  have h := hF.rough i hi hfi 2 Nat.prime_two (even_iff_two_dvd.mp he)
  exact hK.not_ge (by simpa using h)

end Pascal.Outer
end

end SourceOuterNorm
