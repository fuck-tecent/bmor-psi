import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared17
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib

section

namespace B33RamanujanZeroSum

open Finset B33RamanujanMass
open scoped Classical
noncomputable section

def boxPairs (B T : ℕ) : Finset (ℕ×ℕ) := Ico T (B*T) ×ˢ Ico T (B*T)

def pairMass (H : ℕ) (a b : ℕ×ℕ) : ℕ :=
  ((shortProduct a).gcd (shortProduct b))^2*
    frequencyMass H (shortProduct a)*frequencyMass H (shortProduct b)

def shortKernel (B T H : ℕ) : ℝ :=
  ∑ a∈boxPairs B T,∑ b∈boxPairs B T,
    (pairMass H a b:ℝ)/((shortProduct a:ℝ)*(shortProduct b:ℝ))

private theorem box_subset (B T : ℕ) (hT : 0<T) :
    boxPairs B T⊆shortPairs (B*T) := by
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  obtain ⟨h₁T,h₁U⟩ := mem_Ico.mp h₁
  obtain ⟨h₂T,h₂U⟩ := mem_Ico.mp h₂
  exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hT.trans_le h₁T,h₁U.le⟩,
    mem_Ioc.mpr ⟨hT.trans_le h₂T,h₂U.le⟩⟩

private theorem shortProduct_lower {B T : ℕ} {a : ℕ×ℕ} (ha : a∈boxPairs B T) :
    T^2 ≤ shortProduct a := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  simpa only [pow_two,shortProduct] using
    Nat.mul_le_mul (mem_Ico.mp h₁).1 (mem_Ico.mp h₂).1

theorem shortKernel_nonneg (B T H : ℕ) : 0 ≤ shortKernel B T H := by
  unfold shortKernel
  positivity

theorem shortKernel_bound (B T H F : ℕ) (hT : 0<T)
    (hτ : ∀ n∈Ioc 0 ((B*T)^2),n.divisors.card≤F) :
    shortKernel B T H≤(B:ℝ)^6*(F:ℝ)^4*(H:ℝ)^2*(T:ℝ)^2 := by
  have hT₀ : (0:ℝ)<T := by exact_mod_cast hT
  have hsub := box_subset B T hT
  have hmass : (∑ a∈boxPairs B T,∑ b∈boxPairs B T,pairMass H a b)≤F^4*H^2*(B*T)^6 := by
    calc
      _ ≤ ∑ a∈boxPairs B T,∑ b∈shortPairs (B*T),pairMass H a b := by
        apply sum_le_sum
        intro a _
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ a∈shortPairs (B*T),∑ b∈shortPairs (B*T),pairMass H a b :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := short_frequency_mass (B*T) H F hτ
  have hmassR : (∑ a∈boxPairs B T,∑ b∈boxPairs B T,(pairMass H a b:ℝ))≤
      (F:ℝ)^4*(H:ℝ)^2*((B:ℝ)*(T:ℝ))^6 := by exact_mod_cast hmass
  unfold shortKernel
  calc
    _ ≤ ∑ a∈boxPairs B T,∑ b∈boxPairs B T,(pairMass H a b:ℝ)/(T:ℝ)^4 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      have h₁ : (T:ℝ)^2 ≤ shortProduct a := by exact_mod_cast shortProduct_lower ha
      have h₂ : (T:ℝ)^2 ≤ shortProduct b := by exact_mod_cast shortProduct_lower hb
      have hd : (T:ℝ)^4≤(shortProduct a:ℝ)*(shortProduct b:ℝ) := by
        calc
          _ = (T:ℝ)^2*(T:ℝ)^2 := by ring
          _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hT₀ _) hd
    _ = (∑ a∈boxPairs B T,∑ b∈boxPairs B T,(pairMass H a b:ℝ))/(T:ℝ)^4 := by
      simp only [sum_div]
    _ ≤ ((F:ℝ)^4*(H:ℝ)^2*((B:ℝ)*(T:ℝ))^6)/(T:ℝ)^4 :=
      div_le_div_of_nonneg_right hmassR (by positivity)
    _ = _ := by field_simp [ne_of_gt hT₀] <;> ring

theorem dyadic_reciprocal_square (Q : ℕ) (hQ : 0<Q) :
    (∑ q∈Ico Q (2*Q),(1:ℝ)/(q:ℝ)^2)≤1/(Q:ℝ) := by
  have hQ₀ : (0:ℝ)<Q := by exact_mod_cast hQ
  have hc : (Ico Q (2*Q)).card=Q := by simp only [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ _q∈Ico Q (2*Q),(1:ℝ)/(Q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (pow_pos hQ₀ _)
        (pow_le_pow_left₀ hQ₀.le (by exact_mod_cast (mem_Ico.mp hq).1) 2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; field_simp [ne_of_gt hQ₀] <;> ring

theorem dyadic_reciprocal (S : ℕ) (hS : 0<S) :
    (∑ s∈Ico S (2*S),(1:ℝ)/(s:ℝ))≤1 := by
  have hS₀ : (0:ℝ)<S := by exact_mod_cast hS
  have hc : (Ico S (2*S)).card=S := by simp only [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ _s∈Ico S (2*S),(1:ℝ)/(S:ℝ) := by
      apply sum_le_sum
      intro s hs
      exact one_div_le_one_div_of_le hS₀ (by exact_mod_cast (mem_Ico.mp hs).1)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; field_simp [ne_of_gt hS₀]

def zeroEnvelope (Q S B T H : ℕ) (Y : ℝ) : ℝ :=
  ∑ q∈Ico Q (2*Q),∑ s∈Ico S (2*S),Y^2/((q:ℝ)^2*s)*shortKernel B T H

theorem zeroEnvelope_bound (Q S B T H F : ℕ) (Y : ℝ)
    (hQ : 0<Q) (hS : 0<S) (hT : 0<T)
    (hτ : ∀ n∈Ioc 0 ((B*T)^2),n.divisors.card≤F) :
    zeroEnvelope Q S B T H Y≤(B:ℝ)^6*(F:ℝ)^4*(H:ℝ)^2*Y^2*(T:ℝ)^2/(Q:ℝ) := by
  have he : zeroEnvelope Q S B T H Y=
      (∑ q∈Ico Q (2*Q),(1:ℝ)/(q:ℝ)^2)*
        (∑ s∈Ico S (2*S),(1:ℝ)/(s:ℝ))*Y^2*shortKernel B T H := by
    unfold zeroEnvelope
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  calc
    _ ≤ (1/(Q:ℝ))*1*Y^2*((B:ℝ)^6*(F:ℝ)^4*(H:ℝ)^2*(T:ℝ)^2) := by
      apply mul_le_mul _ (shortKernel_bound B T H F hT hτ) (shortKernel_nonneg _ _ _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg Y)
      exact mul_le_mul (dyadic_reciprocal_square Q hQ) (dyadic_reciprocal S hS)
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring

end
end B33RamanujanZeroSum

end

section

namespace B33ActualLabelEnvelopes

open Finset B33ActualCorrelation B33RamanujanMass B33RamanujanZeroSum
open scoped Classical
noncomputable section

def allLabels (T H : ℕ) : Finset Label := shortPairs T ×ˢ Ioc 0 H
def boxLabels (B T H : ℕ) : Finset Label := boxPairs B T ×ˢ Ioc 0 H

theorem label_geometry {B T H : ℕ} {j : Label} (hj : j ∈ boxLabels B T H) :
    T ≤ j.1.1 ∧ j.1.1 < B*T ∧ T ≤ j.1.2 ∧ j.1.2 < B*T ∧ 0 < j.2 ∧ j.2 ≤ H := by
  obtain ⟨ha,hh⟩ := mem_product.mp hj
  obtain ⟨ht,hv⟩ := mem_product.mp ha
  exact ⟨(mem_Ico.mp ht).1,(mem_Ico.mp ht).2,(mem_Ico.mp hv).1,(mem_Ico.mp hv).2,
    (mem_Ioc.mp hh).1,(mem_Ioc.mp hh).2⟩

theorem label_determinant_size {B T H q : ℕ} {j k : Label}
    (hj : j ∈ boxLabels B T H) (hk : k ∈ boxLabels B T H)
    (hsize : 2*H*(B*T)^2 < q) :
    |B33CompletedPhaseArithmetic.determinant (j.2:ℤ) (k.2:ℤ)
      (j.1.1:ℤ) (j.1.2:ℤ) (k.1.1:ℤ) (k.1.2:ℤ)| < (q:ℤ) := by
  have hjg := label_geometry hj
  have hkg := label_geometry hk
  have hh (n r : ℕ) (hn : n ≤ r) : |(n:ℤ)| ≤ (r:ℤ) := by
    simpa only [Int.abs_natCast] using (show (n:ℤ) ≤ r by exact_mod_cast hn)
  apply (B33CompletedPhaseArithmetic.abs_determinant_le
    (hh _ _ hjg.2.2.2.2.2) (hh _ _ hkg.2.2.2.2.2)
    (hh _ _ hjg.2.1.le) (hh _ _ hjg.2.2.2.1.le)
    (hh _ _ hkg.2.1.le) (hh _ _ hkg.2.2.2.1.le)).trans_lt
  exact_mod_cast hsize

theorem short_tau_of_complete_tau (B T m F : ℕ) (hm : 0 < m)
    (hτ : ∀ n ∈ Ioc 0 (m*(B*T)^2),n.divisors.card ≤ F) :
    ∀ n ∈ Ioc 0 ((B*T)^2),n.divisors.card ≤ F := by
  intro n hn
  apply hτ n
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
    (mem_Ioc.mp hn).2.trans (Nat.le_mul_of_pos_left _ hm)⟩

theorem pair_tau_bounds {B T H m F : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hτ : ∀ n ∈ Ioc 0 (m*(B*T)^2),n.divisors.card ≤ F)
    {j k : Label} (hj : j ∈ boxLabels B T H) (hk : k ∈ boxLabels B T H) :
    (m*(j.1.1*k.1.1)).divisors.card ≤ F ∧ (j.1.2*k.1.2).divisors.card ≤ F := by
  have hjg := label_geometry hj
  have hkg := label_geometry hk
  have hM : m*(j.1.1*k.1.1) ∈ Ioc 0 (m*(B*T)^2) := by
    refine mem_Ioc.mpr ⟨Nat.mul_pos hm (Nat.mul_pos (hT.trans_le hjg.1) (hT.trans_le hkg.1)),?_⟩
    simpa only [pow_two] using Nat.mul_le_mul_left m (Nat.mul_le_mul hjg.2.1.le hkg.2.1.le)
  have hN : j.1.2*k.1.2 ∈ Ioc 0 ((B*T)^2) := by
    refine mem_Ioc.mpr ⟨Nat.mul_pos (hT.trans_le hjg.2.2.1) (hT.trans_le hkg.2.2.1),?_⟩
    simpa only [pow_two] using Nat.mul_le_mul hjg.2.2.2.1.le hkg.2.2.2.1.le
  exact ⟨hτ _ hM,short_tau_of_complete_tau B T m F hm hτ _ hN⟩

def sqrtMass (H n : ℕ) : ℝ := ∑ h ∈ Ioc 0 H,Real.sqrt (h.gcd n:ℝ)

def offAtom (j k : Label) : ℝ :=
  ((shortProduct j.1).gcd (shortProduct k.1):ℝ)*
    Real.sqrt (j.2.gcd (shortProduct j.1):ℝ)*Real.sqrt (k.2.gcd (shortProduct k.1):ℝ)

def zeroAtom (j k : Label) : ℝ :=
  (((((shortProduct j.1).gcd (shortProduct k.1))^2*
    (j.2.gcd (shortProduct j.1)*k.2.gcd (shortProduct k.1)):ℕ):ℝ)/
    ((shortProduct j.1:ℝ)*(shortProduct k.1:ℝ)))

theorem box_labels_subset (B T H : ℕ) (hT : 0 < T) :
    boxLabels B T H ⊆ allLabels (B*T) H := by
  intro j hj
  obtain ⟨ha,hh⟩ := mem_product.mp hj
  obtain ⟨ht,hv⟩ := mem_product.mp ha
  exact mem_product.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨hT.trans_le (mem_Ico.mp ht).1,(mem_Ico.mp ht).2.le⟩,
      mem_Ioc.mpr ⟨hT.trans_le (mem_Ico.mp hv).1,(mem_Ico.mp hv).2.le⟩⟩,hh⟩

private theorem pair_sum_subset (J K : Finset Label) (hJK : J ⊆ K)
    (f : Label → Label → ℝ) (hf : ∀ j k,0 ≤ f j k) :
    (∑ j ∈ J,∑ k ∈ J,f j k) ≤ ∑ j ∈ K,∑ k ∈ K,f j k := by
  calc
    _ ≤ ∑ j ∈ K,∑ k ∈ J,f j k :=
      sum_le_sum_of_subset_of_nonneg hJK (fun j _ _ => sum_nonneg (fun k _ => hf j k))
    _ ≤ _ := sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg hJK (fun k _ _ => hf j k))

theorem off_frequency_sum (H : ℕ) (a b : ℕ×ℕ) :
    (∑ h ∈ Ioc 0 H,∑ h' ∈ Ioc 0 H,offAtom (a,h) (b,h')) =
      ((shortProduct a).gcd (shortProduct b):ℝ)*sqrtMass H (shortProduct a)*sqrtMass H (shortProduct b) := by
  unfold offAtom sqrtMass
  symm
  calc
    _ = ((shortProduct a).gcd (shortProduct b):ℝ)*
        ((∑ h ∈ Ioc 0 H,Real.sqrt (h.gcd (shortProduct a):ℝ))*
          (∑ h' ∈ Ioc 0 H,Real.sqrt (h'.gcd (shortProduct b):ℝ))) := by ring
    _ = _ := by
      rw [Finset.sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro h' _
      ring

theorem off_label_bound (B T H : ℕ) {F : ℝ} (hT : 0 < T) (hF : 0 ≤ F)
    (J : Finset Label) (hJ : J ⊆ boxLabels B T H)
    (hτ : ∀ n ∈ Ioc 0 ((B*T)^2),(n.divisors.card:ℝ) ≤ F) :
    (∑ j ∈ J,∑ k ∈ J,offAtom j k) ≤
      F^4*(H:ℝ)^2*((B*T:ℕ):ℝ)^4*(harmonic ((B*T)^2):ℝ) := by
  have he : (∑ j ∈ allLabels (B*T) H,∑ k ∈ allLabels (B*T) H,offAtom j k) =
      ∑ a ∈ shortPairs (B*T),∑ b ∈ shortPairs (B*T),
        ((shortProduct a).gcd (shortProduct b):ℝ)*sqrtMass H (shortProduct a)*sqrtMass H (shortProduct b) := by
    unfold allLabels
    simp only [sum_product]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    exact off_frequency_sum H a b
  calc
    _ ≤ ∑ j ∈ allLabels (B*T) H,∑ k ∈ allLabels (B*T) H,offAtom j k :=
      pair_sum_subset J _ (hJ.trans (box_labels_subset B T H hT)) _ (by intro j k; unfold offAtom; positivity)
    _ = _ := he
    _ ≤ _ := B33OffDiagonalMass.offDiagonal_gcd_sum (B*T) H hF hτ

theorem zero_frequency_sum (H : ℕ) (a b : ℕ×ℕ) :
    (∑ h ∈ Ioc 0 H,∑ h' ∈ Ioc 0 H,zeroAtom (a,h) (b,h')) =
      (pairMass H a b:ℝ)/((shortProduct a:ℝ)*(shortProduct b:ℝ)) := by
  let N (h h' : ℕ) := ((shortProduct a).gcd (shortProduct b))^2*
    (h.gcd (shortProduct a)*h'.gcd (shortProduct b))
  have hI : Ioc 0 H=Icc 1 H := by ext h; simp only [mem_Ioc,mem_Icc]; omega
  have hn : (∑ h ∈ Ioc 0 H,∑ h' ∈ Ioc 0 H,N h h')=pairMass H a b := by
    dsimp only [N]
    unfold pairMass frequencyMass
    rw [hI]
    simp only [mul_sum,sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro h' _
    ring
  have hr : (∑ h ∈ Ioc 0 H,∑ h' ∈ Ioc 0 H,(N h h':ℝ))=(pairMass H a b:ℝ) := by
    exact_mod_cast hn
  unfold zeroAtom
  change (∑ h ∈ Ioc 0 H,∑ h' ∈ Ioc 0 H,(N h h':ℝ)/
    ((shortProduct a:ℝ)*(shortProduct b:ℝ))) = _
  simp_rw [←sum_div]
  rw [hr]

theorem zero_label_bound (B T H F : ℕ) (hT : 0 < T)
    (J : Finset Label) (hJ : J ⊆ boxLabels B T H)
    (hτ : ∀ n ∈ Ioc 0 ((B*T)^2),n.divisors.card ≤ F) :
    (∑ j ∈ J,∑ k ∈ J,zeroAtom j k) ≤
      (B:ℝ)^6*(F:ℝ)^4*(H:ℝ)^2*(T:ℝ)^2 := by
  have he : (∑ j ∈ boxLabels B T H,∑ k ∈ boxLabels B T H,zeroAtom j k)=shortKernel B T H := by
    unfold boxLabels shortKernel
    simp only [sum_product]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    exact zero_frequency_sum H a b
  calc
    _ ≤ ∑ j ∈ boxLabels B T H,∑ k ∈ boxLabels B T H,zeroAtom j k :=
      pair_sum_subset J _ hJ _ (by intro j k; unfold zeroAtom; positivity)
    _ = shortKernel B T H := he
    _ ≤ _ := shortKernel_bound B T H F hT hτ

end
end B33ActualLabelEnvelopes

end

section

namespace B33ActualCorrEstimate

open Finset B33ActualCorrelation B33CorrelationExpansion B33ActualDiagonalMass
open B33ActualPhysicalPairBound B33ActualLabelEnvelopes B33PhysicalFiberCount
open B33RamanujanMass B33WindowDilation B33FixedMajorant
open scoped Classical FourierTransform SchwartzMap
noncomputable section

set_option maxHeartbeats 800000 in

theorem actual_corr_estimate :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ (q s B T H F : ℕ),q.Prime → 0 < s → 1 ≤ B → 0 < T →
      ∀ (Y : ℝ) (hY : 1 ≤ Y) (J : Finset Label) (coef : Label → ℂ)
        (A Z : ℕ → ℤ) (κ a₀ : ℤ),
      J ⊆ boxLabels B T H → (∀ j ∈ J,‖coef j‖ ≤ 1) →
      IsUnit (κ:ZMod (q*s)) →
      (∀ j ∈ J,((q*s)*j.1.1).Coprime j.1.2) →
      (∀ j ∈ J,IsCoprime (((q*s)*j.1.1:ℕ):ℤ) (A j.1.1)) →
      (∀ j ∈ J,IsCoprime (j.1.2:ℤ) (Z j.1.2)) →
      (∀ j ∈ J,A j.1.1 ≡ a₀ [ZMOD (q:ℤ)]) →
      (∀ j ∈ J,(Z j.1.2:ZMod (q*s))=(κ:ZMod (q*s))*(A j.1.1:ZMod (q*s))) →
      (∀ n ∈ Ioc 0 ((q*s)*(B*T)^2),n.divisors.card ≤ F) →
      2*H*(B*T)^2 < q →
      actualCorr (q*s) κ Y (zero_lt_one.trans_le hY) J coef A Z ≤
        450*(F:ℝ)^3*H*((B*T:ℕ):ℝ)^2*Y*(1+Y/((q*s:ℕ):ℝ))+
        C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(F:ℝ)^6*Real.sqrt q*s*
          ((B*T:ℕ):ℝ)^6*H^2*(harmonic ((B*T)^2):ℝ)+
        ‖(𝓕 majorant) 0‖^2*Y^2/((q:ℝ)^2*s)*
          ((B:ℝ)^6*(F:ℝ)^4*H^2*T^2) := by
  obtain ⟨C,D,hC,hD,hPair⟩ := actual_physical_pair_bound
  refine ⟨C,D,hC,hD,?_⟩
  intro q s B T H F hq hs hB hT Y hY J coef A Z κ a₀ hJ hcoef hκ hrow hA hZ hAq htarget hτ hsize
  have hm : 0 < q*s := Nat.mul_pos hq.pos hs
  letI : NeZero (q*s) := ⟨hm.ne'⟩
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  have hmr : (0:ℝ) < (q*s:ℕ) := by exact_mod_cast hm
  let U : ℕ := B*T
  let P (j k : Label) : ℂ :=
    pairMoment (physicalBox Y ×ˢ physicalBox Y) (weight (q*s) κ Y hY₀) (phase (q*s) A Z) j k
  let C₀ : ℝ := C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(F:ℝ)^2*Real.sqrt q*s*(U:ℝ)^2
  let Z₀ : ℝ := ‖(𝓕 majorant) 0‖^2*Y^2/((q:ℝ)^2*s)
  let D₀ : ℝ := (2*(F:ℝ)^3*H*(U:ℝ)^2)*(225*Y*(1+Y/((q*s:ℕ):ℝ)))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hZ₀ : 0 ≤ Z₀ := by dsimp only [Z₀]; positivity
  have hAtoms (j k : Label) : 0 ≤ offAtom j k ∧ 0 ≤ zeroAtom j k := by
    constructor <;> first | (unfold offAtom; positivity) | (unfold zeroAtom; positivity)
  have hτShort := short_tau_of_complete_tau B T (q*s) F hm hτ
  have hτShortR : ∀ n ∈ Ioc 0 ((B*T)^2),(n.divisors.card:ℝ) ≤ (F:ℝ) := by
    intro n hn
    exact_mod_cast hτShort n hn
  have hvalid : ∀ j ∈ J,0 < j.1.1 ∧ 0 < j.1.2 ∧ ((q*s)*j.1.1).Coprime j.1.2 := by
    intro j hj
    have hg := label_geometry (hJ hj)
    exact ⟨hT.trans_le hg.1,hT.trans_le hg.2.2.1,hrow j hj⟩
  have hDiag : (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then ‖P j k‖ else 0) ≤ D₀ := by
    exact actual_diagonal_bound (B*T) H F J A Z κ hY hmr le_rfl hκ
      (hJ.trans (box_labels_subset B T H hT)) hτShort hvalid htarget
  have hOff (j : Label) (hj : j ∈ J) (k : Label) (hk : k ∈ J) (hnot : ¬isDiagonal j k) :
      ‖P j k‖ ≤ C₀*offAtom j k+Z₀*zeroAtom j k := by
    have gj := label_geometry (hJ hj)
    have gk := label_geometry (hJ hk)
    have ht := hT.trans_le gj.1
    have hv := hT.trans_le gj.2.2.1
    have ht' := hT.trans_le gk.1
    have hv' := hT.trans_le gk.2.2.1
    letI : NeZero (j.1.1*k.1.1) := ⟨(Nat.mul_pos ht ht').ne'⟩
    letI : NeZero (j.1.2*k.1.2) := ⟨(Nat.mul_pos hv hv').ne'⟩
    letI : NeZero ((q*s)*(j.1.1*k.1.1)) := ⟨(Nat.mul_pos hm (Nat.mul_pos ht ht')).ne'⟩
    letI : NeZero ((q*s)*(j.1.2*k.1.2)) := ⟨(Nat.mul_pos hm (Nat.mul_pos hv hv')).ne'⟩
    have hc := hrow j hj
    have hc' := hrow k hk
    have hcomplete : (q*s).Coprime (j.1.2*k.1.2) :=
      (hc.coprime_dvd_left (dvd_mul_right (q*s) j.1.1)).mul_right
        (hc'.coprime_dvd_left (dvd_mul_right (q*s) k.1.1))
    have hcomp := short_period_comparable (m:=q*s) (t:=j.1.1) (v:=j.1.2)
      (t':=k.1.1) (v':=k.1.2) hY₀ hTr hBr
      (by exact_mod_cast gj.1) (by exact_mod_cast gj.2.2.1)
      (by exact_mod_cast gk.1) (by exact_mod_cast gk.2.2.1)
      (by exact_mod_cast gj.2.1.le) (by exact_mod_cast gj.2.2.2.1.le)
      (by exact_mod_cast gk.2.1.le) (by exact_mod_cast gk.2.2.2.1.le)
    have htau := pair_tau_bounds hT hm hτ (hJ hj) (hJ hk)
    have hneq : B33CompletedPhaseArithmetic.determinant (j.2:ℤ) (k.2:ℤ)
        (j.1.1:ℤ) (j.1.2:ℤ) (k.1.1:ℤ) (k.1.2:ℤ) ≠ 0 :=
      fun he => hnot ((isDiagonal_iff j k).2 he)
    have hp := hPair (q:=q) (S:=s) (t:=j.1.1) (v:=j.1.2) (t':=k.1.1) (v':=k.1.2)
      (a:=A j.1.1) (a':=A k.1.1) (b:=Z j.1.2) (b':=Z k.1.2)
      (h:=j.2) (h':=k.2) (κ:=κ) (F:=(F:ℝ)) (T:=(U:ℝ)) (Y:=Y) (K:=(B:ℝ)^2)
      hq hs ht hv ht' hv' hc hc' hcomplete (hA j hj) (hA k hk) (hZ j hj) (hZ k hk)
      ((hAq j hj).trans (hAq k hk).symm) (label_determinant_size (hJ hj) (hJ hk) hsize) hneq
      (Nat.cast_nonneg F) (Nat.cast_nonneg U) hY₀ (one_le_pow₀ hBr)
      (by exact_mod_cast gj.2.1.le) (by exact_mod_cast gj.2.2.2.1.le)
      (by exact_mod_cast gk.2.1.le) (by exact_mod_cast gk.2.2.2.1.le)
      (by exact_mod_cast htau.1) (by exact_mod_cast htau.2) hcomp.1 hcomp.2
    change ‖pairMoment _ _ _ j k‖ ≤ _
    rw [pairMoment_to_physical hm ht hv ht' hv' hc hc' hcomplete A Z κ Y hY₀ hκ
      (htarget j hj) (htarget k hk)]
    dsimp only at hp
    simp only [Int.gcd_def,Int.natAbs_natCast] at hp
    convert hp using 1 <;>
      (dsimp only [C₀,Z₀,U,offAtom,zeroAtom,shortProduct] <;> push_cast <;> ring)
  have hOffSum : (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then 0 else ‖P j k‖) ≤
      C₀*(∑ j ∈ J,∑ k ∈ J,offAtom j k)+Z₀*(∑ j ∈ J,∑ k ∈ J,zeroAtom j k) := by
    calc
      _ ≤ ∑ j ∈ J,∑ k ∈ J,(C₀*offAtom j k+Z₀*zeroAtom j k) := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro k hk
        split
        · exact add_nonneg (mul_nonneg hC₀ (hAtoms j k).1) (mul_nonneg hZ₀ (hAtoms j k).2)
        · exact hOff j hj k hk ‹¬isDiagonal j k›
      _ = _ := by simp only [sum_add_distrib,mul_sum]
  have hSplit : (∑ j ∈ J,∑ k ∈ J,‖P j k‖) =
      (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then ‖P j k‖ else 0)+
        (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then 0 else ‖P j k‖) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hd : isDiagonal j k <;> simp only [hd,ite_true,ite_false,add_zero,zero_add]
  have hOffMass := off_label_bound B T H hT (Nat.cast_nonneg F) J hJ hτShortR
  have hZeroMass := zero_label_bound B T H F hT J hJ hτShort
  calc
    _ ≤ ∑ j ∈ J,∑ k ∈ J,‖P j k‖ := actual_corr_le_pair_norms (q*s) κ Y hY₀ J coef A Z hcoef
    _ = _ := hSplit
    _ ≤ D₀+(C₀*(∑ j ∈ J,∑ k ∈ J,offAtom j k)+Z₀*(∑ j ∈ J,∑ k ∈ J,zeroAtom j k)) := add_le_add hDiag hOffSum
    _ ≤ D₀+(C₀*((F:ℝ)^4*(H:ℝ)^2*((B*T:ℕ):ℝ)^4*(harmonic ((B*T)^2):ℝ))+
        Z₀*((B:ℝ)^6*(F:ℝ)^4*(H:ℝ)^2*(T:ℝ)^2)) := by
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hOffMass hC₀)
        (mul_le_mul_of_nonneg_left hZeroMass hZ₀))
    _ = _ := by
      dsimp only [D₀,C₀,Z₀,U]
      push_cast
      ring

end
end B33ActualCorrEstimate

end

section

namespace B33OuterBoxMass

open Finset
open scoped Classical
noncomputable section

theorem dyadic_card (Q : ℕ) : (Ico Q (2*Q)).card=Q := by
  simp only [Nat.card_Ico]
  omega

theorem sum_subset_box (Q S : ℕ) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (f : ℕ → ℕ → ℝ) (hf : ∀ q s,0 ≤ f q s) :
    (∑ q ∈ Qidx,∑ s ∈ Sidx q,f q s) ≤
      ∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),f q s := by
  calc
    _ ≤ ∑ q ∈ Qidx,∑ s ∈ Ico S (2*S),f q s :=
      sum_le_sum (fun q hq => sum_le_sum_of_subset_of_nonneg (hSidx q hq)
        (fun s _ _ => hf q s))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQidx
      (fun q _ _ => sum_nonneg (fun s _ => hf q s))

theorem dyadic_s_sum (S : ℕ) :
    (∑ s ∈ Ico S (2*S),(s:ℝ)) ≤ 2*(S:ℝ)^2 := by
  calc
    _ ≤ ∑ _s ∈ Ico S (2*S),2*(S:ℝ) := by
      apply sum_le_sum
      intro s hs
      exact_mod_cast (mem_Ico.mp hs).2.le
    _ = _ := by rw [sum_const,nsmul_eq_mul,dyadic_card]; push_cast; ring

theorem dyadic_sqrt_sum (Q : ℕ) :
    (∑ q ∈ Ico Q (2*Q),Real.sqrt (q:ℝ)) ≤ 2*(Q:ℝ)*Real.sqrt (Q:ℝ) := by
  have hpoint (q : ℕ) (hq : q ∈ Ico Q (2*Q)) :
      Real.sqrt (q:ℝ) ≤ 2*Real.sqrt (Q:ℝ) := by
    calc
      _ ≤ Real.sqrt (4*(Q:ℝ)) := Real.sqrt_le_sqrt (by
        have hqR : (q:ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast (mem_Ico.mp hq).2.le
        linarith only [hqR,Nat.cast_nonneg (α:=ℝ) Q])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  calc
    _ ≤ ∑ _q ∈ Ico Q (2*Q),2*Real.sqrt (Q:ℝ) := sum_le_sum hpoint
    _ = _ := by rw [sum_const,nsmul_eq_mul,dyadic_card]; ring

theorem sqrt_times_s_mass (Q S : ℕ) (hQ : 0 < Q) (hS : 0 < S)
    (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) :
    (∑ q ∈ Qidx,∑ s ∈ Sidx q,Real.sqrt (q:ℝ)*(s:ℝ)) ≤
      4*(Q:ℝ)^(3/2:ℝ)*(S:ℝ)^2 := by
  have hQ₀ : (0:ℝ) < Q := by exact_mod_cast hQ
  have hfull : (∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),Real.sqrt (q:ℝ)*(s:ℝ))=
      (∑ q ∈ Ico Q (2*Q),Real.sqrt (q:ℝ))*(∑ s ∈ Ico S (2*S),(s:ℝ)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
  have hpow : (Q:ℝ)*Real.sqrt (Q:ℝ)=(Q:ℝ)^(3/2:ℝ) := by
    calc
      _ = (Q:ℝ)^1*(Q:ℝ)^(1/2:ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
      _ = (Q:ℝ)^(1+1/2:ℝ) := (Real.rpow_add hQ₀ _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ ∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),Real.sqrt (q:ℝ)*(s:ℝ) :=
      sum_subset_box Q S Qidx Sidx hQidx hSidx _ (fun q s => by positivity)
    _ = _ := hfull
    _ ≤ (2*(Q:ℝ)*Real.sqrt (Q:ℝ))*(2*(S:ℝ)^2) :=
      mul_le_mul (dyadic_sqrt_sum Q) (dyadic_s_sum S)
        (sum_nonneg (fun s _ => Nat.cast_nonneg s)) (by positivity)
    _ = _ := by rw [show 2*(Q:ℝ)*Real.sqrt (Q:ℝ)=2*((Q:ℝ)*Real.sqrt (Q:ℝ)) by ring,hpow]; ring

theorem reciprocal_mass (Q S : ℕ) (hQ : 0 < Q) (hS : 0 < S)
    (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) :
    (∑ q ∈ Qidx,∑ s ∈ Sidx q,(1:ℝ)/((q:ℝ)^2*s)) ≤ 1/(Q:ℝ) := by
  have hfull : (∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),(1:ℝ)/((q:ℝ)^2*s))=
      (∑ q ∈ Ico Q (2*Q),(1:ℝ)/(q:ℝ)^2)*
        (∑ s ∈ Ico S (2*S),(1:ℝ)/(s:ℝ)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  calc
    _ ≤ ∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),(1:ℝ)/((q:ℝ)^2*s) :=
      sum_subset_box Q S Qidx Sidx hQidx hSidx _ (fun q s => by positivity)
    _ = _ := hfull
    _ ≤ (1/(Q:ℝ))*1 := mul_le_mul
      (B33RamanujanZeroSum.dyadic_reciprocal_square Q hQ)
      (B33RamanujanZeroSum.dyadic_reciprocal S hS)
      (sum_nonneg (fun s _ => by positivity)) (by positivity)
    _ = _ := mul_one _

theorem fibre_mass (Q S : ℕ) (hQ : 0 < Q) (hS : 0 < S)
    (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ q ∈ Qidx,∑ s ∈ Sidx q,Y*(1+Y/((q:ℝ)*s))) ≤
      (Q:ℝ)*S*Y*(1+Y/((Q:ℝ)*S)) := by
  have hQ₀ : (0:ℝ) < Q := by exact_mod_cast hQ
  have hS₀ : (0:ℝ) < S := by exact_mod_cast hS
  calc
    _ ≤ ∑ q ∈ Ico Q (2*Q),∑ s ∈ Ico S (2*S),Y*(1+Y/((q:ℝ)*s)) :=
      sum_subset_box Q S Qidx Sidx hQidx hSidx _ (fun q s => by positivity)
    _ ≤ ∑ _q ∈ Ico Q (2*Q),∑ _s ∈ Ico S (2*S),Y*(1+Y/((Q:ℝ)*S)) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro s hs
      have hprod : (Q:ℝ)*S ≤ (q:ℝ)*s := mul_le_mul
        (by exact_mod_cast (mem_Ico.mp hq).1) (by exact_mod_cast (mem_Ico.mp hs).1)
        hS₀.le (Nat.cast_nonneg q)
      have hf := div_le_div_of_nonneg_left hY (mul_pos hQ₀ hS₀) hprod
      have hadd : 1+Y/((q:ℝ)*s) ≤ 1+Y/((Q:ℝ)*S) := by linarith only [hf]
      exact mul_le_mul_of_nonneg_left hadd hY
    _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,dyadic_card,dyadic_card]; ring

end
end B33OuterBoxMass

end

section

namespace B33ActualCorrOuter

open Finset B33ActualCorrEstimate B33ActualCorrelation B33ActualLabelEnvelopes
open B33FixedMajorant B33OuterBoxMass
open scoped Classical FourierTransform
noncomputable section

structure CorrData (q s B T H : ℕ) where
  labels : Finset Label
  coeff : Label → ℂ
  leftTarget : ℕ → ℤ
  rightTarget : ℕ → ℤ
  slope : ℤ
  commonQ : ℤ
  support : labels ⊆ boxLabels B T H
  coeff_bound : ∀ j ∈ labels,‖coeff j‖ ≤ 1
  slope_unit : IsUnit (slope:ZMod (q*s))
  row_coprime : ∀ j ∈ labels,((q*s)*j.1.1).Coprime j.1.2
  left_unit : ∀ j ∈ labels,IsCoprime (((q*s)*j.1.1:ℕ):ℤ) (leftTarget j.1.1)
  right_unit : ∀ j ∈ labels,IsCoprime (j.1.2:ℤ) (rightTarget j.1.2)
  common_q : ∀ j ∈ labels,leftTarget j.1.1 ≡ commonQ [ZMOD (q:ℤ)]
  compatible : ∀ j ∈ labels,(rightTarget j.1.2:ZMod (q*s))=
    (slope:ZMod (q*s))*(leftTarget j.1.1:ZMod (q*s))

def CorrData.value {q s B T H : ℕ} (d : CorrData q s B T H) (Y : ℝ) (hY : 0 < Y) : ℝ :=
  actualCorr (q*s) d.slope Y hY d.labels d.coeff d.leftTarget d.rightTarget

set_option maxHeartbeats 800000 in

theorem actual_corr_outer :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ (Q S B T H F : ℕ),
      0 < Q → 0 < S → 1 ≤ B → 0 < T →
      ∀ (Y : ℝ) (hY : 1 ≤ Y) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      (∀ q ∈ Qidx,q.Prime) →
      (∀ n ∈ Ioc 0 (4*Q*S*(B*T)^2),n.divisors.card ≤ F) →
      2*H*(B*T)^2 < Q → ∀ data : ∀ q s : ℕ,CorrData q s B T H,
      (∑ q ∈ Qidx,∑ s ∈ Sidx q,(data q s).value Y (zero_lt_one.trans_le hY)) ≤
        450*(F:ℝ)^3*H*((B*T:ℕ):ℝ)^2*
          ((Q:ℝ)*S*Y*(1+Y/((Q:ℝ)*S)))+
        4*C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(F:ℝ)^6*
          ((B*T:ℕ):ℝ)^6*H^2*(harmonic ((B*T)^2):ℝ)*(Q:ℝ)^(3/2:ℝ)*S^2+
        ‖(𝓕 majorant) 0‖^2*Y^2*(B:ℝ)^6*(F:ℝ)^4*H^2*T^2/(Q:ℝ) := by
  obtain ⟨C,D,hC,hD,hlocal⟩ := actual_corr_estimate
  refine ⟨C,D,hC,hD,?_⟩
  intro Q S B T H F hQ hS hB hT Y hY Qidx Sidx hQidx hSidx hPrime hτ hsize data
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let dC : ℝ := 450*(F:ℝ)^3*H*((B*T:ℕ):ℝ)^2
  let oC : ℝ := C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(F:ℝ)^6*
    ((B*T:ℕ):ℝ)^6*H^2*(harmonic ((B*T)^2):ℝ)
  let zC : ℝ := ‖(𝓕 majorant) 0‖^2*Y^2*(B:ℝ)^6*(F:ℝ)^4*H^2*T^2
  have hHarm : 0 ≤ (harmonic ((B*T)^2):ℝ) := B33DivisorMoment.real_harmonic_nonneg _
  have hdC : 0 ≤ dC := by dsimp only [dC]; positivity
  have hoC : 0 ≤ oC := by dsimp only [oC]; positivity
  have hzC : 0 ≤ zC := by dsimp only [zC]; positivity
  have hpoint (q : ℕ) (hq : q ∈ Qidx) (s : ℕ) (hs : s ∈ Sidx q) :
      (data q s).value Y hY₀ ≤
        dC*(Y*(1+Y/((q:ℝ)*s)))+oC*(Real.sqrt (q:ℝ)*s)+zC*((1:ℝ)/((q:ℝ)^2*s)) := by
    have hqb := mem_Ico.mp (hQidx hq)
    have hsb := mem_Ico.mp (hSidx q hq hs)
    have hs₀ : 0 < s := hS.trans_le hsb.1
    have hqs : q*s ≤ 4*Q*S := calc
      _ ≤ (2*Q)*(2*S) := Nat.mul_le_mul hqb.2.le hsb.2.le
      _ = _ := by ring
    have hτlocal : ∀ n ∈ Ioc 0 ((q*s)*(B*T)^2),n.divisors.card ≤ F := by
      intro n hn
      exact hτ n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
        (mem_Ioc.mp hn).2.trans (Nat.mul_le_mul_right _ hqs)⟩)
    have he := hlocal q s B T H F (hPrime q hq) hs₀ hB hT Y hY
      (data q s).labels (data q s).coeff (data q s).leftTarget (data q s).rightTarget
      (data q s).slope (data q s).commonQ
      (data q s).support (data q s).coeff_bound (data q s).slope_unit
      (data q s).row_coprime (data q s).left_unit (data q s).right_unit
      (data q s).common_q (data q s).compatible hτlocal (hsize.trans_le hqb.1)
    change actualCorr _ _ _ _ _ _ _ _ ≤ _
    convert he using 1 <;> (dsimp only [dC,oC,zC]; push_cast; ring)
  have hfactor : (∑ q ∈ Qidx,∑ s ∈ Sidx q,
      (dC*(Y*(1+Y/((q:ℝ)*s)))+oC*(Real.sqrt (q:ℝ)*s)+zC*((1:ℝ)/((q:ℝ)^2*s)))) =
      dC*(∑ q ∈ Qidx,∑ s ∈ Sidx q,Y*(1+Y/((q:ℝ)*s)))+
        oC*(∑ q ∈ Qidx,∑ s ∈ Sidx q,Real.sqrt (q:ℝ)*s)+
        zC*(∑ q ∈ Qidx,∑ s ∈ Sidx q,(1:ℝ)/((q:ℝ)^2*s)) := by
    simp only [sum_add_distrib,mul_sum]
  calc
    _ ≤ ∑ q ∈ Qidx,∑ s ∈ Sidx q,
        (dC*(Y*(1+Y/((q:ℝ)*s)))+oC*(Real.sqrt (q:ℝ)*s)+zC*((1:ℝ)/((q:ℝ)^2*s))) :=
      sum_le_sum (fun q hq => sum_le_sum (fun s hs => hpoint q hq s hs))
    _ = _ := hfactor
    _ ≤ dC*((Q:ℝ)*S*Y*(1+Y/((Q:ℝ)*S)))+
        oC*(4*(Q:ℝ)^(3/2:ℝ)*(S:ℝ)^2)+zC*(1/(Q:ℝ)) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (fibre_mass Q S hQ hS Qidx Sidx hQidx hSidx Y hY₀.le) hdC)
        (mul_le_mul_of_nonneg_left (sqrt_times_s_mass Q S hQ hS Qidx Sidx hQidx hSidx) hoC))
        (mul_le_mul_of_nonneg_left (reciprocal_mass Q S hQ hS Qidx Sidx hQidx hSidx) hzC)
    _ = _ := by dsimp only [dC,oC,zC]; ring

end
end B33ActualCorrOuter

end

section

namespace B33UniformDivisorCap

open Finset Filter Real
open scoped Classical
noncomputable section

def divisorCap (N : ℕ) : ℕ := (Icc 1 N).sup (fun n => n.divisors.card)

theorem divisor_le_cap {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors.card ≤ divisorCap N := by
  exact Finset.le_sup (f:=fun k : ℕ => k.divisors.card)
    (mem_Icc.mpr ⟨hn,hnN⟩ : n ∈ Icc 1 N)

theorem cap_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ divisorCap N := by
  have hh := divisor_le_cap (N:=N) (n:=1) (by decide) hN
  simpa using hh

theorem cap_real_le {N : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (hτ : ∀ n ∈ Icc 1 N,(n.divisors.card:ℝ) ≤ X) :
    (divisorCap N:ℝ) ≤ X := by
  have hn : divisorCap N ≤ ⌊X⌋₊ := by
    unfold divisorCap
    apply Finset.sup_le
    intro n hn
    exact (Nat.le_floor_iff hX).2 (hτ n hn)
  exact (show (divisorCap N:ℝ) ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hn).trans (Nat.floor_le hX)

theorem eventually_cap_small :
    ∀ᶠ N : ℕ in atTop,(divisorCap N:ℝ) ≤ (N:ℝ)^(1/32768:ℝ) := by
  obtain ⟨D,hD,hτ⟩ := B33ScaleLoss.divisor_power_constant
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hConst := B33LogPower.eventually_log_le_rpow 0
    (s:=1/65536) (c:=1/D) (by norm_num) (by positivity)
  filter_upwards [hConst,eventually_ge_atTop (1:ℕ)] with N hconst hN
  have hNr : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  simp only [pow_zero] at hconst
  have he : (1/D)*(N:ℝ)^(1/65536:ℝ)=(N:ℝ)^(1/65536:ℝ)/D := by ring
  rw [he] at hconst
  have hDsmall : D ≤ (N:ℝ)^(1/65536:ℝ) := (one_le_div hD₀).1 hconst
  apply cap_real_le (by positivity)
  intro n hn
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
  calc
    _ ≤ D*(n:ℝ)^(1/65536:ℝ) := hτ n hn₀
    _ ≤ (N:ℝ)^(1/65536:ℝ)*(N:ℝ)^(1/65536:ℝ) :=
      mul_le_mul hDsmall (Real.rpow_le_rpow (Nat.cast_nonneg n) hnN (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add hNr]; norm_num

end
end B33UniformDivisorCap

end

section

namespace B33ActualCorrLoss

open Finset Real B33ActualCorrOuter B33FixedMajorant B33ActualLabelEnvelopes
open scoped Classical FourierTransform
noncomputable section

def diagonal (Q S T H Y : ℝ) : ℝ := Q*S*T^2*H*Y*(Y/(Q*S)+1)
def offDiagonal (Q S T H : ℝ) : ℝ := Q^(3/2:ℝ)*S^2*T^6*H^2
def zero (Q T H Y : ℝ) : ℝ := Y^2*H^2*T^2/Q

def loss (C D : ℝ) (B F T : ℕ) : ℝ :=
  450*(B:ℝ)^2*(F:ℝ)^3+
    4*C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(B:ℝ)^6*(F:ℝ)^6*
      (harmonic ((B*T)^2):ℝ)+
    ‖(𝓕 majorant) 0‖^2*(B:ℝ)^6*(F:ℝ)^4

theorem zero_le_diagonal {Q S T H Y : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hY : 0 ≤ Y) (hHQ : H ≤ Q) :
    zero Q T H Y ≤ diagonal Q S T H Y := by
  have hH2 : H^2 ≤ Q*H := by nlinarith
  have hfirst : zero Q T H Y ≤ Y^2*T^2*H := by
    unfold zero
    apply (div_le_iff₀ hQ).2
    nlinarith only [mul_le_mul_of_nonneg_left hH2 (by positivity : 0 ≤ Y^2*T^2)]
  calc
    _ ≤ Y^2*T^2*H := hfirst
    _ ≤ Y^2*T^2*H+Q*S*T^2*H*Y := le_add_of_nonneg_right (by positivity)
    _ = diagonal Q S T H Y := by unfold diagonal; field_simp <;> ring

theorem raw_bound_le_loss {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (Q S B T H F : ℕ) (hQ : 0 < Q) (hS : 0 < S)
    (Y : ℝ) (hY : 0 ≤ Y) (hHQ : H ≤ Q) :
    450*(F:ℝ)^3*H*((B*T:ℕ):ℝ)^2*((Q:ℝ)*S*Y*(1+Y/((Q:ℝ)*S)))+
      4*C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(F:ℝ)^6*
        ((B*T:ℕ):ℝ)^6*H^2*(harmonic ((B*T)^2):ℝ)*(Q:ℝ)^(3/2:ℝ)*S^2+
      ‖(𝓕 majorant) 0‖^2*Y^2*(B:ℝ)^6*(F:ℝ)^4*H^2*T^2/(Q:ℝ) ≤
        loss C D B F T*(diagonal Q S T H Y+offDiagonal Q S T H) := by
  let a : ℝ := 450*(B:ℝ)^2*(F:ℝ)^3
  let b : ℝ := 4*C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(B:ℝ)^6*(F:ℝ)^6*
    (harmonic ((B*T)^2):ℝ)
  let c : ℝ := ‖(𝓕 majorant) 0‖^2*(B:ℝ)^6*(F:ℝ)^4
  have hh : 0 ≤ (harmonic ((B*T)^2):ℝ) := B33DivisorMoment.real_harmonic_nonneg _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ diagonal Q S T H Y := by unfold diagonal; positivity
  have ho : 0 ≤ offDiagonal Q S T H := by unfold offDiagonal; positivity
  have hz := zero_le_diagonal (Q:=(Q:ℝ)) (S:=(S:ℝ))
    (by exact_mod_cast hQ) (by exact_mod_cast hS)
    (Nat.cast_nonneg T) (Nat.cast_nonneg H) hY (by exact_mod_cast hHQ)
  calc
    _ = a*diagonal Q S T H Y+b*offDiagonal Q S T H+c*zero Q T H Y := by
      dsimp only [a,b,c,diagonal,offDiagonal,zero]; push_cast; ring
    _ ≤ a*diagonal Q S T H Y+b*offDiagonal Q S T H+c*diagonal Q S T H Y := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hc)
    _ ≤ (a+b+c)*(diagonal Q S T H Y+offDiagonal Q S T H) := by
      nlinarith only [mul_nonneg ha ho,mul_nonneg hb hd,mul_nonneg hc ho]
    _ = _ := rfl

set_option maxHeartbeats 800000 in

theorem actual_corr_loss :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ (Q S B T H F : ℕ),
      0 < Q → 0 < S → 1 ≤ B → 0 < T →
      ∀ (Y : ℝ) (hY : 1 ≤ Y) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      (∀ q ∈ Qidx,q.Prime) →
      (∀ n ∈ Ioc 0 (4*Q*S*(B*T)^2),n.divisors.card ≤ F) →
      2*H*(B*T)^2 < Q → ∀ data : ∀ q s : ℕ,CorrData q s B T H,
      (∑ q ∈ Qidx,∑ s ∈ Sidx q,(data q s).value Y (zero_lt_one.trans_le hY)) ≤
        loss C D B F T*(diagonal Q S T H Y+offDiagonal Q S T H) := by
  obtain ⟨C,D,hC,hD,houter⟩ := actual_corr_outer
  refine ⟨C,D,hC,hD,?_⟩
  intro Q S B T H F hQ hS hB hT Y hY Qidx Sidx hQidx hSidx hPrime hτ hsize data
  have hBT : 1 ≤ (B*T)^2 := by
    have hp : 1 ≤ B*T := Nat.mul_pos (zero_lt_one.trans_le hB) hT
    exact one_le_pow₀ hp
  have hHQ : H ≤ Q := by
    have hm := Nat.mul_le_mul_left (2*H) hBT
    omega
  exact (houter Q S B T H F hQ hS hB hT Y hY Qidx Sidx hQidx hSidx hPrime hτ hsize data).trans
    (raw_bound_le_loss hC.le hD.le Q S B T H F hQ hS Y (zero_le_one.trans hY) hHQ)

def fixedLoss (C D : ℝ) (B : ℕ) : ℝ :=
  450*(B:ℝ)^2+4*C*D*((B:ℝ)^4+3*(B:ℝ)^2+3)*(B:ℝ)^6+
    ‖(𝓕 majorant) 0‖^2*(B:ℝ)^6

theorem loss_nonneg {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (B F T : ℕ) :
    0 ≤ loss C D B F T := by
  have hh := B33DivisorMoment.real_harmonic_nonneg ((B*T)^2)
  unfold loss
  positivity

theorem loss_le_fixed {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (B F T : ℕ) (hB : 1 ≤ B) (hF : 1 ≤ F) (hT : 0 < T) :
    loss C D B F T ≤ fixedLoss C D B*(F:ℝ)^6*(harmonic ((B*T)^2):ℝ) := by
  have hF₁ : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hBT : 1 ≤ (B*T)^2 := one_le_pow₀ (Nat.mul_pos (zero_lt_one.trans_le hB) hT)
  have hh : (1:ℝ) ≤ (harmonic ((B*T)^2):ℝ) := by
    simpa using B33DivisorMoment.real_harmonic_mono hBT
  have h3 : (F:ℝ)^3 ≤ (F:ℝ)^6*(harmonic ((B*T)^2):ℝ) :=
    (pow_le_pow_right₀ hF₁ (by decide : (3:ℕ) ≤ 6)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  have h4 : (F:ℝ)^4 ≤ (F:ℝ)^6*(harmonic ((B*T)^2):ℝ) :=
    (pow_le_pow_right₀ hF₁ (by decide : (4:ℕ) ≤ 6)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  unfold loss fixedLoss
  nlinarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 450*(B:ℝ)^2),
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖(𝓕 majorant) 0‖^2*(B:ℝ)^6)]

theorem harmonic_log_bound (B T N : ℕ) (hB : 0 < B) (hT : 0 < T) (hTN : T ≤ N) :
    (harmonic ((B*T)^2):ℝ) ≤ (3+2*Real.log B)*B33RHKernelMain.L N := by
  have hBn : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hTn : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hlog : Real.log (T:ℝ) ≤ Real.log N := Real.log_le_log hTpos (by exact_mod_cast hTN)
  have hlB := Real.log_natCast_nonneg B
  have hlN := Real.log_natCast_nonneg N
  calc
    _ ≤ 1+Real.log (((B*T)^2:ℕ):ℝ) := harmonic_le_one_add_log _
    _ = 1+2*(Real.log B+Real.log T) := by
      push_cast
      rw [Real.log_pow,Real.log_mul hBn hTn]
      norm_num
    _ ≤ _ := by
      unfold B33RHKernelMain.L
      nlinarith only [hlog,hlN,mul_nonneg hlB hlN]

theorem eventually_loss_small {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in Filter.atTop,∀ T : ℕ,0 < T → T ≤ N →
      loss C D B (B33UniformDivisorCap.divisorCap N) T ≤ (N:ℝ)^(1/4096:ℝ) := by
  let K := fixedLoss C D B*(3+2*Real.log B)
  have hlB := Real.log_natCast_nonneg B
  have hBreal : (0:ℝ) < B := by exact_mod_cast (zero_lt_one.trans_le hB)
  have hK : 0 < K := by dsimp [K,fixedLoss]; positivity
  have hlog := B33LogPower.eventually_log_le_rpow 1
    (s:=1/16384) (c:=1/K) (by norm_num) (by positivity)
  filter_upwards [B33UniformDivisorCap.eventually_cap_small,hlog,
      Filter.eventually_ge_atTop (1:ℕ)] with N hcap hlogN hN
  intro T hT hTN
  have hNr : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfix : 0 ≤ fixedLoss C D B := by unfold fixedLoss; positivity
  have hlogK : K*B33RHKernelMain.L N ≤ (N:ℝ)^(1/16384:ℝ) := by
    calc
      _ ≤ K*((1/K)*(N:ℝ)^(1/16384:ℝ)) := by
        simpa only [pow_one] using mul_le_mul_of_nonneg_left hlogN hK.le
      _ = _ := by field_simp
  calc
    _ ≤ fixedLoss C D B*(B33UniformDivisorCap.divisorCap N:ℝ)^6*
        (harmonic ((B*T)^2):ℝ) :=
      loss_le_fixed hC.le hD.le B _ T hB (B33UniformDivisorCap.cap_one hN) hT
    _ ≤ fixedLoss C D B*((N:ℝ)^(1/32768:ℝ))^6*
        ((3+2*Real.log B)*B33RHKernelMain.L N) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 6) hfix)
        (harmonic_log_bound B T N (zero_lt_one.trans_le hB) hT hTN)
        (B33DivisorMoment.real_harmonic_nonneg _) (by positivity)
    _ = ((N:ℝ)^(1/32768:ℝ))^6*(K*B33RHKernelMain.L N) := by dsimp [K]; ring
    _ ≤ ((N:ℝ)^(1/32768:ℝ))^6*(N:ℝ)^(1/16384:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_mul_natCast hNr.le,←Real.rpow_add hNr]; norm_num

end
end B33ActualCorrLoss

end

section

namespace B33OriginalScaleBudget

open Real
noncomputable section

theorem near_original_scale {N P Y Q R g L : ℝ}
    (hN : 0 < N) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hg : 1 ≤ g) (hL : 0 < L)
    (hQmax : Q ≤ N^(7/16:ℝ)) (hRmax : R ≤ N^(1/16:ℝ)/g)
    (hprod : N/(g*L) ≤ P*Y) :
    (Q*R)^2 ≤ P*Y*L := by
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hnum : (Q*R)^2 ≤ N/g^2 := calc
    _ ≤ (N^(7/16:ℝ)*(N^(1/16:ℝ)/g))^2 := by gcongr
    _ = ((N^(7/16:ℝ)*N^(1/16:ℝ))^2)/g^2 := by ring
    _ = _ := by
      rw [←Real.rpow_add hN,←Real.rpow_mul_natCast hN.le]
      norm_num
  have hg₂ : g ≤ g^2 := by nlinarith only [mul_le_mul_of_nonneg_left hg hg₀.le]
  calc
    _ ≤ N/g^2 := hnum
    _ ≤ N/g := div_le_div_of_nonneg_left hN.le hg₀ hg₂
    _ ≤ P*Y*L := by
      have hm := mul_le_mul_of_nonneg_right hprod hL.le
      convert hm using 1 <;> field_simp <;> ring

theorem joint_ratios {N P Y Q R g L : ℝ}
    (hN : 1 < N) (hP : 0 < P) (hY : 0 < Y) (hQ : 0 < Q)
    (hR : 0 ≤ R) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hPmin : N^(59/128-1/4096:ℝ) ≤ P)
    (hQmax : Q ≤ N^(7/16:ℝ))
    (hRmax : R ≤ N^(1/16:ℝ)/g)
    (hprod : N/(g*L) ≤ P*Y) :
    Q/P ≤ N^(-1/64:ℝ) ∧
      Q^(7/2:ℝ)*R^6/(P*Y)^2 ≤ L^2*N^(-3/32:ℝ)/g^4 := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hl : 0 < L := zero_lt_one.trans_le hL
  constructor
  · calc
      _ ≤ Q/N^(59/128-1/4096:ℝ) :=
        div_le_div_of_nonneg_left hQ.le (by positivity) hPmin
      _ ≤ N^(7/16:ℝ)/N^(59/128-1/4096:ℝ) :=
        div_le_div_of_nonneg_right hQmax (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_sub hn]
        exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  · have hnum : Q^(7/2:ℝ)*R^6 ≤ N^(61/32:ℝ)/g^6 := calc
      _ ≤ (N^(7/16:ℝ))^(7/2:ℝ)*(N^(1/16:ℝ)/g)^6 :=
        mul_le_mul (Real.rpow_le_rpow hQ.le hQmax (by norm_num))
          (pow_le_pow_left₀ hR hRmax _) (by positivity) (by positivity)
      _ = ((N^(7/16:ℝ))^(7/2:ℝ)*(N^(1/16:ℝ))^6)/g^6 := by
        rw [div_pow]
        ring
      _ = _ := by
        rw [←Real.rpow_mul hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
        norm_num
    calc
      _ ≤ (N^(61/32:ℝ)/g^6)/(P*Y)^2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (N^(61/32:ℝ)/g^6)/(N/(g*L))^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hprod 2)
      _ = L^2*(N^(61/32:ℝ)/N^2)/g^4 := by field_simp <;> ring
      _ = _ := by
        rw [←Real.rpow_natCast N 2,←Real.rpow_sub hn]
        norm_num

theorem large_shared_cauchy {N P Y Q R g U C : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hg : 0 < g) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hprod : P*Y ≤ C*N/g) (hRmax : R ≤ U/g) :
    Q*P*(P*Y+Q*R*Y) ≤
      C*(N*P*Q/g+Q^2*U*N/g^2) := by
  calc
    _ = (P*Q+Q^2*R)*(P*Y) := by ring
    _ ≤ (P*Q+Q^2*R)*(C*N/g) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (P*Q+Q^2*(U/g))*(C*N/g) := by gcongr
    _ = _ := by field_simp <;> ring

theorem zero_cauchy {N P Y Q S g U C : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hQ : 0 < Q)
    (hS : 0 < S) (hg : 0 < g) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hprod : P*Y ≤ C*N/g) :
    Q*P*(P*Y)*(1+U^2/(Q*S)) ≤
      C*(N*P*Q/g+N*P*U^2/(g*S)) := by
  calc
    _ ≤ Q*P*(C*N/g)*(1+U^2/(Q*S)) := by gcongr
    _ = _ := by field_simp <;> ring

theorem large_shared_N_power {N P Y Q R g U C : ℝ}
    (hN : 1 < N) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hg : 1 ≤ g) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hprod : P*Y ≤ C*N/g) (hRmax : R ≤ U/g)
    (hPmax : P ≤ N^(9/16-1/256+1/4096:ℝ))
    (hQmax : Q ≤ N^(7/16:ℝ)) (hUmax : U ≤ N^(1/16:ℝ)) :
    Q*P*(P*Y+Q*R*Y) ≤ 2*C*N^(2-1/512:ℝ)/g := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hA : N*P*Q ≤ N^(2-1/512:ℝ) := calc
    _ ≤ N*N^(9/16-1/256+1/4096:ℝ)*N^(7/16:ℝ) := by gcongr
    _ ≤ _ := by
      nth_rw 1 [←Real.rpow_one N]
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hB : Q^2*U*N ≤ N^(2-1/512:ℝ) := calc
    _ ≤ (N^(7/16:ℝ))^2*N^(1/16:ℝ)*N := by gcongr
    _ ≤ _ := by
      conv_lhs => arg 2; rw [←Real.rpow_one N]
      rw [←Real.rpow_mul_natCast hn.le]
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hgg : g ≤ g^2 := by nlinarith only [mul_le_mul_of_nonneg_left hg hg₀.le]
  calc
    _ ≤ C*(N*P*Q/g+Q^2*U*N/g^2) :=
      large_shared_cauchy hn.le hP hY hQ hR hg₀ hU hC hprod hRmax
    _ ≤ C*(N^(2-1/512:ℝ)/g+N^(2-1/512:ℝ)/g) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add (div_le_div_of_nonneg_right hA hg₀.le)
      exact (div_le_div_of_nonneg_right hB (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hg₀ hgg)
    _ = _ := by ring

theorem completed_original_scale {N P Y Q R S T H F W g L : ℝ}
    (hN : 1 < N) (hP : 0 < P) (hY : 0 < Y) (hQ : 0 < Q)
    (hR : 0 ≤ R) (hS : 1 ≤ S) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hF : 0 ≤ F) (hW : 0 ≤ W) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hST : S*T ≤ R) (hQS : Q*S ≤ Y)
    (hPmin : N^(59/128-1/4096:ℝ) ≤ P)
    (hQmax : Q ≤ N^(7/16:ℝ)) (hRmax : R ≤ N^(1/16:ℝ)/g)
    (hprod : N/(g*L) ≤ P*Y)
    (hFmax : F ≤ N^(1/256:ℝ)) (hWmax : W ≤ N^(1/1024:ℝ))
    (hLmax : L ≤ N^(1/1024:ℝ))
    (hHmax : H ≤ W*Q*S*T^2/P) :
    F*(Q*S*T^2*H*Y*(Y/(Q*S)+1)+Q^(3/2:ℝ)*S^2*T^6*H^2) ≤
      3*(Y^2*T^4*S)*N^(-1/128:ℝ) := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  obtain ⟨hqp,hqr₀⟩ := joint_ratios hN hP hY hQ hR hg hL hPmin hQmax hRmax hprod
  have hFacNonneg : 0 ≤ L^2*N^(-3/32:ℝ) := by positivity
  have hG4 : 1 ≤ g^4 := one_le_pow₀ hg
  have hNoG : L^2*N^(-3/32:ℝ)/g^4 ≤ L^2*N^(-3/32:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < g^4)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hG4 hFacNonneg
  have hqr : Q^(7/2:ℝ)*R^6/(P*Y)^2 ≤ N^(-1/16:ℝ) := calc
    _ ≤ L^2*N^(-3/32:ℝ)/g^4 := hqr₀
    _ ≤ L^2*N^(-3/32:ℝ) := hNoG
    _ ≤ (N^(1/1024:ℝ))^2*N^(-3/32:ℝ) := by gcongr
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hD : F*W*(Q/P) ≤ N^(-1/128:ℝ) := calc
    _ ≤ N^(1/256:ℝ)*N^(1/1024:ℝ)*N^(-1/64:ℝ) := by gcongr
    _ ≤ _ := by
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hO : F*W^2*(Q^(7/2:ℝ)*R^6/(P*Y)^2) ≤ N^(-1/128:ℝ) := calc
    _ ≤ N^(1/256:ℝ)*(N^(1/1024:ℝ))^2*N^(-1/16:ℝ) := by gcongr
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hwindow : Y/(Q*S)+1 ≤ 2*(Y/(Q*S)) := by
    have hh : 1 ≤ Y/(Q*S) := (one_le_div (by positivity)).2 hQS
    linarith only [hh]
  have hd : F*(Q*S*T^2*H*Y*(Y/(Q*S)+1)) ≤
      2*(Y^2*T^4*S)*N^(-1/128:ℝ) := calc
    _ ≤ F*(Q*S*T^2*(W*Q*S*T^2/P)*Y*(2*(Y/(Q*S)))) := by gcongr
    _ = 2*(Y^2*T^4*S)*(F*W*(Q/P)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hrPow : S^3*T^6 ≤ R^6 := calc
    _ ≤ S^6*T^6 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hS (show (3:ℕ) ≤ 6 by decide)) (by positivity)
    _ = (S*T)^6 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hST _
  have hqPow : Q^(3/2:ℝ)*Q^2 = Q^(7/2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hQ]
    norm_num
  have ho : F*(Q^(3/2:ℝ)*S^2*T^6*H^2) ≤
      (Y^2*T^4*S)*N^(-1/128:ℝ) := calc
    _ ≤ F*(Q^(3/2:ℝ)*S^2*T^6*(W*Q*S*T^2/P)^2) := by gcongr
    _ = (Y^2*T^4*S)*(F*W^2*(Q^(7/2:ℝ)*(S^3*T^6)/(P*Y)^2)) := by
      rw [←hqPow]
      field_simp
    _ ≤ (Y^2*T^4*S)*(F*W^2*(Q^(7/2:ℝ)*R^6/(P*Y)^2)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hO (by positivity)
  rw [mul_add]
  linarith only [hd,ho]

end
end B33OriginalScaleBudget

end

section

namespace B33ActualOriginalBudget

open Finset Filter Real B33ActualCorrOuter B33ActualCorrLoss B33UniformDivisorCap
open scoped Classical
noncomputable section

theorem original_box_inputs {N Q S B T : ℕ} {g R : ℝ}
    (hN : 1 ≤ N) (hS : 0 < S) (hg : 1 ≤ g)
    (hQ : (Q:ℝ) ≤ (N:ℝ)^(7/16:ℝ))
    (hST : (S:ℝ)*T ≤ R) (hR : R ≤ (N:ℝ)^(1/16:ℝ)/g)
    (hB : 4*(B:ℝ)^2 ≤ (N:ℝ)^(7/16:ℝ)) :
    4*Q*S*(B*T)^2 ≤ N ∧ T ≤ N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hS₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hSTN : (S:ℝ)*T ≤ (N:ℝ)^(1/16:ℝ) :=
    hST.trans (hR.trans (div_le_self (by positivity) hg))
  have hSS : (S:ℝ) ≤ (S:ℝ)^2 := by nlinarith only [sq_nonneg ((S:ℝ)-1),hS₁]
  have hST2 : (S:ℝ)*T^2 ≤ ((S:ℝ)*T)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hSS (sq_nonneg (T:ℝ))]
  have hbox : ((4*Q*S*(B*T)^2:ℕ):ℝ) ≤ N := calc
    _ = (4*(B:ℝ)^2)*(Q:ℝ)*((S:ℝ)*T^2) := by push_cast; ring
    _ ≤ (4*(B:ℝ)^2)*(Q:ℝ)*((S:ℝ)*T)^2 := by gcongr
    _ ≤ (N:ℝ)^(7/16:ℝ)*(N:ℝ)^(7/16:ℝ)*((N:ℝ)^(1/16:ℝ))^2 := by gcongr
    _ = _ := by
      rw [←Real.rpow_mul_natCast hNr.le,←Real.rpow_add hNr,←Real.rpow_add hNr]
      norm_num
  have hTle : (T:ℝ) ≤ N := calc
    _ ≤ (S:ℝ)*T := le_mul_of_one_le_left (Nat.cast_nonneg T) hS₁
    _ ≤ (N:ℝ)^(1/16:ℝ) := hSTN
    _ ≤ (N:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
    _ = _ := Real.rpow_one _
  exact ⟨by exact_mod_cast hbox,by exact_mod_cast hTle⟩

theorem actual_corr_original_N :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ B : ℕ,1 ≤ B →
      ∀ᶠ N : ℕ in atTop,∀ (Q S T H : ℕ),0 < Q → 0 < S → 0 < T →
      ∀ (Y : ℝ) (hY : 1 ≤ Y) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      (∀ q ∈ Qidx,q.Prime) → 2*H*(B*T)^2 < Q →
      ∀ data : ∀ q s : ℕ,CorrData q s B T H,
      ∀ P R g L W G : ℝ,0 < P → 0 ≤ R → 1 ≤ g → 1 ≤ L → 0 ≤ W → 0 ≤ G →
      (S:ℝ)*T ≤ R → (Q:ℝ)*S ≤ Y →
      (N:ℝ)^(59/128-1/4096:ℝ) ≤ P → (Q:ℝ) ≤ (N:ℝ)^(7/16:ℝ) →
      R ≤ (N:ℝ)^(1/16:ℝ)/g → (N:ℝ)/(g*L) ≤ P*Y →
      W ≤ (N:ℝ)^(1/1024:ℝ) → L ≤ (N:ℝ)^(1/1024:ℝ) →
      (H:ℝ) ≤ W*Q*S*T^2/P → G ≤ (N:ℝ)^(1/512:ℝ) →
      G*(∑ q ∈ Qidx,∑ s ∈ Sidx q,(data q s).value Y (zero_lt_one.trans_le hY)) ≤
        3*(Y^2*(T:ℝ)^4*S)*(N:ℝ)^(-1/128:ℝ) := by
  obtain ⟨C,D,hC,hD,hCorr⟩ := actual_corr_loss
  refine ⟨C,D,hC,hD,?_⟩
  intro B hB
  have hBreal : (0:ℝ) < B := by exact_mod_cast (zero_lt_one.trans_le hB)
  have hBc : 0 < 4*(B:ℝ)^2 := by positivity
  have hconst := B33LogPower.eventually_log_le_rpow 0
    (s:=7/16) (c:=1/(4*(B:ℝ)^2)) (by norm_num) (by positivity)
  filter_upwards [eventually_loss_small hC hD B hB,hconst,eventually_ge_atTop (2:ℕ)]
    with N hLoss hconstN hN
  intro Q S T H hQ hS hT Y hY Qidx Sidx hQidx hSidx hPrime hsize data
    P R g L W G hP hR hg hL hW hG hST hQS hPmin hQmax hRmax hprod hWmax hLmax hHmax hGmax
  have hN₁ : 1 ≤ N := by omega
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hBsize : 4*(B:ℝ)^2 ≤ (N:ℝ)^(7/16:ℝ) := by
    simp only [pow_zero] at hconstN
    have he : (1/(4*(B:ℝ)^2))*(N:ℝ)^(7/16:ℝ)=(N:ℝ)^(7/16:ℝ)/(4*(B:ℝ)^2) := by ring
    rw [he] at hconstN
    exact (one_le_div hBc).1 hconstN
  obtain ⟨hbox,hTN⟩ := original_box_inputs hN₁ hS hg hQmax hST hRmax hBsize
  have hτ : ∀ n ∈ Ioc 0 (4*Q*S*(B*T)^2),n.divisors.card ≤ divisorCap N := by
    intro n hn
    exact divisor_le_cap (mem_Ioc.mp hn).1 ((mem_Ioc.mp hn).2.trans hbox)
  have hcorr := hCorr Q S B T H (divisorCap N) hQ hS hB hT Y hY Qidx Sidx
    hQidx hSidx hPrime hτ hsize data
  have hloss₀ := loss_nonneg hC.le hD.le B (divisorCap N) T
  have hFmax : G*loss C D B (divisorCap N) T ≤ (N:ℝ)^(1/256:ℝ) := calc
    _ ≤ (N:ℝ)^(1/512:ℝ)*(N:ℝ)^(1/4096:ℝ) :=
      mul_le_mul hGmax (hLoss T hT hTN) hloss₀ (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add (zero_lt_one.trans hNr)]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num)
  have hbudget := B33OriginalScaleBudget.completed_original_scale
    hNr hP (zero_lt_one.trans_le hY) (by exact_mod_cast hQ) hR
    (by exact_mod_cast hS) (Nat.cast_nonneg T) (Nat.cast_nonneg H)
    (mul_nonneg hG hloss₀) hW hg hL hST hQS hPmin hQmax hRmax hprod hFmax hWmax hLmax hHmax
  calc
    _ ≤ G*(loss C D B (divisorCap N) T*(diagonal Q S T H Y+offDiagonal Q S T H)) :=
      mul_le_mul_of_nonneg_left hcorr hG
    _ = (G*loss C D B (divisorCap N) T)*
        ((Q:ℝ)*S*T^2*H*Y*(Y/((Q:ℝ)*S)+1)+(Q:ℝ)^(3/2:ℝ)*S^2*T^6*H^2) := by
      unfold diagonal offDiagonal
      ring
    _ ≤ _ := hbudget

end
end B33ActualOriginalBudget

end

section

namespace B33ActualCutoff

open Filter Real
noncomputable section

def cut (N : ℕ) : ℝ := (N:ℝ)^(1/2048:ℝ)
def maxPeriod (Q S B T : ℕ) : ℕ := 4*Q*S*(B*T)^2
def cutoff (N Q S B T : ℕ) (P : ℝ) : ℕ :=
  ⌊cut N*(maxPeriod Q S B T:ℝ)/P⌋₊
def budgetWidth (N B : ℕ) : ℝ := 4*(B:ℝ)^2*cut N

theorem cutoff_bound (N Q S B T : ℕ) {P : ℝ} (hP : 0 < P) :
    (cutoff N Q S B T P:ℝ) ≤ budgetWidth N B*(Q:ℝ)*S*T^2/P := by
  calc
    _ ≤ cut N*(maxPeriod Q S B T:ℝ)/P := Nat.floor_le (by unfold cut; positivity)
    _ = _ := by unfold maxPeriod budgetWidth; push_cast; ring

theorem eventually_cutoff_valid (B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ cut N ∧ 0 ≤ budgetWidth N B ∧ budgetWidth N B ≤ (N:ℝ)^(1/1024:ℝ) ∧
      ∀ (Q S T : ℕ) (P R g : ℝ),0 < Q → 0 < S →
        1 ≤ g → (S:ℝ)*T ≤ R → R ≤ (N:ℝ)^(1/16:ℝ)/g →
        (N:ℝ)^(59/128-1/4096:ℝ) ≤ P →
        2*cutoff N Q S B T P*(B*T)^2 < Q := by
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (zero_lt_one.trans_le hB)
  have hC : 0 < 8*(B:ℝ)^4 := by positivity
  have hD : 0 < 4*(B:ℝ)^2 := by positivity
  have hsmall := B33LogPower.eventually_log_le_rpow 0
    (s:=1/16-1/2048) (c:=1/(8*(B:ℝ)^4)) (by norm_num) (by positivity)
  have hwidth := B33LogPower.eventually_log_le_rpow 0
    (s:=1/2048) (c:=1/(4*(B:ℝ)^2)) (by norm_num) (by positivity)
  filter_upwards [hsmall,hwidth,eventually_ge_atTop (2:ℕ)] with N hsmallN hwidthN hN
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn : (0:ℝ) < N := zero_lt_one.trans hNr
  have hc₁ : 1 ≤ cut N := Real.one_le_rpow hNr.le (by norm_num)
  have hCsmall : 8*(B:ℝ)^4 ≤ (N:ℝ)^(1/16-1/2048:ℝ) := by
    simp only [pow_zero] at hsmallN
    have he : (1/(8*(B:ℝ)^4))*(N:ℝ)^(1/16-1/2048:ℝ)=
        (N:ℝ)^(1/16-1/2048:ℝ)/(8*(B:ℝ)^4) := by ring
    rw [he] at hsmallN
    exact (one_le_div hC).1 hsmallN
  have hDsmall : 4*(B:ℝ)^2 ≤ cut N := by
    simp only [pow_zero] at hwidthN
    have he : (1/(4*(B:ℝ)^2))*(N:ℝ)^(1/2048:ℝ)=
        (N:ℝ)^(1/2048:ℝ)/(4*(B:ℝ)^2) := by ring
    rw [he] at hwidthN
    exact (one_le_div hD).1 hwidthN
  have hwidthValid : budgetWidth N B ≤ (N:ℝ)^(1/1024:ℝ) := calc
    _ ≤ cut N*cut N := mul_le_mul_of_nonneg_right hDsmall (by unfold cut; positivity)
    _ = _ := by unfold cut; rw [←Real.rpow_add hn]; norm_num
  refine ⟨hc₁,by unfold budgetWidth cut; positivity,hwidthValid,?_⟩
  intro Q S T P R g hQ hS hg hST hR hPmin
  have hP : 0 < P := (Real.rpow_pos_of_pos hn _).trans_le hPmin
  have hS₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hSTN : (S:ℝ)*T ≤ (N:ℝ)^(1/16:ℝ) :=
    hST.trans (hR.trans (div_le_self (by positivity) hg))
  have hS4 : (S:ℝ) ≤ (S:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hS₁ (by decide : (1:ℕ) ≤ 4)
  have hST4 : (S:ℝ)*T^4 ≤ (N:ℝ)^(1/4:ℝ) := calc
    _ ≤ ((S:ℝ)*T)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hS4 (pow_nonneg (Nat.cast_nonneg T) 4)]
    _ ≤ ((N:ℝ)^(1/16:ℝ))^4 := pow_le_pow_left₀ (by positivity) hSTN 4
    _ = _ := by rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have hcoeff : 8*(B:ℝ)^4*cut N ≤ (N:ℝ)^(1/16:ℝ) := calc
    _ ≤ (N:ℝ)^(1/16-1/2048:ℝ)*cut N := mul_le_mul_of_nonneg_right hCsmall (by unfold cut; positivity)
    _ = _ := by unfold cut; rw [←Real.rpow_add hn]; norm_num
  have hshort : 8*(B:ℝ)^4*cut N*S*T^4 < P := calc
    _ = (8*(B:ℝ)^4*cut N)*((S:ℝ)*T^4) := by ring
    _ ≤ (N:ℝ)^(1/16:ℝ)*(N:ℝ)^(1/4:ℝ) :=
      mul_le_mul hcoeff hST4 (by positivity) (by positivity)
    _ = (N:ℝ)^(5/16:ℝ) := by rw [←Real.rpow_add hn]; norm_num
    _ < (N:ℝ)^(59/128-1/4096:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hNr (by norm_num)
    _ ≤ P := hPmin
  have hH := (le_div_iff₀ hP).1 (cutoff_bound N Q S B T hP)
  have hgate : ((2*cutoff N Q S B T P*(B*T)^2:ℕ):ℝ)*P < (Q:ℝ)*P := calc
    _ = (2*((B*T:ℕ):ℝ)^2)*((cutoff N Q S B T P:ℝ)*P) := by push_cast; ring
    _ ≤ (2*((B*T:ℕ):ℝ)^2)*(budgetWidth N B*(Q:ℝ)*S*T^2) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = (Q:ℝ)*(8*(B:ℝ)^4*cut N*S*T^4) := by unfold budgetWidth; push_cast; ring
    _ < (Q:ℝ)*P := mul_lt_mul_of_pos_left hshort (by exact_mod_cast hQ)
  have hgateReal : ((2*cutoff N Q S B T P*(B*T)^2:ℕ):ℝ) < Q :=
    (mul_lt_mul_iff_left₀ hP).1 hgate
  exact_mod_cast hgateReal

end
end B33ActualCutoff

end

section

namespace B33PoissonCoefficientNormalization

open scoped SchwartzMap FourierTransform
noncomputable section

def normalized (ψ : 𝓢(ℝ,ℂ)) (a scale C : ℝ) (h : ℤ) (lam : ℂ) : ℂ :=
  lam*((a/scale:ℝ):ℂ)*((𝓕 ψ) (a*(h:ℝ))/(C:ℂ))

theorem normalized_norm_le (ψ : 𝓢(ℝ,ℂ)) {a scale C : ℝ}
    (ha : 0 ≤ a) (hs : 0<scale) (haS : a ≤ scale) (hC : 0<C)
    (hψ : ∀ x,‖(𝓕 ψ) x‖ ≤ C) (h : ℤ) (lam : ℂ) (hlam : ‖lam‖ ≤ 1) :
    ‖normalized ψ a scale C h lam‖ ≤ 1 := by
  unfold normalized
  rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha hs.le),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  have hratio : a/scale ≤ 1 := (div_le_one hs).2 haS
  have hf : ‖(𝓕 ψ) (a*(h:ℝ))‖/C ≤ 1 := (div_le_one hC).2 (hψ _)
  have hfirst : ‖lam‖*(a/scale) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hlam hratio (div_nonneg ha hs.le) zero_le_one
  simpa only [one_mul] using mul_le_mul hfirst hf
    (div_nonneg (norm_nonneg _) hC.le) zero_le_one

theorem normalized_restore (ψ : 𝓢(ℝ,ℂ)) {a scale C : ℝ}
    (hs : 0<scale) (hC : 0<C) (h : ℤ) (lam : ℂ) :
    ((scale*C:ℝ):ℂ)*normalized ψ a scale C h lam=
      lam*(a:ℂ)*(𝓕 ψ) (a*(h:ℝ)) := by
  have hsc : (scale:ℂ)≠0 := by exact_mod_cast hs.ne'
  have hCc : (C:ℂ)≠0 := by exact_mod_cast hC.ne'
  unfold normalized
  push_cast
  field_simp
  <;> ring

end
end B33PoissonCoefficientNormalization

end

section

namespace B33ActualSecondCauchy

open Finset B33ActualCorrelation B33CorrelationExpansion B33PhysicalFiberCount
open scoped Classical
noncomputable section

def activeGrid {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) : Finset (γ × (ℤ×ℤ)) :=
  (K ×ˢ (U ×ˢ W)).filter
    (fun z => (z.2.2:ZMod (m z.1))=(κ z.1:ZMod (m z.1))*(z.2.1:ZMod (m z.1)))

def inner {γ : Type*} (J : γ → Finset Label) (coef : γ → Label → ℂ)
    (m : γ → ℕ) (A B : γ → ℕ → ℤ) (z : γ × (ℤ×ℤ)) : ℂ :=
  ∑ j ∈ J z.1,coef z.1 j*phase (m z.1) (A z.1) (B z.1) j z.2

theorem active_grid_card {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) :
    (activeGrid K U W m κ).card=
      ∑ k ∈ K,fibreCount U W (m k) (κ k:ZMod (m k)) := by
  simp only [activeGrid,card_eq_sum_ones,sum_filter,sum_product,fibreCount]

theorem active_grid_card_bound {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) {Y D : ℝ}
    (hY : 1 ≤ Y) (hD : 0 < D) (hm : ∀ k ∈ K,0 < m k)
    (hDm : ∀ k ∈ K,D ≤ m k)
    (hU : U ⊆ physicalBox Y) (hW : W ⊆ physicalBox Y) :
    ((activeGrid K U W m κ).card:ℝ) ≤
      (K.card:ℝ)*(225*Y*(1+Y/D)) := by
  rw [active_grid_card,Nat.cast_sum]
  calc
    _  ≤  ∑ _k ∈ K,225*Y*(1+Y/D) := by
      apply sum_le_sum
      intro k hk
      letI : NeZero (m k) := ⟨(hm k hk).ne'⟩
      have hsub : fibreCount U W (m k) (κ k:ZMod (m k)) ≤
          fibreCount (physicalBox Y) (physicalBox Y) (m k) (κ k:ZMod (m k)) := by
        unfold fibreCount
        calc
          _  ≤  ∑ u ∈ U,((physicalBox Y).filter
              (fun w : ℤ => (w:ZMod (m k))=(κ k:ZMod (m k))*(u:ZMod (m k)))).card := by
            apply sum_le_sum
            intro u _
            exact card_le_card (filter_subset_filter _ hW)
          _  ≤  _ := sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)
      exact (by exact_mod_cast hsub : (fibreCount U W (m k) (κ k:ZMod (m k)):ℝ) ≤ _).trans
        (physical_fibre_count hY hD (hDm k hk) (κ k:ZMod (m k)))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

theorem active_grid_small_moduli {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) {Y D : ℝ}
    (hY : 1 ≤ Y) (hD : 0 < D) (hm : ∀ k ∈ K,0 < m k)
    (hDm : ∀ k ∈ K,D ≤ m k) (hK : (K.card:ℝ) ≤ D) (hDY : D ≤ Y)
    (hU : U ⊆ physicalBox Y) (hW : W ⊆ physicalBox Y) :
    ((activeGrid K U W m κ).card:ℝ) ≤ 450*Y^2 := by
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  calc
    _ ≤ (K.card:ℝ)*(225*Y*(1+Y/D)) :=
      active_grid_card_bound K U W m κ hY hD hm hDm hU hW
    _ ≤ D*(225*Y*(1+Y/D)) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 225*Y*(D+Y) := by field_simp  <;>  ring
    _ ≤ 450*Y^2 := by nlinarith only [mul_le_mul_of_nonneg_left hDY hY₀]

theorem actual_corr_nonneg (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y)
    (J : Finset Label) (coef : Label → ℂ) (A B : ℕ → ℤ) :
    0 ≤ actualCorr m κ Y hY J coef A B := by
  unfold actualCorr corr
  apply sum_nonneg
  intro z _
  apply mul_nonneg _ (sq_nonneg _)
  unfold weight
  exact mul_nonneg (mul_nonneg
    (B33FixedMajorant.scaled_re_nonneg Y hY _)
    (B33FixedMajorant.scaled_re_nonneg Y hY _)) (by split  <;>  norm_num)

theorem actual_second_cauchy {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) (J : γ → Finset Label)
    (coef : γ → Label → ℂ) (A B : γ → ℕ → ℤ)
    (α : ℤ → ℂ) {F Y : ℝ} (hF : 0 ≤ F) (hY : 0 < Y)
    (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y)
    (hW : ∀ w ∈ W,0 ≤ (w:ℝ) ∧ (w:ℝ) ≤ 4*Y)
    (hUbox : U ⊆ physicalBox Y) (hWbox : W ⊆ physicalBox Y)
    (hαU : ∀ u ∈ U,‖α u‖ ≤ F) (hαW : ∀ w ∈ W,‖α w‖ ≤ F) :
    ‖∑ z ∈ activeGrid K U W m κ,
        (α z.2.1*star (α z.2.2))*inner J coef m A B z‖^2  ≤
      F^4*((activeGrid K U W m κ).card:ℝ)*
        (∑ k ∈ K,actualCorr (m k) (κ k) Y hY (J k) (coef k) (A k) (B k)) := by
  let grid := K ×ˢ (physicalBox Y ×ˢ physicalBox Y)
  let b := fun z : γ × (ℤ×ℤ) => α z.2.1*star (α z.2.2)
  let wt := fun z : γ × (ℤ×ℤ) => weight (m z.1) (κ z.1) Y hY z.2
  have hsub : activeGrid K U W m κ ⊆ grid := by
    intro z hz
    obtain ⟨hz,_⟩ := mem_filter.mp hz
    obtain ⟨hk,huw⟩ := mem_product.mp hz
    obtain ⟨hu,hw⟩ := mem_product.mp huw
    exact mem_product.mpr ⟨hk,mem_product.mpr ⟨hUbox hu,hWbox hw⟩⟩
  have hwt : ∀ z ∈ grid,0 ≤ wt z := by
    intro z _
    dsimp only [wt,weight]
    exact mul_nonneg (mul_nonneg
      (B33FixedMajorant.scaled_re_nonneg Y hY _)
      (B33FixedMajorant.scaled_re_nonneg Y hY _)) (by split  <;>  norm_num)
  have hone : ∀ z ∈ activeGrid K U W m κ,1 ≤ wt z := by
    intro z hz
    obtain ⟨hz,hκz⟩ := mem_filter.mp hz
    obtain ⟨_,huw⟩ := mem_product.mp hz
    obtain ⟨hu,hw⟩ := mem_product.mp huw
    dsimp only [wt,weight]
    rw [B33FixedMajorant.scaled_one hY (hU _ hu).1 (hU _ hu).2,
      B33FixedMajorant.scaled_one hY (hW _ hw).1 (hW _ hw).2]
    simp only [Complex.one_re,hκz,ite_true,mul_one,le_refl]
  have hb : ∀ z ∈ activeGrid K U W m κ,‖b z‖ ≤ F^2 := by
    intro z hz
    obtain ⟨hz,_⟩ := mem_filter.mp hz
    obtain ⟨_,huw⟩ := mem_product.mp hz
    obtain ⟨hu,hw⟩ := mem_product.mp huw
    dsimp only [b]
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hαU _ hu) (hαW _ hw) (norm_nonneg _) hF
  have hh := B33FiniteCauchy.bounded_smooth_cauchy
    (activeGrid K U W m κ) grid b (inner J coef m A B) wt
    (sq_nonneg F) hb hsub hwt hone
  have he : (∑ z ∈ grid,wt z*‖inner J coef m A B z‖^2)=
      ∑ k ∈ K,actualCorr (m k) (κ k) Y hY (J k) (coef k) (A k) (B k) := by
    simp only [grid,sum_product,actualCorr,corr,inner,wt]
  rw [he,show (F^2)^2=F^4 by ring] at hh
  exact hh

end
end B33ActualSecondCauchy

end

section

namespace B33SignedFirstFrequencies

open Finset B33ActualCorrelation B33ActualRowPhase
open scoped Classical
noncomputable section

theorem rowPhase_norm_le (m t v : ℕ) (h a b u w : ℤ) :
    ‖rowPhase m t v h a b u w‖ ≤ 1 := by
  unfold rowPhase
  split
  · split
    · have he (x : ℚ) : ‖B33ActualCRTPhase.e x‖=1 := by
        unfold B33ActualCRTPhase.e
        have hx : (2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)=
            (((2*Real.pi*(x:ℝ)):ℝ):ℂ)*Complex.I := by push_cast; ring
        rw [hx]
        exact Complex.norm_exp_ofReal_mul_I _
      exact (he _).le
    · simp only [norm_zero,zero_le_one]
  · simp only [norm_zero,zero_le_one]

theorem rowPhase_neg (m t v : ℕ) (h a b u w : ℤ) :
    rowPhase m t v (-h) a b u w=star (rowPhase m t v h a b u w) := by
  unfold rowPhase
  split
  · split
    · rw [B33ActualCRTPhase.e_star]
      congr 1
      push_cast
      ring
    · simp only [star_zero]
  · simp only [star_zero]

def negativePhase (m : ℕ) (A B : ℕ → ℤ) (j : Label) (z : ℤ×ℤ) : ℂ :=
  rowPhase m j.1.1 j.1.2 (-(j.2:ℤ)) (A j.1.1) (B j.1.2) z.1 z.2

theorem negative_inner (m : ℕ) (A B : ℕ → ℤ) (J : Finset Label)
    (coef : Label → ℂ) (z : ℤ×ℤ) :
    (∑ j ∈ J,coef j*negativePhase m A B j z)=
      star (∑ j ∈ J,star (coef j)*phase m A B j z) := by
  simp only [star_sum,star_mul,star_star,negativePhase,phase,rowPhase_neg,mul_comm]

theorem negative_corr (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y)
    (J : Finset Label) (coef : Label → ℂ) (A B : ℕ → ℤ) :
    B33CorrelationExpansion.corr J
      (B33PhysicalFiberCount.physicalBox Y ×ˢ B33PhysicalFiberCount.physicalBox Y)
      (weight m κ Y hY) coef (negativePhase m A B)=
        actualCorr m κ Y hY J (fun j => star (coef j)) A B := by
  unfold B33CorrelationExpansion.corr actualCorr
  apply sum_congr rfl
  intro z _
  rw [negative_inner,norm_star]

theorem norm_add_sq_le (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have hn := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
  nlinarith only [hn,sq_nonneg (‖x‖-‖y‖)]

theorem signed_corr_bound (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y)
    (J : Finset Label) (pos neg : Label → ℂ) (A B : ℕ → ℤ) :
    (∑ z ∈ B33PhysicalFiberCount.physicalBox Y ×ˢ B33PhysicalFiberCount.physicalBox Y,
      weight m κ Y hY z*
        ‖(∑ j ∈ J,pos j*phase m A B j z)+
          (∑ j ∈ J,neg j*negativePhase m A B j z)‖^2) ≤
      2*actualCorr m κ Y hY J pos A B+
        2*actualCorr m κ Y hY J (fun j => star (neg j)) A B := by
  unfold actualCorr B33CorrelationExpansion.corr
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hw : 0 ≤ weight m κ Y hY z := by
    unfold weight
    exact mul_nonneg (mul_nonneg
      (B33FixedMajorant.scaled_re_nonneg Y hY _)
      (B33FixedMajorant.scaled_re_nonneg Y hY _)) (by split  <;>  norm_num)
  rw [negative_inner]
  calc
    _  ≤  weight m κ Y hY z*
        (2*‖∑ j ∈ J,pos j*phase m A B j z‖^2+
          2*‖∑ j ∈ J,star (neg j)*phase m A B j z‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hw
      simpa only [norm_star] using norm_add_sq_le
        (∑ j ∈ J,pos j*phase m A B j z)
        (star (∑ j ∈ J,star (neg j)*phase m A B j z))
    _ = _ := by ring

end
end B33SignedFirstFrequencies

end
