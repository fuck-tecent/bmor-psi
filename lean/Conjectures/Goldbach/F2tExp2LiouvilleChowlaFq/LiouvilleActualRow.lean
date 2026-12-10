import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleRowAssembly
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleRowVdC

namespace LiouvilleActualRow

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part27b2CS Char2Chowla.Part30a
open LiouvilleRowAssembly LiouvilleRowVdC LiouvilleFibreRows LiouvilleFrobeniusMatrix
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- The enlarged modulus preserves the prime support of the intermediate modulus D·R₀. -/
theorem same_prime_support (D R₀ : K[X]) (P : K[X]) (hP : Irreducible P) :
    P ∣ D*R₀ ↔ P ∣ D^2*R₀ := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
  rw [hp.dvd_mul, hp.dvd_mul, hp.dvd_pow_iff_dvd (by decide : 2 ≠ 0)]

set_option maxHeartbeats 900000 in
/-- A directly usable masked-row bound on a subbox. The hypothesis at infinity is
supplied by the odd or even Stickelberger formula according to the face being used. -/
theorem subBox {L m j : ℕ} {h d : Fin L → K[X]} (hinj : Function.Injective h)
    (F D R₀ : K[X]) (S : AdmissibleSplitK h F m j) (hR : S.R = D^2*R₀)
    (hd : ∀ i, (d i).Monic) (hdD : ∀ i, d i ∣ D)
    (hM : ∀ v ∈ fibreShiftsK h, (F+v).Monic ∧ 1 ≤ (F+v).natDegree)
    (hfull : ∀ v ∈ fibreShiftsK h, sqfullPartK (F+v) ∣ R₀) (x₀ : K[X] × K[X])
    (hsign : (∀ i, d i ∣ F+split1K (h i)) → ∃ ε : Fin L → ℤ, (∀ i, |ε i|=1) ∧
      ∀ x ∈ subBoxK ((m+1)/2) (m/2) x₀, ∀ i,
        let W := (frobNormMapK x + split0K (h i)) /ₘ d i
        let M := (F+split1K (h i)) /ₘ d i
        d i ∣ frobNormMapK x + split0K (h i) → ∀ Z, IsCoprime W M → M^2 ∣ W*Z-1 →
        muK (W^2+X*M^2) = ε i * signZ2 (trK (phiDFK M W Z))) :
    |∑ x ∈ subBoxK ((m+1)/2) (m/2) x₀, (masked h d ((frobNormMapK x)^2 + X*F^2) : ℝ)| ≤
      splitVdCRhsK S * (qK K:ℝ)^m := by
  have hm i : split1K (h i) ∈ fibreShiftsK h := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  by_cases hv : ∀ i, d i ∣ F+split1K (h i)
  · obtain ⟨ε,hε,hs⟩ := hsign hv
    have hstep : D*(D*R₀) ∣ S.R := by rw [hR, sq, mul_assoc]
    have hRS (P : K[X]) (hp : Irreducible P) : P ∣ D*R₀ ↔ P ∣ S.R := by rw [hR]; exact same_prime_support _ _ _ hp
    obtain ⟨f,Φ,hab,hper,hΦ,hpts⟩ := assemble h d hinj F D (D*R₀) S.R hd hdD
      (dvd_mul_right _ _) hstep hRS (fun i => (hM _ (hm i)).1) hv
      (fun i => dvd_mul_of_dvd_right (hfull _ (hm i)) _) ε hε _ hs
    exact subBox_bound_of_factors hinj hM x₀ S _ f hab hper hΦ hpts
  · have hp (x : K[X] × K[X]) : masked h d ((frobNormMapK x)^2+X*F^2) = 0 := by
      rw [masked_eq_prod_row h d hd x F,ite_eq_right hv]
    apply subBox_bound_of_factors hinj hM x₀ S _ (fun _ => 0) (by simp)
      (by intro x a b; rfl) (Ψ := fun _ => 0) (by intro ds x; simp)
    intro x hx
    rw [hp x]
    simp

set_option maxHeartbeats 900000 in
/-- The actual odd Frobenius row, summed over every polynomial of degree at most m,
obeys the same vdC bound as an undilated row. -/
theorem odd {L m j : ℕ} {h d : Fin L → K[X]} (hinj : Function.Injective h)
    (F : MonicDegK K m) (D R₀ : K[X]) (S : AdmissibleSplitK h F.1 (m+1) j)
    (hR : S.R = D^2*R₀) (hd : ∀ i, (d i).Monic) (hdD : ∀ i, d i ∣ D)
    (hm : shiftMaxDegK h < m) (hs : ∀ i, (d i).natDegree < m)
    (hfull : ∀ v ∈ fibreShiftsK h, sqfullPartK (F.1+v) ∣ R₀) :
    letI : Fintype (degreeLT K (m+1)) := fintypeDegreeLTK K (m+1)
    |∑ A : degreeLT K (m+1), (masked h d (A.1^2+X*F.1^2) : ℝ)| ≤
      splitVdCRhsK S * (qK K:ℝ)^(m+1) := by
  let _ : Fintype (degreeLT K (m+1)) := fintypeDegreeLTK K (m+1)
  let α := (m+1+1)/2
  let β := (m+1)/2
  have hab : α+β=m+1 := by dsimp [α,β]; omega
  have hbal : α=β ∨ α=β+1 := by dsimp [α,β]; omega
  have hbox (x : K[X] × K[X]) : x ∈ subBoxK α β 0 ↔ frobNormMapK x ∈ degreeLT K (m+1) :=
    hab ▸ mem_subBoxK_zero_iff_frobNormMapK_mem hbal x
  have hsum : (∑ A : degreeLT K (m+1), (masked h d (A.1^2+X*F.1^2) : ℝ)) =
      ∑ x ∈ subBoxK α β 0, (masked h d ((frobNormMapK x)^2+X*F.1^2) : ℝ) := by
    apply Finset.sum_bij (fun A _ => splitPairK A.1)
    · intro A _; rw [hbox,frobNormMapK_splitPairK]; exact A.2
    · intro A _ B _ e; exact Subtype.ext (splitPairK_injective e)
    · intro x hx; exact ⟨⟨frobNormMapK x,(hbox x).mp hx⟩,mem_univ _,splitPairK_frobNormMapK x⟩
    · intro A _; rw [frobNormMapK_splitPairK]
  rw [hsum]
  have hM (v) (hv : v ∈ fibreShiftsK h) : (F.1+v).Monic ∧ (F.1+v).natDegree = m := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hv' := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h i).2 hm
    have hlt : (split1K (h i)).degree < F.1.degree := by
      rw [degree_eq_natDegree F.2.1.ne_zero,F.2.2]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hv')
    exact ⟨F.2.1.add_of_left hlt, (natDegree_add_eq_left_of_natDegree_lt (F.2.2.symm ▸ hv')).trans F.2.2⟩
  apply subBox hinj F.1 D R₀ S hR hd hdD (fun v hv => ⟨(hM v hv).1, by rw [(hM v hv).2]; omega⟩) hfull 0
  intro hdF
  refine ⟨fun i => oddInfSignK K (m - (d i).natDegree), fun i => abs_oddInfSignK _, ?_⟩
  intro x hx i
  dsimp only
  intro _ Z hcop hW
  have hh := hM _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hdeg (z : K[X]) : (z /ₘ d i).natDegree = z.natDegree - (d i).natDegree :=
    natDegree_divByMonic z (hd i)
  have hMd : ((F.1+split1K (h i)) /ₘ d i).natDegree = m - (d i).natDegree := (hdeg _).trans (by rw [hh.2])
  have hMm : ((F.1+split1K (h i)) /ₘ d i).Monic := by
    obtain ⟨a,ha⟩ := hdF i
    rw [ha,mul_divByMonic_cancel_left _ (hd i)]
    exact (hd i).of_mul_monic_left (ha ▸ hh.1)
  have hFx : (frobNormMapK x).natDegree ≤ m := by
    by_cases h : frobNormMapK x = 0
    · simp [h]
    · have hh' := natDegree_lt_of_mem_degreeLTK ((hbox x).mp hx) h
      omega
  have hA : ((frobNormMapK x + split0K (h i)) /ₘ d i).natDegree ≤ m - (d i).natDegree := by
    rw [hdeg]
    exact Nat.sub_le_sub_right ((natDegree_add_le _ _).trans (max_le hFx ((splitK_deg_le_shiftMaxDegK h i).1.trans hm.le))) _
  exact muK_frob_single_odd (by have := hs i; omega) hA hMm hMd hcop hW

end LiouvilleActualRow
