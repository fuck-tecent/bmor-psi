import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MeshSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceWeights

/- The fibre identities follow the arguments for crossing products in
   Maynard2020IncompleteNormFormsAsymptotic4k.MeshSupport, commit 2089407,
   Apache-2.0. The empty ordering set makes the ordering condition vacuous. -/

namespace MaynardBilinear
open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardTruncated
open MaynardOrderPartition MaynardQuantitativeBrun
open scoped Classical Topology
noncomputable section
namespace PrimeSlices
variable {K : Type} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {w τ v x M : ℝ} {H Y Z : ℕ} {t : ℤ}
variable (B : PrimeSlices K H τ v)

def block (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ)
    (V : Finset (Ideal (𝓞 K))) :=
  (B.primes V).filter fun _ =>
    rankPosition S B.columns ∅ r (first ∅ r 0) ∈ left i j

theorem block_conditions (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ)
    {V} (hv : V ∈ B.support) :
    PrimeInterval (B.block S r i j V) ∧
    ∀ P ∈ B.block S r i j V, (H:ℝ)^τ ≤ P.absNorm := by
  refine ⟨⟨fun P hp => (B.valid hv (mem_filter.mp hp).1).1,?_⟩,?_⟩
  · intro P hp R hr Q hq hpr hl hu
    have hp' := (B.bounds V hv P (mem_filter.mp hp).1).2.1
    have hr' := (B.bounds V hv R (mem_filter.mp hr).1).2.2.1
    exact mem_filter.mpr ⟨B.covers V hv Q hq hpr (hp'.trans (Nat.cast_lt.mpr hl))
      ((Nat.cast_lt.mpr hu).trans_le hr'),(mem_filter.mp hp).2⟩
  intro P hp
  exact (B.lower V hv).trans (B.bounds V hv P (mem_filter.mp hp).1).2.1.le

private theorem screened_block_iff {P d : Ideal (𝓞 K)} (hp : Prime P) (hd : d ≠ 0)
    (hc : (primorial Z).Coprime (P*d).absNorm) (hw : 0 < w) (t : ℤ) :
    P*d ∈ screenedWindow K Z (meshLeft w t) w ↔ normCode w (P*d) = t := by
  rw [mem_screenedWindow K (meshLeft_pos hw t).le hw.le,and_iff_right (mul_ne_zero hp.ne_zero hd),
    and_iff_right hc,normCode_iff_mesh hw (mul_ne_zero hp.ne_zero hd)]

theorem centered_sum (hw : 0 < w) (hy : meshLeft w t * (1+w) ≤ Y)
    (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ)
    (hc : ∀ D ∈ B.columns, (primorial Z).Coprime D.absNorm)
    (W : Ideal (𝓞 K) → E) :
    let G := screenedWindow K Z (meshLeft w t) w
    (∑ D ∈ idealBall K Y with normCode w D = t,
      centered S B.columns ∅ (idealBall K Y) r (fun _ => 1) (normCode w) Z i j D • W D) =
    ∑ V ∈ B.support, (1:ℝ) • primeContrast
      (blockPrimes (B.block S r i j V) (modulus V) w t) G (modulus V) W := by
  intro G
  apply (centered_column_fiber hw hy S B.columns ∅ r (fun _ => 1) i j hc W).trans
  rw [B.column_sum]
  apply sum_congr rfl
  intro V hv
  have hd := modulus_ne_zero (B.sub_pool hv)
  rw [one_smul,primeContrast_eq]
  have heq : blockPrimes (B.block S r i j V) (modulus V) w t =
      (B.primes V).filter fun P => P*modulus V ∈ G ∧
        rankPosition S B.columns ∅ r (first ∅ r (P*modulus V)) ∈ left i j := by
    ext P
    rw [mem_blockPrimes hw hd,block,mem_filter,mem_filter,first_empty r (P*modulus V) 0]
    by_cases hp : P ∈ B.primes V
    · have hP := (B.valid hv hp).1
      have hm : P*modulus V ∈ B.columns := B.mem_columns.mpr ⟨V,hv,P,hp,rfl⟩
      rw [show G = _ from rfl,screened_block_iff hP hd (hc _ hm) hw t]
      tauto
    · exact ⟨fun h => (hp h.1.1).elim,fun h => (hp h.1).elim⟩
  simp only [heq,sum_filter,one_smul]
  rfl

end PrimeSlices
end
end MaynardBilinear
