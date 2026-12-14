import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.RadColumns

namespace MaynardBilinear
open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardTruncated
open MaynardOrderPartition MaynardQuantitativeBrun
open scoped Classical Topology
noncomputable section
namespace PrimeSlices
variable {K : Type} [Field K] [NumberField K]
variable {w τ v x M : ℝ} {H Z : ℕ}
variable (B : PrimeSlices K H τ v)

def slab (V : Finset (Ideal (𝓞 K))) (x w : ℝ) : Finset (Ideal (𝓞 K)) :=
  (B.primes V).filter fun P =>
    x < (P.absNorm:ℝ)*(modulus V).absNorm ∧
    (P.absNorm:ℝ)*(modulus V).absNorm ≤ x*(1+w)

theorem slab_slice {V} (hv : V ∈ B.support) (hw : 0 ≤ w) (hx : 0 < x)
    (J : Ideal (𝓞 K)) :
    Slice (B.lo V) (B.hi V) ∅ J (x/(modulus V).absNorm) w (B.slab V x w) := by
  have hV := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (modulus_ne_zero (B.sub_pool hv)))
  have hn : 0 < ((modulus V).absNorm:ℝ) := Nat.cast_pos.mpr hV
  have he (P : Ideal (𝓞 K)) :
      P ∈ primeWindow K (x/(modulus V).absNorm) w ↔
      Prime P ∧ x < (P.absNorm:ℝ)*(modulus V).absNorm ∧
        (P.absNorm:ℝ)*(modulus V).absNorm ≤ x*(1+w) := by
    rw [mem_primeWindow K (div_pos hx hn).le hw,div_lt_iff₀ hn,
      div_mul_eq_mul_div,le_div_iff₀ hn]
  refine ⟨fun P hp => (he P).mpr ⟨(B.valid hv (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩,
    ?_,?_⟩
  · intro P hp
    have h := B.bounds V hv P (mem_filter.mp hp).1
    exact ⟨h.2.1,h.2.2.1,by simp⟩
  intro P hp hpr hl hu _
  obtain ⟨hp',h⟩ := (he P).mp hp
  exact mem_filter.mpr ⟨B.covers V hv P hp' hpr hl hu,h⟩

theorem support_mass (hm : (∑ V ∈ smallSets K H ⌊(H:ℝ)^τ⌋₊ v ((H:ℝ)^v),
    1/((modulus V).absNorm:ℝ)) ≤ M) :
    ∑ V ∈ B.support, 1/((modulus V).absNorm:ℝ) ≤ M :=
  (sum_le_sum_of_subset_of_nonneg B.supp (fun _ _ _ => by positivity)).trans hm

theorem first_empty (r : Ideal (𝓞 K) → ℕ) (D J : Ideal (𝓞 K)) :
    first ∅ r D = first ∅ r J := by simp [first,active]

theorem slab_total (hw : 0 ≤ w) (hx : 0 < x)
    (hc : ∀ D ∈ B.columns, (primorial Z).Coprime D.absNorm)
    (r : Ideal (𝓞 K) → ℕ) (J : Ideal (𝓞 K)) :
    (∑ D ∈ screenedWindow K Z x w,
      prefixWeight B.columns ∅ r (fun _ => 1) J D) =
      ∑ V ∈ B.support, (1:ℝ) * (B.slab V x w).card := by
  rw [sum_prefix,B.column_sum]
  apply sum_congr rfl
  intro V hv
  rw [one_mul,slab,natCast_card_filter]
  apply sum_congr rfl
  intro P hp
  have hD : P * modulus V ∈ B.columns := B.mem_columns.mpr ⟨V,hv,P,hp,rfl⟩
  rw [one_mul]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  rw [first_empty r (P*modulus V) J,and_iff_left le_rfl,
    mem_screenedWindow K hx.le hw, and_iff_right (B.ne_zero hD),
    and_iff_right (hc _ hD), map_mul,Nat.cast_mul]

end PrimeSlices
end
end MaynardBilinear
