import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TotalMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PrimeLowerBound
import Mathlib.Data.Fin.Tuple.Sort

namespace RadicalSieve.Mesh
open Finset Filter NumberField CMGold MaynardComparison MaynardIdealAnalytic
open scoped Classical Topology
noncomputable section
variable {m : ℕ}

variable {K : Type} [Field K] [NumberField K] {n H : ℕ} {a c : ℝ}

open MaynardTruncated MaynardPreSieve
variable {τ δ : ℝ} {I : Ideal (𝓞 K)}

theorem sorted_tuple {ι : Type*} (A : Finset ι) (t : ι → ℝ) (hc : A.card = m) :
    ∃ p : Fin m ↪ ι, univ.map p = A ∧ Monotone (fun i => t (p i)) := by
  let e := (Finset.equivFinOfCardEq hc).symm
  let f := fun i => t (e i).val
  let u := (Tuple.sort f).trans e
  let p : Fin m ↪ ι := ⟨fun i => (u i).val, fun _ _ h => u.injective (Subtype.ext h)⟩
  refine ⟨p,?_,Tuple.monotone_sort f⟩
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (u j).property
  · intro hi
    refine ⟨u.symm ⟨i,hi⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (u.apply_symm_apply ⟨i,hi⟩)

theorem size_range {ι : Type*} {A : Finset ι} {w : ι → ℝ}
    (hs : sized w A) (ht : ∀ i ∈ A, tiny ≤ w i) :
    1 ≤ A.card ∧ A.card ≤ 22 := by
  have hl := hs.1
  have hu := hs.2
  have h : (A.card:ℝ)*tiny ≤ mass w A := by
    simpa only [mass,sum_const,nsmul_eq_mul] using
      (sum_le_sum (f:=fun _ => tiny) (g:=w) ht)
  constructor
  · by_contra! hh
    rw [card_eq_zero.mp (by omega : A.card=0)] at hl
    norm_num [mass] at hl
  · by_contra! hh
    have h' : (23:ℝ) ≤ A.card := by exact_mod_cast (show 23≤A.card by omega)
    unfold tiny at h
    linarith

theorem positive_tag (hH : 1<(H:ℝ)) (hδ : 0<δ) (he : δ ≤ 1/1000000)
    (A : Finset (Ideal (𝓞 K)))
    (hs : sized (grid n H δ) A) (hp : ∀ P ∈ A, P.absNorm.Prime)
    (hI : modulus A = I)
    (hl : 0 < loss δ (shape (idx n H δ) A)) :
    ∃ j : Fin 22, tag n H j.val I (loss δ (shape (idx n H δ) A)) := by
  have ho : ¬openPattern δ (shape (idx n H δ) A) := by
    intro h
    simp [loss,h] at hl
  have ha : ¬accessible (grid n H δ) A :=
    fun h => ho ((accessible_iff (idx n H δ) δ A).mp h)
  have htiny : ∀ P ∈ A, tiny ≤ grid n H δ P := by
    intro P hP
    by_contra! hf
    have hz := sifted_out hs ha (fun Q _ => grid_nonneg n H hδ Q) hP hf
    rw [loss,if_neg ho,cost_eq] at hl
    change 0 < max 0 (-sieve (grid n H δ) A) at hl
    simp [hz] at hl
  obtain ⟨h₁,h₂⟩ := size_range hs htiny
  let j : Fin 22 := ⟨A.card-1,by omega⟩
  have hcard : A.card = j.val+1 := by dsimp [j];omega
  obtain ⟨p,hpA,hmono⟩ := sorted_tuple A (ht n H) hcard
  have hm (i : Fin (j.val+1)) : p i ∈ A := hpA ▸ Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let t := fun i => ht n H (p i)
  let w := fun i => grid n H δ (p i)
  let f := fun i => idx n H δ (p i)
  have heq : shape (idx n H δ) A = shape f univ := by
    rw [← hpA,shape,shape,Finset.map_val,Multiset.map_map]
    rfl
  have hs' : sized w univ := by
    have hm' : mass w univ = mass (grid n H δ) A := by
      rw [←hpA,mass,mass,sum_map]
    rw [sized,hm']
    exact hs
  have hu : ¬accessible w univ := fun h => ho (heq.symm ▸ (accessible_iff f δ _).mp h)
  have hr (i) : tiny ≤ w i := htiny _ (hm i)
  have hz : loss δ (shape (idx n H δ) A) = weightLoss w := by
    rw [loss,if_neg ho,heq,cost_eq]
    exact weight_sieve (Nat.succ_pos _) hs' hu hr
  have hP i := nz (hp _ (hm i))
  obtain ⟨hfit, hstate⟩ := pack_fit (w:=w) (t:=t)
    (show ∀ i, i≤Fin.last j.val from Fin.le_last) j.isLt hs' hu hr
    (fun i => ht_nonneg n hH (hP i)) (fun i => ht_le_grid n H hδ _)
    (fun i => (grid_lt n hH hδ (hP i)).le.trans (add_le_add le_rfl he)) hmono
  rw [hz]
  refine ⟨j,packed t (Fin.last j.val),hstate,p,?_,fun i => hp _ (hm i),hfit⟩
  rw [← hpA,modulus,prod_map] at hI
  exact hI
theorem margin (K : Type) [Field K] [NumberField K] (n : ℕ) (a c : ℝ)
    (hn : 0<n) (ha : 0<a) (hac : a<c) : Margin K n a c := by
  refine margin_of_loss_bound hn ha hac (show (94:ℝ)/100 < 1 by norm_num) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  change 0<τ at hτ
  let δ := dust / ((factorLimit n τ:ℝ)+1)
  have hp : 0<dust := by norm_num [dust]
  have hδ : 0<δ := by unfold δ; positivity
  have h : δ*((factorLimit n τ:ℝ)+1) = dust := div_mul_cancel₀ _ (by positivity)
  have hsmall : δ ≤ dust := by nlinarith [Nat.cast_nonneg (α:=ℝ) (factorLimit n τ)]
  have hd : (factorLimit n τ:ℝ)*δ ≤ dust := by linarith
  have he : δ ≤ 1/1000000 := hsmall.trans (by norm_num [dust])
  refine ⟨δ,hδ,hd,?_⟩
  filter_upwards [good_size (K:=K) hn hτ ha hac hδ hd,limits_eventually K hn ha hac,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hs hl hc hH
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  rw [div_le_iff₀ (RadicalSieve.scale_pos n hH),mul_assoc]
  unfold totalLoss
  refine all_bound ha hac (baseline_pos hn hH hac) hl (filter_subset ..)
    (fun _ _ => loss_nonneg ..) ?_
  intro I hi hv
  obtain ⟨hw,hcl⟩ := mem_filter.mp hi
  have hI : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hw).1).1
  have he' := exact_product hI hcl.1 (window_span hn hH' ha hac hc hw) (clean_sq hcl)
  refine positive_tag hH' hδ he _ (hs I hw hcl.1 (clean_sq hcl)) ?_ he' hv
  intro P hP
  have hP' := mem_pool.mp (mem_supp.mp hP).1
  apply prime_norm hP'.1 hP'.2.1
  intro u hu
  exact hcl.2 u (hu.trans (map_dvd Ideal.absNorm (mem_supp.mp hP).2))

end
end RadicalSieve.Mesh
