import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceWeights
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Shape

namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated MaynardBilinear MaynardPreSieve CMGold
open scoped Classical Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k H i z : ℕ} {δ τ v : ℝ}
variable {P Q D : Ideal (𝓞 K)} {A T : Finset (Ideal (𝓞 K))} {s b : Multiset ℕ}

def endpoint (n H : ℕ) (δ : ℝ) (i : ℕ) := (H:ℝ)^((i:ℝ)*δ*n/22)

theorem pool_large (h : P ∈ pool K H (cutoff H τ) v) : (H:ℝ)^τ < P.absNorm :=
  rough_of_norm_coprime K (by positivity) (mem_pool.mp h).2.2.2
    (prime_of_pool h) (dvd_refl P)

theorem idx_range (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ) (hP : P ≠ ⊥) :
    idx n H δ P = i ↔
    endpoint n H δ (i-1) < P.absNorm ∧ (P.absNorm:ℝ) ≤ endpoint n H δ i ∨
    (i = 0 ∧ (P.absNorm:ℝ) ≤ 1) := by
  by_cases hi : i = 0
  · subst i
    have he : endpoint n H δ 0 = 1 := by simp [endpoint]
    have h : idx n H δ P = 0 ↔ (P.absNorm:ℝ) ≤ 1 := by
      rw [idx,Nat.ceil_eq_zero,div_le_iff₀ hδ,zero_mul,ht_le_iff hn hH hP]
      norm_num
    rw [h,Nat.zero_sub,he]
    exact ⟨fun hh => Or.inr ⟨rfl,hh⟩,fun hh => hh.elim And.right And.right⟩
  rw [idx,Nat.ceil_eq_iff hi,lt_div_iff₀ hδ,div_le_iff₀ hδ,
    ← not_le,ht_le_iff hn hH hP,ht_le_iff hn hH hP,not_le]
  simp only [endpoint,hi,false_and,or_false]

theorem idx_mono (n : ℕ) (hH : 1 < (H:ℝ)) (hδ : 0 < δ) (hP : P ≠ ⊥)
    (hle : P.absNorm ≤ Q.absNorm) : idx n H δ P ≤ idx n H δ Q := by
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.log_le_log (norm_pos hP) (Nat.cast_le.mpr hle)) (Real.log_pos hH).le)
      (by positivity)) hδ.le

def group (K : Type) [Field K] [NumberField K] (n H z : ℕ) (v δ : ℝ)
    (s : Multiset ℕ) : Finset (Ideal (𝓞 K)) :=
  (((pool K H z v).powerset).filter fun A => shape (idx n H δ) A = s).image modulus

theorem mem_group : D ∈ group K n H z v δ s ↔
    ∃ A ⊆ pool K H z v, shape (idx n H δ) A = s ∧ modulus A = D := by
  simp only [group,mem_image,mem_filter,mem_powerset,← and_assoc]

theorem group_coprime (hd : D ∈ group K n H z v δ s) :
    (primorial z).Coprime D.absNorm := by
  obtain ⟨_,hs,_,rfl⟩ := mem_group.mp hd
  exact modulus_coprime hs

theorem group_ne (hd : D ∈ group K n H z v δ s) : D ≠ ⊥ := by
  obtain ⟨_,hs,_,rfl⟩ := mem_group.mp hd
  exact modulus_ne_zero hs

theorem group_shape (hd : D ∈ group K n H z v δ s) :
    shape (idx n H δ) (supp H z v D) = s := by
  obtain ⟨A,hs,he,rfl⟩ := mem_group.mp hd
  rwa [supp_modulus hs]

theorem group_prod (hd : D ∈ group K n H z v δ s) :
    modulus (supp H z v D) = D := by
  obtain ⟨A,hs,he,rfl⟩ := mem_group.mp hd
  rw [supp_modulus hs]

theorem width_ht (n : ℕ) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (hs : A ⊆ pool K H z v) (he : shape (idx n H δ) A = s) :
    ht n H (modulus A) ≤ width δ s ∧
    width δ s ≤ ht n H (modulus A) + (s.card:ℝ)*δ := by
  rw [←he,width_shape,shape_card]
  exact grid_bounds n hH hδ (fun _ hp => (mem_pool.mp (hs hp)).1)

theorem group_span (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (hu : width δ b ≤ topCut) (hd : D ∈ group K n H z v δ b) :
    (D.absNorm:ℝ) ≤ (H:ℝ)^(span n) := by
  obtain ⟨A,hs,he,rfl⟩ := mem_group.mp hd
  have ht := (width_ht n hH hδ hs he).1.trans hu
  apply ((ht_le_iff hn hH (modulus_ne_zero hs) topCut).mp ht).trans
  apply Real.rpow_le_rpow_of_exponent_le hH.le
  unfold topCut span
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem exists_slices (K : Type) [Field K] [NumberField K]
    (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ) (hτ : 0 < τ)
    (hl : border ≤ width δ b) (hu : width δ b ≤ topCut) :
    ∃ B : PrimeSlices K H τ (span n), B.columns = group K n H (cutoff H τ) (span n) δ b := by
  let Z := cutoff H τ
  let U := pool K H Z (span n)
  let f : Ideal (𝓞 K) → ℕ := idx n H δ
  have hb : b.toFinset.Nonempty := by
    by_contra! he
    have hz : b = 0 := Multiset.toFinset_eq_empty.mp he
    rw [hz] at hl
    norm_num [border,width] at hl
  obtain ⟨i,hb',hle⟩ := exists_min_image b.toFinset id hb
  let t := b.erase i
  have heq : b = i ::ₘ t := (Multiset.cons_erase (Multiset.mem_toFinset.mp hb')).symm
  obtain ⟨r,hi,ho,_⟩ := exists_norm_rank U
  let family := (smallSets K H Z (span n) ((H:ℝ)^(span n))).filter
    (fun V => shape f V = t)
  let ps := fun V : Finset (Ideal (𝓞 K)) => U.filter fun P => f P = i ∧ ∀ Q ∈ V, r P < r Q
  have hsub (V) (hv : V ∈ family) : V ⊆ U :=
    mem_powerset.mp (mem_filter.mp (mem_filter.mp hv).1).1
  have hτ1 := Real.one_le_rpow hH.le hτ.le
  have hzero := zero_lt_one.trans hH
  let B : PrimeSlices K H τ (span n) :=
    { support := family
      primes := ps
      lo := fun _ => max ((H:ℝ)^τ) (endpoint n H δ (i-1))
      hi := fun V => cap (min ((H:ℝ)^(span n)) (endpoint n H δ i)) V
      rank := r
      supp := filter_subset ..
      lower := fun _ _ => le_max_left ..
      upper := by
        intro V hv
        refine lt_cap.mpr ⟨lt_min (Real.rpow_pos_of_pos hzero _) (Real.rpow_pos_of_pos hzero _),?_⟩
        exact fun P hp => norm_pos (mem_pool.mp (hsub V hv hp)).1
      bounds := by
        intro V hv P hp
        obtain ⟨hp',hidx,hlt⟩ := mem_filter.mp hp
        have hn' := mem_pool.mp hp'
        have hgt := pool_large hp'
        obtain ⟨hl',hu'⟩ := ((idx_range hn hH hδ hn'.1).mp hidx).resolve_right
          (fun h => (hτ1.trans_lt hgt).not_ge h.2)
        refine ⟨hp',max_lt hgt hl',le_cap.mpr ⟨le_min hn'.2.2.1 hu',?_⟩,hlt⟩
        intro Q hQ
        exact Nat.cast_le.mpr (le_of_not_gt fun h =>
          (ho Q (hsub V hv hQ) P hp' h).not_ge (hlt Q hQ).le)
      covers := by
        intro V hv P hp hp' hlow hhigh
        obtain ⟨hτ',hl'⟩ := max_lt_iff.mp hlow
        obtain ⟨hup,hV⟩ := lt_cap.mp hhigh
        obtain ⟨hv',hu'⟩ := lt_min_iff.mp hup
        have hc : (primorial Z).Coprime P.absNorm := by
          rw [Nat.coprime_comm,hp'.coprime_iff_not_dvd,hp'.dvd_primorial_iff]
          exact not_le.mpr ((Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^τ)).mpr hτ')
        have hpU : P ∈ U := mem_pool.mpr
          ⟨hp.ne_zero,Ideal.isPrime_of_prime hp,hv'.le,hc⟩
        exact mem_filter.mpr ⟨hpU,(idx_range hn hH hδ hp.ne_zero).mpr
          (Or.inl ⟨hl',hu'.le⟩),fun Q hQ => ho P hpU Q (hsub V hv hQ)
            (Nat.cast_lt.mp (hV Q hQ))⟩ }
  refine ⟨B,?_⟩
  ext D
  rw [B.mem_columns,mem_group]
  constructor
  · rintro ⟨V,hV,P,hP,rfl⟩
    obtain ⟨_,hn',hs,he⟩ := B.valid hV hP
    have e₁ : f P = i := (mem_filter.mp (show P ∈ ps V from hP)).2.1
    have e₂ : shape f V = t := (mem_filter.mp (show V ∈ family from hV)).2
    exact ⟨_,hs,by rw [shape_insert f hn',e₁,e₂,←heq],he⟩
  rintro ⟨A,hA,hshape,rfl⟩
  change shape f A = b at hshape
  obtain ⟨Q,hQ,hq⟩ := (mem_shape f).mp (hshape.symm ▸ Multiset.mem_toFinset.mp hb' :
    i ∈ shape f A)
  obtain ⟨P,hP,hmin⟩ := exists_min_image A r ⟨Q,hQ⟩
  have hpq : P.absNorm ≤ Q.absNorm :=
    le_of_not_gt fun h => (ho Q (hA hQ) P (hA hP) h).not_ge (hmin Q hQ)
  have hfp : f P = i := le_antisymm ((idx_mono n hH hδ
    (mem_pool.mp (hA hP)).1 hpq).trans_eq hq) (hle (f P) (Multiset.mem_toFinset.mpr
      (hshape ▸ (mem_shape f).mpr ⟨P,hP,rfl⟩)))
  have hev : shape f (A.erase P) = t := by
    apply (Multiset.cons_inj_right i).mp
    rw [← hfp,← shape_insert f (notMem_erase _ _),insert_erase hP,hshape,hfp,←heq]
  have hmod : modulus (A.erase P) ∣ modulus A := by
    apply (modulus_dvd_iff ((erase_subset _ _).trans hA) _).mpr
    exact fun Q hQ => (modulus_dvd_iff hA _).mp dvd_rfl Q (mem_erase.mp hQ).2
  have hd : modulus A ∈ group K n H Z (span n) δ b := mem_group.mpr ⟨A,hA,hshape,rfl⟩
  have hbnd := (norm_dvd (modulus_ne_zero hA) hmod).trans (group_span hn hH hδ hu hd)
  refine ⟨A.erase P,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans hA),hbnd⟩,hev⟩,
    P,mem_filter.mpr ⟨hA hP,hfp,?_⟩,?_⟩
  · intro Q hQ
    obtain ⟨hne,hQ'⟩ := mem_erase.mp hQ
    exact lt_of_le_of_ne (hmin Q hQ') (fun e => hne (hi (hA hQ') (hA hP) e.symm))
  · rw [← show modulus (insert P (A.erase P)) = P * modulus (A.erase P) from
      prod_insert (notMem_erase _ _),insert_erase hP]


end
end RadicalSieve
