import Conjectures.Goldbach.Hx1454Exceptions.Part010
import Conjectures.Goldbach.Hx1454Exceptions.Part014
import Conjectures.Goldbach.Hx1454Exceptions.Part022
import Conjectures.Goldbach.Hx1454Exceptions.Part027
import Conjectures.Goldbach.Hx1454Exceptions.Part028
import Conjectures.Goldbach.Hx1454Exceptions.Part029
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SampleRatPack -/
section
namespace HXEX19.Sample

open ArcChoice Finset

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ}

theorem energy_pack_table (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hY : 4*X < S^6) (hS : 20 < S) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Real.sqrt (4*(X:ℝ)))*I.card +
        46*(S:ℝ)*J.card*(2*(X:ℝ)^(δ/4)*Real.sqrt (4*(X:ℝ))^3/V^2) :=
  energy_pack_grid hx hb hc hP hK hY
    (fun y _ => rat_nondiv_images hx hb hP hK hY y)
    (fun y _ => rat_div_image hx hb hS hK (hc.height_count hx hb).1 y)

end HXEX19.Sample
end

/- Goldbach19.SampleTagKernel -/
section
namespace HXEX19.Sample

open AddCircle Collision Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def tagKernel (L : ℕ) (z : AddCircle (1:ℝ)) : ℝ :=
  ‖∑ h ∈ range L, fourier (h:ℤ) z‖ ^ 2

noncomputable def tagMoment (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (d : ℕ) : ℝ :=
  ‖∑ i ∈ J, fourier (d:ℤ) (θ i)‖ ^ 2

theorem tagKernel_nonneg (L : ℕ) (z : AddCircle (1:ℝ)) : 0 ≤ tagKernel L z :=
  sq_nonneg _

theorem tagKernel_lower {B : ℝ} (hB : 0 < B) {z : AddCircle (1:ℝ)} (hz : ‖z‖ ≤ 1/B) :
    (⌈B/16⌉₊:ℝ)^2 ≤ 4 * tagKernel ⌈B/16⌉₊ z := by
  let L := ⌈B/16⌉₊
  have herr : ‖∑ h ∈ range L, (fourier (h:ℤ) z - 1)‖ ≤ ∑ _h ∈ range L, (1/2:ℝ) := by
    refine norm_sum_le_of_le _ fun h hh => ?_
    have hh' : (h:ℝ) < B/16 := Nat.lt_ceil.mp (mem_range.mp hh)
    calc
      _ ≤ 2 * Real.pi * h * ‖z‖ := fourier_chord h z
      _ ≤ 2 * 4 * h * (1/B) := by gcongr; exact Real.pi_lt_four.le
      _ = 8 * (h:ℝ) / B := by ring
      _ ≤ 1/2 := (div_le_iff₀ hB).mpr (by linarith)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at herr
  rw [norm_sub_rev] at herr
  have hl := (norm_sub_norm_le _ _).trans herr
  rw [Complex.norm_natCast] at hl
  have hl' : (L:ℝ)/2 ≤ ‖∑ h ∈ range L, fourier (h:ℤ) z‖ := by linarith
  change (L:ℝ)^2 ≤ 4 * ‖∑ h ∈ range L, fourier (h:ℤ) z‖ ^ 2
  linarith only [pow_le_pow_left₀ (by positivity) hl' 2]

private theorem char_sub (d : ℤ) (x y : AddCircle (1:ℝ)) :
    fourier d (x-y) = fourier d x * conj (fourier d y) := by
  rw [← fourier_neg, sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply,
    zsmul_add, smul_neg, neg_smul, toCircle_add, Circle.coe_mul]

private theorem kernel_cast (L : ℕ) (z : AddCircle (1:ℝ)) :
    (tagKernel L z : ℂ) = ∑ h ∈ range L, ∑ k ∈ range L, fourier ((h:ℤ)-k) z := by
  rw [tagKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [sub_eq_add_neg, fourier_add, fourier_neg]

private theorem moment_cast (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (d : ℤ) :
    ((‖∑ i ∈ J, fourier d (θ i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ J, ∑ j ∈ J, fourier d (θ i - θ j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (char_sub d _ _).symm

private theorem gap_moment (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (p h k : ℕ) :
    ‖∑ i ∈ J, fourier ((h:ℤ)-k) (p • θ i)‖ ^ 2 = tagMoment J θ (Nat.dist h k * p) := by
  have he (d i : ℕ) : fourier (d:ℤ) (p • θ i) = fourier ((d*p:ℕ):ℤ) (θ i) := by
    rw [fourier_apply, fourier_apply, natCast_zsmul, natCast_zsmul, mul_smul]
  unfold tagMoment
  rcases le_total k h with hh | hh
  · rw [Nat.dist_eq_sub_of_le_right hh, ← Nat.cast_sub hh]
    simp_rw [he]
  · rw [Nat.dist_eq_sub_of_le hh, show (h:ℤ)-k = -((k-h:ℕ):ℤ) by omega]
    simp_rw [fourier_neg, he, ← map_sum, Complex.norm_conj]

theorem tagKernel_expand (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (L p : ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) =
      ∑ h ∈ range L, ∑ k ∈ range L, tagMoment J θ (Nat.dist h k * p) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, kernel_cast, ← gap_moment, moment_cast]
  simpa only [sum_product] using
    (sum_comm (s := J ×ˢ J) (t := range L ×ˢ range L) (f := fun i h =>
      fourier ((h.1:ℤ)-h.2) (p • θ i.1 - p • θ i.2)))

private theorem gap_row {L h : ℕ} (hh : h ∈ range L) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ k ∈ range L, f (Nat.dist h k)) ≤ f 0 + 2 * ∑ d ∈ (range L).erase 0, f d := by
  rw [← add_sum_erase _ _ hh, Nat.dist_eq_zero rfl]
  apply add_le_add le_rfl
  apply sum_repeated f _ _ (fun d _ => hf d)
  · intro k hk
    obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    have h₁ := mem_range.mp hh
    have h₂ := mem_range.mp hk'
    rw [mem_erase, mem_range, Nat.dist]
    omega
  · intro d _
    have hs : (((range L).erase h).filter fun k => Nat.dist h k = d) ⊆ {h-d,h+d} := by
      intro k hk
      have hk' := (mem_filter.mp hk).2
      rw [Nat.dist] at hk'
      rw [mem_insert, mem_singleton]
      omega
    exact_mod_cast (card_le_card hs).trans card_le_two

theorem tagKernel_upper (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (L p : ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) ≤
      (L:ℝ) * ((J.card:ℝ)^2 + 2 * ∑ d ∈ (range L).erase 0, tagMoment J θ (d*p)) := by
  rw [tagKernel_expand]
  have h := sum_le_sum (s := range L) fun _h hh =>
    gap_row hh (fun d => tagMoment J θ (d*p)) (fun _ => sq_nonneg _)
  have hz : tagMoment J θ 0 = (J.card:ℝ)^2 := by
    simp only [tagMoment, Nat.cast_zero, fourier_zero, sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
  simpa only [zero_mul, hz, sum_const, card_range, nsmul_eq_mul] using h

private theorem grid_swap (Y i d : ℕ) (t : AddCircle (1:ℝ)) :
    fourier (d:ℤ) (t + (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ))) =
      fourier (d:ℤ) t * fourier (i:ℤ) (((d:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) := by
  have h : d • (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) =
      i • (((d:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm (d:ℝ)]
  simp only [fourier_apply, natCast_zsmul, smul_add, toCircle_add, Circle.coe_mul, h]

theorem tagMoment_grid {Y : ℕ} {J : Finset ℕ} (hY : 0 < Y) (hJ : J ⊆ range Y)
    (t : AddCircle (1:ℝ)) :
    (∑ d ∈ range Y, tagMoment J (fun i => t + (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ))) d) =
      (Y:ℝ) * J.card := by
  let w (i : ℕ) : ℂ := if i ∈ J then 1 else 0
  have hw : (∑ i ∈ range Y, ‖w i‖^2) = (J.card:ℝ) := by
    simp only [w, apply_ite norm, norm_one, norm_zero, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      sum_ite_mem, inter_eq_right.mpr hJ, sum_const, nsmul_eq_mul, mul_one]
  rw [← hw, ← Boxes.parseval hY w 0]
  refine sum_congr rfl fun d _ => ?_
  unfold tagMoment
  simp only [grid_swap, ← mul_sum, norm_mul, show ‖fourier (d:ℤ) t‖ = 1 from Circle.norm_coe _,
    one_mul, zero_add, w, ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hJ]

end HXEX19.Sample
end

/- Goldbach19.SampleTag -/
section
namespace HXEX19.Sample

open AddCircle ArcChoice Collision Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {S Y X L K : ℕ} {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {B : ℝ}

theorem band_gap_sum (hY : Y < S^6) (hcut : ∀ d ∈ range L, ∀ p ∈ band S, d*p < Y)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ p ∈ band S, ∑ d ∈ (range L).erase 0, f (d*p)) ≤ 5 * ∑ d ∈ range Y, f d := by
  let E := band S ×ˢ (range L).erase 0
  let q (z : ℕ × ℕ) := z.2 * z.1
  have hq (z : ℕ × ℕ) (hz : z ∈ E) : q z ∈ (range Y).erase 0 := by
    obtain ⟨hp,hd⟩ := mem_product.mp hz
    obtain ⟨hne,hd'⟩ := mem_erase.mp hd
    exact mem_erase.mpr ⟨mul_ne_zero hne (mem_filter.mp hp).2.ne_zero,
      mem_range.mpr (hcut _ hd' _ hp)⟩
  have hm (n : ℕ) (hn : n ∈ (range Y).erase 0) :
      ((E.filter fun z => q z = n).card:ℝ) ≤ 5 := by
    obtain ⟨hne,hn'⟩ := mem_erase.mp hn
    have hc : (E.filter fun z => q z = n).card ≤ ((band S).filter fun p => p ∣ n).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_product.mp hz').1, he ▸ dvd_mul_left z.1 z.2⟩
      · intro a ha b hb he
        have hp := (mem_filter.mp (mem_product.mp (mem_filter.mp ha).1).1).2
        have heq : a.2 * a.1 = b.2 * b.1 :=
          (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        rw [← he] at heq
        exact Prod.ext he (mul_right_cancel₀ hp.ne_zero heq)
    exact_mod_cast hc.trans (rat_band_dvd_card (k := 5) (Nat.pos_of_ne_zero hne)
      ((mem_range.mp hn').trans hY))
  rw [← sum_product']
  apply (sum_repeated f hq hm (fun d _ => hf d)).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun d _ _ => hf d)) (by norm_num)

theorem tagKernel_band (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (hY : Y < S^6) (hcut : ∀ d ∈ range L, ∀ p ∈ band S, d*p < Y) :
    (∑ p ∈ band S, ∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) ≤
      (L:ℝ) * (S * (J.card:ℝ)^2 + 10 * ∑ d ∈ range Y, tagMoment J θ d) := by
  have hm := band_gap_sum hY hcut (tagMoment J θ) (fun _ => sq_nonneg _)
  apply (sum_le_sum (s := band S) fun p _ => tagKernel_upper J θ L p).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) (sq_nonneg _))
    (by linarith only [hm])

private theorem np_le_indices (hI : I ⊆ table J S) (g : ℕ × ℕ → ℕ) (y p : ℕ) :
    np I g y p ≤ ((J.filter fun i => (i,p) ∈ I ∧ g (i,p) = y).card:ℝ) := by
  unfold np
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro w hw
    obtain ⟨h,hy,hp⟩ := mem_filter.mp hw
    rw [← hp]
    exact mem_filter.mpr ⟨(mem_product.mp (hI h)).1,h,hy⟩
  · intro v hv w hw he
    exact Prod.ext he ((mem_filter.mp hv).2.2.trans (mem_filter.mp hw).2.2.symm)

theorem tagEnergy_kernel (hI : I ⊆ table J S) (hB : 0 < B) (K : ℕ)
    (θ : ℕ → AddCircle (1:ℝ)) (g : ℕ × ℕ → ℕ)
    (hclose : ∀ p i j, (i,p) ∈ I → (j,p) ∈ I → g (i,p) = g (j,p) →
      ‖p • θ i - p • θ j‖ ≤ 1/B) :
    (⌈B/16⌉₊:ℝ)^2 * tagEnergy I g K S ≤
      4 * ∑ p ∈ band S, ∑ i ∈ J, ∑ j ∈ J, tagKernel ⌈B/16⌉₊ (p • θ i - p • θ j) := by
  let L := ⌈B/16⌉₊
  rw [tagEnergy, sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun p _ => ?_
  let A (y : ℕ) := J.filter fun i => (i,p) ∈ I ∧ g (i,p) = y
  let F (z : ℕ × ℕ) := tagKernel L (p • θ z.1 - p • θ z.2)
  let b (z : ℕ × ℕ) := g (z.1,p)
  have hf (z : ℕ × ℕ) : 0 ≤ F z := tagKernel_nonneg _ _
  have hcell (y : ℕ) : (L:ℝ)^2 * (np I g y p)^2 ≤
      4 * ∑ z ∈ J ×ˢ J with b z = y, F z := by
    have hs : A y ×ˢ A y ⊆ (J ×ˢ J).filter fun z => b z = y := by
      intro z hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩,
        (mem_filter.mp hi).2.2⟩
    calc
      _ ≤ (L:ℝ)^2 * ((A y).card:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (np_le_indices hI g y p) 2) (sq_nonneg _)
      _ = ∑ _z ∈ A y ×ˢ A y, (L:ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq ((A y).card:ℝ), mul_comm]
      _ ≤ ∑ z ∈ A y ×ˢ A y, 4 * F z := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        obtain ⟨hi',hgi⟩ := (mem_filter.mp hi).2
        obtain ⟨hj',hgj⟩ := (mem_filter.mp hj).2
        exact tagKernel_lower hB (hclose p _ _ hi' hj' (hgi.trans hgj.symm))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
          (fun z _ _ => hf z)) (by norm_num)
  rw [mul_sum]
  apply (sum_le_sum (s := range K) fun y _ => hcell y).trans
  rw [← mul_sum, sum_fiberwise_eq_sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => hf z)).trans_eq
    (sum_product J J F)

theorem tagEnergy_le_of_close (hI : I ⊆ table J S) (hB : 0 < B) (hBS : B*S = Y)
    (hN : (J.card:ℝ) ≤ B) (hY : Y < S^6) (K : ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (g : ℕ × ℕ → ℕ)
    (hclose : ∀ p i j, (i,p) ∈ I → (j,p) ∈ I → g (i,p) = g (j,p) →
      ‖p • θ i - p • θ j‖ ≤ 1/B)
    (hgrid : (∑ d ∈ range Y, tagMoment J θ d) = (Y:ℝ)*J.card) :
    tagEnergy I g K S ≤ 704 * (S:ℝ) * J.card := by
  let L := ⌈B/16⌉₊
  have hl : B/16 ≤ (L:ℝ) := Nat.le_ceil _
  have hl' : 0 < (L:ℝ) := by linarith
  have hcut (d : ℕ) (hd : d ∈ range L) (p : ℕ) (hp : p ∈ band S) : d*p < Y := by
    have hd' : (d:ℝ) < B/16 := Nat.lt_ceil.mp (mem_range.mp hd)
    have hp' : (p:ℝ) < 2*S := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have he : (d:ℝ)*p < Y := calc
      _ < B/16 * (2*S) := by gcongr
      _ ≤ (Y:ℝ) := by rw [← hBS]; linarith [mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) S)]
    exact_mod_cast he
  have hk := tagKernel_band J θ hY hcut
  rw [hgrid, ← hBS] at hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl')
  apply (tagEnergy_kernel hI hB K θ g hclose).trans
  apply (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 4)).trans
  have hn : (J.card:ℝ)^2 ≤ B * J.card := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)
  have hbl : B ≤ 16*(L:ℝ) := by linarith
  calc
    _ ≤ 4 * ((L:ℝ) * (S * (B * J.card) + 10 * (B*S*J.card))) := by gcongr
    _ = 44 * (L:ℝ) * B * S * J.card := by ring
    _ ≤ 44 * (L:ℝ) * (16*L) * S * J.card := by gcongr
    _ = _ := by ring

theorem tagEnergy_le {t : AddCircle (1:ℝ)} (hI : I ⊆ table J S) (hJ : J ⊆ range (4*X))
    (hN : (J.card:ℝ) ≤ 4*(X:ℝ)/S) (hB : 16 ≤ 4*(X:ℝ)/S)
    (hK : 4*(X:ℝ)/S ≤ K) (hY : 4*X < S^6) :
    tagEnergy I (bin X K t) K S ≤ 1024 * (S:ℝ) * J.card := by
  have hb : 0 < 4*(X:ℝ)/S := by linarith
  have hk : 0 < K := by exact_mod_cast hb.trans_le hK
  have hs : 0 < S := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hY
  have hbs : 4*(X:ℝ)/S*S = ((4*X:ℕ):ℝ) := by
    rw [div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  have hy : 0 < 4*X := by
    have : (0:ℝ) < ((4*X:ℕ):ℝ) := hbs ▸ mul_pos hb (Nat.cast_pos.mpr hs)
    exact_mod_cast this
  refine (tagEnergy_le_of_close hI hb hbs hN hY K (fun i => t + sample X i)
    (bin X K t) ?_ ?_).trans (by gcongr; norm_num)
  · intro p i j _ _ he
    have hh : ‖orbitLabel X t (i,p) - orbitLabel X t (j,p)‖ < 1/(K:ℝ) := cell_close hk he
    exact hh.le.trans (one_div_le_one_div_of_le hb hK)
  · simpa only [sample, Nat.cast_mul, Nat.cast_ofNat] using tagMoment_grid hy hJ t

end HXEX19.Sample
end

/- Goldbach19.LiftGraphTable -/
section
namespace HXEX19.LiftGraph

open Finset

variable (X : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ)

def vertices (st : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter fun x => st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧
    g (x.1, st.1) = g (x.2, st.2)

def parked (st : ℕ × ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (vertices X I g st).filter fun x => p ≠ st.1 ∧ p ≠ st.2 ∧
    (x.1, p) ∈ I ∧ (x.2, p) ∈ I

def contact (p : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (g (x.1, p), g (x.2, p))

def entries (st b : ℕ × ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (parked X I g st p).filter fun x => contact g p x = b

noncomputable def occupancy (y : ℕ) : ℝ := ((I.filter fun w => g w = y).card : ℝ)

noncomputable def tagged (y p : ℕ) : ℝ :=
  ((I.filter fun w => g w = y ∧ w.2 = p).card : ℝ)

noncomputable def pairWeight (b : ℕ × ℕ) : ℝ := occupancy I g b.1 * occupancy I g b.2

noncomputable def loads (A : Finset ℕ) (st b : ℕ × ℕ) : ℝ :=
  ∑ p ∈ A, ((entries X I g st b p).card : ℝ)

def TwoCells : Prop :=
  ∀ ⦃i j p q : ℕ⦄, p ≠ q → (i, p) ∈ I → (j, p) ∈ I → (i, q) ∈ I → (j, q) ∈ I →
    g (i, p) = g (j, p) → g (i, q) = g (j, q) → i = j

variable {X I g} {A Y : Finset ℕ} {st b b' x : ℕ × ℕ} {p : ℕ}

theorem mem_vertices : x ∈ vertices X I g st ↔
    (x.1 ∈ X ∧ x.2 ∈ X) ∧ st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧
    g (x.1, st.1) = g (x.2, st.2) := by
  rw [vertices, mem_filter, mem_product]

theorem mem_entries : x ∈ entries X I g st b p ↔
    x ∈ vertices X I g st ∧ p ≠ st.1 ∧ p ≠ st.2 ∧ (x.1, p) ∈ I ∧ (x.2, p) ∈ I ∧
    contact g p x = b := by
  simp only [entries, parked, mem_filter, and_assoc]

theorem entries_sub (st b : ℕ × ℕ) (p : ℕ) : entries X I g st b p ⊆ vertices X I g st :=
  fun _ hx => (mem_entries.mp hx).1

theorem entries_unique (hx : x ∈ entries X I g st b p) (hy : x ∈ entries X I g st b' p) :
    b = b' := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

theorem entries_cap {μ : ℝ} (ht : TwoCells I g)
    (hb : tagged I g b.1 p ≤ μ) : ((entries X I g st b p).card : ℝ) ≤ μ := by
  apply le_trans _ hb
  unfold tagged
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1, p))
  · intro z hz
    obtain ⟨_, _, _, hz₁, _, he⟩ := mem_entries.mp hz
    exact mem_filter.mpr ⟨hz₁, congrArg Prod.fst he, rfl⟩
  · intro z hz w hw he
    obtain ⟨hz', _, hp, _, hz₂, hgz⟩ := mem_entries.mp hz
    obtain ⟨hw', _, _, _, hw₂, hgw⟩ := mem_entries.mp hw
    obtain ⟨_, _, _, hzt, ez⟩ := mem_vertices.mp hz'
    obtain ⟨_, _, _, hwt, ew⟩ := mem_vertices.mp hw'
    have hf := congrArg Prod.fst he
    change z.1 = w.1 at hf
    refine Prod.ext hf (ht hp hz₂ hw₂ hzt hwt (congrArg Prod.snd (hgz.trans hgw.symm)) ?_)
    rw [← ez, ← ew, hf]

theorem sum_vertices_le (X : Finset ℕ) (A : Finset ℕ) (hy : ∀ w ∈ I, g w ∈ Y) :
    (∑ st ∈ A ×ˢ A, ((vertices X I g st).card : ℝ)) ≤
      ∑ y ∈ Y, (occupancy I g y) ^ 2 := by
  let U := (A ×ˢ A).sigma (vertices X I g)
  let Z := fun y => I.filter fun w => g w = y
  let T := Y.sigma fun y => Z y ×ˢ Z y
  let enc : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
    fun z => ⟨g (z.2.1, z.1.1), (z.2.1, z.1.1), (z.2.2, z.1.2)⟩
  let dec : (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) → (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    fun z => ⟨(z.2.1.2, z.2.2.2), (z.2.1.1, z.2.2.1)⟩
  have hh : U.card ≤ T.card := by
    apply card_le_card_of_injOn enc
    · intro z hz
      obtain ⟨_, _, h₁, h₂, he⟩ := mem_vertices.mp (mem_sigma.mp hz).2
      exact mem_sigma.mpr ⟨hy _ h₁, mem_product.mpr
        ⟨mem_filter.mpr ⟨h₁, rfl⟩, mem_filter.mpr ⟨h₂, he.symm⟩⟩⟩
    · intro z _ w _ he
      exact congrArg dec he
  simp only [U, T, card_sigma, card_product] at hh
  simpa only [Z, occupancy, sq, Nat.cast_sum, Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr hh

theorem loads_sum (X A : Finset ℕ) (hy : ∀ w ∈ I, g w ∈ Y) (st : ℕ × ℕ) :
    (∑ b ∈ Y ×ˢ Y, pairWeight I g b * loads X I g A st b) =
      ∑ p ∈ A, ∑ x ∈ parked X I g st p, pairWeight I g (contact g p x) := by
  simp only [loads, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hm : ∀ x ∈ parked X I g st p, contact g p x ∈ Y ×ˢ Y := by
    intro x hx
    obtain ⟨_, _, _, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨hy _ h₁, hy _ h₂⟩
  rw [← sum_fiberwise_of_maps_to' hm (pairWeight I g)]
  exact sum_congr rfl fun b _ => by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem pair_costs {C : ℕ × ℕ → ℝ} {U : ℕ → ℝ} {S U₀ : ℝ}
    (hu : ∀ s ∈ A, 0 ≤ U s)
    (hpair : ∀ st ∈ A ×ˢ A, C st ^ 2 ≤ U st.1 * U st.2)
    (ha : (A.card : ℝ) ≤ S) (hs : ∑ s ∈ A, U s ≤ U₀) :
    (∑ st ∈ A ×ˢ A, C st) ≤ S * U₀ ∧ (∑ st ∈ A ×ˢ A, C st ^ 2) ≤ U₀ ^ 2 := by
  have h0 : 0 ≤ ∑ s ∈ A, U s := sum_nonneg hu
  have hs0 := h0.trans hs
  have hsq : (∑ st ∈ A ×ˢ A, C st ^ 2) ≤ U₀ ^ 2 := by
    refine (sum_le_sum hpair).trans ?_
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul]
    rw [← sq]
    exact pow_le_pow_left₀ h0 hs 2
  refine ⟨?_, hsq⟩
  have hS := (Nat.cast_nonneg A.card).trans ha
  apply le_of_sq_le_sq _ (mul_nonneg hS hs0)
  have h := sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1 : ℝ)) C
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul] at h
  rw [mul_pow]
  exact h.trans (mul_le_mul (by rw [sq]; exact mul_self_le_mul_self (by positivity) ha)
    hsq (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

end HXEX19.LiftGraph
end

/- Goldbach19.SampleTwoCells -/
section
namespace HXEX19.Sample

open AddCircle ArcChoice Collision Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X K S : ℕ} {ψ : ℝ → ℝ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)}

private theorem unscale_close {p q : ℕ} {x : AddCircle (1:ℝ)}
    (h : p.Coprime q) (hK : p + q < K)
    (hp : ‖p • x‖ < 1/(K:ℝ)) (hq : ‖q • x‖ < 1/(K:ℝ)) :
    (p:ℝ) * ‖x‖ < 1/(K:ℝ) := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, (θ : AddCircle (1:ℝ)) = x := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hp hq
  let m := round (p * θ)
  let n := round (q * θ)
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet : |(((q:ℤ) * m - (p:ℤ) * n : ℤ) : ℝ)| < 1 := by
    calc
      _ = |(p:ℝ) * (q * θ - n) - (q:ℝ) * (p * θ - m)| := by push_cast; ring_nf
      _ ≤ (p:ℝ) * (1/K) + (q:ℝ) * (1/K) := by
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),
          abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
        exact add_le_add (mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg _))
      _ < 1 := by
        rw [← add_mul, mul_one_div, div_lt_one hk]
        exact_mod_cast hK
  have hd : |(q:ℤ) * m - (p:ℤ) * n| < 1 := by exact_mod_cast hdet
  have he : (q:ℤ) * m = (p:ℤ) * n := by have := abs_lt.mp hd; omega
  obtain ⟨a, ha⟩ := h.isCoprime.dvd_of_dvd_mul_left (show (p:ℤ) ∣ q * m from ⟨n, he⟩)
  have ha' : (m:ℝ) = (p:ℝ) * a := by exact_mod_cast ha
  rw [UnitAddCircle.norm_eq]
  calc
    _ ≤ (p:ℝ) * |θ - a| := mul_le_mul_of_nonneg_left (round_le _ _) (Nat.cast_nonneg _)
    _ = |(p:ℝ) * θ - m| := by
      rw [ha', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    _ < 1/(K:ℝ) := hp

theorem two_cells (hx : 0 < X) (hb : Block ψ X δ t J V P) (hI : I ⊆ table J S)
    (hK : 4*(X:ℝ)/S ≤ K) (hlarge : 4*S < K) :
    HXEX19.LiftGraph.TwoCells I (bin X K t) := by
  intro i j p q hne hip hjp hiq _ hgp hgq
  obtain ⟨hi, hp⟩ := mem_product.mp (hI hip)
  have hj := (mem_product.mp (hI hjp)).1
  have hq := (mem_product.mp (hI hiq)).2
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  obtain ⟨hs, hpu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  have hqu := (mem_Ico.mp (mem_filter.mp hq).1).2
  have hS : 0 < S := by omega
  have hk : 0 < K := by omega
  have close (r : ℕ) (hr : bin X K t (i,r) = bin X K t (j,r)) :
      ‖r • ((t + sample X i) - (t + sample X j))‖ < 1/(K:ℝ) := by
    rw [smul_sub]
    exact cell_close hk hr
  have hu := unscale_close hc (K:=K) (by omega) (close p hgp) (close q hgq)
  by_contra hij
  have hsep := hb.separated hi hj hij
  rw [dist_eq_norm] at hsep
  apply hu.not_ge
  calc
    1/(K:ℝ) ≤ 1/(4*(X:ℝ)/S) := one_div_le_one_div_of_le (by positivity) hK
    _ = (S:ℝ) * (1/(4*(X:ℝ))) := by rw [one_div_div, mul_one_div]
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hs) hsep (by positivity) (Nat.cast_nonneg _)

end HXEX19.Sample
end
