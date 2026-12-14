import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriStripe
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriVary -/
section

/-! Finite summation by parts in one real coordinate. Removing a maximizing
index costs the distance between the old endpoint and that index, even when
the maximum has multiplicity greater than one. -/

namespace Tri
open Finset

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}
  {Z : κ → ℝ} {v : ι → ℝ → ℂ} {g : ι → κ → ℂ} {C K l u : ℝ}

private lemma sum_at (w : ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ i ∈ I, ‖w i‖ ≤ R) (hk : (∑ i ∈ I, ‖∑ j ∈ J, g i j‖) ≤ K) :
    (∑ i ∈ I, ‖w i * ∑ j ∈ J, g i j‖) ≤ R * K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hR)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)

private lemma sum_difference (hC : 0 ≤ C)
    (hv : ∀ i ∈ I, ∀ x y : ℝ, ‖v i x - v i y‖ ≤ C * |x-y|)
    (hu : l ≤ u) (hZ : ∀ j ∈ J, l ≤ Z j ∧ Z j ≤ u)
    (hk : ∀ J' ⊆ J, (∑ i ∈ I, ‖∑ j ∈ J', g i j‖) ≤ K) :
    (∑ i ∈ I, ‖∑ j ∈ J, (v i (Z j) - v i u) * g i j‖) ≤ C * (u-l) * K := by
  classical
  induction J using Finset.strongInductionOn generalizing u with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · have hK : 0 ≤ K := by simpa using hk ∅ (empty_subset _)
      simpa using mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hu)) hK
    obtain ⟨m,hm,hmax⟩ := J.exists_max_image Z hJ
    have hm' := (hZ m hm).2
    have hprev := ih (J.erase m) (erase_ssubset hm) (hZ m hm).1
      (fun j hj => ⟨(hZ j (mem_of_mem_erase hj)).1,hmax j (mem_of_mem_erase hj)⟩)
      (fun J' hJ' => hk J' (hJ'.trans (erase_subset m J)))
    have hw : ∀ i ∈ I, ‖v i (Z m) - v i u‖ ≤ C * (u - Z m) := by
      intro i hi
      simpa only [abs_of_nonpos (sub_nonpos.mpr hm'),neg_sub] using hv i hi (Z m) u
    have hrest := sum_at (fun i => v i (Z m) - v i u)
      (mul_nonneg hC (sub_nonneg.mpr hm')) hw (hk J (Subset.refl _))
    refine le_trans ?_ ((add_le_add hprev hrest).trans_eq (by ring))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => le_trans ?_ (norm_add_le _ _)
    apply le_of_eq
    congr 1
    rw [sum_erase_eq_sub hm, sub_self, zero_mul, sub_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem variation_sum (hC : 0 ≤ C)
    (hv : ∀ i ∈ I, ∀ x : ℝ, ‖v i x‖ ≤ C ∧ ∀ y : ℝ, ‖v i x - v i y‖ ≤ C * |x-y|)
    (hu : l ≤ u) (hZ : ∀ j ∈ J, l ≤ Z j ∧ Z j ≤ u)
    (hk : ∀ J' ⊆ J, (∑ i ∈ I, ‖∑ j ∈ J', g i j‖) ≤ K) :
    (∑ i ∈ I, ‖∑ j ∈ J, v i (Z j) * g i j‖) ≤ C * (1 + (u-l)) * K := by
  have hd := sum_difference (v := v) hC (fun i hi x => (hv i hi x).2) hu hZ hk
  have he := sum_at (fun i => v i u) hC (fun i hi => (hv i hi u).1) (hk J (Subset.refl _))
  refine le_trans ?_ ((add_le_add hd he).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => le_trans ?_ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [sub_mul, sub_add_cancel]

theorem vary_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (I : Finset ι) (J : Finset κ) (Z : κ → ℝ) (a b : ι → ℝ) (g : ι → κ → ℂ)
      (L K : ℝ), 0 ≤ L → (∀ j ∈ J, |Z j| ≤ L) → (∀ i ∈ I, |a i| ≤ 2) →
      (∀ i ∈ I, |b i| ≤ 4) → (∀ J' ⊆ J, (∑ i ∈ I, ‖∑ j ∈ J', g i j‖) ≤ K) →
      (∑ i ∈ I, ‖∑ j ∈ J, vWeight (a i) (b i) (Z j) * g i j‖) ≤ C * (1+2*L) * K := by
  obtain ⟨C,hC,h⟩ := vWeight_bound
  refine ⟨C,hC,?_⟩
  intro I J Z a b g L K hL hZ ha hb hk
  rw [show 2*L = L - -L by ring]
  exact variation_sum (v := fun i => vWeight (a i) (b i)) (Z := Z)
    hC.le (fun i hi => h _ _ (ha i hi) (hb i hi))
    (neg_le_self hL) (fun j hj => abs_le.mp (hZ j hj)) hk

end Tri

end

/- TriFront -/
section

/-! Uniform first-completion weights on the short stripe. The common
variation variable is the signed ratio attached to a prime and a mode. -/
namespace Tri
open Finset Filter

variable {x D Q U E p t j : ℕ}

private lemma ratio_bound (hc : Scale x D Q U) {s : ℕ} (hs : s ∈ sset x D)
    {h : ℤ} (hh : h ∈ modes x D Q U) : |ratio x D Q U s h| ≤ L x := by
  have hd : (D : ℝ) ≤ s := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hs).1).1
  have hs' := hc.d_pos.trans_le hd
  have hL : 0 ≤ L x := by unfold L; positivity
  have hb := hc.b_pos
  have hh' : |h| ≤ (⌊L x * B x D Q U⌋₊ : ℤ) := abs_le.mpr
    (mem_Icc.mp (mem_erase.mp hh).2)
  have hc' : |(h : ℝ)| ≤ (⌊L x * B x D Q U⌋₊ : ℝ) := by exact_mod_cast hh'
  rw [ratio, abs_div, abs_mul, abs_of_pos hc.d_pos,
    abs_of_pos (mul_pos hs' hb), div_le_iff₀ (mul_pos hs' hb)]
  calc
    _ ≤ L x * B x D Q U * s := by
      gcongr
      exact hc'.trans (Nat.floor_le (by positivity))
    _ = _ := by ring

private lemma stripe_args (hc : Cluster x D Q U E p t j) {R : ℝ}
    (hR : ValidR x U R) {w : ℕ × ℕ} (hw : w ∈ stripe Q U p t j) :
    |B x D Q U * R / ((D:ℝ)*w.1*t)| ≤ 2 ∧
    |B x D Q U * (2*x) / ((D:ℝ)*w.1*t*(p*w.2))| ≤ 4 := by
  have h := hc.toScale
  have hd := h.d_pos
  have hQ : (Q:ℝ) ≤ w.1 := Nat.cast_le.mpr (mem_Ico.mp (mem_product.mp hw).1).1
  have ht : (D:ℝ) ≤ t := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hc.ht).1).1
  have hu : (U:ℝ) ≤ p*w.2 := by
    exact_mod_cast (mem_filter.mp (mem_product.mp hw).2).2.1
  have hq := h.q_pos.trans_le hQ
  have ht' := hd.trans_le ht
  have hu' := h.u_pos.trans_le hu
  have hM := h.m_pos
  have hb := h.b_pos
  have hr := (half_pos hM).trans_le hR.1
  have hs : B x D Q U * M x U ≤ (D:ℝ)*w.1*t := by
    rw [B, div_mul_cancel₀ _ hM.ne', show (Q:ℝ)*D^2 = D * (Q:ℝ) * D by ring]
    gcongr
  constructor
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact ((mul_le_mul_of_nonneg_left hR.2 hb.le).trans hs).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos (by positivity) hu')]
    calc
      _ = 2 * ((B x D Q U * M x U) * U) := by
        rw [mul_assoc (B x D Q U), M, div_mul_cancel₀ _ h.u_pos.ne']
        ring
      _ ≤ 4 * ((D:ℝ)*w.1*t*(p*w.2)) := by gcongr; norm_num

private lemma front_absorb {C l z : ℝ} (hc : 0 ≤ C) (h : 6*C ≤ l)
    (hl : 1 ≤ l) (hz : 0 ≤ z) :
    C * (1+2*l) * (2*z / l^175) ≤ z / l^170 := by
  have hl' := zero_lt_one.trans_le hl
  have hpow : C * (1+2*l) * 2 ≤ l^5 := by
    calc
      _ ≤ C * (l+2*l) * 2 := by gcongr
      _ = 6*C*l := by ring
      _ ≤ l*l := mul_le_mul_of_nonneg_right h hl'.le
      _ ≤ l^5 := by rw [←sq]; exact pow_le_pow_right₀ hl (by decide)
  calc
    _ = (C*(1+2*l)*2 / l^5) * (z / l^170) := by
      rw [div_mul_div_comm, ← pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hpow)

theorem front_at :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
      Cluster x D Q U E p t j → SquareAt x D Q U E p t j → FrontAt x D Q U E p t j := by
  obtain ⟨C,hC,hvar⟩ := vary_sum (ι := ℕ × ℕ) (κ := ℕ × ℤ)
  filter_upwards [l_big (6*C), l_big 1] with x hl hl'
  intro D Q U E p t j hc hsq R hR S hS a ha
  let I := stripe Q U p t j
  let J := (S.erase t) ×ˢ modes x D Q U
  let Z := fun z : ℕ × ℤ => ratio x D Q U z.1 z.2
  let α := fun w : ℕ × ℕ => B x D Q U * R / ((D:ℝ)*w.1*t)
  let β := fun w : ℕ × ℕ => B x D Q U * (2*x) / ((D:ℝ)*w.1*t*(p*w.2))
  let b := fun s : ℕ => fun _ : ℤ => a s * ((D:ℂ)/s)
  let g := fun (w : ℕ × ℕ) (z : ℕ × ℤ) =>
    if z.1.Coprime (p*w.2) then b z.1 z.2 * osc (E*(2*x)) (E*w.1) z.1 t p w.2 j z.2 else 0
  have hZ (z) (hz : z ∈ J) : |Z z| ≤ L x :=
    ratio_bound hc.toScale (hS (mem_erase.mp (mem_product.mp hz).1).2) (mem_product.mp hz).2
  have hK (J' : Finset (ℕ × ℤ)) (hJ' : J' ⊆ J) :
      (∑ i ∈ I, ‖∑ z ∈ J', g i z‖) ≤ 2*((E:ℝ)*Q*U*D) / (L x)^175 := by
    have hv : ValidI x D Q U t J' := by
      intro z hz
      obtain ⟨hs,hh⟩ := mem_product.mp (hJ' hz)
      exact mem_product.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hs).1,hS (mem_erase.mp hs).2⟩,hh⟩
    have hb (z) (hz : z ∈ J') : ‖b z.1 z.2‖ ≤ 1 := by
      have hs := (mem_erase.mp (mem_product.mp (hJ' hz)).1).2
      have hd : (D:ℝ) ≤ z.1 := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (hS hs)).1).1
      dsimp only [b]
      rw [norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((div_le_one (hc.toScale.d_pos.trans_le hd)).mpr hd)).trans (ha z.1 hs)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact front_cs hc hsq hv b hb
  exact (hvar I J Z α β g _ _ (zero_le_one.trans hl') hZ
    (fun _ hw => (stripe_args hc hR hw).1) (fun _ hw => (stripe_args hc hR hw).2) hK).trans
    (front_absorb hC.le hl hl' (by positivity))

end Tri

end
