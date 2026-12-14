import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23SingularLocal
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RamCRT
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23PrimeProd

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold CMGold.MajorMethod Finset
open scoped Classical
noncomputable section
namespace D23

private lemma tors_coprime {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : a.Coprime b)
    (F : Fr K → ℝ) :
    (∑ r ∈ tors K (a*b), F r) = ∑ r ∈ tors K a, ∑ s ∈ tors K b, F (r+s) := by
  let S := tors K a ×ˢ tors K b
  let f : Fr K × Fr K → Fr K := fun x => x.1 + x.2
  have hsub : S.image f ⊆ tors K (a*b) := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hr
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply add_mem_tors
    · exact (mem_tors_iff_dvd (mul_pos ha hb)).mpr
        (((mem_tors_iff_dvd ha).mp hx).trans (dvd_mul_right _ _))
    · exact (mem_tors_iff_dvd (mul_pos ha hb)).mpr
        (((mem_tors_iff_dvd hb).mp hy).trans (dvd_mul_left _ _))
  have hinj : Set.InjOn f S := by
    rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' he
    change x+y=x'+y' at he
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy'
    have heq : x-x' = y'-y := by rw [sub_eq_sub_iff_add_eq_add]; exact he.trans (add_comm _ _)
    have h1 := (mem_tors_iff_dvd ha).mp (sub_mem_tors hx hx')
    have h2 := (mem_tors_iff_dvd hb).mp (sub_mem_tors hy' hy)
    rw [← heq] at h2
    have ho : addOrderOf (x-x') ∣ 1 := by
      simpa [h.gcd_eq_one] using Nat.dvd_gcd h1 h2
    have he0 : x-x' = 0 := by
      simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp ho
    exact Prod.ext (sub_eq_zero.mp he0) (sub_eq_zero.mp (heq.symm.trans he0)).symm
  have hi : S.image f = tors K (a*b) := by
    apply eq_of_subset_of_card_le hsub
    unfold S
    rw [card_image_of_injOn hinj,card_product,card_tors K ha,card_tors K hb,
      card_tors K (mul_pos ha hb),mul_pow]
  rw [← hi,sum_image hinj]
  exact sum_product _ _ _

private def mass (a : ℕ) : ℝ := ∑ r ∈ tors K a, ‖ram r‖^3
private lemma mass_nn (a : ℕ) : 0 ≤ mass a := sum_nonneg fun _ _ => by positivity

private lemma mass_one : mass 1 = 1 := by
  have h1 : tors K 1 = {0} := by ext x; rw [mem_tors one_pos,one_nsmul,mem_singleton]
  unfold mass
  rw [h1,sum_singleton,ram_zero,norm_one,one_pow]
private lemma mass_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : a.Coprime b) :
    mass (a*b) = mass a * mass b := by
  unfold mass
  rw [tors_coprime ha hb h,sum_mul_sum]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  rw [ram_mul_tors ha hb h r s hr hs,norm_mul,mul_pow]

private lemma mass_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    mass (∏ p ∈ s, p) = ∏ p ∈ s, mass p := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,mass_one]
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs _ (mem_insert_of_mem hq)
    have hps : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes hp' (hs' _ hq)).mpr (by rintro rfl; exact hp hq))
    rw [prod_insert hp,prod_insert hp,mass_mul hp'.pos
      (Finset.prod_pos fun q hq => (hs' _ hq).pos) hps,ih hs']

private lemma mass_two (z : R) (ho : Odd z.re) (he : Even z.im) :
    mass 2 = 4 := by
  unfold mass
  trans ∑ _ ∈ tors K 2, (1:ℝ)
  · refine sum_congr rfl fun r hr => ?_
    have h := congrArg norm (two_phase z ho he r hr)
    rw [norm_mul, norm_wave, mul_one, norm_pow, norm_one] at h
    exact h
  rw [sum_const,card_tors K (by decide : 0<2), CMGold.deg_eq,rankTwo]
  norm_num

private lemma odd_part (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    (∏ p ∈ s, mass p) ≤ (99:ℝ)/50 := by
  refine le_trans ?_ (primeProd hs)
  exact Finset.prod_le_prod₀ (fun p _ => mass_nn p) (fun p hp => Singular.mass_bound (hs p hp).1)

private lemma center_mass (z : R) (ho : Odd z.re) (he : Even z.im)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    (∑ r ∈ centers K Q, ‖ram r‖^3) ≤ 4*((99:ℝ)/50) := by
  let s := (Icc 1 Q).filter Nat.Prime
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have h2 : 2 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hQ⟩,Nat.prime_two⟩
  let D := ∏ p ∈ s, p
  have hd : 0 < D := prod_pos fun p hp => (hs p hp).pos
  let A := (centers K Q).filter (fun r => ram r ≠ 0)
  have hsub : A ⊆ tors K D := by
    intro r hr
    obtain ⟨hr0,hne⟩ := mem_filter.mp hr
    obtain ⟨hpos,hle⟩ := mem_centers.mp hr0
    have hsq := ram_sqfree hpos hne
    have hsub' : (addOrderOf r).primeFactors ⊆ s := by
      intro p hp
      have hp0 := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0.pos, (Nat.le_of_dvd hpos
        (Nat.dvd_of_mem_primeFactors hp)).trans hle⟩, hp0⟩
    apply (mem_tors_iff_dvd hd).mpr
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact prod_dvd_prod_of_subset _ _ (fun p => p) hsub'
  have hodd : ∀ p ∈ s.erase 2, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    have hprime := hs p hp'
    exact ⟨hprime, by have := hprime.two_le; omega⟩
  calc
    _ = ∑ r ∈ A, ‖ram r‖^3 := by
      symm
      refine sum_subset (filter_subset _ _) fun r hr hr' => ?_
      have hh : ram r = 0 := by
        by_contra hn; exact hr' (mem_filter.mpr ⟨hr,hn⟩)
      rw [hh,norm_zero,zero_pow (by decide : 3 ≠ 0)]
    _ ≤ mass D := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    _ = 4 * ∏ p ∈ s.erase 2, mass p := by
      unfold D
      rw [mass_primes s hs, ← mul_prod_erase _ _ h2, mass_two z ho he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_part _ hodd) (by norm_num)

lemma series_lower (z : R) (ho : Odd z.re) (he : Even z.im) (Q : ℕ) (hQ : 0 < Q) :
    (1/20 : ℝ) ≤ (seriesPart Q (intEquiv z)).re := by
  by_cases hq : Q = 1
  · subst Q
    have h : centers K 1 = {0} := by
      ext r
      rw [mem_centers, mem_singleton]
      constructor
      · intro hr
        have h1 : addOrderOf r = 1 := by omega
        have h0 := addOrderOf_nsmul_eq_zero r
        rwa [h1, one_nsmul] at h0
      · rintro rfl; rw [addOrderOf_zero]; omega
    rw [seriesPart, h,sum_singleton,ram_zero,wave_zero_left]
    norm_num
  have hQ2 : 2 ≤ Q := by omega
  have hsub : tors K 2 ⊆ centers K Q := by
    intro r hr
    have hd := (mem_tors_iff_dvd (by decide : 0<2)).mp hr
    exact mem_centers.mpr ⟨Nat.pos_of_dvd_of_pos hd (by decide),
      (Nat.le_of_dvd (by decide) hd).trans hQ2⟩
  let F := fun r : Fr K => ram r ^ 3 * wave r (-intEquiv z)
  have hnn (r : Fr K) : 0 ≤ (F r).re + ‖ram r‖^3 := by
    have hh := Complex.re_le_norm (-F r)
    rw [Complex.neg_re, norm_neg] at hh
    dsimp only [F] at hh ⊢
    rw [norm_mul,norm_wave,mul_one,norm_pow] at hh
    linarith only [hh]
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
  rw [sum_add_distrib,sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum] at hle
  have hsmall : (∑ r ∈ tors K 2, F r) = 4 := by
    trans ∑ _ ∈ tors K 2, (1:ℂ)
    · exact sum_congr rfl fun r hr => two_phase z ho he r hr
    rw [sum_const,card_tors K (by decide : 0<2), CMGold.deg_eq,rankTwo]
    norm_num
  have hm : (∑ r ∈ tors K 2, ‖ram r‖^3) = 4 := mass_two z ho he
  rw [hsmall,hm] at hle
  change (1/20:ℝ) ≤ (∑ r ∈ centers K Q, F r).re
  have hc := center_mass z ho he Q hQ2
  norm_num at hle
  rw [Complex.re_sum]
  linarith only [hle,hc]

end D23
