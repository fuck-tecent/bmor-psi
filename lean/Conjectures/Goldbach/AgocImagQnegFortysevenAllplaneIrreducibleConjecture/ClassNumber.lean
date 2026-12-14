import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Presieve

/-!
The class number is five. Use a representative of least norm q in each
class. The two rows with real part between zero and q/2 contain more
than q points. Two have the same residue, so the norm of their nonzero
difference lies between q² and q²/4+q/2+12.
-/
open NumberField Finset
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc47

variable {I J : Idl}

theorem least_rep (C : ClassGroup O) :
    ∃ I : Idl, I ≠ 0 ∧ cl I = C ∧
      ∀ J : Idl, J ≠ 0 → cl J = C → I.absNorm ≤ J.absNorm := by
  have h : ∃ q : ℕ, ∃ I : Idl, I ≠ 0 ∧ cl I = C ∧ I.absNorm = q := by
    obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C
    have hn : (J:Idl) ≠ 0 := nonZeroDivisors.ne_zero J.2
    refine ⟨_,J,hn,?_,rfl⟩
    rw [cl_eq hn]
    exact hJ
  obtain ⟨I,hi,hc,hq⟩ := Nat.find_spec h
  refine ⟨I,hi,hc,fun J hj hc' => ?_⟩
  rw [hq]
  exact Nat.find_min' h ⟨J,hj,hc',rfl⟩

theorem rectangle (hi : I ≠ 0) :
    ∃ x : R, x ≠ 0 ∧ I ∣ prin x ∧
      2*|x.re| ≤ (I.absNorm : ℤ) ∧ |x.im| ≤ 1 := by
  let := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  let n : ℤ := (I.absNorm:ℤ)/2
  let S := ((Icc (0:ℤ) n) ×ˢ Icc (0:ℤ) 1).map coords.toEmbedding
  have hc : (univ : Finset (O ⧸ I)).card < S.card := by
    rw [card_univ,← Nat.card_eq_fintype_card,red_card]
    simp only [S,card_map,card_product,Int.card_Icc]
    unfold n
    norm_num
    omega
  have hb (x : R) (hx : x ∈ S) : 0 ≤ x.re ∧ x.re ≤ n ∧ 0 ≤ x.im ∧ x.im ≤ 1 := by
    unfold S at hx
    rw [mem_map_equiv] at hx
    simpa [coords,and_assoc] using hx
  obtain ⟨a,ha,b,hb',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := red I) hc (fun _ _ => mem_univ _)
  refine ⟨a-b,sub_ne_zero.mpr hne,(red_iff_dvd ..).mp (by rw [map_sub,he,sub_self]),?_⟩
  have h₁ := hb a ha
  have h₂ := hb b hb'
  change 2*|a.re-b.re| ≤ (I.absNorm:ℤ) ∧ |a.im-b.im| ≤ 1
  unfold n at h₁ h₂
  rw [abs_le]
  cases le_total a.re b.re with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega

theorem min_norm (hi : I ≠ 0) (hm : ∀ J : Idl, J ≠ 0 → cl J = cl I → I.absNorm ≤ J.absNorm)
    {x : R} (hx : x ≠ 0) (hd : I ∣ prin x) :
    I.absNorm^2 ≤ (prin x).absNorm := by
  have hn : prin x ≠ 0 := by simpa [prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] using hx
  obtain ⟨J,hJ⟩ := hd
  have hj : J ≠ 0 := fun e => hn (by rw [hJ,e,mul_zero])
  obtain ⟨K',hk,_,hne,he⟩ := complement hj
  have he' : cl I * cl J = 1 := by rw [← cl_mul hi hj,← hJ]; exact cl_span _
  have hc : cl K' = cl I := mul_right_cancel (b := cl J) (by rw [mul_comm,he,he'])
  have hl := hm K' hk hc
  rw [hne] at hl
  rw [hJ,map_mul,sq]
  exact Nat.mul_le_mul_left _ hl

theorem least_small (hi : I ≠ 0) (hm : ∀ J : Idl, J ≠ 0 → cl J = cl I → I.absNorm ≤ J.absNorm) :
    small I.absNorm := by
  obtain ⟨x,hx,hd,hr,hu⟩ := rectangle hi
  have hn : (I.absNorm:ℤ)^2 ≤ x.re^2 + x.re*x.im + 12*x.im^2 := by
    rw [← norm_prin]
    exact_mod_cast min_norm hi hm hx hd
  have hr' : (2*|x.re|)^2 ≤ (I.absNorm:ℤ)^2 := pow_le_pow_left₀ (by positivity) hr 2
  have hi' : |x.im|^2 ≤ (1:ℤ)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [mul_pow,sq_abs] at hr'
  rw [sq_abs] at hi'
  have hp := norm_pos hi
  have hb : I.absNorm ≤ 4 := by
    by_contra! hh
    have h5 : (5:ℤ) ≤ I.absNorm := by exact_mod_cast hh
    nlinarith [sq_nonneg (x.re-x.im)]
  have h4 : I.absNorm ≠ 4 := by
    intro h
    have d : (4:ℤ) ∣ x.re^2 + x.re*x.im + 12*x.im^2 := by
      rw [← norm_prin,← show (I.absNorm:ℤ) = 4 by exact_mod_cast h]
      exact_mod_cast Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
    rw [h] at hn hr
    have hu₁ := abs_le.mp hu
    have hr₁ := abs_le.mp (show |x.re| ≤ 2 by omega)
    have hv : x.re ∈ Icc (-2:ℤ) 2 := mem_Icc.mpr (by omega)
    have hw : x.im ∈ Icc (-1:ℤ) 1 := mem_Icc.mpr (by omega)
    have ht : ∀ a ∈ Icc (-2:ℤ) 2, ∀ b ∈ Icc (-1:ℤ) 1, 4 ∣ a^2 + a*b + 12*b^2 →
        a^2 + a*b + 12*b^2 < 16 := by decide
    have ha := ht _ hv _ hw d
    norm_num at hn
    omega
  unfold small
  omega

end Disc47
end

namespace Disc47
variable {I : Idl}

lemma exactly_two (q : ℕ) [NeZero q] (hp : q.Prime) (u v : ZMod q)
    (hu : u*u = ((-12:ℤ):ZMod q)+u) (hv : v*v = ((-12:ℤ):ZMod q)+v) (hne : u ≠ v)
    (hi : I.absNorm = q) :
    I = rootId u hu ∨ I = rootId v hv := by
  have prime (J : Idl) (hj : J.absNorm = q) : Prime J :=
    prime_of_norm (by rw [hj];exact hp)
  have mem (J : Idl) (hj : J.absNorm = q) : J ∣ Ideal.span {(q:O)} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← hj]
    exact Ideal.absNorm_mem _
  have hu' := prime _ (norm_rootId u hu)
  have hv' := prime _ (norm_rootId v hv)
  have h := (coprime_distinct hu' hv' (rootId_ne hu hv hne)).mul_dvd
    (mem _ (norm_rootId u hu)) (mem _ (norm_rootId v hv))
  have eq := equal_norm_dvd h (mul_ne_zero hu'.ne_zero hv'.ne_zero)
    (by rw [map_mul,norm_rootId,norm_rootId,norm_int,sq])
  have hi' := mem I hi
  rw [← eq] at hi'
  rcases (prime I hi).dvd_or_dvd hi' with h₁|h₂
  · exact Or.inl (equal_norm_dvd h₁ (prime I hi).ne_zero (hi.trans (norm_rootId u hu).symm))
  exact Or.inr (equal_norm_dvd h₂ (prime I hi).ne_zero (hi.trans (norm_rootId v hv).symm))

noncomputable def representatives : Finset Idl :=
  {1,ram,other,rootId (0:ZMod 3) (by decide),rootId (1:ZMod 3) (by decide)}

theorem norm_two (hi : I.absNorm = 2) : I = ram ∨ I = other :=
  exactly_two 2 (by decide) 0 1 (by decide) (by decide) (by decide) hi

theorem norm_large (hp : Prime I) (h : I ≠ ram) (h' : I ≠ other) : 2 < I.absNorm := by
  have hn := prime_norm hp
  have h2 : I.absNorm ≠ 2 := fun he => (norm_two he).elim h h'
  omega

lemma small_mem (hi : small I.absNorm) : I ∈ representatives := by
  simp only [representatives,mem_insert,mem_singleton]
  rcases hi with h|h|h
  · exact Or.inl (by rw [Ideal.absNorm_eq_one_iff] at h; rw [Ideal.one_eq_top]; exact h)
  · have ht := norm_two h;tauto
  · have ht := exactly_two 3 (by decide) 0 1 (by decide) (by decide) (by decide) h
    tauto

theorem class_five : classNumber K = 5 := by
  have he : representatives.image cl = univ := by
    apply eq_univ_of_forall
    intro C
    obtain ⟨I,hi,rfl,hmin⟩ := least_rep C
    exact mem_image.mpr ⟨I,small_mem (least_small hi hmin),rfl⟩
  have hn : representatives.card ≤ 5 := by
    unfold representatives
    repeat (apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ)
    rw [card_singleton]
  apply le_antisymm _ class_lower
  rw [classNumber,← card_univ,← he]
  exact card_image_le.trans hn

end Disc47
