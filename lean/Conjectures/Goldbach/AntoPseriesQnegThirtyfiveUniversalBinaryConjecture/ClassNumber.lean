import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Field

/-!
SPDX-License-Identifier: Apache-2.0
The least-norm rectangle argument and the two-root lemma adapt Disc47.ClassNumber.
For −35 the rectangle gives norm ≤ 3 directly, and the two ideals over 3 have
the same class because the principal ideal of ω is a square.
-/
open NumberField Finset
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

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
    I.absNorm ≤ 3 := by
  obtain ⟨x,hx,hd,hr,hu⟩ := rectangle hi
  have hn : (I.absNorm:ℤ)^2 ≤ x.re^2 + x.re*x.im + 9*x.im^2 := by
    rw [← norm_prin]
    exact_mod_cast min_norm hi hm hx hd
  have hr' : (2*|x.re|)^2 ≤ (I.absNorm:ℤ)^2 := pow_le_pow_left₀ (by positivity) hr 2
  have hi' : |x.im|^2 ≤ (1:ℤ)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [mul_pow,sq_abs] at hr'
  rw [sq_abs] at hi'
  by_contra! hh
  have h4 : (4:ℤ) ≤ I.absNorm := by exact_mod_cast hh
  nlinarith [sq_nonneg (x.re-2*x.im)]

theorem no_norm_two (I : Idl) : I.absNorm ≠ 2 := by
  intro hi
  let := red_finite (nonzero_of_norm (by rw [hi]; decide : 0 < I.absNorm))
  let := Fintype.ofFinite (O ⧸ I)
  let e := ZMod.ringEquivOfPrime (O ⧸ I) (by decide : Nat.Prime 2)
    (by rw [← Nat.card_eq_fintype_card, red_card, hi])
  let f := e.symm.toRingHom.comp (red I)
  have hw : w*w = (-9:R) + w := by
    ext <;> norm_num [w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> rfl
  have hu := congrArg f hw
  rw [map_mul, map_add, map_neg, map_ofNat] at hu
  exact (by decide : ∀ t : ZMod 2, t*t ≠ -9+t) (f w) hu

theorem norm_large (hp : Prime I) : 2 < I.absNorm := by
  have := prime_norm hp
  have := no_norm_two I
  omega

lemma exactly_two (q : ℕ) [NeZero q] (hp : q.Prime) (u v : ZMod q)
    (hu : u*u = ((-9:ℤ):ZMod q)+u) (hv : v*v = ((-9:ℤ):ZMod q)+v) (hne : u ≠ v)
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

theorem norm_three (hi : I.absNorm = 3) : I = ram ∨ I = other :=
  exactly_two 3 (by decide) 0 1 (by decide) (by decide) (by decide) hi

theorem split_three : ram * other = Ideal.span {(3:O)} := by
  have hd (J : Idl) (hj : J.absNorm = 3) : J ∣ Ideal.span {(3:O)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    simpa [hj] using Ideal.absNorm_mem J
  have h := (coprime_distinct ram_prime other_prime ram_ne).mul_dvd
    (hd ram ram_norm) (hd other other_norm)
  apply equal_norm_dvd h (mul_ne_zero ram_nz other_prime.ne_zero)
  rw [map_mul,ram_norm,other_norm]
  exact (norm_int 3).symm

theorem square_w : ram * ram = prin w := by
  have hd : ram ∣ prin w := by
    rw [Ideal.dvd_iff_le, prin, Ideal.span_singleton_le_iff_mem, ram,
      rootId, RingHom.mem_ker, residue_iso]
    simp [w]
  have hn : ¬ other ∣ prin w := by
    rw [Ideal.dvd_iff_le, prin, Ideal.span_singleton_le_iff_mem, other,
      rootId, RingHom.mem_ker, residue_iso]
    simp [w]
  obtain ⟨J,hJ⟩ := hd
  have h : ((prin w).absNorm : ℤ) = 9 := by rw [norm_prin]; norm_num [w]
  rw [hJ,map_mul,ram_norm] at h
  rcases norm_three (I:=J) (by omega) with e|e
  · rw [hJ,e]
  exact False.elim (hn (by rw [hJ,e]; exact dvd_mul_left ..))

theorem ram_square_class : cl ram * cl ram = 1 := by
  rw [← cl_mul ram_nz ram_nz, square_w]
  exact cl_span _

theorem other_class : cl other = cl ram := by
  apply mul_left_cancel (a := cl ram)
  rw [ram_square_class, ← cl_mul ram_nz other_prime.ne_zero, split_three, cl_span]

theorem class_cases (C : Cl) : C = 1 ∨ C = cl ram := by
  obtain ⟨I,hi,rfl,hmin⟩ := least_rep C
  have ht := least_small hi hmin
  have hp := norm_pos hi
  have hn := no_norm_two I
  rcases (show I.absNorm = 1 ∨ I.absNorm = 3 by omega) with he|he
  · rw [Ideal.absNorm_eq_one_iff, ← Ideal.one_eq_top] at he
    left
    rw [he]
    simpa using cl_span 1
  right
  rcases norm_three he with rfl|rfl
  · rfl
  exact other_class

theorem class_card : Nat.card Cl = 2 := by
  apply (Nat.card_eq_two_iff' 1).mpr
  exact ⟨cl ram, ram_nonprincipal, fun C h => (class_cases C).resolve_left h⟩

theorem class_two : classNumber K = 2 := by
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact class_card

def classEquiv : Cl ≃* Multiplicative (ZMod 2) :=
  mulEquivOfPrimeCardEq class_card
    (by change Nat.card (ZMod 2) = 2; rw [Nat.card_eq_fintype_card, ZMod.card])

theorem nonprincipal_mul {C D : Cl} (hc : C ≠ 1) (hd : D ≠ 1) : C * D = 1 := by
  rw [(class_cases C).resolve_left hc, (class_cases D).resolve_left hd, ram_square_class]

/-- Positive definite reduction with the positive boundary convention. -/
def Reduced35 (a b c : ℤ) : Prop :=
  b^2 - 4*a*c = -35 ∧ 0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ (|b| = a ∨ a = c → 0 ≤ b)

theorem reduced_forms (a b c : ℤ) :
    Reduced35 a b c ↔ (a = 1 ∧ b = 1 ∧ c = 9) ∨ (a = 3 ∧ b = 1 ∧ c = 3) := by
  constructor
  · rintro ⟨hd, ha, hb, hc, hsign⟩
    have hsq : b^2 ≤ a^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
    have h3 : a ≤ 3 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    have hbm : -3 ≤ b := by omega
    have hbp : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at * <;> omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num [Reduced35]

theorem ram_lattice (x y : ℤ) : iso (⟨x,y⟩ : R) ∈ ram ↔ 3 ∣ x := by
  rw [ram,rootId,RingHom.mem_ker,residue_iso]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem second_form (x y : ℤ) :
    ((prin ⟨3*x,y⟩).absNorm : ℤ) = 3 * (3*x^2 + x*y + 3*y^2) := by
  rw [norm_prin]
  dsimp
  ring

end Disc35
end
