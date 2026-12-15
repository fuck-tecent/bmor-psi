import Conjectures.Goldbach.Anon16Fermat7p11.Part2Curves

namespace F711

noncomputable section
open Polynomial
namespace LocalD0

private lemma normNat (n : ℕ) : Algebra.norm ℚ (n : K) = (n : ℚ)^3 := by
  rw [Algebra.norm_natCast, F711.degree]

private lemma normNonneg {x : K} (hx : IsIntegral ℤ x) :
    0 ≤ padicValRat 2 (Algebra.norm ℚ x) := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  rw [← ha, algebraMap_int_eq, Int.coe_castRingHom, padicValRat.of_int]
  exact_mod_cast Nat.zero_le _

private lemma valSeven : padicValRat 2 (7 : ℚ) = 0 := by
  rw [show (7 : ℚ) = ((7 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (7 : ℕ))]
  rfl

private lemma unitVal : padicValRat 2 (Algebra.norm ℚ (2*t+3)) = 0 ∧
    Algebra.norm ℚ (2*t+3) ≠ 0 := by
  let u := 2*t+3
  let v := -(u^2 - 7*u + 7)
  have hu : IsIntegral ℤ u := by
    unfold u
    exact ((isIntegral_natCast (R := ℤ) (B := K) 2).mul t_int).add (isIntegral_natCast 3)
  have h7 : IsIntegral ℤ (7 : K) := isIntegral_natCast 7
  have hv : IsIntegral ℤ v := ((hu.pow 2 |>.sub (h7.mul hu)).add h7).neg
  have he : u*v = 7 := by
    unfold v u
    linear_combination -8*cubic
  have hn := congrArg (Algebra.norm ℚ) he
  rw [map_mul, show Algebra.norm ℚ (7 : K) = 7^3 from normNat 7] at hn
  have hnz : Algebra.norm ℚ u * Algebra.norm ℚ v ≠ 0 := by rw [hn]; norm_num
  have ha := congrArg (padicValRat 2) hn
  rw [padicValRat.mul (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz),
    padicValRat.pow, valSeven, mul_zero] at ha
  exact ⟨le_antisymm (by linarith [normNonneg hv]) (normNonneg hu), left_ne_zero_of_mul hnz⟩

theorem irred : Irreducible d0 := by
  have he : d0 = C 196 * (X^11 - C ((2*t+3)^2 / (2^2*7^3))) := by
    rw [mul_sub, ← map_mul]
    unfold d0
    congr 2
    field_simp
    ring
  rw [he]
  refine irreducible_mul_iff.mpr (Or.inr ⟨?_, isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))⟩)
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro a ha
  have hn := congrArg (Algebra.norm ℚ) ((eq_div_iff (by norm_num)).mp ha)
  rw [map_mul, map_pow, map_mul, map_pow, map_pow, map_pow,
    show Algebra.norm ℚ (2 : K) = 2^3 from normNat 2,
    show Algebra.norm ℚ (7 : K) = 7^3 from normNat 7] at hn
  have hv := congrArg (padicValRat 2) ((eq_div_iff (by norm_num)).mpr hn)
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  rw [padicValRat.div (pow_ne_zero _ unitVal.2) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num)] at hv
  simp only [padicValRat.pow, unitVal.1, valSeven, h2] at hv
  norm_num at hv
  omega

abbrev A := Coord d0
abbrev ic := algebraMap K[X] A
abbrev y : A := QuadraticAlgebra.omega
abbrev N : A →* K[X] := QuadraticAlgebra.norm
abbrev S (a : A) := Ideal.span {a}

theorem deg : d0.natDegree = 11 := by
  unfold d0
  compute_degree!

private lemma normEq (a : A) : N a = a.re^2 - d0 * a.im^2 := by
  simp only [N, QuadraticAlgebra.norm_def]
  ring

private lemma normInfo (a : A) :
    ((N a).natDegree = 2*a.re.natDegree ∧
      (N a).leadingCoeff = a.re.leadingCoeff^2 ∧ (a.im ≠ 0 → 11 ≤ (N a).natDegree)) ∨
    ((N a).natDegree = 11 + 2*a.im.natDegree ∧
      (N a).leadingCoeff = -d0.leadingCoeff*a.im.leadingCoeff^2) := by
  rw [normEq]
  by_cases hi : a.im = 0
  · left
    simp [hi, natDegree_pow, leadingCoeff_pow]
  have hd : (d0 * a.im^2).natDegree = 11 + 2*a.im.natDegree := by
    rw [natDegree_mul irred.ne_zero (pow_ne_zero _ hi), deg, natDegree_pow]
  have hr := natDegree_pow a.re 2
  rcases lt_or_gt_of_ne (show (a.re^2).natDegree ≠ (d0 * a.im^2).natDegree by omega) with h|h
  · right
    rw [natDegree_sub_eq_right_of_natDegree_lt h, leadingCoeff_sub_of_degree_lt' (degree_lt_degree h),
      hd, leadingCoeff_mul, leadingCoeff_pow, neg_mul]
    exact ⟨rfl,rfl⟩
  · left
    rw [natDegree_sub_eq_left_of_natDegree_lt h, leadingCoeff_sub_of_degree_lt (degree_lt_degree h),
      leadingCoeff_pow]
    exact ⟨by omega, rfl, fun _ => by omega⟩

private lemma normNe {a : A} (ha : a ≠ 0) : N a ≠ 0 := by
  intro h
  by_cases hi : a.im = 0
  · rw [normEq, hi] at h
    simp at h
    exact ha (QuadraticAlgebra.ext h hi)
  have hd := normInfo a
  rw [h, natDegree_zero] at hd
  rcases hd with ⟨_,_,hl⟩ | ⟨hl,_⟩
  · exact (by decide : ¬ 11 ≤ 0) (hl hi)
  · omega

local instance dom : IsDomain A := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hn
  apply mul_ne_zero (normNe hn.1) (normNe hn.2)
  rw [← map_mul, h]
  exact QuadraticAlgebra.norm_zero

abbrev bar (I : Ideal A) : Ideal A := I.map starRingAut

private lemma barMem (I : Ideal A) (a : A) : a ∈ bar I ↔ star a ∈ I := by
  rw [bar, Ideal.mem_map_iff_of_surjective _ starRingAut.surjective]
  exact ⟨fun ⟨x,hx,he⟩ => by rw [← he]; change star (star x) ∈ I; simpa,
    fun h => ⟨_,h,star_star a⟩⟩

private lemma barBar (I : Ideal A) : bar (bar I) = I := by
  ext a
  rw [barMem, barMem, star_star]

private lemma barNz {I : Ideal A} (h : I ≠ ⊥) : bar I ≠ ⊥ := by
  intro he
  exact h (by rw [← barBar I, he]; exact Ideal.map_bot)

private lemma barMul (I J : Ideal A) : bar (I*J) = bar I * bar J :=
  Ideal.map_mul _ _ _

private lemma barS (a : A) : bar (S a) = S (star a) := by
  simp only [bar, S, Ideal.map_span, Set.image_singleton]
  rfl

private lemma component (I : Ideal A) (z : A) :
    ∃ a : K[X], ∀ r : K[X], ic r * z ∈ I ↔ a ∣ r := by
  let J : Ideal K[X] :=
    { add_mem' := by
        intro x y hx hy
        change ic (x+y) * z ∈ I
        rw [map_add, add_mul]
        exact I.add_mem hx hy
      carrier := {r | ic r * z ∈ I}
      zero_mem' := by simp
      smul_mem' := by
        intro r x hx
        change ic (r*x) * z ∈ I
        rw [map_mul, mul_assoc]
        exact I.mul_mem_left _ hx }
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal J
  refine ⟨a, fun r => ?_⟩
  change r ∈ J ↔ _
  rw [ha]
  exact Ideal.mem_span_singleton

private lemma ysquare : y*y = ic d0 := by
  exact QuadraticAlgebra.omega_mul_omega_eq_mk

private lemma splitStar {I : Ideal A} (hs : bar I = I) {x : A} (hx : x ∈ I) :
    ic x.re ∈ I ∧ ic x.im * y ∈ I := by
  have ht : star x ∈ I := (barMem I x).mp (by rwa [hs])
  have he : ic (C (2:K)⁻¹) * (x + star x) = ic x.re := by
    apply QuadraticAlgebra.ext
    · simp [ic]
      rw [← two_mul, ← mul_assoc, ← map_ofNat (C : K →+* K[X]) 2, ← map_mul]
      norm_num
    · simp [ic]
  have hr := I.mul_mem_left (ic (C (2:K)⁻¹)) (I.add_mem hx ht)
  rw [he] at hr
  exact ⟨hr, by rw [show ic x.im * y = x - ic x.re by
    apply QuadraticAlgebra.ext <;> simp [ic, y]]; exact I.sub_mem hx hr⟩

private lemma stable {I : Ideal A} (hs : bar I = I) : ∃ z : A, I = S z := by
  obtain ⟨a,ha⟩ := component I 1
  simp only [mul_one] at ha
  obtain ⟨b,hb⟩ := component I y
  have ha' := (ha a).mpr dvd_rfl
  have hb' := (hb b).mpr dvd_rfl
  obtain ⟨c,hc⟩ := (hb a).mp (I.mul_mem_right _ ha')
  have hd : a ∣ b*d0 := (ha _).mp (by
    rw [map_mul, ← ysquare, ← mul_assoc]
    exact I.mul_mem_right _ hb')
  have cover (z : A) (hz : z ∈ I) (h1 : z ∣ ic a) (h2 : z ∣ ic b*y) : I = S z := by
    refine le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr hz)
    obtain ⟨hr,hi⟩ := splitStar hs hx
    obtain ⟨r,hr⟩ := (ha _).mp hr
    obtain ⟨s,hi⟩ := (hb _).mp hi
    rw [show x = ic x.re + ic x.im * y by apply QuadraticAlgebra.ext <;> simp [ic,y],
      hr, hi, map_mul, map_mul, mul_right_comm (ic b)]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  by_cases hb0 : b = 0
  · exact ⟨_,cover _ ha' dvd_rfl (by simp [hb0])⟩
  obtain ⟨d,he⟩ := hd
  rw [hc,mul_assoc] at he
  have he' := mul_left_cancel₀ hb0 he
  rcases irred.isUnit_or_isUnit he' with hu|hu
  · refine ⟨_, cover _ ha' dvd_rfl (dvd_mul_of_dvd_left (ic.map_dvd ?_) _)⟩
    rw [hc]
    exact (associated_mul_unit_left _ _ hu).dvd
  · refine ⟨_, cover _ hb' ?_ dvd_rfl⟩
    obtain ⟨w,hw⟩ := (associated_mul_unit_left c d hu).dvd
    rw [hc, hw, ← he', map_mul, map_mul, ← ysquare]
    exact ⟨y * ic w, by ring⟩

private lemma productS (I : Ideal A) : ∃ z : A, I * bar I = S z :=
  stable (by rw [barMul, barBar, mul_comm])

abbrev cl (I : Ideal A) : Jac d0 := QuotientAddGroup.mk (FreeAbelianGroup.of I)

private lemma clS (a : A) : cl (S a) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨a,rfl⟩))

private lemma clBot : cl ⊥ = 0 := by simpa [S] using clS 0

private lemma clMul {I J : Ideal A} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    cl (I * J) = cl I + cl J := by
  have hm : FreeAbelianGroup.of (I*J) - FreeAbelianGroup.of I - FreeAbelianGroup.of J ∈
      relations d0 := AddSubgroup.subset_closure (Or.inl ⟨I,J,hi,hj,rfl⟩)
  have h := (QuotientAddGroup.eq_zero_iff _).mpr hm
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h
  exact h

private lemma clBar {I : Ideal A} (hi : I ≠ ⊥) : cl (bar I) = - cl I := by
  obtain ⟨z,hz⟩ := productS I
  apply eq_neg_of_add_eq_zero_right
  rw [← clMul hi (barNz hi), hz, clS]

private lemma mulNz {I J : Ideal A} (hi : I ≠ ⊥) (hj : J ≠ ⊥) : I*J ≠ ⊥ :=
  mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hi,hj⟩)

theorem represent (P : Jac d0) : ∃ I : Ideal A, I ≠ ⊥ ∧ cl I = P := by
  have hz : ∃ I : Ideal A, I ≠ ⊥ ∧ cl I = 0 :=
    ⟨S 1, by simp [S], clS 1⟩
  induction P using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simpa using hz
    | of I =>
      by_cases hi : I = ⊥
      · change ∃ J : Ideal A, J ≠ ⊥ ∧ cl J = cl I
        rwa [hi, clBot]
      · exact ⟨I, hi, rfl⟩
    | neg I ih =>
      obtain ⟨J,hj,he⟩ := ih
      exact ⟨bar J, barNz hj, by rw [clBar hj, he, QuotientAddGroup.mk_neg]⟩
    | add x y hx hy =>
      obtain ⟨I,hi,he⟩ := hx
      obtain ⟨J,hj,hf⟩ := hy
      exact ⟨I*J, mulNz hi hj, by rw [clMul hi hj, he, hf, QuotientAddGroup.mk_add]⟩

open scoped nonZeroDivisors
abbrev FI := FractionalIdeal A⁰ (FractionRing A)

private lemma invertible {I : Ideal A} (hi : I ≠ ⊥) : IsUnit (I : FI) := by
  obtain ⟨z,hz⟩ := productS I
  have hn : z ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, ← show I * bar I = Ideal.span {z} from hz]
    exact mulNz hi (barNz hi)
  apply isUnit_of_mul_isUnit_left (y := (bar I : FI))
  rw [← FractionalIdeal.coeIdeal_mul, hz]
  exact isUnit_of_mul_isUnit_left
    ((FractionalIdeal.coeIdeal_span_singleton_mul_inv (FractionRing A) hn).symm ▸ isUnit_one :
      IsUnit ((S z : FI) * (S z : FI)⁻¹))

open Classical in
private def toCG (I : Ideal A) : Additive (ClassGroup A) :=
  if h : I ≠ ⊥ then Additive.ofMul (ClassGroup.mk (FractionRing A) (invertible h).unit)
  else 0

private lemma toCGS (a : A) : toCG (S a) = 0 := by
  unfold toCG
  split
  next h =>
    change Additive.ofMul _ = Additive.ofMul (1 : ClassGroup A)
    exact congrArg Additive.ofMul ((ClassGroup.mk_eq_one_of_coe_ideal
      (invertible h).unit_spec).mpr ⟨a,mt Ideal.span_singleton_eq_bot.mpr h,rfl⟩)
  next => rfl

private lemma toCGMul {I J : Ideal A} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    toCG (I*J) = toCG I + toCG J := by
  rw [toCG, dite_eq_left (mulNz hi hj), toCG, dite_eq_left hi, toCG, dite_eq_left hj,
    ← ofMul_mul, ← map_mul]
  congr 2
  apply Units.ext
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec,
    FractionalIdeal.coeIdeal_mul]

private lemma cgKer : relations d0 ≤ (FreeAbelianGroup.lift toCG).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ (⟨I,J,hi,hj,rfl⟩|⟨a,rfl⟩)
  · apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, toCGMul hi hj]
    abel
  · apply AddMonoidHom.mem_ker.mpr
    rw [FreeAbelianGroup.lift_apply_of]
    exact toCGS a

theorem principal {I : Ideal A} (hi : I ≠ ⊥) (h : cl I = 0) :
    ∃ z : A, z ≠ 0 ∧ I = S z := by
  have hh := AddMonoidHom.mem_ker.mp (cgKer ((QuotientAddGroup.eq_zero_iff _).mp h))
  rw [FreeAbelianGroup.lift_apply_of, toCG, dite_eq_left hi] at hh
  exact (ClassGroup.mk_eq_one_of_coe_ideal (invertible hi).unit_spec).mp
    (congrArg Additive.toMul hh)

private lemma pointNonzero {u v : K} (h : OnD u v) : abel d0 u v ≠ 0 := by
  let l := X - C u
  let m : A := ⟨-C v, 1⟩
  let I : Ideal A := Ideal.span {ic l,m}
  have hl : l ≠ 0 := X_sub_C_ne_zero u
  have hlI : ic l ∈ I := Ideal.subset_span (by simp)
  have hmI : m ∈ I := Ideal.subset_span (by simp)
  have hi : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hlI
    exact hl (congrArg QuadraticAlgebra.re hlI)
  intro hz
  obtain ⟨a,_,ha⟩ := principal hi hz
  rw [ha, Ideal.mem_span_singleton] at hlI hmI
  have hn : N a ∣ l^2 := by
    rw [← QuadraticAlgebra.norm_algebraMap (a := d0) (b := 0)]
    exact N.map_dvd hlI
  have hd := natDegree_le_of_dvd hn (pow_ne_zero _ hl)
  rw [natDegree_pow, show l.natDegree = 1 from natDegree_X_sub_C u] at hd
  have him : a.im = 0 := by
    by_contra he
    rcases normInfo a with ⟨_,_,hb⟩|⟨_,_⟩
    · have := hb he
      omega
    · omega
  obtain ⟨w,hw⟩ := hmI
  have hu : a.re * w.im = 1 := by
    simpa [m,him] using congrArg QuadraticAlgebra.im hw.symm
  have h1 : (1 : A) ∈ I := by
    rw [ha, Ideal.mem_span_singleton]
    exact ⟨ic w.im, by
      rw [show a = ic a.re by apply QuadraticAlgebra.ext <;> simp [ic,him],
        ← map_mul, hu, map_one]⟩
  have hv : eval u d0 = v^2 := by
    simp [d0]
    unfold OnD at h
    linear_combination -h/7
  let e : A →+* K :=
    { toFun := fun z => eval u z.re + eval u z.im * v
      map_zero' := by simp
      map_one' := by change eval u (1:K[X]) + eval u 0 * v = 1; simp
      map_add' := by intros; simp; ring
      map_mul' := by intros; simp [hv]; ring }
  have hk : I ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro z (rfl|hz')
    · simp [RingHom.mem_ker, e, ic, l]
    · rw [Set.mem_singleton_iff.mp hz']
      simp [RingHom.mem_ker, e, m]
  exact one_ne_zero (show (1:K) = 0 by simpa using (RingHom.mem_ker.mp (hk h1)))

private lemma normAssoc {I : Ideal A} (hi : I ≠ ⊥) {a b : A}
    (he : S a * I = S b * bar I) : Associated (N a) (N b) := by
  obtain ⟨z,hz⟩ := productS I
  have hn : z ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr
    (show S z ≠ ⊥ by rw [← hz]; exact mulNz hi (barNz hi))
  have hh := congrArg bar he
  rw [barMul,barMul,barS,barS,barBar] at hh
  have hS : S (ic (N a)) = S (ic (N b)) := by
    apply (Ideal.span_singleton_mul_left_inj hn).mp
    change S (ic (N a)) * S z = S (ic (N b)) * S z
    rw [← hz, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    calc
      _ = (S a * I) * (S (star a) * bar I) := by
        rw [mul_mul_mul_comm, S, S, Ideal.span_singleton_mul_span_singleton]
      _ = (S b * bar I) * (S (star b) * I) := by rw [he,hh]
      _ = _ := by
        rw [mul_mul_mul_comm, S, S, Ideal.span_singleton_mul_span_singleton, mul_comm (bar I)]
  have pull {p q : K[X]} (h : ic p ∣ ic q) : p ∣ q := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x.re, by simpa [ic] using congrArg QuadraticAlgebra.re hx⟩
  have ha := Ideal.span_singleton_eq_span_singleton.mp hS
  exact associated_of_dvd_dvd (pull ha.dvd) (pull ha.symm.dvd)

private lemma scaleNorm {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Associated (N a) (N b)) : ∃ w : A, IsUnit w ∧ N (a*w) = N b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← he] at hu
  have hd := congrArg natDegree hu
  rw [natDegree_mul (normNe ha) (C_ne_zero.mpr hc.ne_zero), natDegree_C, add_zero] at hd
  have hl := congrArg leadingCoeff hu
  rw [leadingCoeff_mul, leadingCoeff_C] at hl
  have hs : ∃ r : K, r^2 = c := by
    have hsq {x y : K} (he : x^2*c = y^2) (hy : y^2 ≠ 0) : ∃ r : K, r^2 = c := by
      have hx : x^2 ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hy : x^2*c ≠ 0)
      exact ⟨y/x, by rw [div_pow, ← he, mul_comm, mul_div_cancel_right₀ _ hx]⟩
    have hn := leadingCoeff_ne_zero.mpr (normNe hb)
    rcases normInfo a with ⟨_,h1,_⟩|⟨_,h1⟩ <;>
      rcases normInfo b with ⟨_,h2,_⟩|⟨_,h2⟩
    · rw [h1,h2] at hl
      exact hsq hl (h2 ▸ hn)
    · omega
    · omega
    · rw [h1,h2,mul_assoc] at hl
      rw [h2] at hn
      exact hsq (mul_left_cancel₀ (left_ne_zero_of_mul hn) hl) (right_ne_zero_of_mul hn)
  obtain ⟨r,hr⟩ := hs
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; exact hc.ne_zero (by simp [← hr])
  refine ⟨ic (C r), (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hr0)).map ic, ?_⟩
  rw [map_mul, QuadraticAlgebra.norm_algebraMap, ← map_pow, hr]
  exact hu

private lemma clearNorm {I : Ideal A} (hi : I ≠ ⊥) {a b : A} (ha : a ≠ 0)
    (he : S a * I = S b * bar I) (hn : N a = N b) (hc : a + star b ≠ 0) :
    cl I = 0 := by
  let c := a + star b
  have hsub : S c * I ≤ bar (S c * I) := by
    rw [barMul,barS]
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro x hx
    have hm : a*x ∈ S b * bar I := by
      rw [← he]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hw'⟩ := Ideal.mem_span_singleton_mul.mp hm
    have he' : a * star a = b * star b := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hn]
    have hs : star a * w = star b * x := by
      apply mul_left_cancel₀ ha
      rw [← mul_assoc,he',mul_comm b,mul_assoc,hw',mul_left_comm]
    apply Ideal.mem_span_singleton_mul.mpr
    exact ⟨w,hw, by rw [show c = a + star b from rfl, star_add, star_star, add_mul,hs,hw', add_mul,add_comm]⟩
  have hstable : bar (S c * I) = S c * I := by
    refine le_antisymm ?_ hsub
    intro x hx
    have hh := hsub ((barMem _ _).mp hx)
    simpa using (barMem _ _).mp hh
  obtain ⟨z,hz⟩ := stable hstable
  have hzero : cl (S c * I) = 0 := by rw [hz,clS]
  rwa [clMul (mt Ideal.span_singleton_eq_bot.mp hc) hi, clS, zero_add] at hzero

private lemma twoFree (P : Jac d0) (h : (2 : ℕ) • P = 0) : P = 0 := by
  obtain ⟨I,hi,rfl⟩ := represent P
  have h2 : cl (I*I) = 0 := by rw [clMul hi hi, ← two_nsmul]; exact h
  obtain ⟨b,hb,hb'⟩ := principal (mulNz hi hi) h2
  obtain ⟨a,ha'⟩ := productS I
  have ha : a ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr
    (show S a ≠ ⊥ by rw [← ha']; exact mulNz hi (barNz hi))
  have he : S a * I = S b * bar I := by rw [← ha', ← hb', mul_right_comm]
  obtain ⟨w,hw,hn⟩ := scaleNorm ha hb (normAssoc hi he)
  have hew : S (a*w) * I = S b * bar I := by
    rw [show S (a*w) = S a from Ideal.span_singleton_eq_span_singleton.mpr
      (associated_mul_unit_left _ _ hw), he]
  have hw0 := mul_ne_zero ha hw.ne_zero
  by_cases hc : a*w + star b = 0
  · have hcn : a*w + star (-b) ≠ 0 := by
      rw [star_neg, ← sub_eq_add_neg]
      intro hz
      rw [← sub_eq_zero.mp hz] at hc
      apply hw0
      have htwo : ic (C 2) ≠ 0 := by
        intro hh
        have : C (2:K) = 0 := congrArg QuadraticAlgebra.re hh
        simp at this
      apply mul_left_cancel₀ htwo
      rw [map_ofNat, map_ofNat, two_mul, mul_zero, hc]
    apply clearNorm hi hw0 _ _ hcn
    · simpa [S] using hew
    · exact hn.trans (QuadraticAlgebra.norm_neg b).symm
  · exact clearNorm hi hw0 hew hn hc

open NumberField
abbrev theta : 𝓞 K := ⟨t,t_int⟩

private lemma equalNorm {r : K} (h : r^3 + r^2 - 2*r - 1 = 0) :
    Algebra.norm ℚ (3+r) = Algebra.norm ℚ (3+t) := by
  have he : f.eval₂ (Algebra.ofId ℚ K).toRingHom (2-r) = 0 := by
    simp only [f_rat,eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]
    linear_combination -h
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) (2-r) he
  let e := AlgEquiv.ofBijective φ ⟨φ.injective,
    (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).mp φ.injective⟩
  have ht : e t = r := by
    change φ (2 - AdjoinRoot.root f) = _
    rw [map_sub,map_ofNat]
    rw [show φ (AdjoinRoot.root f) = 2-r from AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) (2-r) he]
    ring
  have hh := Algebra.norm_eq_of_algEquiv e (3+t)
  rw [map_add, map_ofNat, ht] at hh
  exact hh

abbrev p13 := Ideal.span {(3 + theta : 𝓞 K)}
abbrev p5 := Ideal.span {(5 : 𝓞 K)}

theorem size13 : Ideal.absNorm p13 = 13 := by
  have he : (3+t)*(3+t₂)*(3+t₃) = 13 := by
    unfold t₂ t₃
    linear_combination (-t^2 - 3*t + 1)*cubic
  have hn := congrArg (Algebra.norm ℚ) he
  rw [map_mul, map_mul, equalNorm cubic₂, equalNorm cubic₃,
    show Algebra.norm ℚ (13:K) = 13^3 from normNat 13] at hn
  have hx : Algebra.norm ℚ (3+t) = 13 :=
    (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective (by
      rw [pow_succ, sq]
      exact hn)
  have hz : Algebra.norm ℤ (3+theta) = 13 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, Int.cast_ofNat]
    rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_ofNat]
    exact hx
  rw [p13, Ideal.absNorm_span_singleton, hz]
  rfl

theorem maximal13 : p13.IsMaximal := by
  have hp : Prime (3+theta) := Ideal.prime_of_irreducible_absNorm_span
    (show Irreducible (Ideal.absNorm p13) by
      rw [size13]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 13)).irreducible)
  exact (Ideal.isPrime_span_singleton_of_prime hp).isMaximal (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)

theorem size5 : Ideal.absNorm p5 = 125 := by
  simpa [RingOfIntegers.rank, F711.degree] using
    (Ideal.absNorm_span_natCast (S := 𝓞 K) 5)

private lemma cubicImage {k : Type} [CommRing k] (ρ : 𝓞 K →+* k) :
    (ρ theta)^3 + (ρ theta)^2 - 2*ρ theta - 1 = 0 := by
  have h : theta^3 + theta^2 - 2*theta - 1 = 0 := by
    apply RingOfIntegers.ext
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_zero]
    exact cubic
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_zero] using congrArg ρ h

private lemma notSmall {k : Type} [Field k] (h5 : (5:k) = 0)
    {x : k} (hx : x^3+x^2-2*x-1 = 0) : x^25 ≠ x := by
  intro he
  have hf (z : k) (hz : z^3+z^2-2*z-1 = 0) : z^5 = z^2-2 := by
    linear_combination (z^2-z+3)*hz + (-z^2+z+1)*h5
  have hy : (x^2-2)^3 + (x^2-2)^2 - 2*(x^2-2) - 1 = 0 := by
    linear_combination (x^3-x^2-2*x+1)*hx
  rw [show 25 = 5 * 5 by decide,pow_mul,hf x hx,hf _ hy] at he
  have hl : x^2+2*x-1=0 := by linear_combination (x-1)*hx - he
  have h7 : (7:k) = 0 := by
    linear_combination (-x-4)*hx + (x^2+3*x-3)*hl
  have : (1:k) = 0 := by linear_combination 3*h5 - 2*h7
  exact one_ne_zero this

theorem maximal5 : p5.IsMaximal := by
  obtain ⟨P,hP,_,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 5)
    p5 (by rw [size5]; decide)
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdiv)
  rw [size5] at hd
  have hn : Ideal.absNorm P ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : 125 ≠ (0:ℕ)) hd
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hf : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by
    rwa [← Ideal.absNorm_eq_natCard])
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  have hc : (5 : 𝓞 K ⧸ P) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk P) 5, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.le_of_dvd hdiv)
  have hm := notSmall hc (cubicImage (Ideal.Quotient.mk P))
  have he : Ideal.absNorm P = 125 := by
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5) (m := 3)).mp hd
    interval_cases i
    · exact (hP.ne_top (Ideal.absNorm_eq_one_iff.mp he)).elim
    · rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at he
      exact (hm (by rw [show 25 = (Fintype.card (𝓞 K ⧸ P))^2 by rw [he]; decide,
        FiniteField.pow_card_pow])).elim
    · rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at he
      exact (hm (by rw [show 25 = Fintype.card (𝓞 K ⧸ P) by rw [he]; decide,
        FiniteField.pow_card])).elim
    · exact he
  obtain ⟨J,hj⟩ := hdiv
  have hb := size5
  rw [hj,map_mul,he] at hb
  have hj' := Ideal.absNorm_eq_one_iff.mp (show Ideal.absNorm J = 1 by omega)
  rw [hj,hj',Ideal.mul_top]
  exact hP

/-- Integral equation after replacing the ordinate by seven times the ordinate. -/
def lead (k : Type) [Field k] : k := 7^2*196
def constant {k : Type} [Field k] (r : k) : k := -7*(2*r+3)^2

theorem integralModel (x v : K) :
    OnD x v ↔ (7*v)^2 = lead K * x^11 + constant t := by
  unfold OnD lead constant
  constructor
  · intro h
    linear_combination 7*h
  · intro h
    linear_combination h/7

/-- The affine chart and the reciprocal chart with coordinates 1/x and y/x^6. -/
def SmoothCharts {k : Type} [Field k] (a b : k) : Prop :=
  (∀ x v : k, v^2 = a*x^11+b → 2*v = 0 → 11*a*x^10 ≠ 0) ∧
  (∀ u w : k, w^2 = a*u+b*u^12 → 2*w = 0 → a+12*b*u^11 ≠ 0)

theorem smoothCharts {k : Type} [Field k] {a b : k} (h2 : (2:k) ≠ 0)
    (h11 : (11:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) : SmoothCharts a b := by
  constructor
  · intro x v he hv
    have hv0 := (mul_eq_zero.mp hv).resolve_left h2
    have hx : x ≠ 0 := by
      intro h
      simp [h,hv0] at he
      exact hb he.symm
    exact mul_ne_zero (mul_ne_zero h11 ha) (pow_ne_zero _ hx)
  · intro u w he hw hz
    have hw0 := (mul_eq_zero.mp hw).resolve_left h2
    rw [hw0,zero_pow (by decide : 2 ≠ 0)] at he
    by_cases hu : u = 0
    · simp [hu,ha] at hz
    have hu' : u * (a+b*u^11) = 0 := by linear_combination -he
    have hl := (mul_eq_zero.mp hu').resolve_left hu
    apply mul_ne_zero h11 ha
    linear_combination 12*hl - hz

theorem smoothResidue {k : Type} [Field k] (ρ : 𝓞 K →+* k)
    (hc : CharP k 5 ∨ CharP k 13) :
    lead k ≠ 0 ∧ constant (ρ theta) ≠ 0 ∧ SmoothCharts (lead k) (constant (ρ theta)) := by
  have he : (2:k) ≠ 0 ∧ (7:k) ≠ 0 ∧ (11:k) ≠ 0 ∧ (196:k) ≠ 0 := by
    have h {p : ℕ} [CharP k p] (n : ℕ) (hn : ¬ p ∣ n) : (n:k) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff k p n).mp hn
    rcases hc with h5 | h13
    · exact ⟨h (p := 5) 2 (by decide),h (p := 5) 7 (by decide),
        h (p := 5) 11 (by decide),h (p := 5) 196 (by decide)⟩
    · exact ⟨h (p := 13) 2 (by decide),h (p := 13) 7 (by decide),
        h (p := 13) 11 (by decide),h (p := 13) 196 (by decide)⟩
  obtain ⟨h2,h7,h11,h196⟩ := he
  have ht : 2*ρ theta + 3 ≠ 0 := by
    intro h
    apply h7
    linear_combination 8*cubicImage ρ - (4*(ρ theta)^2 - 2*ρ theta - 5)*h
  have ha : lead k ≠ 0 := mul_ne_zero (pow_ne_zero _ h7) h196
  have hb : constant (ρ theta) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h7) (pow_ne_zero _ ht)
  exact ⟨ha,hb,smoothCharts h2 h11 ha hb⟩

theorem goodFive :
    let _ := maximal5
    let _ := Ideal.Quotient.field p5
    Nat.card (𝓞 K ⧸ p5) = 125 ∧
      SmoothCharts (lead _) (constant (Ideal.Quotient.mk p5 theta)) := by
  intro _ _
  refine ⟨by rw [← Ideal.absNorm_eq_natCard, size5],
    (smoothResidue (Ideal.Quotient.mk p5) (Or.inl ?_)).2.2⟩
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
  rw [← map_natCast (Ideal.Quotient.mk p5), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem goodThirteen :
    let _ := maximal13
    let _ := Ideal.Quotient.field p13
    Nat.card (𝓞 K ⧸ p13) = 13 ∧
      SmoothCharts (lead _) (constant (Ideal.Quotient.mk p13 theta)) := by
  intro _ _
  refine ⟨by rw [← Ideal.absNorm_eq_natCard, size13],
    (smoothResidue (Ideal.Quotient.mk p13) (Or.inr ?_)).2.2⟩
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 13)).mpr
  rw [← map_natCast (Ideal.Quotient.mk p13), Ideal.Quotient.eq_zero_iff_mem, ← size13]
  exact Ideal.absNorm_mem _

def projectiveCount {k : Type} [Field k] (a b : k) :=
  Nat.card {z : k × k // z.2^2 = a*z.1^11+b} + 1

private lemma powerPerm {k : Type} [Field k] [Finite k]
    (hc : (Nat.card k - 1).Coprime 11) : Function.Bijective (fun x : k => x^11) := by
  apply Finite.surjective_iff_bijective.mp
  intro z
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have h : (Nat.card kˣ).Coprime 11 := by rwa [Nat.card_units]
  obtain ⟨u,hu⟩ := h.pow_left_bijective.surjective (Units.mk0 z hz)
  exact ⟨u,congrArg Units.val hu⟩

theorem countPerm {k : Type} [Field k] [Finite k] {a b : k}
    (hc : (Nat.card k - 1).Coprime 11) (ha : a ≠ 0) :
    projectiveCount a b = Nat.card k + 1 := by
  let proj : {z : k × k // z.2^2 = a*z.1^11+b} → k := fun z => z.val.2
  have hp : Function.Bijective proj := by
    constructor
    · rintro ⟨⟨x,v⟩,hx⟩ ⟨⟨y,w⟩,hy⟩ he
      change v = w at he
      subst w
      have heq : a*x^11 + b = a*y^11 + b := hx.symm.trans hy
      have he' : x = y := (powerPerm hc).injective
        (mul_left_cancel₀ ha (add_right_cancel heq))
      subst y
      rfl
    · intro v
      obtain ⟨x,hx⟩ := (powerPerm hc).surjective ((v^2-b)/a)
      refine ⟨⟨(x,v),?_⟩,rfl⟩
      change v^2 = a*x^11+b
      rw [show x^11 = _ from hx, mul_div_cancel₀ _ ha, sub_add_cancel]
  exact congrArg (· + 1) (Nat.card_congr (Equiv.ofBijective proj hp))

theorem countsThirteen {k : Type} [Field k] [Finite k] {n : ℕ}
    (hn : n ∈ Finset.Icc 1 5) (hc : Nat.card k = 13^n)
    (ρ : 𝓞 K →+* k) [CharP k 13] :
    projectiveCount (lead k) (constant (ρ theta)) = 13^n + 1 := by
  rw [countPerm _ (smoothResidue ρ (Or.inr inferInstance)).1, hc]
  rw [hc]
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide

theorem countsFive {k : Type} [Field k] [Finite k] {n : ℕ}
    (hn : n ∈ Finset.Icc 1 4) (hc : Nat.card k = 125^n)
    (ρ : 𝓞 K →+* k) [CharP k 5] :
    projectiveCount (lead k) (constant (ρ theta)) = 125^n + 1 := by
  rw [countPerm _ (smoothResidue ρ (Or.inl inferInstance)).1, hc]
  rw [hc]
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide

namespace Quintic

/-- Arithmetic modulo 5 and T^5 - T - 1. -/
abbrev V := ℕ × ℕ × ℕ × ℕ × ℕ

def mul (x y : V) : V :=
  let (a,b,c,d,e) := x
  let (f,g,h,i,j) := y
  let l := b*j+c*i+d*h+e*g
  let m := c*j+d*i+e*h
  let n := d*j+e*i
  let o := e*j
  ((a*f+l) % 5, (a*g+b*f+l+m) % 5, (a*h+b*g+c*f+m+n) % 5,
    (a*i+b*h+c*g+d*f+n+o) % 5, (a*j+b*i+c*h+d*g+e*f+o) % 5)

def shift (x : V) (i : ℕ) : V := (x.1+i,x.2)

def power (x : V) : ℕ → ℕ → V
  | 0, _ => (1,0,0,0,0)
  | k+1, n =>
    let z := power x k (n / 2)
    if n % 2 = 0 then mul z z else mul (mul z z) x

def gen : V := (0,2,0,0,0)

def test (n : ℕ) : V := power (shift (power (power gen 4 11) 9 n) 2) 11 1562

def score (v : V) : ℤ :=
  if v = (1,0,0,0,0) then 1 else if v = (4,0,0,0,0) then -1
  else if v = (0,0,0,0,0) then 0 else 1000

def tally : ℕ → ℤ
  | 0 => 0
  | i+1 => tally i + score (test i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma tallyCheck : tally 284 = 41 := by decide +kernel

variable {k : Type} [Field k] [CharP k 5]

def atRoot (z : k) (v : V) : k :=
  let (a,b,c,d,e) := v
  a + b*z + c*z^2 + d*z^3 + e*z^4

set_option maxHeartbeats 1000000 in
private lemma atMul {z : k} (hz : z^5 = z+1) (x y : V) :
    atRoot z (mul x y) = atRoot z x * atRoot z y := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨f,g,h,i,j⟩ := y
  simp only [mul, atRoot, ← CharP.natCast_eq_natCast_mod k 5, Nat.cast_add, Nat.cast_mul]
  linear_combination -(b*j+c*i+d*h+e*g+(c*j+d*i+e*h)*z+(d*j+e*i)*z^2+e*j*z^3)*hz

private lemma atPower {z : k} (hz : z^5 = z+1) (x : V) (m n : ℕ) (h : n < 2^m) :
    atRoot z (power x m n) = atRoot z x ^ n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [power,atRoot,show n = 0 by omega]
  | succ m ih =>
    rw [pow_succ] at h
    rw [power]
    split
    · rw [atMul hz, ih _ (by omega), ← pow_add]
      congr 1
      omega
    · rw [atMul hz,atMul hz,ih _ (by omega), ← pow_add, ← pow_succ]
      congr 1
      omega

omit [CharP k 5] in
private lemma atShift (z : k) (x : V) (i : ℕ) :
    atRoot z (shift x i) = atRoot z x + i := by
  simp only [shift,atRoot,Nat.cast_add]
  ring

omit [CharP k 5] in
private lemma atGen (z : k) : atRoot z gen = 2*z := by simp [gen,atRoot]

private lemma genFull [Finite k] {z : k} (hz : z^5 = z+1) (hcard : Nat.card k = 3125) :
    orderOf (2*z) = 3124 := by
  have h5 : (5:k) = 0 := CharP.cast_eq_zero k 5
  have h2 : (2:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 5 2).mp (by decide)
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let _ := Fintype.ofFinite k
  have hc : Fintype.card k = 3125 := by rwa [← Nat.card_eq_fintype_card]
  have hn (n : ℕ) (hn : n < 2048) (v : V)
      (he : mul (shift (power gen 11 n) 4) v = (1,0,0,0,0)) : (2*z)^n ≠ 1 := by
    have hb := congrArg (atRoot z) he
    rw [atMul hz, atShift, atPower hz _ _ _ hn, atGen] at hb
    intro ha
    rw [ha, show (1:k) + ((4:ℕ):k) = 0 by norm_num; linear_combination h5] at hb
    simp [atRoot] at hb
  apply orderOf_eq_of_pow_and_pow_div_prime
  · simpa [hc] using FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero h2 hz0)
  · intro p hp hdiv
    have : p = 2 ∨ p = 11 ∨ p = 71 := by
      rw [show 3124 = 2*2*11*71 by decide] at hdiv
      simp only [hp.dvd_mul] at hdiv
      have h' {q : ℕ} (hq : Nat.Prime q) (hd : p ∣ q) : p = q :=
        ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one
      rcases hdiv with ((h|h)|h)|h
      · exact Or.inl (h' (by decide) h)
      · exact Or.inl (h' (by decide) h)
      · exact Or.inr (Or.inl (h' (by decide) h))
      · exact Or.inr (Or.inr (h' (by decide) h))
    rcases this with rfl|rfl|rfl
    · exact hn 1562 (by decide) (2,0,0,0,0) (by decide +kernel)
    · exact hn 284 (by decide) (4,2,4,3,4) (by decide +kernel)
    · exact hn 44 (by decide) (1,3,3,4,2) (by decide +kernel)

private lemma valid (i : ℕ) (hi : i < 284) : score (test i) ≠ 1000 := by
  have lower (n : ℕ) : -(n:ℤ) ≤ tally n ∧
      (i < n → score (test i) = 1000 → 1000 - n ≤ tally n) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      have hl : -1 ≤ score (test n) := by unfold score; split_ifs <;> decide
      rw [tally]
      constructor
      · omega
      · intro h he
        by_cases h' : i = n
        · subst i; omega
        · have := ih.2 (by omega) he
          omega
  intro h
  have := (lower 284).2 hi h
  rw [tallyCheck] at this
  norm_num at this

variable [Fintype k] [DecidableEq k]

private lemma charEval {z : k} {v : V} (hv : score v ≠ 1000) {x : k}
    (he : atRoot z v = x^1562) (hc : Fintype.card k = 3125) :
    quadraticChar k x = score v := by
  have h5 : (5:k) = 0 := CharP.cast_eq_zero k 5
  have h2 : ringChar k ≠ 2 := by rw [ringChar.eq k 5]; decide
  have hχ := quadraticChar_eq_pow_of_char_ne_two' h2 x
  rw [hc, show 3125 / 2 = 1562 by decide, ← he] at hχ
  have hsc : (score v : k) = atRoot z v := by
    unfold score at hv ⊢
    split_ifs at hv ⊢ <;> try contradiction
    all_goals subst v; simp [atRoot]
    linear_combination -h5
  have h4 : (-1:k) = 4 := by linear_combination -h5
  have h40 : (4:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 5 4).mp (by decide)
  have h41 : (4:k) ≠ 1 := by
    intro h
    have hx : (3:k) = 0 := by linear_combination h
    exact (mt (CharP.cast_eq_zero_iff k 5 3).mp (by decide)) hx
  have hval := hχ.trans hsc.symm
  have htr : score v = 0 ∨ score v = 1 ∨ score v = -1 := by
    unfold score at hv ⊢; split_ifs at hv ⊢ <;> first | contradiction | decide
  rcases quadraticChar_isQuadratic k x with h|h|h <;> rcases htr with ht|ht|ht <;>
    simp [h,ht,h4,h40,h41,Ne.symm h40,Ne.symm h41] at hval ⊢

set_option maxRecDepth 8192 in
omit [DecidableEq k] in
private lemma existsRoot (hc : Fintype.card k = 3125) : ∃ z : k, z^5 = z+1 := by
  let p : k[X] := X^5 - X - 1
  have hd : p.natDegree = 5 := by unfold p; compute_degree!
  have hdeg : p.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega))
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ := ZMod.algebra k 5
  have hs : (X^3125 - X : k[X]).Splits := by
    simpa [hc] using FiniteField.splits_X_pow_card_sub_X 5 (K := k)
  have hn : (X^3125 - X : k[X]) ≠ 0 := by
    have h : (X^3125 - X : k[X]).natDegree = 3125 := by compute_degree!
    intro hz
    simp [hz] at h
  have hm : p ∣ X^3125 - X := by
    apply AdjoinRoot.mk_eq_zero.mp
    let r := AdjoinRoot.root p
    have he := AdjoinRoot.mk_self (f := p)
    change AdjoinRoot.mk p (X^5 - X - 1) = 0 at he
    rw [map_sub,map_sub,map_pow,map_one,AdjoinRoot.mk_X] at he
    have hr : r^5 = r + 1 := by unfold r; linear_combination he
    have h5 : (5 : AdjoinRoot p) = 0 := by
      simpa only [map_zero,map_ofNat] using congrArg (algebraMap k (AdjoinRoot p))
        (show (5:k) = 0 from CharP.cast_eq_zero k 5)
    have _ := AdjoinRoot.nontrivial p hdeg
    have _ : CharP (AdjoinRoot p) 5 :=
      (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr h5
    have hpow (n : ℕ) : r^(5^n) = r + n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,pow_mul,ih,add_pow_char _ _ 5,hr]
        have hm : (n:AdjoinRoot p)^5 = n := by
          have hf := map_natCast (frobenius (AdjoinRoot p) 5) n
          exact hf
        rw [hm,Nat.cast_succ]
        ring
    rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]
    exact (hpow 5).trans (by rw [show ((5:ℕ):AdjoinRoot p) = 0 from h5,add_zero])
  obtain ⟨z,hz⟩ := (hs.of_dvd hn hm).exists_eval_eq_zero hdeg
  simp [p] at hz
  exact ⟨z,by linear_combination hz⟩

omit [CharP k 5] [DecidableEq k] in
private lemma sumPowers {g : k} (hc : Fintype.card k = 3125) (ho : orderOf g = 3124)
    (hg : g ≠ 0) (f : k → ℤ) :
    ∑ x, f x = f 0 + ∑ i ∈ Finset.range 3124, f (g^i) := by
  let e : Option (Fin 3124) → k := fun i => i.elim 0 (fun n => g^n.val)
  have hb : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [hc]⟩
    rintro (_|i) (_|j) he
    · rfl
    · exact ((pow_ne_zero j.val hg) he.symm).elim
    · exact ((pow_ne_zero i.val hg) he).elim
    · apply congrArg some
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := g) _ _ he
      · exact (show i.val < orderOf g by rw [ho]; exact i.isLt)
      · exact (show j.val < orderOf g by rw [ho]; exact j.isLt)
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb) f,Fintype.sum_option]
  exact congrArg (f 0 + ·) (Fin.sum_univ_eq_sum_range (fun i => f (g^i)) 3124)

set_option maxHeartbeats 900000 in
private lemma charSum (hc : Fintype.card k = 3125) :
    ∑ x : k, quadraticChar k (x^11+2) = 450 := by
  obtain ⟨z,hz⟩ := existsRoot hc
  have ho := genFull hz (by rwa [Nat.card_eq_fintype_card])
  have hg : 2*z ≠ 0 := by
    intro he
    rw [he,orderOf_zero] at ho
    contradiction
  let χ : k → ℤ := fun x => quadraticChar k (x+2)
  have ht (m : ℕ) (hm : m ≤ 284) :
      ∑ i ∈ Finset.range m, χ ((2*z)^(11*i)) = tally m := by
    induction m with
    | zero => simp [tally]
    | succ i ih =>
      rw [Finset.sum_range_succ,ih (by omega),tally]
      refine congrArg (tally i + ·) (charEval (z := z) (x := (2*z)^(11*i)+2) (valid i hm) ?_ hc)
      rw [test,atPower hz _ 11 1562 (by decide),atShift,atPower hz _ 9 i (by norm_num; omega),
        atPower hz _ 4 11 (by decide),atGen,pow_mul (2*z) 11 i]
      norm_num
  have hs (n : ℕ) :
      ∑ i ∈ Finset.range (n*284), χ ((2*z)^(11*i)) = n*41 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      have hper (i : ℕ) : (2*z)^(11*(n*284+i)) = (2*z)^(11*i) := by
        rw [Nat.mul_add,show 11*(n*284) = orderOf (2*z)*n by rw [ho]; ring,
          pow_add,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
      simp_rw [hper]
      rw [ht 284 le_rfl,tallyCheck]
      push_cast
      ring
  have hzero : quadraticChar k 2 = -1 := by
    have h2 : (2:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 5 2).mp (by decide)
    have h4 : (2:k)^4 = 1 := by
      have h5 : (5:k) = 0 := CharP.cast_eq_zero k 5
      linear_combination 3*h5
    rw [quadraticChar_eq_pow_of_char_ne_two (by rw [ringChar.eq k 5]; decide) h2,hc,
      show 3125 / 2 = 4*390+2 by decide,pow_add,pow_mul,h4,one_pow,one_mul,ite_eq_right]
    intro he
    have h3 : (3:k) = 0 := by linear_combination he
    exact (mt (CharP.cast_eq_zero_iff k 5 3).mp (by decide)) h3
  rw [sumPowers hc ho hg (fun x => quadraticChar k (x^11+2)),zero_pow (by decide : 11 ≠ 0),
    zero_add,hzero]
  simp_rw [← pow_mul, Nat.mul_comm _ 11]
  change -1 + ∑ i ∈ Finset.range (11*284), χ ((2*z)^(11*i)) = 450
  rw [hs]
  norm_num

omit [DecidableEq k] in
theorem count3125 (hc : Fintype.card k = 3125) :
    projectiveCount (1:k) 2 = 3576 := by
  classical
  have h2 : ringChar k ≠ 2 := by rw [ringChar.eq k 5]; decide
  have hs : ∀ x : k, (Nat.card {v : k // v^2 = x^11+2} : ℤ) =
      quadraticChar k (x^11+2) + 1 := by
    intro x
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts h2 (x^11+2)
  unfold projectiveCount
  simp only [one_mul]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x v : k => v^2 = x^11+2)),
    Nat.card_sigma]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hs x)
  rw [Finset.sum_add_distrib, charSum hc, Finset.sum_const, Finset.card_univ, hc,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum] at he
  omega

end Quintic

theorem unramifiedFive : (Ideal.span {(5:ℤ)}).ramificationIdx' p5 = 1 := by
  have he : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(5:ℤ)}) = p5 := by
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  rw [← he]
  apply Ideal.ramificationIdx'_map_self_eq_one
  · rw [he]; exact maximal5.ne_top
  · rw [he]; exact mt Ideal.absNorm_eq_zero_iff.mpr (by rw [size5]; decide)

theorem unramifiedThirteen : (Ideal.span {(13:ℤ)}).ramificationIdx' p13 = 1 := by
  have he : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(13:ℤ)}) =
      Ideal.span {(13:𝓞 K)} := by
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have h13 : (13:𝓞 K) ∈ p13 := by
    simpa only [size13,Nat.cast_ofNat] using Ideal.absNorm_mem p13
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr h13
  rw [← he] at hle
  by_contra hn
  have hd := (Ideal.ramificationIdx'_ne_one_iff hle).mp hn
  rw [he, p13, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton] at hd
  have ht : theta^3 + theta^2 - 2*theta - 1 = 0 := cubicImage (RingHom.id _)
  have he' : (13:𝓞 K) = (3+theta)*(theta^2 - 2*theta + 4) := by linear_combination -ht
  have hne : (3+theta) ≠ 0 := fun h => by rw [h] at he'; norm_num at he'
  rw [he',sq,mul_dvd_mul_iff_left hne] at hd
  have hc : theta^2 - 2*theta + 4 ∈ p13 := Ideal.mem_span_singleton.mpr hd
  have hx : 3+theta ∈ p13 := Ideal.subset_span (Set.mem_singleton _)
  have h1 : (1:𝓞 K) ∈ p13 := by
    have h := p13.sub_mem h13 (p13.mul_mem_left 2
      (p13.sub_mem (p13.sub_mem hc (p13.mul_mem_left (theta-5) hx)) h13))
    convert h using 1
    ring
  exact maximal13.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem normalizeThirteen {k : Type} [Field k] [CharP k 13]
    (ρ : 𝓞 K →+* k) (h : p13 ≤ RingHom.ker ρ) :
    (4:k) ≠ 0 ∧ lead k = (4:k)^11 ∧ constant (ρ theta) = 2 := by
  have h13 : (13:k) = 0 := CharP.cast_eq_zero k 13
  have ht : 3 + ρ theta = 0 := by
    rw [← map_ofNat ρ 3, ← map_add]
    exact RingHom.mem_ker.mp (h (Ideal.subset_span (Set.mem_singleton _)))
  refine ⟨mt (CharP.cast_eq_zero_iff k 13 4).mp (by decide),?_,?_⟩
  · unfold lead
    linear_combination -321900*h13
  · unfold constant
    linear_combination -28*ρ theta*ht - 5*h13

theorem normalizeFive {k : Type} [Field k] [Finite k] [CharP k 5]
    (hc : Nat.card k = 125) (ρ : 𝓞 K →+* k) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ lead k = b^2*a^11 ∧ constant (ρ theta) = b^2*2 := by
  obtain ⟨hl,hc',_⟩ := smoothResidue ρ (Or.inl inferInstance)
  let b := 7*(2*ρ theta+3)
  have he : constant (ρ theta) = b^2*2 := by
    have h5 : (5:k) = 0 := CharP.cast_eq_zero k 5
    unfold constant b
    linear_combination -21*(2*ρ theta+3)^2*h5
  have hb : b ≠ 0 := by intro hz; rw [he,hz] at hc'; simp at hc'
  obtain ⟨a,ha⟩ := (powerPerm (k := k) (by rw [hc]; decide)).surjective (lead k / b^2)
  have hl' : lead k = b^2*a^11 := by
    rw [show a^11 = _ from ha,mul_div_cancel₀ _ (pow_ne_zero _ hb)]
  exact ⟨a,b,fun h => by rw [hl',h] at hl; simp at hl,hb,hl',he⟩

/-- Newton identities through degree five when the first four counts are q^i + 1. -/
theorem newtonFive (q n : ℤ) (c : ℕ → ℤ) (h0 : c 0 = 1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      (j:ℤ)*c j = ∑ i ∈ Finset.range j, c (j-1-i)*(if i = 4 then n-q^5-1 else 0)) :
    c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ 5*c 5 = n-q^5-1 := by
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ,h0] at h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

/-- Evaluate the reciprocal numerator after cubic base change. -/
theorem cubicNumerator {R : Type} [CommRing R] (ζ a q : R) (hz : ζ^2+ζ+1 = 0) :
    (1+a+q)*(1+a*ζ+q*ζ^2)*(1+a*ζ^2+q*ζ) =
      1+q^3+a^3-3*q*a := by
  linear_combination (1+a+q)*(a*q*ζ^2+(a^2+q^2-a*q)*ζ+a+q-a^2-q^2+a*q)*hz

/-- Counts on the normalized curve over extensions of the prime field. -/
def baseCount (p n : ℕ) [Fact p.Prime] (b : ℕ) : ℕ :=
  projectiveCount (1 : GaloisField p n) (b : GaloisField p n)

private lemma baseRegular (p n b : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (hp : (p^n-1).Coprime 11) : baseCount p n b = p^n+1 := by
  unfold baseCount
  rw [countPerm _ one_ne_zero,GaloisField.card p n hn]
  rwa [GaloisField.card p n hn]

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem baseCountsFive (i : ℕ) (hi : i < 5) :
    baseCount 5 (i+1) 2 = 5^(i+1)+1 + (if i = 4 then 450 else 0) := by
  by_cases h : i = 4
  · subst i
    let _ := Fintype.ofFinite (GaloisField 5 5)
    exact Quintic.count3125 (k := GaloisField 5 5)
      (by rw [← Nat.card_eq_fintype_card, GaloisField.card 5 5 (by decide)]; decide)
  rw [ite_eq_right h, add_zero,baseRegular _ _ _ (by omega)]
  interval_cases i <;> first | contradiction | decide

theorem baseCountsThirteen (i : ℕ) (hi : i < 5) (b : ℕ) :
    baseCount 13 (i+1) b = 13^(i+1)+1 := by
  apply baseRegular _ _ _ (by omega)
  interval_cases i <;> decide

def Newton (p b : ℕ) [Fact p.Prime] (c : ℕ → ℤ) : Prop :=
  c 0 = 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
    (j:ℤ)*c j = ∑ i ∈ Finset.range j, c (j-1-i)*
      ((baseCount p (i+1) b : ℤ) - (p:ℤ)^(i+1) - 1)

def numerator {R : Type} [CommRing R] (p : ℕ) (c : ℕ → ℤ) (z : R) : R :=
  (∑ i ∈ Finset.range 5, (c i : R)*(z^i+(p:R)^(5-i)*z^(10-i))) + (c 5 : R)*z^5

theorem numeratorFive {c : ℕ → ℤ} (h : Newton 5 2 c) {R : Type} [CommRing R] (z : R) :
    numerator 5 c z = 1 + 90*z^5 + 3125*z^10 := by
  have hc := newtonFive 5 3576 c h.1 (by
    intro j hj hj'
    rw [h.2 j hj hj']
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := lt_of_lt_of_le (Finset.mem_range.mp hi) hj'
    rw [baseCountsFive i hi']
    split <;> push_cast <;> ring)
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  have he : c 5 = 90 := by norm_num at h5; omega
  norm_num [numerator,Finset.sum_range_succ,h.1,h1,h2,h3,h4,he]
  ring

theorem valueThirteen {c : ℕ → ℤ} {b : ℕ} (h : Newton 13 b c) :
    numerator 13 c (1:ℤ) = 371294 := by
  have hc := newtonFive 13 371294 c h.1 (by
    intro j hj hj'
    rw [h.2 j hj hj']
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := lt_of_lt_of_le (Finset.mem_range.mp hi) hj'
    rw [baseCountsThirteen i hi']
    push_cast
    norm_num)
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  have he : c 5 = 0 := by norm_num at h5; omega
  norm_num [numerator,Finset.sum_range_succ,h.1,h1,h2,h3,h4,he]

theorem valueFive {c : ℕ → ℤ} (h : Newton 5 2 c) {R : Type} [CommRing R]
    (ζ : R) (hz : ζ^2+ζ+1 = 0) :
    numerator 5 c (1:R) * numerator 5 c ζ * numerator 5 c (ζ^2) = 30517463376 := by
  have hz3 : ζ^3 = 1 := by linear_combination (ζ-1)*hz
  have hz5 : ζ^5 = ζ^2 := by rw [show 5 = 3+2 by decide,pow_add,hz3,one_mul]
  have hz10 : ζ^10 = ζ := by rw [show 10 = 3*3+1 by decide,pow_add,pow_mul,hz3,one_pow,one_mul,pow_one]
  have hz20 : ζ^20 = ζ^2 := by rw [show 20 = 10*2 by decide,pow_mul,hz10]
  rw [numeratorFive h,numeratorFive h,numeratorFive h,← pow_mul,← pow_mul,
    show 2*5 = 10 by decide,show 2*10 = 20 by decide,hz20,hz10,hz5,one_pow,one_pow,
    mul_one,mul_one,mul_right_comm]
  rw [cubicNumerator ζ 90 3125 hz]
  ring

section Kernel

variable {G k : Type} [AddCommGroup G] [Field k]

/-- Data needed from local coordinates on the kernel of a reduction map.
The coordinates start with the first power of a uniformizer. Multiplication
by the rational prime moves the leading digit up one place. -/
structure KernelCoordinates (p : ℕ) (k : Type) [Field k] (red : Jac d0 →+ G) where
  digit : Jac d0 → ℕ → Fin 5 → k
  zero : ∀ j, digit 0 j = 0
  separate : ∀ x, red x = 0 → (∀ j, digit x j = 0) → x = 0
  addition : ∀ x y j, red x = 0 → red y = 0 →
    (∀ i < j, digit x i = 0) → (∀ i < j, digit y i = 0) →
    digit (x+y) j = digit x j + digit y j
  shift : ∀ x j, red x = 0 → (∀ i < j, digit x i = 0) →
    digit (p • x) (j+1) = digit x j

variable {p : ℕ} {red : Jac d0 →+ G}

private theorem leadingDigit (d : KernelCoordinates p k red)
    {x : Jac d0} (hx : red x = 0) (n j : ℕ) (hz : ∀ i < j, d.digit x i = 0) :
    d.digit (n • x) j = n • d.digit x j := by
  induction n generalizing j with
  | zero => simp [d.zero]
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,d.addition _ _ _ _ hx _ hz,ih j hz]
    · simp [hx]
    · intro i hi
      rw [ih i (fun l hl => hz l (hl.trans hi)),hz i hi,smul_zero]

theorem kernelTorsionFree [CharP k p] (hp : p.Prime) (d : KernelCoordinates p k red)
    (x : Jac d0) (hx : red x = 0) (h : Torsion x) : x = 0 := by
  obtain ⟨n,hn,he⟩ := h
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    apply d.separate x hx
    intro j
    induction j using Nat.strong_induction_on with
    | ind j hj =>
      by_cases hd : p ∣ n
      · obtain ⟨m,rfl⟩ := hd
        rw [mul_comm, mul_smul] at he
        have hm : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
        have hpx := ih m (by nlinarith [hp.two_le]) (p • x) (by simp [hx]) hm he
        rw [← d.shift x j hx hj,hpx,d.zero]
      · have hm := leadingDigit d hx n j hj
        rw [he,d.zero,← Nat.cast_smul_eq_nsmul k] at hm
        exact (smul_eq_zero.mp hm.symm).resolve_left (mt (CharP.cast_eq_zero_iff k p n).mp hd)

theorem injectTorsion [CharP k p] (hp : p.Prime) (d : KernelCoordinates p k red) :
    Set.InjOn red {x | Torsion x} := by
  rintro x ⟨n,hn,hx⟩ y ⟨m,hm,hy⟩ h
  apply sub_eq_zero.mp
  apply kernelTorsionFree hp d (x-y) (by rw [map_sub,h,sub_self])
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  rw [smul_sub,mul_smul, smul_comm n m x,mul_smul,hx,hy,smul_zero,smul_zero,sub_self]

theorem orderAnnihilates [CharP k p] (hp : p.Prime) (d : KernelCoordinates p k red)
    (x : Jac d0) (hx : Torsion x) : Nat.card G • x = 0 := by
  apply kernelTorsionFree hp d
  · rw [map_nsmul,card_nsmul_eq_zero']
  · obtain ⟨n,hn,he⟩ := hx
    exact ⟨n,hn,by rw [smul_comm,he,smul_zero]⟩

theorem fiveFromReduction [CharP k 5] (d : KernelCoordinates 5 k red)
    {c : ℕ → ℤ} (hc : Newton 5 2 c) (ζ : ℂ) (hz : ζ^2+ζ+1 = 0)
    (horder : (Nat.card G : ℂ) = numerator 5 c (1:ℂ)*numerator 5 c ζ*numerator 5 c (ζ^2))
    (P : Jac d0) (h : Torsion P) : (30517463376 : ℕ) • P = 0 := by
  rw [valueFive hc ζ hz] at horder
  have he : Nat.card G = 30517463376 := by exact_mod_cast horder
  rw [← he]
  exact orderAnnihilates (by decide : Nat.Prime 5) d P h

theorem thirteenFromReduction [CharP k 13] (d : KernelCoordinates 13 k red)
    {c : ℕ → ℤ} {b : ℕ} (hc : Newton 13 b c)
    (horder : (Nat.card G : ℤ) = numerator 13 c (1:ℤ))
    (P : Jac d0) (h : Torsion P) : (371294 : ℕ) • P = 0 := by
  rw [valueThirteen hc] at horder
  have he : Nat.card G = 371294 := by exact_mod_cast horder
  rw [← he]
  exact orderAnnihilates (by decide : Nat.Prime 13) d P h

end Kernel


/-- Low coefficients of the reciprocal numerator for these two binomials. -/
def low (a : ℤ) (i : ℕ) : ℤ := if i = 0 then 1 else if i = 5 then a else 0

theorem newtonCertificateFive : Newton 5 2 (low 90) := by
  refine ⟨rfl,?_⟩
  intro j hj hk
  have hs : ∑ i ∈ Finset.range j, low 90 (j-1-i)*
      ((baseCount 5 (i+1) 2 : ℤ) - ((5:ℕ):ℤ)^(i+1) - 1) =
      ∑ i ∈ Finset.range j, low 90 (j-1-i)*(if i = 4 then 450 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [baseCountsFive i ((Finset.mem_range.mp hi).trans_le hk)]
    split <;> push_cast <;> ring
  rw [hs]
  interval_cases j <;> norm_num [low,Finset.sum_range_succ]

theorem newtonCertificateThirteen (b : ℕ) : Newton 13 b (low 0) := by
  refine ⟨rfl,?_⟩
  intro j hj hk
  have hj0 : low 0 j = 0 := by simp [low,Nat.ne_of_gt hj]
  rw [hj0,mul_zero]
  symm
  apply Finset.sum_eq_zero
  intro i hi
  rw [baseCountsThirteen i ((Finset.mem_range.mp hi).trans_le hk)]
  push_cast
  ring

theorem computedFive (ζ : ℂ) (hz : ζ^2+ζ+1 = 0) :
    numerator 5 (low 90) (1:ℂ) * numerator 5 (low 90) ζ *
      numerator 5 (low 90) (ζ^2) = 30517463376 :=
  valueFive newtonCertificateFive ζ hz

theorem computedThirteen : numerator 13 (low 0) (1:ℤ) = 371294 :=
  valueThirteen (newtonCertificateThirteen 2)

end LocalD0
end

theorem injectD0 {X Y : K} (h : OnD X Y) : abel d0 X Y ≠ 0 := by
  exact LocalD0.pointNonzero h

theorem noTwoD0 (P : Jac d0) (h : (2 : ℕ) • P = 0) : P = 0 := by
  exact LocalD0.twoFree P h

end F711
