import Mathlib

/- Saturate the height-one exponent columns. An elementary argument with residue
classes splits a module relation in positive characteristic. The resulting
homogeneous basis has a bound depending only on the original exponents. -/

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

/- Algebra for the homogeneous monoid of a Newton polytope. The construction
   uses integral multiples only, and is independent of choices of faces. -/

abbrev Lat (ι : Type) := ι → ℤ

variable {ι J : Type} [Fintype J]

def lin (g : J → Lat ι) (a : J → ℕ) : Lat ι := ∑ j, a j • g j

lemma lin_apply (g : J → Lat ι) (a : J → ℕ) (i : ι) :
    lin g a i = ∑ j, (a j : ℤ) * g j i := by
  rw [lin, Finset.sum_apply]
  simp only [Pi.smul_apply, nsmul_eq_mul]

lemma lin_add (g : J → Lat ι) (a b : J → ℕ) : lin g (a+b) = lin g a + lin g b := by
  simp only [lin, Pi.add_apply, add_smul, sum_add_distrib]

lemma lin_scale (g : J → Lat ι) (a : J → ℕ) (m : ℕ) : lin g (m • a) = m • lin g a := by
  simp only [lin, smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

lemma lin_single [DecidableEq J] (g : J → Lat ι) (j : J) :
    lin g (Pi.single j 1) = g j := by
  rw [lin, sum_eq_single_of_mem j (mem_univ j), Pi.single_eq_same, one_smul]
  exact fun i _ h => by rw [Pi.single_eq_of_ne h, zero_smul]

def sat (g : J → Lat ι) : AddSubmonoid (Lat ι) := by
  refine ⟨⟨{v | ∃ (m : ℕ) (a : J → ℕ), 0 < m ∧ m • v = lin g a}, ?_⟩,
    ⟨1,0,by decide,by simp [lin]⟩⟩
  rintro x y ⟨m,a,hm,h⟩ ⟨n,b,hn,k⟩
  exact ⟨m*n,n • a + m • b,Nat.mul_pos hm hn,by
    rw [lin_add, lin_scale, lin_scale, ← h, ← k, smul_add, mul_smul, mul_smul, smul_comm m n]⟩

variable {g : J → Lat ι}

lemma lin_mem (g : J → Lat ι) (a : J → ℕ) : lin g a ∈ sat g :=
  ⟨1,a,one_pos,one_smul _ _⟩

lemma gen_mem (g : J → Lat ι) (j : J) : g j ∈ sat g := by
  classical
  exact lin_single g j ▸ lin_mem g (Pi.single j 1)

lemma sat_down {m : ℕ} (hm : 0 < m) {v : Lat ι} (h : m • v ∈ sat g) : v ∈ sat g := by
  obtain ⟨n,a,hn,he⟩ := h
  exact ⟨n*m,a,Nat.mul_pos hn hm,(mul_smul n m v).trans he⟩

def radius (g : J → Lat ι) (w : Lat ι) : Lat ι :=
  fun i => (∑ j, |g j i|) + |w i|

def window (g : J → Lat ι) (w : Lat ι) :=
  Set.Icc (-(radius g w)) (radius g w)

lemma residue_bound {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    {v w : Lat ι} {b : J → ℕ} (hb : ∀ j, b j < m*Q)
    (he : m • (Q • v + w) = lin g b) : v ∈ window g w := by
  have ht (i : ι) : |v i| ≤ radius g w i := by
    have h := congrFun he i
    change m • (Q • v i + w i) = lin g b i at h
    simp only [nsmul_eq_mul, lin_apply] at h
    have h1 : ((m*Q : ℕ) : ℤ) * v i =
        (∑ j, (b j : ℤ) * g j i) - (m:ℤ) * w i := by rw [Nat.cast_mul, ← h]; ring
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < ↑(m*Q) by positivity)
    calc
      _ = |(↑(m*Q) : ℤ) * v i| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ ↑(m*Q))]
      _ ≤ |∑ j, (b j : ℤ) * g j i| + |(m:ℤ) * w i| := by
        rw [h1]
        exact abs_sub _ _
      _ ≤ _ := by
        rw [radius, mul_add, mul_sum]
        apply add_le_add
        · apply (abs_sum_le_sum_abs _ _).trans
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, Int.abs_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hb j).le) (abs_nonneg _)
        rw [abs_mul, Int.abs_natCast]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_mul_of_pos_right m hQ) (abs_nonneg _)
  exact ⟨fun i => (abs_le.mp (ht i)).1,fun i => (abs_le.mp (ht i)).2⟩

lemma residue {v w : Lat ι} {Q : ℕ} (hQ : 0 < Q) (h : Q • v + w ∈ sat g) :
    ∃ a : J → ℕ, ∃ r ∈ window g w, Q • r + w ∈ sat g ∧ v = r + lin g a := by
  obtain ⟨m,c,hm,hc⟩ := h
  let a := fun j => c j / (m*Q)
  let b := fun j => c j % (m*Q)
  have he : c = b + (m*Q) • a := by
    funext j
    exact (Nat.mod_add_div (c j) (m*Q)).symm
  rw [he, lin_add, lin_scale] at hc
  let r := v - lin g a
  have hr : m • (Q • r + w) = lin g b := by
    have ht : Q • r + w = Q • v + w - Q • lin g a := by
      rw [show r = v - lin g a from rfl, smul_sub]; abel
    rw [ht, smul_sub, hc, ← mul_smul, add_sub_cancel_right]
  exact ⟨a, r, residue_bound hm hQ (fun j => Nat.mod_lt _ (Nat.mul_pos hm hQ)) hr,
    ⟨m,b,hm,hr⟩, (sub_add_cancel v _).symm⟩

variable [Fintype ι]

lemma finite_window (g : J → Lat ι) (w : Lat ι) : (window g w).Finite := by
  classical
  exact Set.finite_Icc _ _

omit [Fintype ι] in
lemma translate_decomp {v : Lat ι} (h : v ∈ sat g) :
    ∃ r ∈ window g 0, r ∈ sat g ∧ ∃ a : J → ℕ, v = r + lin g a := by
  obtain ⟨a,r,hr,ht,he⟩ := residue (w:=0) (v:=v) (g:=g) (Q:=1) one_pos (by simpa using h)
  exact ⟨r,hr,by simpa using ht,a,he⟩

lemma ray_mem (v w : Lat ι) (h : ∃ᶠ Q : ℕ in atTop, Q • v + w ∈ sat g) : v ∈ sat g := by
  classical
  have hh : ∃ᶠ Q : ℕ in atTop, ∃ r ∈ window g 0, ∃ a : J → ℕ, Q • v + w = r + lin g a := by
    refine h.mono fun Q hQ => ?_
    obtain ⟨r,hr,_,he⟩ := translate_decomp hQ
    exact ⟨r,hr,he⟩
  obtain ⟨r,_,hr⟩ := (frequently_exists_finite (finite_window g 0)).mp hh
  obtain ⟨φ,hφ,hv⟩ := extraction_of_frequently_atTop hr
  choose a ha using hv
  obtain ⟨i,j,hlt,hij⟩ := WellQuasiOrderedLE.wqo a
  have hle := hφ hlt
  have ha' : a j = a i + (a j - a i) := (add_tsub_cancel_of_le hij).symm
  have he := ha j
  rw [ha', lin_add, ← add_assoc, ← ha i, show φ j = φ i + (φ j - φ i) from
    (Nat.add_sub_of_le hle.le).symm, add_smul, add_right_comm, add_right_inj] at he
  apply sat_down (Nat.sub_pos_of_lt hle)
  rw [he]
  exact lin_mem _ _

/-- The residue extraction used for the Frobenius splitting of a normal
    affine semigroup algebra. The threshold can depend on the offset. -/
lemma ray_uniform (g : J → Lat ι) (w : Lat ι) :
    ∀ᶠ Q : ℕ in atTop, ∀ v, Q • v + w ∈ sat g → v ∈ sat g := by
  have h : ∀ᶠ Q : ℕ in atTop, ∀ r ∈ window g w, Q • r + w ∈ sat g → r ∈ sat g := by
    apply (eventually_all_finite (finite_window g w)).mpr
    intro r _
    by_contra! hc
    exact (hc.mono (fun _ h => h.2)).exists.choose_spec (ray_mem r w (hc.mono fun _ h => h.1))
  filter_upwards [h,eventually_gt_atTop 0] with Q hu hQ v hv
  obtain ⟨a,r,hr,ht,rfl⟩ := residue hQ hv
  exact (sat g).add_mem (hu r hr ht) (lin_mem _ _)

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {M : Type} [AddCommMonoid M] [IsCancelAdd M] {Q : ℕ} {t : M}

/-- A residue class with the property that all its elements can be divided
    after subtracting its distinguished representative. -/
structure Good (Q : ℕ) (t : M) : Prop where
  inj : Function.Injective (fun y : M => Q • y)
  back : ∀ a x y : M, Q • a + x = Q • y + t → ∃ b, x = Q • b + t

lemma Good.shift_inj (h : Good Q t) : Function.Injective (fun y : M => Q • y + t) :=
  fun _ _ e => h.inj (add_right_cancel e)

variable {K : Type} [Field K]

def sectionAt (τ : K ≃+* K) (h : Good Q t) :
    AddMonoidAlgebra K M →+ AddMonoidAlgebra K M where
  toFun f := ofCoeff (Finsupp.mapRange τ (map_zero _) <|
    Finsupp.comapDomain (fun y => Q • y + t) f.coeff h.shift_inj.injOn)
  map_zero' := by
    apply AddMonoidAlgebra.ext
    ext i
    simp
  map_add' f g := by
    apply AddMonoidAlgebra.ext
    ext i
    simp

variable (τ : K ≃+* K) (h : Good Q t)

lemma sectionAt_coeff (f : AddMonoidAlgebra K M) (i : M) :
    (sectionAt τ h f).coeff i = τ (f.coeff (Q • i + t)) := rfl

lemma sectionAt_single (i : M) (r : K) :
    sectionAt τ h (single (Q • i + t) r) = single i (τ r) := by
  classical
  apply AddMonoidAlgebra.ext
  ext j
  rw [sectionAt_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply,
    apply_ite τ, map_zero]
  exact if_congr h.shift_inj.eq_iff rfl rfl

lemma sectionAt_off {i : M} (hi : ¬∃ j, i = Q • j + t) (r : K) :
    sectionAt τ h (single i r) = 0 := by
  classical
  apply AddMonoidAlgebra.ext
  ext j
  rw [sectionAt_coeff, coeff_single, Finsupp.single_apply,
    ite_eq_right (fun he => hi ⟨j,he⟩), map_zero]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] {l : ℕ}

abbrev splitAt (h : Good (p^l) t) :
    AddMonoidAlgebra K M →+ AddMonoidAlgebra K M :=
  sectionAt (iterateFrobeniusEquiv K p l).symm h

lemma split_single (h : Good (p^l) t) (i : M) (r : K) :
    splitAt h (single (p^l • i + t) r) = single i ((iterateFrobeniusEquiv K p l).symm r) :=
  sectionAt_single _ h i r

lemma split_mul (h : Good (p^l) t) (f g : AddMonoidAlgebra K M) :
    splitAt h (f^(p^l) * g) = f * splitAt h g := by
  let _ := CharP.of_ringHom_of_ne_zero (algebraMap K (AddMonoidAlgebra K M)) p
    (Fact.out : p.Prime).ne_zero
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, zero_mul, map_zero]
  | add f₁ f₂ h₁ h₂ => rw [add_pow_expChar_pow, add_mul, map_add, h₁, h₂, add_mul]
  | single i r =>
    rw [single_pow]
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | single j s =>
      rw [single_mul_single]
      by_cases hj : ∃ b, j = p^l • b + t
      · obtain ⟨b,rfl⟩ := hj
        rw [← add_assoc, ← smul_add, split_single, split_single, single_mul_single,
          map_mul, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
      have hi : ¬∃ b, p^l • i + j = p^l • b + t :=
        fun ⟨b,hb⟩ => hj (h.back i j b hb)
      rw [splitAt, sectionAt_off _ h hi, sectionAt_off _ h hj, mul_zero]

variable {ι J : Type} [Fintype ι] [Fintype J] {g : J → Lat ι}

lemma good_sat (t : sat g) : ∀ᶠ Q : ℕ in atTop, Good Q t := by
  filter_upwards [ray_uniform g t.val, eventually_gt_atTop 0] with Q hQ hp
  constructor
  · intro x y h
    apply Subtype.ext
    exact (nsmul_right_inj hp.ne').mp (show Q • x.val = Q • y.val from congrArg Subtype.val h)
  intro a x y he
  have hc : Q • (y.val - a.val) + t.val = x.val := by
    have hh : Q • a.val + x.val = Q • y.val + t.val := congrArg Subtype.val he
    rw [smul_sub, sub_add_eq_add_sub, ← hh, add_sub_cancel_left]
  have hm : Q • (y.val - a.val) + t.val ∈ sat g := hc.symm ▸ x.property
  exact ⟨⟨_, hQ _ hm⟩, Subtype.ext hc.symm⟩

lemma skip_sat (s t : sat g) :
    ∀ᶠ Q : ℕ in atTop, ∀ i : sat g, s = Q • i + t → i = 0 := by
  by_cases he : s = t
  · filter_upwards [good_sat t] with Q hQ i hi
    exact hQ.shift_inj (show Q • i + t = Q • (0 : sat g) + t by rw [← hi, he, smul_zero, zero_add])
  have hh : ¬∀ j, s.val j = t.val j := fun h => he (Subtype.ext (funext h))
  obtain ⟨j,hj⟩ := not_forall.mp hh
  filter_upwards [eventually_gt_atTop (s.val j - t.val j).natAbs] with Q hQ i hi
  have hd : (Q : ℤ) ∣ s.val j - t.val j := by
    refine ⟨i.val j,?_⟩
    have h1 : s.val j = (Q • i.val j) + t.val j :=
      congrFun (show s.val = Q • i.val + t.val from congrArg Subtype.val hi) j
    rw [h1, add_sub_cancel_right, nsmul_eq_mul]
  exact False.elim ((not_le_of_gt hQ) (by simpa using
    (Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hj))))

abbrev ConeRing (K : Type) [Field K] (g : J → Lat ι) := AddMonoidAlgebra K (sat g)

omit [Fintype ι] in
lemma pick_coeff {b : ConeRing K g} (hb : b ≠ 0) : ∃ t, b.coeff t ≠ 0 := by
  by_contra! h
  exact hb (AddMonoidAlgebra.ext (Finsupp.ext h))

lemma split_exists (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {b : ConeRing K g} (hb : b ≠ 0) :
    ∃ (l : ℕ) (E : ConeRing K g →+ ConeRing K g), E b = 1 ∧
      ∀ f z, E (f ^ (p^l) * z) = f * E z := by
  classical
  obtain ⟨t,ht⟩ := pick_coeff hb
  have hf : ∀ᶠ Q : ℕ in atTop, ∀ s ∈ b.coeff.support, ∀ i : sat g, s = Q • i + t → i = 0 :=
    (eventually_all_finite b.coeff.support.finite_toSet).mpr fun s _ => skip_sat s t
  obtain ⟨l,h1,h2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (Fact.out : p.Prime).one_lt).eventually ((good_sat t).and hf)).exists
  let τ := (iterateFrobeniusEquiv K p l).symm
  let c := τ (b.coeff t)
  have hc : c ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr ht
  have h3 : splitAt h1 b = single (0 : sat g) c := by
    apply AddMonoidAlgebra.ext
    ext i
    rw [splitAt, sectionAt_coeff, coeff_single, Finsupp.single_apply]
    by_cases hi : i = 0
    · subst i
      simp [c,τ]
    have hh : b.coeff (p^l • i + t) = 0 := by
      by_contra h
      exact hi (h2 _ (Finsupp.mem_support_iff.mpr h) i rfl)
    rw [hh, map_zero, ite_eq_right (Ne.symm hi)]
  refine ⟨l, c⁻¹ • splitAt h1, ?_, ?_⟩
  · rw [AddMonoidHom.smul_apply, h3, smul_single, smul_eq_mul, inv_mul_cancel₀ hc]
    rfl
  intro f z
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, split_mul, mul_smul_comm]

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {ι K : Type} [Fintype ι] [Field K] {Q : ℕ}

def digit (i : ι → Fin Q) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

lemma digit_apply (i : ι → Fin Q) (j : ι) : digit i j = (i j).val := by
  simp [digit]

lemma digit_good (hQ : 0 < Q) (i : ι → Fin Q) : Good Q (digit i) := by
  constructor
  · intro x y h
    exact (nsmul_right_inj hQ.ne').mp h
  intro a x y h
  let b := y-a
  have h1 (j : ι) : Q * a j + x j = Q * y j + (i j).val := by
    have ht := DFunLike.congr_fun h j
    simpa [digit_apply] using ht
  have h2 (j : ι) : a j ≤ y j := by
    by_contra! hn
    have ht := Nat.mul_le_mul_left Q (show y j + 1 ≤ a j by omega)
    have hb := h1 j
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  refine ⟨b,?_⟩
  ext j
  have hu : y j = a j + b j := by simp [b, Nat.add_sub_of_le (h2 j)]
  have ht := h1 j
  rw [hu, mul_add, add_assoc, add_right_inj] at ht
  simpa [digit_apply] using ht

lemma digit_decomp (hQ : 0 < Q) (v : ι →₀ ℕ) :
    ∃ (a : ι →₀ ℕ) (i : ι → Fin Q), v = Q • a + digit i := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun j => v j / Q),
    fun j => ⟨v j % Q, Nat.mod_lt _ hQ⟩,?_⟩
  ext j
  simp [digit_apply, Nat.div_add_mod]

lemma digit_unique {a b : ι →₀ ℕ} {i j : ι → Fin Q}
    (h : Q • a + digit i = Q • b + digit j) : i = j := by
  ext k
  have hc : Q*a k + (i k).val = Q*b k + (j k).val := by
    simpa [digit_apply] using DFunLike.congr_fun h k
  have ht := congrArg (· % Q) hc
  simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (i k).isLt, Nat.mod_eq_of_lt (j k).isLt] using ht

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] {l : ℕ}

def polySection (i : ι → Fin (p^l)) : MvPolynomial ι K →+ MvPolynomial ι K :=
  splitAt (digit_good (pow_pos (Fact.out : p.Prime).pos l) i)

lemma polySection_mul (i : ι → Fin (p^l)) (f g : MvPolynomial ι K) :
    polySection i (f^(p^l) * g) = f * polySection i g :=
  split_mul (digit_good (pow_pos (Fact.out : p.Prime).pos l) i) f g

open scoped Classical in
theorem poly_expansion (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (l : ℕ) (f : MvPolynomial ι K) :
    f = ∑ i : ι → Fin (p^l), (polySection i f)^(p^l) * single (digit i) 1 := by
  classical
  let _ := CharP.of_ringHom_of_ne_zero (algebraMap K (MvPolynomial ι K)) p
    (Fact.out : p.Prime).ne_zero
  have hq := pow_pos (Fact.out : p.Prime).pos l
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow hq.ne']
  | add f g hf hg =>
    simp only [map_add, add_pow_expChar_pow, add_mul, sum_add_distrib]
    exact congrArg₂ (· + ·) hf hg
  | single v c =>
    obtain ⟨a,i,rfl⟩ := digit_decomp hq v
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [polySection, split_single, single_pow, single_mul_single, mul_one,
        ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
    intro j _ hji
    have hh : ¬∃ b, p^l • a + digit i = p^l • b + digit j :=
      fun ⟨_,he⟩ => hji (digit_unique he).symm
    rw [polySection, splitAt, sectionAt_off _ _ hh, zero_pow hq.ne', zero_mul]

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

/- The positive characteristic direct summand argument for normal monoid rings.
   We keep both maps of the splitting in order to work with graded generators. -/

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

def HasSection (A R : Type) [CommRing A] [CommRing R] [Algebra A R] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → R) (s : R →ₗ[A] (I → A)),
    ∀ x, ∑ i, (s x i) • v i = x

lemma denominator (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Module.Finite A R] :
    ∃ (I : Type) (_ : Fintype I) (v : I → R) (s : R →ₗ[A] (I → A))
      (b : A), b ≠ 0 ∧ ∀ x, ∑ i, (s x i) • v i = b • x := by
  classical
  obtain ⟨n,w,hw⟩ := Module.Finite.exists_fin (R:=A) (M:=R)
  obtain ⟨S,hi,b,hb,h⟩ := exists_linearIndepOn_smul_mem_span hw
  let v : S → R := S.domRestrict w
  have he : Set.range v = w '' S := Set.range_domRestrict w S
  have h1 (x : R) : ∃ c, Fintype.linearCombination A v c = b • x :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (he.symm ▸ h x)
  choose s hs using h1
  have hu := (show LinearIndependent A v from hi).fintypeLinearCombination_injective
  let f : R →ₗ[A] (S → A) :=
    { toFun := s
      map_add' := by
        intro x y
        apply hu
        rw [map_add, hs, hs, hs, smul_add]
      map_smul' := by
        intro a x
        apply hu
        change _ = Fintype.linearCombination A v (a • s x)
        rw [map_smul, hs, hs, smul_comm b a] }
  exact ⟨S, inferInstance, v, f, b, hb, hs⟩

variable {K ι I : Type} [Field K] [Fintype ι] [Fintype I]
  {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] {l : ℕ}

open scoped Classical
open AddMonoidAlgebra

abbrev Pol (K ι : Type) [Field K] := MvPolynomial ι K

section Factor
variable [Algebra (Pol K ι) R]

def through (s : R →ₗ[Pol K ι] (I → Pol K ι)) (j : I × (ι → Fin (p^l))) :
    R →ₗ[Pol K ι] Pol K ι where
  toFun x := polySection j.2 (s (x^(p^l)) j.1)
  map_add' x y := by
    let _ := CharP.of_ringHom_of_ne_zero (algebraMap K (Pol K ι)) p (Fact.out : p.Prime).ne_zero
    have hh : (x + y)^(p^l) = x^(p^l) + y^(p^l) := by
      by_cases h : Nontrivial R
      · let _ := CharP.of_ringHom_of_ne_zero (algebraMap (Pol K ι) R) p (Fact.out : p.Prime).ne_zero
        exact add_pow_expChar_pow _ _ _ _
      exact (not_nontrivial_iff_subsingleton.mp h).elim _ _
    rw [hh, map_add, Pi.add_apply, map_add]
  map_smul' a x := by
    rw [smul_pow, map_smul, Pi.smul_apply]
    exact polySection_mul _ _ _

lemma factor_section (s : R →ₗ[Pol K ι] (I → Pol K ι)) (v : I → R)
    (b : Pol K ι) (h : ∀ x, ∑ i, (s x i) • v i = b • x)
    (E : R →+ R) (hE : E (algebraMap (Pol K ι) R b) = 1)
    (hs : ∀ f z, E (f^(p^l)*z) = f*E z) : HasSection (Pol K ι) R := by
  let w := fun j : I × (ι → Fin (p^l)) => E ((single (digit j.2) (1:K) : Pol K ι) • v j.1)
  refine ⟨I × (ι → Fin (p^l)), inferInstance, w, LinearMap.pi (through s), ?_⟩
  intro x
  have hu : E (b • x^(p^l)) = x := by
    rw [Algebra.smul_def, mul_comm, hs, hE, mul_one]
  conv_rhs => rw [← hu, ← h, map_sum]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [poly_expansion p l (s _ i), sum_smul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  change polySection j (s (x^(p^l)) i) • E ((single (digit j) (1:K) : Pol K ι) • v i) = _
  rw [mul_smul]
  simp only [Algebra.smul_def, map_pow (algebraMap (Pol K ι) R), hs]
end Factor

theorem section_cone (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {ν J : Type} [Fintype ν] [Fintype J] (g : J → Lat ν)
    [Algebra (Pol K ι) (ConeRing K g)] [Module.Finite (Pol K ι) (ConeRing K g)]
    (hi : Function.Injective (algebraMap (Pol K ι) (ConeRing K g))) :
    HasSection (Pol K ι) (ConeRing K g) := by
  obtain ⟨B,_,v,s,b,hb,he⟩ := denominator (Pol K ι) (ConeRing K g)
  have hn := (map_ne_zero_iff _ hi).mpr hb
  obtain ⟨l,E,hE,hs⟩ := split_exists p hn
  exact factor_section s v b he E hE hs

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open scoped Matrix

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {I : Type} [Fintype I]

lemma change_section (h : HasSection A R) {v : I → R}
    (hv : Submodule.span A (Set.range v) = ⊤) :
    ∃ s : R →ₗ[A] (I → A), ∀ x, Fintype.linearCombination A v (s x) = x := by
  obtain ⟨B,_,w,t,ht⟩ := h
  have he (i : B) : ∃ a, Fintype.linearCombination A v a = w i :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (hv.symm ▸ Submodule.mem_top)
  choose c hc using he
  refine ⟨(Fintype.linearCombination A c).comp t,fun x => ?_⟩
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply A c, map_sum]
  simp only [map_smul, hc, ht]

/-- A spanning family in a finite projective module is free if its image at
    a point is independent. We will use the augmentation of a polynomial ring. -/
lemma independent_of_section [IsDomain A] {k : Type} [Field k]
    (φ : A →+* k) (h : HasSection A R) {v : I → R}
    (hv : Submodule.span A (Set.range v) = ⊤)
    (hi : ∀ c : I → A, (∑ i, c i • v i) = 0 → ∀ i, φ (c i) = 0) :
    LinearIndependent A v := by
  classical
  obtain ⟨s,hs⟩ := change_section h hv
  let P : Matrix I I A := Matrix.of (fun i j => s (v j) i)
  have he : φ.mapMatrix P = 1 := by
    ext i j
    have h0 : Fintype.linearCombination A v (s (v j) - Pi.single j 1) = 0 := by
      rw [map_sub, hs, Fintype.linearCombination_apply_single, one_smul, sub_self]
    have ht := hi _ h0 i
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at ht
    change φ (s (v j) i) = _
    rw [ht, Matrix.one_apply]
    by_cases hj : i = j
    · subst j
      simp
    simp [hj]
  have hd : P.det ≠ 0 := by
    intro hz
    have ht := φ.map_det P
    rw [he, hz, map_zero, Matrix.det_one] at ht
    exact zero_ne_one ht
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hh : P *ᵥ c = 0 := by
    ext j
    have ht := congrFun (congrArg s hc) j
    rw [map_sum, map_zero, Finset.sum_apply] at ht
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    rw [Matrix.mulVec, dotProduct]
    exact (sum_congr rfl fun a _ => mul_comm _ _).trans ht
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hh) i

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {ι J I K : Type} [Fintype J] [Field K] {g : J → Lat ι}

def atom (g : J → Lat ι) (j : J) : sat g := ⟨g j, gen_mem g j⟩

def term (K : Type) [Field K] {M : Type} [AddCommMonoid M] (u : M) :
    AddMonoidAlgebra K M := single u 1

lemma term_add {M : Type} [AddCommMonoid M] (K : Type) [Field K] (u v : M) :
    term K (u+v) = term K u * term K v := by
  rw [term, term, term, single_mul_single, one_mul]

lemma term_scale {M : Type} [AddCommMonoid M] (K : Type) [Field K] (u : M) (n : ℕ) :
    term K (n • u) = term K u ^ n := by
  rw [term, term, single_pow, one_pow]

def NoZeros (P : I → ConeRing K g) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : ConeRing K g →+* L),
    (∀ i, φ (P i) = 0) → ∀ j, φ (term K (atom g j)) = 0

lemma in_radical {R : Type} [CommRing R] (P : I → R) (x : R)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : R →+* L),
      (∀ i, φ (P i) = 0) → φ x = 0) :
    x ∈ (Ideal.span (Set.range P)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro B ⟨hle,hB⟩
  let E := FractionRing (R ⧸ B)
  let L := AlgebraicClosure E
  let ι := (algebraMap E L).comp (algebraMap (R ⧸ B) E)
  have hi : Function.Injective ι :=
    (algebraMap E L).injective.comp (IsFractionRing.injective _ _)
  have hp : ∀ i, (Ideal.Quotient.mk B) (P i) = 0 :=
    fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_range_self i)))
  have hx := h L (ι.comp (Ideal.Quotient.mk B)) (by intro i; rw [RingHom.comp_apply, hp, map_zero])
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (hx.trans (map_zero ι).symm))

variable [Fintype ι]

lemma outside_finite {P : I → ConeRing K g} (hp : NoZeros P) :
    {u : sat g | term K u ∉ Ideal.span (Set.range P)}.Finite := by
  classical
  let B := Ideal.span (Set.range P)
  have hn (j : J) : ∃ n : ℕ, term K (atom g j) ^ n ∈ B :=
    in_radical P _ (fun L _ _ φ h => hp L φ h j)
  choose n hn using hn
  have hfin := ((finite_window g 0).prod (Set.finite_Iic n)).image
    (fun ra => ra.1 + lin g ra.2)
  apply (hfin.preimage (f := (Subtype.val : sat g → Lat ι)) Subtype.val_injective.injOn).subset
  intro u hu
  obtain ⟨r,hr,h0,a,he⟩ := translate_decomp u.property
  refine ⟨(r,a), ⟨hr, show a ≤ n from ?_⟩, he.symm⟩
  intro i
  by_contra! hl
  have hs : Pi.single i (n i) ≤ a := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using hl.le
    rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
  let b := a - Pi.single i (n i)
  have h1 : a = Pi.single i (n i) + b := (add_tsub_cancel_of_le hs).symm
  have h2 : lin g (Pi.single i (n i)) = n i • g i := by
    rw [lin, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
    exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]
  let w : sat g := ⟨r + lin g b, (sat g).add_mem h0 (lin_mem _ _)⟩
  have he' : u = w + n i • atom g i := by
    apply Subtype.ext
    change u.val = r + lin g b + n i • g i
    rw [he, h1, lin_add, h2, add_comm (_ • _), add_assoc]
  apply hu
  rw [he', term_add, term_scale]
  exact B.mul_mem_left _ (hn i)

def parameters (P : I → ConeRing K g) : Ideal (ConeRing K g) :=
  Ideal.span (Set.range P)

structure Representatives (P : I → ConeRing K g) {S : Type} [Fintype S] (v : S → sat g) :
    Prop where
  spans : ∀ x : sat g, ∃ a : S → K, term K x - ∑ i, a i • term K (v i) ∈ parameters P
  indep : ∀ a : S → K, (∑ i, a i • term K (v i)) ∈ parameters P → ∀ i, a i = 0

lemma representatives {P : I → ConeRing K g} (hp : NoZeros P) :
    ∃ (S : Type) (_ : Fintype S) (v : S → sat g), Representatives P v := by
  classical
  let B := parameters P
  let φ := Ideal.Quotient.mkₐ K B
  let U := {u : sat g | term K u ∉ B}
  let V := (fun u => φ (term K u)) '' U
  obtain ⟨S,hS,hspan,hi⟩ := exists_linearIndependent K V
  have hf : S.Finite := ((outside_finite hp).image (fun u => φ (term K u))).subset hS
  let _ := hf.fintype
  have he (i : S) : ∃ u : sat g, φ (term K u) = i.val := by
    obtain ⟨u,_,hu⟩ := hS i.property
    exact ⟨u,hu⟩
  choose v hv using he
  refine ⟨S,inferInstance,v,?_,?_⟩
  · intro x
    have hx : φ (term K x) ∈ Submodule.span K (Set.range (fun i : S => i.val)) := by
      rw [Subtype.range_coe, hspan]
      by_cases h : term K x ∈ B
      · rw [show φ (term K x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h]
        exact Submodule.zero_mem _
      exact Submodule.subset_span ⟨x,h,rfl⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change φ (term K x - ∑ i, a i • term K (v i)) = 0
    simp only [map_sub, map_sum, map_smul, hv, ha, sub_self]
  intro a ha
  have hz : φ (∑ i, a i • term K (v i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  simp only [map_sum, map_smul, hv] at hz
  exact Fintype.linearIndependent_iff.mp hi _ hz

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {ν J I K : Type} [Fintype J] [Field K] {g : J → Lat ν}

def ht (o : ν) (v : sat g) := v.val o

def SliceAt (o : ν) (d : ℤ) : ConeRing K g →ₗ[K] ConeRing K g where
  toFun f := ofCoeff (Finsupp.filter (fun v => ht o v = d) f.coeff)
  map_add' f h := by
    apply AddMonoidAlgebra.ext
    rw [coeff_add, coeff_ofCoeff, coeff_ofCoeff, coeff_ofCoeff, coeff_add, Finsupp.filter_add]
  map_smul' r f := by
    apply AddMonoidAlgebra.ext
    ext i
    change (Finsupp.filter _ _ : sat g →₀ K) i = (r • Finsupp.filter _ _ : sat g →₀ K) i
    simp [Finsupp.filter_apply]

lemma slice_coeff (o : ν) (d : ℤ) (f : ConeRing K g) (v : sat g) :
    (SliceAt o d f).coeff v = if ht o v = d then f.coeff v else 0 :=
  Finsupp.filter_apply _ _ _

lemma slice_single (o : ν) (d : ℤ) (x : sat g) (c : K) :
    SliceAt o d (single x c) = if ht o x = d then single x c else 0 := by
  by_cases h : ht o x = d
  · rw [ite_eq_left h]
    apply AddMonoidAlgebra.ext
    exact Finsupp.filter_single_of_pos _ h
  rw [ite_eq_right h]
  apply AddMonoidAlgebra.ext
  exact Finsupp.filter_single_of_neg _ h

lemma slice_mul_term (o : ν) (d : ℤ) (x : sat g) (f : ConeRing K g) :
    SliceAt o d (f * term K x) = SliceAt o (d - ht o x) f * term K x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | single y c =>
    rw [term, single_mul_single, slice_single, slice_single, ite_mul, single_mul_single,
      zero_mul]
    exact if_congr eq_sub_iff_add_eq.symm rfl rfl

def LinearForm (o : ν) (f : ConeRing K g) : Prop :=
  ∀ d r, SliceAt o d (r*f) = SliceAt o (d-1) r * f

lemma ht_nonneg {o : ν} (hg : ∀ j, g j o = 1) (v : sat g) : 0 ≤ ht o v := by
  obtain ⟨m,a,hm,ha⟩ := v.property
  have he := congrFun ha o
  change m • ht o v = lin g a o at he
  rw [nsmul_eq_mul, lin_apply] at he
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < m by exact_mod_cast hm)
  rw [he]
  exact sum_nonneg fun j _ => by rw [hg, mul_one]; positivity

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {ν J I S K : Type} [Fintype J] [Fintype S] [Field K] {g : J → Lat ν}
  {P : I → ConeRing K g} {o : ν} {v : S → sat g}

lemma in_grade {V : Submodule K (ConeRing K g)} {d : ℤ} (o : ν)
    (h : ∀ x : sat g, ht o x = d → term K x ∈ V) (f : ConeRing K g) :
    SliceAt o d f ∈ V := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact V.zero_mem
  | add f₁ f₂ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
  | single x c =>
    rw [slice_single]
    split_ifs with hx
    · simpa only [term, smul_single, smul_eq_mul, mul_one] using V.smul_mem c (h x hx)
    exact V.zero_mem

lemma in_all {V : Submodule K (ConeRing K g)} (h : ∀ x : sat g, term K x ∈ V)
    (f : ConeRing K g) : f ∈ V := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact V.zero_mem
  | add f₁ f₂ h₁ h₂ => exact V.add_mem h₁ h₂
  | single x c => simpa only [term, smul_single, smul_eq_mul, mul_one] using V.smul_mem c (h x)

lemma graded_span [Fintype I] (hv : Representatives P v) (hg : ∀ j, g j o = 1)
    (hl : ∀ i, LinearForm o (P i)) (V : Submodule K (ConeRing K g))
    (hV : ∀ i, term K (v i) ∈ V) (hP : ∀ i y, y ∈ V → y * P i ∈ V) :
    ∀ f, f ∈ V := by
  apply in_all
  have he (n : ℕ) : ∀ x : sat g, (ht o x).toNat = n → term K x ∈ V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      obtain ⟨a,ha⟩ := hv.spans x
      obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ConeRing K g)
        (v:=P)).mp ha
      have hh := congrArg (SliceAt o (ht o x)) hb
      rw [map_sub, show SliceAt o (ht o x) (term K x) = term K x from
        (slice_single o (ht o x) x 1).trans (ite_eq_left rfl), eq_sub_iff_add_eq,
        map_sum, map_sum] at hh
      rw [← hh]
      apply V.add_mem
      · apply V.sum_mem
        intro i _
        rw [smul_eq_mul, hl i]
        apply hP
        apply in_grade
        intro y hy
        have := ht_nonneg hg y
        exact ih _ (by omega : (ht o y).toNat < n) y rfl
      apply V.sum_mem
      intro i _
      rw [map_smul, term, slice_single]
      apply V.smul_mem
      split_ifs
      · exact hV i
      exact V.zero_mem
  exact fun x => he _ x rfl

section Parameters

variable [Algebra (Pol K I) (ConeRing K g)]

lemma polynomial_span [Fintype I] (hv : Representatives P v) (hg : ∀ j, g j o = 1)
    (hl : ∀ i, LinearForm o (P i))
    (hp : ∀ a, algebraMap (Pol K I) (ConeRing K g) a = MvPolynomial.aeval P a) :
    Submodule.span (Pol K I) (Set.range (fun i => term K (v i))) = ⊤ := by
  let _ : IsScalarTower K (Pol K I) (ConeRing K g) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change _ = algebraMap _ _ (MvPolynomial.C x)
      rw [hp, MvPolynomial.aeval_C]
  let V := Submodule.span (Pol K I) (Set.range (fun i => term K (v i)))
  have hV : ∀ i, term K (v i) ∈ V := fun i => Submodule.subset_span (Set.mem_range_self i)
  have hP (i : I) (y : ConeRing K g) (hy : y ∈ V) : y * P i ∈ V := by
    have hh := V.smul_mem (MvPolynomial.X i) hy
    rw [Algebra.smul_def, hp, MvPolynomial.aeval_X, mul_comm] at hh
    exact hh
  exact top_unique fun f _ => graded_span hv hg hl (V.restrictScalars K) hV hP f

end Parameters

lemma mod_params (P : I → ConeRing K g) (a : MvPolynomial I K) (y : ConeRing K g) :
    MvPolynomial.aeval P a * y - MvPolynomial.constantCoeff a • y ∈ parameters P := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C, Algebra.smul_def, sub_self]
    exact Ideal.zero_mem _
  | add a b ha hb =>
    rw [map_add, map_add, add_smul, add_mul, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | mul_X a i _ =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, mul_zero,
      zero_smul, sub_zero, mul_right_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

lemma independent_parameters [Algebra (Pol K I) (ConeRing K g)]
    (hv : Representatives P v) (hs : HasSection (Pol K I) (ConeRing K g))
    (hp : ∀ a, algebraMap (Pol K I) (ConeRing K g) a = MvPolynomial.aeval P a)
    (hV : Submodule.span (Pol K I) (Set.range (fun i => term K (v i))) = ⊤) :
    LinearIndependent (Pol K I) (fun i => term K (v i)) := by
  refine independent_of_section MvPolynomial.constantCoeff hs hV ?_
  intro c hc
  have h : (∑ i, (c i • term K (v i) - MvPolynomial.constantCoeff (c i) • term K (v i))) ∈
      parameters P := by
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, hp]
    exact mod_params P _ _
  rw [sum_sub_distrib, hc, zero_sub, Ideal.neg_mem_iff] at h
  exact hv.indep _ h

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra

variable {ν I J K : Type} [Fintype J] [Field K] {g : J → Lat ν}

lemma term_sum {M : Type} [AddCommMonoid M] (K : Type) [Field K]
    (s : Finset I) (v : I → M) : term K (∑ i ∈ s, v i) = ∏ i ∈ s, term K (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; rfl
  | @insert a s h ih => rw [sum_insert h, prod_insert h, term_add, ih]

variable [Fintype I]

def combine {M : Type} [AddCommMonoid M] (w : I → M) (d : I →₀ ℕ) :=
  ∑ i, d i • w i

lemma map_monomial {M : Type} [AddCommMonoid M] (w : I → M) (d : I →₀ ℕ) (c : K) :
    MvPolynomial.aeval (fun i => term K (w i)) (MvPolynomial.monomial d c) =
      single (combine w d) c := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Algebra.smul_def]
  simp only [← term_scale, ← term_sum]
  rw [term, smul_single, smul_eq_mul, mul_one]; rfl

lemma independent_terms {M : Type} [AddCommMonoid M] (K : Type) [Field K]
    (w : I → M) (hin : Function.Injective (combine w)) :
    AlgebraicIndependent K (fun i => term K (w i)) := by
  classical
  let φ : MvPolynomial I K →ₐ[K] AddMonoidAlgebra K M := MvPolynomial.aeval (fun i => term K (w i))
  have he (f : MvPolynomial I K) (i : I →₀ ℕ) : (φ f).coeff (combine w i) = f.coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; rfl
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂]
    | single d c =>
      change (MvPolynomial.aeval (fun i => term K (w i)) (MvPolynomial.monomial d c)).coeff
        (combine w i) = _
      rw [map_monomial, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr hin.eq_iff rfl rfl
  intro f g h
  apply AddMonoidAlgebra.ext
  ext i
  rw [← he, ← he g, show φ f = φ g from h]

lemma independent_atoms (K : Type) [Field K] (g : J → Lat ν) (b : I → J)
    (hi : Function.Injective (lin (g ∘ b))) :
    AlgebraicIndependent K (fun i => term K (atom g (b i))) := by
  apply independent_terms K (fun i => atom g (b i))
  intro d e h
  have hh (a : I →₀ ℕ) :
      (combine (fun i => atom g (b i)) a).val = lin (g ∘ b) a := by
    change (sat g).subtype _ = _
    rw [combine, map_sum, lin]
    exact sum_congr rfl fun _ _ => rfl
  have he := congrArg Subtype.val h
  rw [hh, hh] at he
  exact DFunLike.coe_injective (hi he)

lemma independent_params {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (P : I → R) (h : Cardinal.mk I ≤ Algebra.trdeg K R)
    [Algebra (Pol K I) R] [Module.Finite (Pol K I) R]
    (hp : ∀ a, algebraMap (Pol K I) R a = MvPolynomial.aeval P a) :
    Function.Injective (algebraMap (Pol K I) R) := by
  let B := Algebra.adjoin K (Set.range P)
  let ψ : Pol K I →+* B := ((MvPolynomial.aeval P).codRestrict B
    (fun x => by rw [show B = _ from Algebra.adjoin_range_eq_range_aeval K P]; exact ⟨x,rfl⟩)).toRingHom
  let _ := ψ.toAlgebra
  let _ : IsScalarTower (Pol K I) B R := IsScalarTower.of_algebraMap_eq hp
  let _ := Module.Finite.of_restrictScalars_finite (Pol K I) B R
  let _ := Algebra.IsAlgebraic.of_finite B R
  have he := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K P h).1
  exact fun a b hab => he ((hp a).symm.trans (hab.trans (hp b)))

instance coneUniqueSums (g : J → Lat ν) : UniqueSums (sat g) :=
  UniqueSums.of_injective_addHom (sat g).subtype.toAddHom Subtype.val_injective inferInstance

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ν J I S K : Type} [Fintype J] [Fintype S] [Field K] {g : J → Lat ν}
  {P : I → ConeRing K g} {v : S → sat g} {o : ν}

/-- A homogeneous monomial basis over the parameter algebra. -/
structure BlockBasis (P : I → ConeRing K g) (v : S → sat g) : Prop where
  indep : ∀ a : S → Pol K I, (∑ i, MvPolynomial.aeval P (a i) * term K (v i)) = 0 →
    ∀ i, a i = 0
  spans : ∀ f : ConeRing K g, ∃ a : S → Pol K I,
    (∑ i, MvPolynomial.aeval P (a i) * term K (v i)) = f

variable [Fintype ν] [Fintype I]

lemma block_of_representatives (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (hv : Representatives P v) (hg : ∀ j, g j o = 1) (hl : ∀ i, LinearForm o (P i))
    (b : I → J) (hi : Function.Injective (lin (g ∘ b))) :
    BlockBasis P v := by
  let _ := (MvPolynomial.aeval (R:=K) P).toRingHom.toAlgebra
  have hp : ∀ a, algebraMap (Pol K I) (ConeRing K g) a = MvPolynomial.aeval P a :=
    fun _ => rfl
  have hV := polynomial_span hv hg hl hp
  let _ : Module.Finite (Pol K I) (ConeRing K g) := Module.Finite.of_fg_top
    (by rw [← hV]; exact Submodule.fg_span (Set.finite_range _))
  have hin := independent_params P (independent_atoms K g b hi).cardinalMk_le_trdeg hp
  have hu := independent_parameters hv (section_cone p g hin) hp hV
  constructor
  · intro a ha
    exact Fintype.linearIndependent_iff.mp hu a (by simpa only [Algebra.smul_def, hp] using ha)
  intro f
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Pol K I)
    (v:=fun i => term K (v i)) (x:=f)).mp (by rw [hV]; exact Submodule.mem_top)
  exact ⟨a,by simpa only [Algebra.smul_def, hp] using ha⟩

theorem block_basis (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (hz : NoZeros P) (hg : ∀ j, g j o = 1) (hl : ∀ i, LinearForm o (P i))
    (b : I → J) (hi : Function.Injective (lin (g ∘ b))) :
    ∃ (S : Type) (_ : Fintype S) (v : S → sat g), BlockBasis P v := by
  obtain ⟨S,_,v,hv⟩ := representatives hz
  exact ⟨S,‹_›,v,block_of_representatives p hv hg hl b hi⟩
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra Module

variable {ν J I S K : Type} [Fintype J] [Fintype S] [Field K] {g : J → Lat ν}
  {P : I → ConeRing K g} {v : S → sat g} {o : ν}

def blocksLinear (P : I → ConeRing K g) (v : S → sat g) :
    (S → Pol K I) →ₗ[K] ConeRing K g where
  toFun a := ∑ i, MvPolynomial.aeval P (a i) * term K (v i)
  map_add' a b := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' x a := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, smul_sum]

def BlockBasis.equiv (h : BlockBasis P v) : (S → Pol K I) ≃ₗ[K] ConeRing K g :=
  LinearEquiv.ofBijective (blocksLinear P v) ⟨by
    rw [injective_iff_map_eq_zero]
    exact fun f hf => funext (h.indep f hf),h.spans⟩

variable [Fintype I]

def powers {R : Type} [CommMonoid R] (f : I → R) (a : I → ℕ) : R :=
  ∏ i, f i ^ a i

def vector (P : I → ConeRing K g) (v : S → sat g) (u : S × (I → ℕ)) :=
  powers P u.2 * term K (v u.1)

def BlockBasis.basis (h : BlockBasis P v) : Basis (S × (I → ℕ)) K (ConeRing K g) :=
  ((Pi.basis (fun _ : S => MvPolynomial.basisMonomials I K)).map h.equiv).reindex
    ((Equiv.sigmaEquivProd S (I →₀ ℕ)).trans
      (Equiv.prodCongr (Equiv.refl S) Finsupp.equivFunOnFinite))

omit [Fintype I] in
lemma BlockBasis.equiv_apply (h : BlockBasis P v) (a : S → Pol K I) :
    h.equiv a = ∑ j, MvPolynomial.aeval P (a j) * term K (v j) := rfl

omit [Fintype I] in
lemma BlockBasis.equiv_single [DecidableEq S] (h : BlockBasis P v) (i : S) (a : Pol K I) :
    h.equiv (Pi.single i a) = MvPolynomial.aeval P a * term K (v i) := by
  rw [equiv_apply, sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
  exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]

lemma BlockBasis.coe_basis (h : BlockBasis P v) :
    ⇑h.basis = vector P v := by
  classical
  funext u
  obtain ⟨i,a⟩ := u
  simp only [basis, Basis.reindex_apply, Basis.map_apply, Pi.basis_apply,
    MvPolynomial.coe_basisMonomials, equiv_single, MvPolynomial.aeval_monomial, map_one,
    one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ν J I S K : Type} [Fintype J] [Field K] {g : J → Lat ν}
  {P : I → ConeRing K g} {v : S → sat g} {o : ν}

def Hom (o : ν) (d : ℤ) (f : ConeRing K g) : Prop :=
  ∀ k r, SliceAt o k (r*f) = SliceAt o (k-d) r * f

lemma Hom.one (o : ν) : Hom o 0 (1 : ConeRing K g) := by
  intro k r
  rw [mul_one, sub_zero, mul_one]

lemma Hom.mul {d e : ℤ} {f h : ConeRing K g} (hf : Hom o d f) (hh : Hom o e h) :
    Hom o (d+e) (f*h) := by
  intro k r
  rw [← mul_assoc, hh, hf, show k-e-d = k-(d+e) by omega, mul_assoc]

lemma Hom.pow {d : ℤ} {f : ConeRing K g} (hf : Hom o d f) (a : ℕ) :
    Hom o (a*d) (f^a) := by
  induction a with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact Hom.one o
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

lemma Hom.prod (f : I → ConeRing K g) (d : I → ℤ) (s : Finset I)
    (hf : ∀ i, Hom o (d i) (f i)) :
    Hom o (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact Hom.one o
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (hf i).mul ih

lemma Hom.slice {d : ℤ} {f : ConeRing K g} (hf : Hom o d f) (k : ℤ) :
    SliceAt o k f = if d = k then f else 0 := by
  have h := hf k 1
  rw [one_mul, show (1 : ConeRing K g) = single 0 1 from rfl, slice_single, ite_mul,
    show single (0 : sat g) (1:K) = 1 from rfl, one_mul, zero_mul] at h
  exact h.trans (if_congr (by change (0:ℤ) = k-d ↔ d = k; omega) rfl rfl)

lemma Hom.coeff {d : ℤ} {f : ConeRing K g} (hf : Hom o d f) (x : sat g)
    (hx : f.coeff x ≠ 0) : ht o x = d := by
  by_contra h
  have hh := slice_coeff o d f x
  rw [hf.slice, ite_eq_left rfl, ite_eq_right h] at hh
  exact hx hh

variable [Fintype I]

def wt (o : ν) (v : S → sat g) (u : S × (I → ℕ)) : ℤ :=
  (∑ i, (u.2 i : ℤ)) + ht o (v u.1)

lemma vector_hom (hl : ∀ i, LinearForm o (P i)) (v : S → sat g) (u : S × (I → ℕ)) :
    Hom o (wt o v u) (vector P v u) := by
  apply Hom.mul
  · apply Hom.prod
    intro i
    simpa only [mul_one] using (Hom.pow (d:=1) (hl i) (u.2 i))
  exact fun k r => slice_mul_term o k _ r

lemma abs_le_ht (hg : ∀ j, g j o = 1) {D : ℕ} (hd : ∀ j i, |g j i| ≤ D)
    (x : sat g) (i : ν) : |x.val i| ≤ ht o x * (D:ℤ) := by
  obtain ⟨m,a,hm,he⟩ := x.property
  have hi := congrFun he i
  have ho := congrFun he o
  change m • x.val i = lin g a i at hi
  change m • ht o x = lin g a o at ho
  simp only [nsmul_eq_mul, lin_apply, hg, mul_one] at hi ho
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < m by exact_mod_cast hm)
  rw [← mul_assoc, ho, sum_mul, ← Int.abs_natCast m, ← abs_mul, hi]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, Int.abs_natCast]
  exact mul_le_mul_of_nonneg_left (hd j i) (Int.natCast_nonneg _)
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ν J I S K : Type} [Fintype J] [Field K] {g : J → Lat ν}
  {P : ν → ConeRing K g} {v : S → sat g} {o : ν}

def coordinate {M : Type} (K : Type) [Field K] (x : M) :
    AddMonoidAlgebra K M →ₗ[K] K := (Finsupp.lapply x).comp (coeffLinearEquiv K).toLinearMap

lemma coordinate_apply {M : Type} (x : M) (f : AddMonoidAlgebra K M) :
    coordinate K x f = f.coeff x := rfl

lemma card_of_support {M : Type} [Fintype I] (f : I → AddMonoidAlgebra K M)
    (hi : LinearIndependent K f) (s : Set M) [Fintype s]
    (hs : ∀ i x, (f i).coeff x ≠ 0 → x ∈ s) :
    Fintype.card I ≤ Fintype.card s := by
  let h : I → s → K := fun i x => (f i).coeff x.val
  have hh : LinearIndependent K h := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hi
    apply AddMonoidAlgebra.ext
    ext x
    change coordinate K x _ = 0
    rw [map_sum]
    simp only [map_smul, coordinate_apply]
    by_cases hx : x ∈ s
    · simpa only [Finset.sum_apply, h, Pi.smul_apply, Pi.zero_apply] using
        congrFun hc (⟨x,hx⟩ : s)
    apply sum_eq_zero
    intro i _
    rw [not_not.mp (mt (hs i x) hx), smul_zero]
  simpa only [Module.finrank_pi] using hh.fintype_card_le_finrank

def box (g : J → Lat ν) (R : ℕ) : Set (sat g) := {x | ∀ i, |x.val i| ≤ R}

def boxIndex (R : ℕ) (x : box g R) : ν → Fin (2*R+1) :=
  fun i => ⟨(x.val.val i + R).toNat,by have h := abs_le.mp (x.property i); omega⟩

lemma box_injective (R : ℕ) : Function.Injective (boxIndex (g:=g) R) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hx := abs_le.mp (x.property i)
  have hy := abs_le.mp (y.property i)
  have he : (x.val.val i + R).toNat = (y.val.val i + R).toNat :=
    congrArg Fin.val (congrFun h i)
  omega

variable [Fintype ν]

instance boxFinite (g : J → Lat ν) (R : ℕ) : Finite (box g R) :=
  Finite.of_injective _ (box_injective R)

lemma bound_of_weight [Fintype I] (f : I → ConeRing K g)
    (hi : LinearIndependent K f) (hg : ∀ j, g j o = 1) {D : ℕ} (hd : ∀ j i, |g j i| ≤ D)
    (L : ℕ) (hs : ∀ i, ∃ d : ℤ, d ≤ L ∧ Hom o d (f i)) :
    Fintype.card I ≤ (2*(L*D)+1)^(Fintype.card ν) := by
  classical
  let _ := Fintype.ofFinite (box g (L*D))
  apply le_trans (card_of_support f hi (box g (L*D)) ?_)
  · simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (box_injective (g:=g) (L*D))
  intro i x hx j
  obtain ⟨d,hle,hh⟩ := hs i
  apply (abs_le_ht hg hd x j).trans
  rw [hh.coeff x hx, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)

def rankCap (ν : Type) [Fintype ν] (D : ℕ) :=
  (2*(Fintype.card ν+1)*D+1)^(Fintype.card ν)

theorem BlockBasis.card_le [Fintype S] (h : BlockBasis P v) (hl : ∀ i, LinearForm o (P i))
    (hg : ∀ j, g j o = 1) {D : ℕ} (hd : ∀ j i, |g j i| ≤ D) :
    Fintype.card S ≤ rankCap ν D := by
  classical
  let N := univ.sup fun i => (ht o (v i)).toNat
  let n := Fintype.card ν
  let L := (n+1)*(N+1)
  let W := S × (ν → Fin (N+1))
  let ι : W → S × (ν → ℕ) := fun x => (x.1,fun i => (x.2 i).val)
  have hi : Function.Injective ι := by
    rintro ⟨x,y⟩ ⟨a,b⟩ he
    have h1 : x = a := congrArg (fun b : S × (ν → ℕ) => b.1) he
    have h2 : y = b := funext fun i => Fin.ext (congrArg (fun t : S × (ν → ℕ) => t.2 i) he)
    exact Prod.ext h1 h2
  have hb := h.basis.linearIndependent.comp ι hi
  rw [h.coe_basis] at hb
  have hs (u : W) : ∃ d : ℤ, d ≤ L ∧ Hom o d ((vector P v ∘ ι) u) := by
    refine ⟨wt o v (ι u),?_,vector_hom hl v _⟩
    have h1 : (∑ i, ((ι u).2 i : ℤ)) ≤ (n:ℤ) * (↑(N+1) : ℤ) := by
      rw [← nsmul_eq_mul, show n = #(univ : Finset ν) from card_univ.symm, ← sum_const]
      exact sum_le_sum fun i _ => by exact_mod_cast (u.2 i).isLt.le
    have h2 : (ht o (v u.1)).toNat ≤ N := le_sup (f:=fun i => (ht o (v i)).toNat) (mem_univ u.1)
    change (∑ i, ((ι u).2 i : ℤ)) + ht o (v u.1) ≤ (((n+1)*(N+1) : ℕ) : ℤ)
    rw [add_mul, one_mul, Nat.cast_add, Nat.cast_mul]
    exact add_le_add h1 (by omega)
  have he := bound_of_weight _ hb hg hd L hs
  simp only [W, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at he
  apply le_of_mul_le_mul_right _ (show 0 < (N+1)^n by positivity)
  apply he.trans
  rw [rankCap, show Fintype.card ν = n from rfl, ← mul_pow]
  apply Nat.pow_le_pow_left
  dsimp only [L]
  rw [show (2*(n+1)*D+1)*(N+1) = 2*((n+1)*(N+1)*D)+(N+1) by ring]
  omega
end KmsFkm.Toric

end
end
