import Mathlib

/- The forward classification follows Cochrane–Yip–Yoo,
   arXiv:2608.02568v3, Section 5.2, using Hasse Taylor coefficients. -/

namespace GoldbachRestrictedSubgroup

variable {K : Type*} [Field K] [DecidableEq K]

def restrictedSum (A : Finset K) : Finset K :=
  ((A ×ˢ A).filter (fun x : K × K => x.1 ≠ x.2)).image
    (fun x : K × K => x.1 + x.2)

theorem mem_restrictedSum (A : Finset K) (x : K) :
    x ∈ restrictedSum A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a+b = x := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩, ht, he⟩ := Finset.mem_image.mp hx
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact Finset.mem_image.mpr
      ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hn⟩, rfl⟩

private theorem restrictedSum_insert (x : K) (A : Finset K) (hx : x ∉ A) :
    restrictedSum (insert x A) = (A.image (fun a => x+a)) ∪ restrictedSum A := by
  ext z
  rw [mem_restrictedSum, Finset.mem_union, mem_restrictedSum]
  constructor
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · exact Or.inl (Finset.mem_image.mpr ⟨b,hb',rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbx | hb'
      · exact Or.inl (Finset.mem_image.mpr ⟨a,ha',by rw [← hbx,add_comm]⟩)
      · exact Or.inr ⟨a,ha',b,hb',hne,rfl⟩
  · rintro (hz | hz)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨x, Finset.mem_insert_self _ _, a, Finset.mem_insert_of_mem ha,
        fun he => hx (he ▸ ha), rfl⟩
    · obtain ⟨a, ha, b, hb, hne, rfl⟩ := hz
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hne, rfl⟩

private theorem restrictedSum_singleton (a : K) : restrictedSum {a} = ∅ := by
  ext x
  simp [mem_restrictedSum]

private theorem restrictedSum_two (a b : K) (hab : a ≠ b) :
    restrictedSum {a,b} = {a+b} := by
  rw [restrictedSum_insert a _ (by simpa using hab), restrictedSum_singleton]
  simp

private theorem restrictedSum_three (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    restrictedSum {a,b,c} = {a+b,a+c,b+c} := by
  rw [restrictedSum_insert a _ (by simp [hab,hac]), restrictedSum_two b c hbc]
  ext x
  simp

private theorem restrictedSum_four (a b c d : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    restrictedSum {a,b,c,d} = {a+b,a+c,a+d,b+c,b+d,c+d} := by
  rw [restrictedSum_insert a _ (by simp [hab,hac,had]), restrictedSum_three b c d hbc hbd hcd]
  ext x
  simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

theorem restrictedSum_of_card_three (H : Finset K) (hcard : H.card = 3)
    (h2 : (2 : K) ≠ 0) :
    ∃ A : Finset K, H = restrictedSum A := by
  obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := Finset.card_eq_three.mp hcard
  let a := (u+v-w)/2
  let b := (u+w-v)/2
  let c := (v+w-u)/2
  have h₁ : a+b = u := by dsimp [a,b]; field_simp [h2]; ring
  have h₂ : a+c = v := by dsimp [a,c]; field_simp [h2]; ring
  have h₃ : b+c = w := by dsimp [b,c]; field_simp [h2]; ring
  have hab : a ≠ b := by
    intro h
    exact hvw (by rw [← h₂, ← h₃, h])
  have hac : a ≠ c := by
    intro h
    exact huw (by rw [← h₁, ← h₃, h, add_comm])
  have hbc : b ≠ c := by
    intro h
    exact huv (by rw [← h₁, ← h₂, h])
  exact ⟨{a,b,c}, by rw [restrictedSum_three a b c hab hac hbc, h₁, h₂, h₃]⟩

private theorem restrictedSum_of_three_pairs (u v w : K)
    (h2 : (2 : K) ≠ 0) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huv' : u ≠ -v) (huw' : u ≠ -w) (hvw' : v ≠ -w) :
    ∃ A : Finset K, {u,v,w,-w,-v,-u} = restrictedSum A := by
  let a := (u+v+w)/2
  let b := (u-v-w)/2
  let c := (-u+v-w)/2
  let d := (-u-v+w)/2
  have h₁ : a+b = u := by dsimp [a,b]; field_simp [h2]; ring
  have h₂ : a+c = v := by dsimp [a,c]; field_simp [h2]; ring
  have h₃ : a+d = w := by dsimp [a,d]; field_simp [h2]; ring
  have h₄ : b+c = -w := by dsimp [b,c]; field_simp [h2]; ring
  have h₅ : b+d = -v := by dsimp [b,d]; field_simp [h2]; ring
  have h₆ : c+d = -u := by dsimp [c,d]; field_simp [h2]; ring
  have hab : a ≠ b := by
    intro h
    exact hvw' (by rw [← h₂, ← h₄, h])
  have hac : a ≠ c := by
    intro h
    exact huw' (by rw [← h₁, ← h₄, h, add_comm])
  have had : a ≠ d := by
    intro h
    exact huv' (by rw [← h₁, ← h₅, h, add_comm])
  have hbc : b ≠ c := by
    intro h
    exact huv (by rw [← h₁, ← h₂, h])
  have hbd : b ≠ d := by
    intro h
    exact huw (by rw [← h₁, ← h₃, h])
  have hcd : c ≠ d := by
    intro h
    exact hvw (by rw [← h₂, ← h₃, h])
  exact ⟨{a,b,c,d}, by rw [restrictedSum_four a b c d hab hac had hbc hbd hcd,
    h₁,h₂,h₃,h₄,h₅,h₆]⟩

section PrimeField

variable {p : ℕ} [Fact p.Prime] [NeZero p]

private def unitSubgroup (H : Finset (ZMod p))
    (h1 : 1 ∈ H) (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H)
    (hinv : ∀ x ∈ H, x⁻¹ ∈ H) : Subgroup (ZMod p)ˣ where
  carrier := {x | (x : ZMod p) ∈ H}
  one_mem' := h1
  mul_mem' {x y} hx hy := hmul x hx y hy
  inv_mem' {x} hx := by
    change ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ H
    rw [Units.val_inv_eq_inv_val]
    exact hinv x hx

private noncomputable def unitSetEquiv (H : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) :
    {x : (ZMod p)ˣ // (x : ZMod p) ∈ H} ≃ H where
  toFun x := ⟨(x.1 : ZMod p), x.2⟩
  invFun x := ⟨(hunit x.1 x.2).unit, by rw [IsUnit.unit_spec]; exact x.2⟩
  left_inv x := Subtype.ext (Units.ext (IsUnit.unit_spec _))
  right_inv x := Subtype.ext (IsUnit.unit_spec (hunit x.1 x.2))

omit [NeZero p] in
private theorem neg_one_mem_even (H : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (he : 2 ∣ H.card) : (-1 : ZMod p) ∈ H := by
  let U := unitSubgroup H h1 hmul hinv
  have hcard : Nat.card U = H.card := by
    change Nat.card {x : (ZMod p)ˣ // (x : ZMod p) ∈ H} = H.card
    rw [Nat.card_congr (unitSetEquiv H hu), Nat.card_eq_fintype_card, Fintype.card_coe]
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 (hcard ▸ he)
  let y : ZMod p := x.1
  have hsy : y^2 = 1 := by
    have hpow : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
    have hc := congrArg (fun z : U => ((z.1 : (ZMod p)ˣ) : ZMod p)) hpow
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one, y]
      using hc
  have hy : y ≠ 1 := by
    intro hy
    have hh : x = 1 := Subtype.ext (Units.ext hy)
    rw [hh, orderOf_one] at hx
    omega
  have hf : (y-1)*(y+1) = 0 := by linear_combination hsy
  have hye : y = -1 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hy))
  exact hye ▸ x.2

private theorem two_ne_of_large (H : Finset (ZMod p)) (h : 3 ≤ H.card) :
    (2 : ZMod p) ≠ 0 := by
  have hp : H.card ≤ p := by simpa only [ZMod.card] using H.card_le_univ
  intro hz
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  have hh := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem sign_pairs (H : Finset (ZMod p))
    (hzero : (0 : ZMod p) ∉ H) (hneg : ∀ x ∈ H, -x ∈ H)
    (hcard : H.card = 6) :
    ∃ u v w : ZMod p,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ≠ -v ∧ u ≠ -w ∧ v ≠ -w ∧
      H = {u,v,w,-w,-v,-u} := by
  let T := H.filter (fun a => a.val < (-a).val)
  let V := T.image (fun a => -a)
  have h2 := two_ne_of_large H (by omega)
  have hfixed (x : ZMod p) (hx : x ∈ H) : x ≠ -x := by
    intro he
    have hh : 2*x = 0 := by linear_combination he
    exact hzero (((mul_eq_zero.mp hh).resolve_left h2) ▸ hx)
  have hT (x : ZMod p) : x ∈ T ↔ x ∈ H ∧ x.val < (-x).val := Finset.mem_filter
  have hdis : Disjoint T V := by
    refine Finset.disjoint_left.mpr fun x hx hv => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hh := (hT y).mp hy |>.2
    have h' := (hT (-y)).mp hx |>.2
    rw [neg_neg] at h'
    omega
  have hu : H = T ∪ V := by
    ext x
    rw [Finset.mem_union]
    constructor
    · intro hx
      have hv : x.val ≠ (-x).val := fun he => hfixed x hx (ZMod.val_injective p he)
      rcases lt_or_gt_of_ne hv with hh | hh
      · exact Or.inl ((hT x).mpr ⟨hx,hh⟩)
      · exact Or.inr (Finset.mem_image.mpr
          ⟨-x, (hT (-x)).mpr ⟨hneg x hx, by simpa only [neg_neg] using hh⟩, neg_neg x⟩)
    · rintro (ht | hv)
      · exact ((hT x).mp ht).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact hneg y ((hT y).mp hy).1
  have hTc : T.card = 3 := by
    have hh := Finset.card_union_of_disjoint hdis
    rw [← hu, hcard, show V.card = T.card from Finset.card_image_of_injective _ neg_injective] at hh
    omega
  obtain ⟨u,v,w,huv,huw,hvw,h⟩ := Finset.card_eq_three.mp hTc
  have hne (a b : ZMod p) (ha : a ∈ T) (hb : b ∈ T) : a ≠ -b := by
    intro hab
    exact Finset.disjoint_left.mp hdis ha (Finset.mem_image.mpr ⟨b,hb,hab.symm⟩)
  refine ⟨u,v,w,huv,huw,hvw,hne u v (by simp [h]) (by simp [h]),
    hne u w (by simp [h]) (by simp [h]), hne v w (by simp [h]) (by simp [h]), ?_⟩
  rw [hu, show V = T.image (fun a => -a) from rfl, h]
  ext x
  simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The constructive direction of the restricted-sumset classification. -/
theorem exists_of_card (H : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hcard : H.card = 1 ∨ H.card = 3 ∨ H.card = 6) :
    ∃ A : Finset (ZMod p), H = restrictedSum A := by
  rcases hcard with h | h | h
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have hx1 : x = 1 := by simpa [hx, eq_comm] using h1
    subst x
    refine ⟨{0,1}, ?_⟩
    rw [hx, restrictedSum_two 0 1 zero_ne_one, zero_add]
  · exact restrictedSum_of_card_three H h (two_ne_of_large H (by omega))
  · have hneg1 := neg_one_mem_even H hu h1 hmul hinv (h ▸ (by decide : 2 ∣ 6))
    have hneg (x : ZMod p) (hx : x ∈ H) : -x ∈ H := by
      simpa using hmul (-1) hneg1 x hx
    have hzero : (0 : ZMod p) ∉ H := fun hz => (hu 0 hz).ne_zero rfl
    obtain ⟨u,v,w,huv,huw,hvw,huv',huw',hvw',hh⟩ := sign_pairs H hzero hneg h
    rw [hh]
    exact restrictedSum_of_three_pairs u v w (two_ne_of_large H (by omega)) huv huw hvw huv' huw' hvw'

end PrimeField

section AuxiliaryPolynomial

open Polynomial

private noncomputable def w (A : Finset K) (a : K) : K :=
  Lagrange.nodalWeight A id a

private theorem weighted_coeff (A : Finset K) (R : K[X]) (hR : R.degree < A.card) :
    (∑ a ∈ A, w A a * R.eval a) = R.coeff (A.card-1) := by
  rw [Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn hR]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w, Lagrange.nodalWeight, id_eq, Finset.prod_inv_distrib, div_eq_mul_inv]
  exact mul_comm _ _

private noncomputable def mixed (A : Finset K) (L k : ℕ) : K[X] :=
  ∑ a ∈ A, C (w A a) * ((X + C a)^L * (X - C a)^k)

private theorem mixed_taylor_coeff (A : Finset K) (L k j : ℕ) (b : K) :
    (taylor b (mixed A L k)).coeff j =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
        (L.choose ij.1 : K) * (k.choose ij.2 : K) *
          (∑ a ∈ A, w A a * (a+b)^(L-ij.1) * (b-a)^(k-ij.2)) := by
  have hp (a : K) : taylor b (X + C a) = X + C (a+b) := by
    rw [map_add, taylor_X, taylor_C, map_add]
    ring
  have hm (a : K) : taylor b (X - C a) = X + C (b-a) := by
    rw [map_sub, taylor_X, taylor_C, map_sub]
    ring
  simp only [mixed, map_sum, finsetSum_coeff, taylor_mul, taylor_pow, taylor_C, coeff_C_mul,
    hp, hm]
  simp only [coeff_mul, coeff_X_add_C_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Degree reduction for the two-factor interpolation polynomial. -/
private theorem mixed_natDegree_le (A : Finset K) (L k : ℕ) :
    (mixed A L k).natDegree ≤ L+k-(A.card-1) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← taylor_zero (mixed A L k), mixed_taylor_coeff]
  refine Finset.sum_eq_zero fun ij hij => ?_
  by_cases hL : ij.1 ≤ L
  · by_cases hk : ij.2 ≤ k
    · have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      let e := L-ij.1 + (k-ij.2)
      have he : e < A.card-1 := by dsimp [e]; omega
      have hp : (X^e : K[X]).degree < A.card := by
        rw [degree_pow, degree_X]
        simpa using (show e < A.card by omega)
      have hw := weighted_coeff A (X^e) hp
      simp only [eval_pow, eval_X, coeff_X_pow, show A.card-1 ≠ e by omega,
        ↓reduceIte] at hw
      have hsum : (∑ a ∈ A, w A a * (a+0)^(L-ij.1) * (0-a)^(k-ij.2)) =
          (-1 : K)^(k-ij.2) * (∑ a ∈ A, w A a * a^e) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [add_zero, zero_sub, neg_eq_neg_one_mul, mul_pow, show e = _ from rfl, pow_add]
        ring
      rw [hsum, hw, mul_zero, mul_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < ij.2)]
  · simp [Nat.choose_eq_zero_of_lt (by omega : L < ij.1)]

private theorem weighted_mixed_eval (A : Finset K) (hA : A.Nonempty) (b : K)
    (r s : ℕ) (hrs : r+s ≤ A.card-1) :
    (∑ a ∈ A, w A a * (a+b)^r * (b-a)^s) =
      if r+s = A.card-1 then (-1 : K)^s else 0 := by
  let P : K[X] := (X+C b)^r * (X-C b)^s
  have hP : P.Monic := ((monic_X_add_C b).pow r).mul ((monic_X_sub_C b).pow s)
  have hd : P.natDegree = r+s := by
    dsimp only [P]
    rw [((monic_X_add_C b).pow r).natDegree_mul ((monic_X_sub_C b).pow s)]
    simp [natDegree_pow]
  let R : K[X] := C ((-1 : K)^s) * P
  have hR : R.degree < A.card := by
    have hp := hA.card_pos
    have hh := (natDegree_C_mul_le ((-1 : K)^s) P).trans_eq hd
    change R.natDegree ≤ r+s at hh
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show R.natDegree < A.card by omega))
  have hw := weighted_coeff A R hR
  have hsum : (∑ a ∈ A, w A a * (a+b)^r * (b-a)^s) = ∑ a ∈ A, w A a * R.eval a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [R, P, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C]
    rw [show b-a = (-1)*(a-b) by ring, mul_pow]
    ring
  rw [hsum, hw, show R = C ((-1 : K)^s) * P from rfl, coeff_C_mul]
  split_ifs with he
  · rw [← he, ← hd, coeff_natDegree, hP.leadingCoeff, mul_one]
  · have hc : P.coeff (A.card-1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc, mul_zero]

private noncomputable def mixedResidual (A : Finset K) (d m k : ℕ) : K[X] :=
  mixed A (d+m) k - C (if m+k = A.card-1 then (-1 : K)^k else 0)

private theorem mixedResidual_coeff_at_node (A : Finset K) (hA : A.Nonempty)
    (d m k : ℕ) (hcard : m+k ≤ A.card-1)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)^d = 1)
    (b : K) (hb : b ∈ A) (j : ℕ) (hj : j ≤ m) (hjk : j < k) :
    (taylor b (mixedResidual A d m k)).coeff j = 0 := by
  have hopt (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal j) :
      (∑ a ∈ A, w A a * (a+b)^(d+m-ij.1) * (b-a)^(k-ij.2)) =
        if m-ij.1+(k-ij.2) = A.card-1 then (-1 : K)^(k-ij.2) else 0 := by
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← weighted_mixed_eval A hA b (m-ij.1) (k-ij.2) (by omega)]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : a = b
    · subst a
      rw [sub_self, zero_pow (by omega : k-ij.2 ≠ 0), mul_zero, mul_zero]
    · rw [show d+m-ij.1 = d+(m-ij.1) by omega, pow_add, hroot a ha b hb h, one_mul]
  rw [mixedResidual, map_sub, coeff_sub, taylor_C, mixed_taylor_coeff, coeff_C]
  by_cases h0 : j = 0
  · subst j
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, ite_true]
    have he := hopt (0,0) (by simp)
    simp only [Nat.sub_zero] at he
    rw [he, sub_self]
  · have hz : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
        ((d+m).choose ij.1 : K) * (k.choose ij.2 : K) *
          (∑ a ∈ A, w A a * (a+b)^(d+m-ij.1) * (b-a)^(k-ij.2))) = 0 := by
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hopt ij hij]
      simp [show m-ij.1+(k-ij.2) ≠ A.card-1 by omega]
    rw [hz]
    simp [h0]

/-- The diagonal factor removes the exceptional pairs from all Taylor
    coefficients of order at most (m). If their total multiplicity exceeds
    the degree, the mixed interpolation polynomial is constant. -/
private theorem mixed_eq_constant (A : Finset K) (hA : A.Nonempty)
    (d m k : ℕ) (hmk : m < k) (hcard : m+k ≤ A.card-1)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)^d = 1)
    (hdeg : d+m+k-(A.card-1) < A.card*(m+1)) :
    mixed A (d+m) k = C (if m+k = A.card-1 then (-1 : K)^k else 0) := by
  let Ψ := mixedResidual A d m k
  have hdvd (b : K) (hb : b ∈ A) : (X-C b)^(m+1) ∣ Ψ := by
    have hX : X^(m+1) ∣ taylor b Ψ := X_pow_dvd_iff.mpr
      (fun j hj => mixedResidual_coeff_at_node A hA d m k hcard hroot b hb j
        (by omega) (by omega))
    obtain ⟨Q,hQ⟩ := hX
    refine ⟨Q.comp (X-C b), ?_⟩
    have hh := congrArg (fun T : K[X] => T.comp (X-C b)) hQ
    simpa only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel,
      comp_X, mul_comp, pow_comp] using hh
  have hp : (∏ b ∈ A, (X-C b)^(m+1)) ∣ Ψ := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
    · exact hdvd
  have hP : (∏ b ∈ A, (X-C b)^(m+1)).natDegree = A.card*(m+1) := by
    rw [natDegree_prod_of_monic (h := fun b _ => (monic_X_sub_C b).pow _)]
    simp [natDegree_pow]
  have hΨ : Ψ = 0 := by
    by_contra hn
    have hge := natDegree_le_of_dvd hp hn
    rw [hP] at hge
    have hle : Ψ.natDegree ≤ d+m+k-(A.card-1) := by
      exact ((natDegree_sub_le_of_le (mixed_natDegree_le A (d+m) k)
        (show (C (if m+k = A.card-1 then (-1 : K)^k else 0)).natDegree ≤
          d+m+k-(A.card-1) by simp))).trans (max_self _).le
    omega
  exact sub_eq_zero.mp hΨ

private theorem mixed_diag_not_root (A : Finset K) (hA : A.Nonempty)
    (d t : ℕ) (hd : 0 < d) (ht : 0 < t) (hcard : 2*t ≤ A.card)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)^d = 1)
    (c : K) (hc : mixed A (d+(t-1)) t = C c)
    (hbin : ((d+(t-1)).choose t : K) ≠ 0) (b : K) (hb : b ∈ A) :
    (b+b)^d ≠ 1 := by
  intro hbdiag
  let D := d+(t-1)
  let μ := ∑ a ∈ A, w A a * (a+b)^(d-1) * (b-a)^t
  have hAll (a : K) (ha : a ∈ A) : (a+b)^d = 1 := by
    by_cases h : a = b
    · simpa [h] using hbdiag
    · exact hroot a ha b hb h
  have hne (a : K) (ha : a ∈ A) : a+b ≠ 0 := by
    intro h
    have hh := hAll a ha
    rw [h, zero_pow hd.ne'] at hh
    exact zero_ne_one hh
  have hT : (taylor b (mixed A D t)).coeff t = 0 := by
    rw [hc, taylor_C, coeff_C]
    simp [ht.ne']
  rw [mixed_taylor_coeff] at hT
  have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t,
      (D.choose ij.1 : K) * (t.choose ij.2 : K) *
        (∑ a ∈ A, w A a * (a+b)^(D-ij.1) * (b-a)^(t-ij.2))) =
      (D.choose t : K) * μ := by
    rw [Finset.sum_eq_single (t,0)]
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
      rw [show D-t = d-1 by dsimp [D]; omega]
    · intro ij hij hne'
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hi : ij.1 ≤ t-1 := by
        rcases ij with ⟨i,l⟩
        change i+l = t at hsum
        by_contra! h
        obtain rfl : i = t := by omega
        obtain rfl : l = 0 := by omega
        exact hne' rfl
      have hdeg : t-1-ij.1+(t-ij.2) < A.card-1 := by omega
      have hinner : (∑ a ∈ A, w A a * (a+b)^(D-ij.1) * (b-a)^(t-ij.2)) = 0 := by
        have hh := weighted_mixed_eval A hA b (t-1-ij.1) (t-ij.2) hdeg.le
        rw [ite_eq_right hdeg.ne] at hh
        rw [← hh]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [show D-ij.1 = d+(t-1-ij.1) by dsimp [D]; omega,
          pow_add, hAll a ha, one_mul]
      rw [hinner, mul_zero]
    · intro h
      exact False.elim (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)))
  rw [hsum] at hT
  have hμ : μ = 0 := (mul_eq_zero.mp hT).resolve_left hbin
  let R : K[X] := (C b-X)^t
  have hdeg : R.degree < A.card := by
    have hp : (C b-X : K[X]).degree = 1 := by
      rw [show C b-X = -(X-C b) by ring, degree_neg, degree_X_sub_C]
    dsimp only [R]
    rw [degree_pow, hp, nsmul_one]
    exact_mod_cast (show t < A.card by omega)
  have hnode (a : K) (ha : a ∈ A) : -b ≠ id a := by
    intro h
    change -b = a at h
    exact hne a ha (by rw [← h, neg_add_cancel])
  have hbary := Lagrange.eval_interpolate_not_at_node (s := A) (v := id) (x := -b)
    (r := fun a => R.eval a) hnode
  have hi := Lagrange.eq_interpolate (v := id) Function.injective_id.injOn hdeg
  change R = Lagrange.interpolate A id (fun a => R.eval a) at hi
  rw [← hi] at hbary
  have hsum' : (∑ a ∈ A, Lagrange.nodalWeight A id a * (-b-id a)⁻¹ * R.eval a) = -μ := by
    dsimp only [μ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpow : (a+b)^(d-1) = (a+b)⁻¹ := by
      apply mul_right_cancel₀ (hne a ha)
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), hAll a ha,
        inv_mul_cancel₀ (hne a ha)]
    simp only [R, eval_pow, eval_sub, eval_C, eval_X, id_eq,
      show -b-a = -(a+b) by ring, inv_neg, hpow, w]
    ring
  rw [hsum', hμ, neg_zero, mul_zero] at hbary
  simp only [R, eval_pow, eval_sub, eval_C, eval_X, sub_neg_eq_add] at hbary
  exact pow_ne_zero t (hne b hb) hbary

private noncomputable def reciprocalWeighted (A : Finset K) (b : K) (R : K[X])
    (i : ℕ) : K :=
  ∑ a ∈ A, (w A a * R.eval a) * ((a+b)⁻¹)^i

/-- Barycentric interpolation at (-b), through Taylor order two.
    These identities also account for the signs of the three reciprocal sums. -/
private theorem weighted_recip_jets (A : Finset K) (b : K) (R : K[X])
    (hdeg : R.degree < A.card) (hn : ∀ a ∈ A, a+b ≠ 0) :
    let F := taylor (-b) (Lagrange.nodal A id)
    let T := taylor (-b) R
    let M := reciprocalWeighted A b R
    T.coeff 0 = -(F.coeff 0 * M 1) ∧
    T.coeff 1 = -(F.coeff 1 * M 1) - F.coeff 0 * M 2 ∧
    T.coeff 2 = -(F.coeff 2 * M 1) - F.coeff 1 * M 2 - F.coeff 0 * M 3 := by
  let F := taylor (-b) (Lagrange.nodal A id)
  let T := taylor (-b) R
  let M := reciprocalWeighted A b R
  let E (a : K) := taylor (-b) (Lagrange.nodal (A.erase a) id)
  have hR : R = ∑ a ∈ A, C (w A a * R.eval a) * Lagrange.nodal (A.erase a) id := by
    calc
      R = Lagrange.interpolate A id (fun a => R.eval (id a)) :=
        Lagrange.eq_interpolate Function.injective_id.injOn hdeg
      _ = _ := by
        rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Lagrange.nodal_erase_eq_nodal_div ha, map_mul, w, id_eq]
        ring
  have ht (j : ℕ) : T.coeff j = ∑ a ∈ A, (w A a * R.eval a) * (E a).coeff j := by
    have hh := congrArg (fun P : K[X] => (taylor (-b) P).coeff j) hR
    simpa only [T, E, map_sum, taylor_mul, taylor_C, finsetSum_coeff, coeff_C_mul] using hh
  have hF (a : K) (ha : a ∈ A) : F = (X-C (a+b)) * E a := by
    dsimp only [F, E]
    rw [Lagrange.nodal_eq_mul_nodal_erase (v := id) ha, taylor_mul, map_sub,
      taylor_X, taylor_C, id_eq, map_neg, map_add]
    ring
  have hjet (a : K) (ha : a ∈ A) :
      let v := (a+b)⁻¹
      (E a).coeff 0 = -F.coeff 0*v ∧
      (E a).coeff 1 = -F.coeff 1*v-F.coeff 0*v^2 ∧
      (E a).coeff 2 = -F.coeff 2*v-F.coeff 1*v^2-F.coeff 0*v^3 := by
    dsimp
    have hh (j : ℕ) : F.coeff (j+1) = (E a).coeff j - (a+b)*(E a).coeff (j+1) := by
      rw [hF a ha, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have he : F.coeff 0 = -((a+b)*(E a).coeff 0) := by
      rw [hF a ha, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
    have h₁ := hh 0
    have h₂ := hh 1
    have hu := hn a ha
    constructor
    · field_simp [hu]
      linear_combination he
    constructor
    · field_simp [hu]
      linear_combination (a+b)*h₁ + he
    · field_simp [hu]
      linear_combination (a+b)^2*h₂ + (a+b)*h₁ + he
  change T.coeff 0 = -(F.coeff 0 * M 1) ∧
    T.coeff 1 = -(F.coeff 1 * M 1) - F.coeff 0 * M 2 ∧
    T.coeff 2 = -(F.coeff 2 * M 1) - F.coeff 1 * M 2 - F.coeff 0 * M 3
  constructor
  · rw [ht]
    simp only [M, reciprocalWeighted, Finset.mul_sum, ← Finset.sum_neg_distrib, pow_one]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hjet a ha).1]
    ring
  constructor
  · rw [ht]
    simp only [M, reciprocalWeighted, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, pow_one]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hjet a ha).2.1]
    ring
  · rw [ht]
    simp only [M, reciprocalWeighted, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, pow_one]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hjet a ha).2.2]
    ring

/-- The Taylor projection separates the single diagonal contribution from
    the reciprocal terms. Multiplying by ((b+b)^r) clears the correction
    denominator without imposing (rleq t-1). -/
private theorem mixed_shift_projection (A : Finset K) (hA : A.Nonempty)
    (d t r : ℕ) (ht : 0 < t) (hr : r ≤ t) (hd : r < d)
    (hcard : 2*t ≤ A.card)
    (b : K) (hb : b ∈ A) (hn : ∀ a ∈ A, a+b ≠ 0)
    (hroot : ∀ a ∈ A, a ≠ b → (a+b)^d = 1) :
    let D := d+(t-1)
    let u := b+b
    u^r * (taylor b (mixed A D t)).coeff (t+r) =
      (D.choose r : K) * (w A b * (u^d-1)) * u^(t-1) +
      u^r * (∑ s ∈ Finset.range (r+1),
        (D.choose (t+s) : K) * (t.choose (r-s) : K) *
          reciprocalWeighted A b ((C b-X)^(t-(r-s))) (s+1)) := by
  let D := d+(t-1)
  let u := b+b
  let J := Finset.HasAntidiagonal.antidiagonal (t+r)
  let L (ij : ℕ × ℕ) := (D.choose ij.1 : K) * (t.choose ij.2 : K)
  let W (i l : ℕ) := ∑ a ∈ A, w A a * (a+b)^(D-i) * (b-a)^(t-l)
  let B (i l : ℕ) := ∑ a ∈ A,
    w A a * ((a+b)^(D-i) * ((a+b)⁻¹)^d) * (b-a)^(t-l)
  let M (ij : ℕ × ℕ) := reciprocalWeighted A b ((C b-X)^(t-ij.2)) (ij.1-(t-1))
  let C₀ := (D.choose r : K) * (w A b * (u^d-1)) * u^(t-1)
  have hD : t+r ≤ D := by dsimp [D]; omega
  have hdelta : u^r * (w A b * u^(D-r) * (1-((u⁻¹)^d))) =
      w A b * (u^d-1) * u^(t-1) := by
    calc
      _ = w A b * u^D * (1-((u⁻¹)^d)) := by
        have he : u^D = u^r * u^(D-r) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ D)]
        rw [he]
        ring
      _ = w A b * (u^d * (1-((u⁻¹)^d))) * u^(t-1) := by
        dsimp only [D]
        rw [pow_add]
        ring
      _ = _ := by
        rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero d (hn b hb))]
  have hscale (ij : ℕ × ℕ) (hij : ij ∈ J) :
      u^r * (L ij * W ij.1 ij.2) =
        u^r * (L ij * B ij.1 ij.2) + if ij = (r,t) then C₀ else 0 := by
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hlt : ij.2 ≤ t
    swap
    · have hz : L ij = 0 := by simp [L, Nat.choose_eq_zero_of_lt (by omega : t < ij.2)]
      have hp : ij ≠ (r,t) := fun he => hlt ((congrArg Prod.snd he).le)
      simp [hz,hp]
    have hb' : W ij.1 ij.2 =
        B ij.1 ij.2 + (if ij.2 = t then w A b * u^(D-ij.1) * (1-(u⁻¹)^d) else 0) := by
      have hz : W ij.1 ij.2 - B ij.1 ij.2 =
          if ij.2 = t then w A b * u^(D-ij.1) * (1-(u⁻¹)^d) else 0 := by
        dsimp only [W, B]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
        · rw [sub_self]
          by_cases hl : ij.2 = t
          · rw [hl, Nat.sub_self, pow_zero, mul_one, mul_one]
            simp only [u, ↓reduceIte]
            ring
          · simp [hl, zero_pow (by omega : t-ij.2 ≠ 0)]
        · intro a ha hne
          rw [inv_pow, hroot a ha hne, inv_one, mul_one, sub_self]
        · exact fun h => False.elim (h hb)
      linear_combination hz
    by_cases he : ij.2 = t
    · have hij' : ij = (r,t) := Prod.ext (by omega) he
      subst ij
      rw [hb']
      simp only [L, Nat.choose_self, Nat.cast_one, mul_one, ↓reduceIte, C₀]
      linear_combination (D.choose r : K) * hdelta
    · have hp : ij ≠ (r,t) := fun h => he (congrArg Prod.snd h)
      rw [hb']
      simp [he,hp]
  have hB (ij : ℕ × ℕ) (hij : ij ∈ J) :
      B ij.1 ij.2 = if ij.1 ≤ t-1 then 0 else M ij := by
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 ≤ t-1
    · rw [ite_eq_left hi]
      have hp : t-1-ij.1+(t-ij.2) < A.card-1 := by omega
      have hz := weighted_mixed_eval A hA b (t-1-ij.1) (t-ij.2) hp.le
      rw [ite_eq_right hp.ne] at hz
      rw [← hz]
      refine Finset.sum_congr rfl fun a ha => ?_
      have he : D-ij.1 = d+(t-1-ij.1) := by dsimp [D]; omega
      rw [he, pow_add, inv_pow]
      have hu := mul_inv_cancel₀ (pow_ne_zero d (hn a ha))
      calc
        _ = w A a * ((a+b)^(t-1-ij.1) * ((a+b)^d * ((a+b)^d)⁻¹)) *
            (b-a)^(t-ij.2) := by ring
        _ = _ := by rw [hu, mul_one]
    · rw [ite_eq_right hi]
      refine Finset.sum_congr rfl fun a ha => ?_
      let s := ij.1-(t-1)
      have hs : s ≤ d := by dsimp [D, s] at *; omega
      have he : D-ij.1 = d-s := by dsimp [D, s]; omega
      have hIs : ((a+b)⁻¹)^d = ((a+b)⁻¹)^(d-s) * ((a+b)⁻¹)^s := by
        rw [← pow_add, Nat.sub_add_cancel hs]
      rw [he, hIs, ← mul_assoc _ (((a+b)⁻¹)^(d-s)), inv_pow,
        mul_inv_cancel₀ (pow_ne_zero (d-s) (hn a ha)), one_mul]
      simp only [eval_pow, eval_sub, eval_C, eval_X]
      ring
  have hReindex :
      (∑ ij ∈ J with ¬ij.1 ≤ t-1, L ij * M ij) =
        ∑ s ∈ Finset.range (r+1), (D.choose (t+s) : K) * (t.choose (r-s) : K) *
          reciprocalWeighted A b ((C b-X)^(t-(r-s))) (s+1) := by
    refine Finset.sum_bij (fun ij _ => ij.1-t) ?_ ?_ ?_ ?_
    · intro ij hij
      obtain ⟨hh,hhi⟩ := Finset.mem_filter.mp hij
      have hh' := Finset.HasAntidiagonal.mem_antidiagonal.mp hh
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj he
      obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
      have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hi'
      have hb₁ := Finset.HasAntidiagonal.mem_antidiagonal.mp hj'
      exact Prod.ext (by omega) (by omega)
    · intro s hs
      have hs' := Finset.mem_range.mp hs
      refine ⟨(t+s,r-s),Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩, by dsimp; omega⟩
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      dsimp
      omega
    · intro ij hij
      obtain ⟨hj,hi⟩ := Finset.mem_filter.mp hij
      have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
      have h₁ : t+(ij.1-t) = ij.1 := by omega
      have h₂ : r-(ij.1-t) = ij.2 := by omega
      have h₃ : ij.1-(t-1) = ij.1-t+1 := by omega
      simp only [L, M, h₁, h₂, h₃]
  change u^r * (taylor b (mixed A D t)).coeff (t+r) = C₀ + _
  rw [mixed_taylor_coeff]
  change u^r * (∑ ij ∈ J, L ij * W ij.1 ij.2) = _
  rw [Finset.mul_sum]
  calc
    _ = ∑ ij ∈ J, (u^r * (L ij * B ij.1 ij.2) + if ij = (r,t) then C₀ else 0) :=
      Finset.sum_congr rfl hscale
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hJ : (r,t) ∈ J := Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm r t)
      rw [Finset.sum_ite_eq', ite_eq_left hJ, add_comm C₀]
      congr 1
      congr 1
      rw [← hReindex, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [hB ij hij]
      by_cases hh : ij.1 ≤ t-1 <;> simp [hh]

omit [DecidableEq K] in
private theorem taylor_reverse_linear_pow (b : K) (j i : ℕ) (hij : i ≤ j) :
    (taylor (-b) ((C b-X)^j)).coeff i =
      (-1 : K)^i * (j.choose i : K) * (b+b)^(j-i) := by
  let u := b+b
  have hT : taylor (-b) (C b-X) = -(X+C (-u)) := by
    rw [map_sub, taylor_C, taylor_X]
    simp only [u, map_neg, map_add]
    ring
  have hpow : (-(X+C (-u)))^j = C ((-1 : K)^j)*(X+C (-u))^j := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : K[X]) = C (-1 : K) by simp, ← map_pow]
  rw [taylor_pow, hT, hpow, coeff_C_mul, coeff_X_add_C_pow, neg_eq_neg_one_mul u, mul_pow]
  have hs : (-1 : K)^j * (-1 : K)^(j-i) = (-1)^i := by
    rw [← pow_add, show j+(j-i) = i+2*(j-i) by omega, pow_add, pow_mul]
    simp
  change (-1 : K)^j * ((-1 : K)^(j-i) * u^(j-i) * (j.choose i : K)) = _
  linear_combination u^(j-i)*(j.choose i : K)*hs

private theorem restricted_first_local (A : Finset K) (hA : A.Nonempty)
    (d t : ℕ) (hd : 1 < d) (ht : 0 < t) (hcard : 2*t ≤ A.card)
    (c : K) (hc : mixed A (d+(t-1)) t = C c)
    (hbin : ((d+(t-1)).choose (t+1) : K) ≠ 0)
    (b : K) (hb : b ∈ A) (hn : ∀ a ∈ A, a+b ≠ 0)
    (hroot : ∀ a ∈ A, a ≠ b → (a+b)^d = 1) :
    let F := Lagrange.nodal A id
    (b+b) * F.derivative.eval (-b) + (2*(t : K)+1)*F.eval (-b) = 0 := by
  let D := d+(t-1)
  let u := b+b
  let F := taylor (-b) (Lagrange.nodal A id)
  let c₀ := w A b * (u^d-1) * u^(t-1)
  let B := (D.choose t : K)
  let B₁ := (D.choose (t+1) : K)
  let M (j i : ℕ) := reciprocalWeighted A b ((C b-X)^j) i
  have hP0 : c₀ + B * M t 1 = 0 := by
    have h := mixed_shift_projection A hA d t 0 ht (by omega) (by omega) hcard b hb hn hroot
    change u^0 * (taylor b (mixed A D t)).coeff (t+0) = _ at h
    rw [hc, taylor_C, coeff_C, Nat.add_zero] at h
    simpa [ht.ne', c₀, B, M] using h.symm
  have hP1 : (D : K)*c₀ + u*((t : K)*B*M (t-1) 1+B₁*M t 2) = 0 := by
    have h := mixed_shift_projection A hA d t 1 ht (by omega) hd hcard b hb hn hroot
    change u^1 * (taylor b (mixed A D t)).coeff (t+1) = _ at h
    rw [hc, taylor_C, coeff_C] at h
    simp only [show t+1 ≠ 0 by omega, ↓reduceIte, pow_one, mul_zero, Nat.choose_one_right,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.add_zero,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    change 0 = (D : K) * (w A b * (u^d-1)) * u^(t-1) +
      u*(B*(t : K)*M (t-1) 1+B₁*M t 2) at h
    linear_combination -h
  have hj (j : ℕ) (hjA : j < A.card) :=
    weighted_recip_jets A b ((C b-X)^j) (by
      have hh : (C b - X : K[X]).degree = 1 := by
        rw [show C b-X = -(X-C b) by ring, degree_neg, degree_X_sub_C]
      rw [degree_pow, hh, nsmul_one]
      exact_mod_cast hjA) hn
  have hM0 : F.coeff 0 * M t 1 = -(u*u^(t-1)) := by
    have h := (hj t (by omega)).1
    rw [taylor_reverse_linear_pow b t 0 (Nat.zero_le _)] at h
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
    change u^t = -(F.coeff 0*M t 1) at h
    have he : u^t = u*u^(t-1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ t by omega)]
    rw [he] at h
    linear_combination h
  have hM01 : F.coeff 0 * M (t-1) 1 = -(u^(t-1)) := by
    have h := (hj (t-1) (by omega)).1
    rw [taylor_reverse_linear_pow b (t-1) 0 (Nat.zero_le _)] at h
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
    change u^(t-1) = -(F.coeff 0*M (t-1) 1) at h
    linear_combination h
  have hM1 : F.coeff 0 * M t 2 = (t : K)*u^(t-1)-F.coeff 1*M t 1 := by
    have h := (hj t (by omega)).2.1
    rw [taylor_reverse_linear_pow b t 1 (by omega)] at h
    simp only [pow_one, Nat.choose_one_right, neg_one_mul] at h
    change -(t : K)*u^(t-1) = -(F.coeff 1*M t 1)-F.coeff 0*M t 2 at h
    linear_combination h
  have hstep : ((D : K)-(t : K))*B = ((t : K)+1)*B₁ := by
    have h := congrArg (fun a : ℕ => (a : K)) (Nat.choose_succ_right_eq D t)
    push_cast [Nat.cast_sub (show t ≤ D by dsimp [D]; omega)] at h
    linear_combination -h
  have hu : u ≠ 0 := hn b hb
  have hr : u * F.coeff 1 + (2*(t : K)+1)*F.coeff 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hbin hu) (pow_ne_zero (t-1) hu))
    linear_combination F.coeff 0^2*hP1 - (D : K)*F.coeff 0^2*hP0 +
      (D : K)*B*F.coeff 0*hM0 - u*(t : K)*B*F.coeff 0*hM01 -
      u*B₁*F.coeff 0*hM1 + u*B₁*F.coeff 1*hM0 -
      u*u^(t-1)*F.coeff 0*hstep
  simpa only [F, u, taylor_coeff_one, taylor_coeff_zero] using hr

omit [DecidableEq K] in
private theorem coeff_comp_neg_X (P : K[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : K)^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    have hh : (-X : K[X])^n = C ((-1 : K)^n)*X^n := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : K[X]) = C (-1 : K) by simp, ← map_pow]
    rw [monomial_comp, hh, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst j
      simp [mul_comm]
    · simp [h]

omit [DecidableEq K] in
/-- Equality at every node, together with the degree bound, makes the
    reflected first-derivative equation a condition on each coefficient. -/
private theorem restricted_reflected_coeff (A : Finset K) (hA : A.Nonempty) (t : ℕ)
    (hrel : ∀ b ∈ A,
      (b+b) * (Lagrange.nodal A id).derivative.eval (-b) +
        (2*(t : K)+1)*(Lagrange.nodal A id).eval (-b) = 0) (j : ℕ) :
    let F := Lagrange.nodal A id
    let μ (i : ℕ) := (-1 : K)^i * (2*(t : K)+1-2*(i : K))
    (μ j-μ A.card)*F.coeff j = 0 := by
  let F := Lagrange.nodal A id
  let μ (i : ℕ) := (-1 : K)^i * (2*(t : K)+1-2*(i : K))
  let R := C 2 * (X * F.derivative.comp (-X)) + C (2*(t : K)+1)*F.comp (-X)
  have hFc : F.natDegree = A.card := Lagrange.natDegree_nodal
  have hR (i : ℕ) : R.coeff i = μ i * F.coeff i := by
    change (C 2 *(X * F.derivative.comp (-X)) + C (2*(t : K)+1)*F.comp (-X)).coeff i = _
    simp only [coeff_add, coeff_C_mul, coeff_comp_neg_X]
    cases i with
    | zero => simp [μ]
    | succ i =>
      rw [coeff_X_mul, coeff_comp_neg_X, coeff_derivative]
      simp only [μ, pow_succ (-1 : K) i, Nat.cast_succ]
      ring
  let Q := R-C (μ A.card)*F
  have hdeg : Q.natDegree < A.card := by
    have hpos := hA.card_pos
    have h : Q.natDegree ≤ A.card-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      change (R-C (μ A.card)*F).coeff i = 0
      rw [coeff_sub, coeff_C_mul, hR]
      by_cases he : i = A.card
      · simp [he]
      · have hF : F.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hF, mul_zero, mul_zero, sub_self]
    omega
  have hz : Q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (s := A) (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)) (by
      intro b hb
      have hf : F.eval b = 0 := Lagrange.eval_nodal_at_node (v := id) hb
      have hh := hrel b hb
      change (b+b)*F.derivative.eval (-b)+(2*(t : K)+1)*F.eval (-b)=0 at hh
      simp only [Q, R, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_comp, eval_neg,
        hf, mul_zero, sub_zero]
      linear_combination hh)
  have hh := congrArg (fun P : K[X] => P.coeff j) hz
  change (R-C (μ A.card)*F).coeff j = _ at hh
  rw [coeff_sub, coeff_C_mul, hR, coeff_zero] at hh
  exact (sub_mul ..).trans hh

private theorem mixed_equal_at_node (A : Finset K) (hA : A.Nonempty)
    (d m : ℕ) (hm : 0 < m) (hcard : A.card = 2*m+1)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)^d = 1)
    (b : K) (hb : b ∈ A) :
    (taylor b (mixedResidual A d m m)).coeff m =
      w A b * (b+b)^m * ((b+b)^d-1) := by
  rw [mixedResidual, map_sub, coeff_sub, taylor_C, coeff_C, ite_eq_right hm.ne', sub_zero,
    mixed_taylor_coeff]
  refine (Finset.sum_eq_single (0,m) ?_ ?_).trans ?_
  · intro ij hij hij'
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : ij.2 < m := by
      by_contra! hx
      have h1 : ij.1 = 0 := by omega
      have h2 : ij.2 = m := by omega
      exact hij' (Prod.ext h1 h2)
    have hz := weighted_mixed_eval A hA b (m-ij.1) (m-ij.2) (by omega)
    rw [ite_eq_right (by omega : m-ij.1+(m-ij.2) ≠ A.card-1)] at hz
    have hr : (∑ a ∈ A, w A a * (a+b)^(d+m-ij.1) * (b-a)^(m-ij.2)) = 0 := by
      rw [← hz]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases h : a = b
      · subst a
        rw [sub_self, zero_pow (by omega : m-ij.2 ≠ 0), mul_zero, mul_zero]
      · rw [show d+m-ij.1 = d+(m-ij.1) by omega, pow_add, hroot a ha b hb h, one_mul]
    rw [hr, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add m)))
  · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, one_mul, Nat.sub_zero,
      Nat.sub_self, pow_zero, mul_one]
    have hz := weighted_mixed_eval A hA b m 0 (by omega)
    rw [ite_eq_right (by omega : m+0 ≠ A.card-1)] at hz
    simp only [pow_zero, mul_one] at hz
    have hs : (∑ a ∈ A, w A a * (a+b)^(d+m)) - (∑ a ∈ A, w A a * (a+b)^m) =
        w A b * (b+b)^m * ((b+b)^d-1) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
      · rw [pow_add]
        ring
      · intro a ha hne
        rw [pow_add, hroot a ha b hb hne, one_mul, sub_self]
      · exact fun h => False.elim (h hb)
    simpa only [hz, sub_zero] using hs

private theorem mixed_equal_div_zero (A : Finset K) (hA : A.Nonempty)
    (d m : ℕ) (hcard : A.card = 2*m+1)
    (hroot : ∀ a ∈ A, a^d = 1) :
    X^A.card ∣ mixedResidual A d m m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  let e := 2*m-j
  have he : e ≤ A.card-1 := by dsimp [e]; omega
  have hM := weighted_mixed_eval A hA (0 : K) e 0 (by omega)
  have hM' : (∑ a ∈ A, w A a * a^e) = if j=0 then 1 else 0 := by
    have hh : e = A.card-1 ↔ j = 0 := by dsimp [e]; omega
    simpa only [add_zero, pow_zero, mul_one, hh] using hM
  have hsum (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal j)
      (hi : ij.1 ≤ d+m) (hl : ij.2 ≤ m) :
      (∑ a ∈ A, w A a * (a+0)^(d+m-ij.1) * (0-a)^(m-ij.2)) =
        (-1 : K)^(m-ij.2) * (if j=0 then 1 else 0) := by
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hM', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [add_zero, zero_sub, neg_eq_neg_one_mul, mul_pow]
    have hpow : a^(d+m-ij.1) * a^(m-ij.2) = a^e := by
      rw [← pow_add, show d+m-ij.1+(m-ij.2) = d+e by dsimp [e]; omega,
        pow_add, hroot a ha, one_mul]
    linear_combination w A a * (-1 : K)^(m-ij.2) * hpow
  rw [← taylor_zero (mixedResidual A d m m), mixedResidual, map_sub, coeff_sub, taylor_C, coeff_C,
    mixed_taylor_coeff]
  have hcc : m+m = A.card-1 := by omega
  simp only [hcc, ↓reduceIte]
  by_cases h : j = 0
  · subst j
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hh := hsum (0,0) (by simp) (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, ↓reduceIte] at hh ⊢
    rw [hh, mul_one, sub_self]
  · have hz : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
        ((d+m).choose ij.1 : K) * (m.choose ij.2 : K) *
          (∑ a ∈ A, w A a * (a+0)^(d+m-ij.1) * (0-a)^(m-ij.2))) = 0 := by
      refine Finset.sum_eq_zero fun ij hij => ?_
      by_cases hi : ij.1 ≤ d+m
      · by_cases hl : ij.2 ≤ m
        · rw [hsum ij hij hi hl]
          simp [h]
        · simp [Nat.choose_eq_zero_of_lt (by omega : m < ij.2)]
      · simp [Nat.choose_eq_zero_of_lt (by omega : d+m < ij.1)]
    rw [hz]
    simp [h]

omit [DecidableEq K] in
private theorem natDegree_ge_sum_multiplicity (S : Finset K) (R : K[X]) (hR : R ≠ 0)
    (k : K → ℕ) (hk : ∀ b ∈ S, (X-C b)^k b ∣ R) :
    (∑ b ∈ S, k b) ≤ R.natDegree := by
  have hp : (∏ b ∈ S, (X-C b)^k b) ∣ R := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
    · exact hk
  have hh := natDegree_le_of_dvd hp hR
  rw [natDegree_prod_of_monic (h := fun b _ => (monic_X_sub_C b).pow _)] at hh
  simpa [natDegree_pow] using hh

omit [DecidableEq K] in
private theorem restricted_second_scalar {d t B B₁ B₂ D₂ T₂ y : K}
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0) (hd : d-1 ≠ 0)
    (hD₂ : 2*D₂ = (d+t-1)*(d+t-2)) (hT₂ : 2*T₂ = t*(t-1))
    (hB₁ : B₁*(t+1) = B*(d-1)) (hB₂ : B₂*(t+2) = B₁*(d-2))
    (hJ : (D₂-T₂)*B+t*B₁*(t-1+(-(2*t+1)))+
      B₂*(y-(-(2*t+1))^2-t*(-(2*t+1))-T₂) = 0) :
    (d-2)*y = t*((2*t+1)*d-3*t) := by
  let x := -(2*t+1)
  let z := 2*y-2*x^2-2*t*x-t*(t-1)
  have hJ' : ((d+t-1)*(d+t-2)-t*(t-1))*B+
      2*t*B₁*(t-1+x)+B₂*z = 0 := by
    linear_combination 2*hJ - B*hD₂ + (B+B₂)*hT₂
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hB) hd)
  linear_combination (t+1)*(t+2)*hJ' - 2*t*(t-1+x)*(t+2)*hB₁ -
    z*(t+1)*hB₂ - z*(d-2)*hB₁

omit [DecidableEq K] in
private theorem double_cast_choose_two (i : ℕ) (hi : 1 ≤ i) :
    (2 : K)*(i.choose 2 : K) = (i : K)*((i : K)-1) := by
  have hn : 2*i.choose 2 = i*(i-1) := by
    rw [Nat.choose_two_right, mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self i).two_dvd]
  have hh := congrArg (fun n : ℕ => (n : K)) hn
  push_cast [Nat.cast_sub hi] at hh
  exact hh

private theorem restricted_second_local (A : Finset K) (hA : A.Nonempty)
    (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) (hcard : 2*t ≤ A.card)
    (h2 : (2 : K) ≠ 0) (hd' : ((d : K)-1) ≠ 0)
    (c : K) (hc : mixed A (d+(t-1)) t = C c)
    (hbin : ((d+(t-1)).choose t : K) ≠ 0)
    (hbin₁ : ((d+(t-1)).choose (t+1) : K) ≠ 0)
    (b : K) (hb : b ∈ A) (hn : ∀ a ∈ A, a+b ≠ 0)
    (hroot : ∀ a ∈ A, a ≠ b → (a+b)^d = 1) :
    let F := taylor (-b) (Lagrange.nodal A id)
    ((d : K)-2)*(b+b)^2*F.coeff 2 =
      (t : K)*((2*(t : K)+1)*(d : K)-3*(t : K))*F.coeff 0 := by
  let D := d+(t-1)
  let u := b+b
  let P := u^(t-2)
  let F := taylor (-b) (Lagrange.nodal A id)
  let x := -(2*(t : K)+1)
  let y := u^2*F.coeff 2 / F.coeff 0
  let c₀ := w A b * (u^d-1) * u^(t-1)
  let B := (D.choose t : K)
  let B₁ := (D.choose (t+1) : K)
  let B₂ := (D.choose (t+2) : K)
  let cD := (D.choose 2 : K)
  let cT := (t.choose 2 : K)
  let M (j i : ℕ) := reciprocalWeighted A b ((C b-X)^j) i
  have hu : u ≠ 0 := hn b hb
  have hF : F.coeff 0 ≠ 0 := by
    dsimp only [F]
    rw [taylor_coeff_zero]
    refine Lagrange.eval_nodal_not_at_node fun a ha he => ?_
    change -b = a at he
    exact hn a ha (by rw [← he,neg_add_cancel])
  have hX : u*F.coeff 1 = x*F.coeff 0 := by
    have h := restricted_first_local A hA d t (by omega) (by omega) hcard c hc hbin₁ b hb hn hroot
    change u * (Lagrange.nodal A id).derivative.eval (-b) +
      (2*(t : K)+1)*(Lagrange.nodal A id).eval (-b) = 0 at h
    rw [← taylor_coeff_one, ← taylor_coeff_zero] at h
    change u*F.coeff 1+(2*(t : K)+1)*F.coeff 0 = 0 at h
    linear_combination h
  have hY : u^2*F.coeff 2 = y*F.coeff 0 := (div_mul_cancel₀ _ hF).symm
  have hu₁ : u^(t-1) = u*P := by
    calc
      _ = u^((t-2)+1) := congrArg (u^·) (by omega)
      _ = _ := by rw [pow_succ, mul_comm]
  have hu₂ : u^t = u^2*P := by
    calc
      _ = u^((t-2)+2) := congrArg (u^·) (by omega)
      _ = _ := by rw [pow_add,mul_comm]
  have hj (j : ℕ) (hjA : j < A.card) :=
    weighted_recip_jets A b ((C b-X)^j) (by
      have hh : (C b-X : K[X]).degree = 1 := by
        rw [show C b-X = -(X-C b) by ring, degree_neg, degree_X_sub_C]
      rw [degree_pow, hh, nsmul_one]
      exact_mod_cast hjA) hn
  have hM0 (j : ℕ) (hjA : j < A.card) : F.coeff 0*M j 1 = -u^j := by
    have h := (hj j hjA).1
    rw [taylor_reverse_linear_pow b j 0 (Nat.zero_le _)] at h
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
    change u^j = -(F.coeff 0*M j 1) at h
    linear_combination h
  have hM1 (j : ℕ) (hjA : j < A.card) (hj1 : 1 ≤ j) :
      F.coeff 0*M j 2 = (j : K)*u^(j-1)-F.coeff 1*M j 1 := by
    have h := (hj j hjA).2.1
    rw [taylor_reverse_linear_pow b j 1 hj1] at h
    simp only [pow_one, Nat.choose_one_right, neg_one_mul] at h
    change -(j : K)*u^(j-1) = -(F.coeff 1*M j 1)-F.coeff 0*M j 2 at h
    linear_combination h
  have hM2 : F.coeff 0*M t 3 = -cT*P-F.coeff 2*M t 1-F.coeff 1*M t 2 := by
    have h := (hj t (by omega)).2.2
    rw [taylor_reverse_linear_pow b t 2 ht] at h
    simp only [neg_one_sq, one_mul] at h
    change cT*P = -(F.coeff 2*M t 1)-F.coeff 1*M t 2-F.coeff 0*M t 3 at h
    linear_combination h
  have h01 := hM0 (t-1) (by omega)
  rw [hu₁] at h01
  have h00 := hM0 t (by omega)
  rw [hu₂] at h00
  have h02 := hM0 (t-2) (by omega)
  change F.coeff 0*M (t-2) 1 = -P at h02
  have hX01 : F.coeff 1*M (t-1) 1 = -x*P := by
    apply mul_left_cancel₀ hF
    linear_combination F.coeff 1*h01-P*hX
  have hX00 : F.coeff 1*M t 1 = -x*u*P := by
    apply mul_left_cancel₀ hF
    linear_combination F.coeff 1*h00-u*P*hX
  have h21 : F.coeff 0*M (t-1) 2 = ((t : K)-1+x)*P := by
    have h := hM1 (t-1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one,
      show t-1-1 = t-2 by omega, hX01] at h
    linear_combination h
  have h20 : F.coeff 0*M t 2 = ((t : K)+x)*u*P := by
    have h := hM1 t (by omega) (by omega)
    rw [hu₁, hX00] at h
    linear_combination h
  have hY00 : F.coeff 2*M t 1 = -y*P := by
    apply mul_left_cancel₀ hF
    linear_combination F.coeff 2*h00-P*hY
  have hX20 : F.coeff 1*M t 2 = x*((t : K)+x)*P := by
    apply mul_left_cancel₀ hF
    linear_combination F.coeff 1*h20+((t : K)+x)*P*hX
  have h30 : F.coeff 0*M t 3 = (y-x^2-(t : K)*x-cT)*P := by
    rw [hY00,hX20] at hM2
    linear_combination hM2
  have hP0 : c₀+B*M t 1 = 0 := by
    have h := mixed_shift_projection A hA d t 0 (by omega) (by omega) (by omega)
      hcard b hb hn hroot
    change u^0 * (taylor b (mixed A D t)).coeff (t+0) = _ at h
    rw [hc,taylor_C,coeff_C,Nat.add_zero] at h
    simpa [show t ≠ 0 by omega, c₀,B,M] using h.symm
  have hC : F.coeff 0*c₀ = B*u^2*P := by
    linear_combination F.coeff 0*hP0 - B*h00
  have hP2 : cD*c₀ + u^2*(B*cT*M (t-2) 1 + B₁*(t : K)*M (t-1) 2+B₂*M t 3) = 0 := by
    have h := mixed_shift_projection A hA d t 2 (by omega) ht (by omega) hcard b hb hn hroot
    change u^2 * (taylor b (mixed A D t)).coeff (t+2) = _ at h
    rw [hc,taylor_C,coeff_C] at h
    simp only [show t+2 ≠ 0 by omega, ↓reduceIte, mul_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.add_zero,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    change 0 = cD * (w A b*(u^d-1))*u^(t-1) +
      u^2*(B*cT*M (t-2) 1 + B₁*(t : K)*M (t-1) 2+B₂*M t 3) at h
    linear_combination -h
  have hJ : (cD-cT)*B+(t : K)*B₁*((t : K)-1+x)+B₂*(y-x^2-(t : K)*x-cT) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero (t-2) hu))
    linear_combination F.coeff 0*hP2-cD*hC-u^2*(B*cT*h02+B₁*(t : K)*h21+B₂*h30)
  have hD : (D : K) = (d : K)+(t : K)-1 := by
    dsimp only [D]
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
    ring
  have hB₁ : B₁*((t : K)+1) = B*((d : K)-1) := by
    have h := congrArg (fun i : ℕ => (i : K)) (Nat.choose_succ_right_eq D t)
    rw [show D-t = d-1 by dsimp [D]; omega] at h
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at h
    exact h
  have hB₂ : B₂*((t : K)+2) = B₁*((d : K)-2) := by
    have h := congrArg (fun i : ℕ => (i : K)) (Nat.choose_succ_right_eq D (t+1))
    rw [show D-(t+1) = d-2 by dsimp [D]; omega] at h
    push_cast [Nat.cast_sub (by omega : 2 ≤ d)] at h
    change B₂*((t : K)+1+1) = B₁*((d : K)-2) at h
    linear_combination h
  have hD₂ : 2*cD = ((d : K)+(t : K)-1)*((d : K)+(t : K)-2) := by
    have h := double_cast_choose_two (K := K) D (by dsimp [D]; omega)
    rw [hD] at h
    linear_combination h
  have hT₂ := double_cast_choose_two (K := K) t (by omega)
  have hy := restricted_second_scalar h2 hbin hd' hD₂ hT₂ hB₁ hB₂ hJ
  change ((d : K)-2)*u^2*F.coeff 2 = _
  linear_combination F.coeff 0*hy + ((d : K)-2)*hY

end AuxiliaryPolynomial

section RestrictedIdentity

open Polynomial

variable {p : ℕ} [Fact p.Prime] [NeZero p]

private theorem card_restricted_le (A : Finset (ZMod p)) :
    (restrictedSum A).card ≤ A.card.choose 2 := by
  let ord : LinearOrder (ZMod p) := LinearOrder.lift' ZMod.val (ZMod.val_injective p)
  let T := (A ×ˢ A).filter (fun x : ZMod p × ZMod p => x.1 < x.2)
  have hT : T.card = A.card.choose 2 := Finset.card_product_filter_lt
  have hs : restrictedSum A = T.image (fun x : ZMod p × ZMod p => x.1+x.2) := by
    ext x
    rw [mem_restrictedSum]
    constructor
    · rintro ⟨a,ha,b,hb,hn,rfl⟩
      rcases lt_or_gt_of_ne hn with h | h
      · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb,ha⟩,h⟩,add_comm _ _⟩
    · intro hx
      obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hx
      obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      exact ⟨a,ha,b,hb,hl.ne,he⟩
  rw [hs, ← hT]
  exact Finset.card_image_le

omit [NeZero p] in
private theorem subgroup_elements_pow (H : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (x : ZMod p) (hx : x ∈ H) : x^H.card = 1 := by
  let U := unitSubgroup H h1 hmul hinv
  have hcard : Nat.card U = H.card := by
    change Nat.card {y : (ZMod p)ˣ // (y : ZMod p) ∈ H} = H.card
    rw [Nat.card_congr (unitSetEquiv H hu), Nat.card_eq_fintype_card, Fintype.card_coe]
  let y : U := ⟨(hu x hx).unit, by
    change ↑(hu x hx).unit ∈ H
    rw [IsUnit.unit_spec]
    exact hx⟩
  have hh : y^H.card = 1 := hcard ▸ pow_card_eq_one'
  have hc := congrArg (fun z : U => ((z.1 : (ZMod p)ˣ) : ZMod p)) hh
  simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one,
    y, IsUnit.unit_spec] using hc

omit [NeZero p] in
private theorem restricted_aux_identity (H A : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (himg : H = restrictedSum A)
    (t ε : ℕ) (ht : 0 < t) (hε : ε ≤ 1) (hA : A.card = 2*t+ε) :
    mixed A (H.card+(t-1)) t = C (if ε = 0 then (-1 : ZMod p)^t else 0) := by
  have hpos : 0 < A.card := by omega
  have hn : A.Nonempty := Finset.card_pos.mp hpos
  have hmul2 : 2*H.card ≤ A.card*(A.card-1) := by
    have h := Nat.mul_le_mul_left 2 (himg ▸ card_restricted_le A)
    rw [Nat.choose_two_right, Nat.mul_comm 2 (_ / 2)] at h
    exact h.trans (Nat.div_mul_le_self _ _)
  have hroot (a : ZMod p) (ha : a ∈ A) (b : ZMod p) (hb : b ∈ A) (hnab : a ≠ b) :
      (a+b)^H.card = 1 := by
    apply subgroup_elements_pow H hu h1 hmul hinv
    rw [himg, mem_restrictedSum]
    exact ⟨a,ha,b,hb,hnab,rfl⟩
  have hk : t-1+t = A.card-1 ↔ ε = 0 := by omega
  have hd : H.card+(t-1)+t-(A.card-1) < A.card*((t-1)+1) := by
    have haux : A.card-1 ≤ 2*t := by omega
    have hle := Nat.mul_le_mul_left A.card haux
    have hd' : H.card ≤ A.card*t := by nlinarith
    have htp : (t-1)+1 = t := by omega
    rw [htp]
    by_cases h : ε = 0
    · have haux' : A.card-1 < 2*t := by omega
      have hlt := Nat.mul_lt_mul_of_pos_left haux' hpos
      have hd'' : H.card < A.card*t := by nlinarith
      omega
    · have hh : 0 < A.card*t := Nat.mul_pos hpos ht
      omega
  simpa only [hk] using
    mixed_eq_constant A hn H.card (t-1) t (by omega) (by omega) hroot hd

private theorem subgroup_proper_size (H : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hproper : H ≠ (Finset.univ.filter fun x : ZMod p => IsUnit x)) :
    2*H.card < p := by
  let U := unitSubgroup H h1 hmul hinv
  have hcard : Nat.card U = H.card := by
    change Nat.card {x : (ZMod p)ˣ // (x : ZMod p) ∈ H} = H.card
    rw [Nat.card_congr (unitSetEquiv H hu), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdiv : H.card ∣ p-1 := by
    simpa only [hcard, Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units]
      using U.card_subgroup_dvd_card
  let V := Finset.univ.filter fun x : ZMod p => IsUnit x
  let e : (ZMod p)ˣ ≃ V :=
    (Equiv.subtypeUnivEquiv fun x : (ZMod p)ˣ => show (x : ZMod p) ∈ V by simp [V]).symm.trans
      (unitSetEquiv V fun x hx => (Finset.mem_filter.mp hx).2)
  have hV : V.card = p-1 := by
    simpa only [Fintype.card_coe, ZMod.card_units] using (Fintype.card_congr e).symm
  have hlt : H.card < p-1 := by
    rw [← hV]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,hu x hx⟩,hproper⟩)
  have hpos := Finset.card_pos.mpr ⟨1,h1⟩
  obtain ⟨q,hq⟩ := hdiv
  have hq2 : 2 ≤ q := by
    by_contra! he
    interval_cases q <;> simp_all
  have hh := Nat.mul_le_mul_left H.card hq2
  omega

omit [NeZero p] in
private theorem binomial_ne_zero {n k : ℕ} (hk : k ≤ n) (hn : n < p) :
    (n.choose k : ZMod p) ≠ 0 := by
  intro hz
  have hh : p ∣ n.choose k := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hf : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh _) _
  exact (not_le_of_gt hn) ((Fact.out : p.Prime).dvd_factorial.mp hf)

/-- A restricted decomposition into a proper multiplicative subgroup
    excludes all the diagonal values (a+a). -/
theorem diagonal_exclusion (H A : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hproper : H ≠ (Finset.univ.filter fun x : ZMod p => IsUnit x))
    (himg : H = restrictedSum A) (a : ZMod p) (ha : a ∈ A) :
    a+a ∉ H := by
  have hd : 0 < H.card := Finset.card_pos.mpr ⟨1,h1⟩
  have h1' : (1 : ZMod p) ∈ restrictedSum A := himg ▸ h1
  obtain ⟨b,hb,c,hc,hbc,_⟩ := (mem_restrictedSum A 1).mp h1'
  have hA2 : 2 ≤ A.card := by
    exact Finset.one_lt_card.mpr ⟨b,hb,c,hc,hbc⟩
  let t := A.card/2
  let ε := A.card % 2
  have hA : A.card = 2*t+ε := by
    simpa only [t, ε, Nat.add_comm] using (Nat.mod_add_div A.card 2).symm
  have hε : ε ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have ht : 0 < t := by dsimp [t]; omega
  have hroot (b : ZMod p) (hb : b ∈ A) (c : ZMod p) (hc : c ∈ A) (hn : b ≠ c) :
      (b+c)^H.card = 1 := by
    apply subgroup_elements_pow H hu h1 hmul hinv
    rw [himg, mem_restrictedSum]
    exact ⟨b,hb,c,hc,hn,rfl⟩
  have hp := subgroup_proper_size H hu h1 hmul hinv hproper
  have hAp : A.card ≤ p := by simpa only [ZMod.card] using A.card_le_univ
  have hbin : ((H.card+(t-1)).choose t : ZMod p) ≠ 0 :=
    binomial_ne_zero (by omega) (by omega)
  have hh := restricted_aux_identity H A hu h1 hmul hinv himg t ε ht hε hA
  have hn := mixed_diag_not_root A ⟨a,ha⟩ H.card t hd ht (by omega) hroot _ hh hbin a ha
  exact fun hx => hn (subgroup_elements_pow H hu h1 hmul hinv _ hx)

omit [NeZero p] in
private theorem restricted_sparse_shape (A : Finset (ZMod p)) (t ε : ℕ)
    (ht : 0 < t) (hε : ε ≤ 1) (hcard : A.card = 2*t+ε)
    (hsmall : A.card < p) (h2 : (2 : ZMod p) ≠ 0)
    (hrel : ∀ b ∈ A,
      (b+b) * (Lagrange.nodal A id).derivative.eval (-b) +
        (2*(t : ZMod p)+1)*(Lagrange.nodal A id).eval (-b) = 0) :
    ∃ ξ : ZMod p, ξ ≠ 0 ∧ Lagrange.nodal A id = X^A.card + C ξ*X^(1-ε) := by
  let F := Lagrange.nodal A id
  let n := A.card
  let k := 1-ε
  let μ (i : ℕ) := (-1 : ZMod p)^i * (2*(t : ZMod p)+1-2*(i : ZMod p))
  have hkn : k < n := by dsimp [k,n]; omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hFc : F.natDegree = n := Lagrange.natDegree_nodal
  have hFtop : F.coeff n = 1 := by
    rw [← hFc, coeff_natDegree]
    exact Lagrange.nodal_monic.leadingCoeff
  have hcastn : (n : ZMod p) = 2*(t : ZMod p)+(ε : ZMod p) := by
    push_cast [show n = 2*t+ε from hcard]
    rfl
  have hcastk : (k : ZMod p) = 1-(ε : ZMod p) := by
    dsimp [k]
    rw [Nat.cast_sub hε, Nat.cast_one]
  have hcast (x y : ℕ) (hx : x < p) (hy : y < p)
      (he : (x : ZMod p) = (y : ZMod p)) : x = y := by
    have hh := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hh
  have hv (i : ℕ) (hin : i ≤ n) (hi : i ≠ n) (hik : i ≠ k) : F.coeff i = 0 := by
    have hh := restricted_reflected_coeff A hA t hrel i
    change (μ i - μ n)*F.coeff i = 0 at hh
    refine (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ?_)
    intro he
    have hs (h : (-1 : ZMod p)^i = (-1 : ZMod p)^n) : False := by
      have hsign : (-1 : ZMod p)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      dsimp only [μ] at he
      rw [h] at he
      have hlin := mul_left_cancel₀ hsign he
      have hcast' : (i : ZMod p) = (n : ZMod p) := by
        apply mul_left_cancel₀ h2
        linear_combination -hlin
      exact hi (hcast i n (by omega) hsmall hcast')
    have ho (h : (-1 : ZMod p)^i = -((-1 : ZMod p)^n)) : False := by
      have hsign : (-1 : ZMod p)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      dsimp only [μ] at he
      rw [h, neg_mul, ← mul_neg] at he
      have hlin := mul_left_cancel₀ hsign he
      have hcast' : (i : ZMod p) = (k : ZMod p) := by
        apply mul_left_cancel₀ h2
        linear_combination hlin - 2*hcastn - 2*hcastk
      exact hik (hcast i k (by omega) (by omega) hcast')
    rcases Nat.even_or_odd i with hi' | hi' <;> rcases Nat.even_or_odd n with hn' | hn'
    · exact hs (by rw [hi'.neg_one_pow, hn'.neg_one_pow])
    · exact ho (by rw [hi'.neg_one_pow, hn'.neg_one_pow, neg_neg])
    · exact ho (by rw [hi'.neg_one_pow, hn'.neg_one_pow])
    · exact hs (by rw [hi'.neg_one_pow, hn'.neg_one_pow])
  have hform : F = X^n + C (F.coeff k)*X^k := by
    ext i
    rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
    by_cases hi : i = n
    · subst i
      simp [hFtop, hkn.ne']
    · by_cases hk : i = k
      · subst i
        simp [hkn.ne]
      · simp only [hi,hk,↓reduceIte,add_zero]
        by_cases hh : i ≤ n
        · exact hv i hh hi hk
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hξ : F.coeff k ≠ 0 := by
    intro h
    have hpow : F = X^n := by simpa [h] using hform
    have hsub : A ⊆ {0} := by
      intro a ha
      have he : F.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) ha
      simp only [hpow, eval_pow, eval_X] at he
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact (pow_ne_zero _ hne) he
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hh
    omega
  exact ⟨F.coeff k,hξ,hform⟩

omit [NeZero p] in
private theorem restricted_decomp_size_le (H A : Finset (ZMod p))
    (hA : A.Nonempty) (himg : H = restrictedSum A) : A.card ≤ H.card+1 := by
  obtain ⟨a,ha⟩ := hA
  have hh : (A.erase a).image (fun b => b+a) ⊆ H := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    have hb' := Finset.mem_erase.mp hb
    rw [himg, mem_restrictedSum]
    exact ⟨b,hb'.2,a,ha,hb'.1,rfl⟩
  have h := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ (add_left_injective a), Finset.card_erase_of_mem ha] at h
  omega

/-- A restricted decomposition with at least three subgroup elements has a
    binomial root polynomial. -/
theorem restricted_decomposition_shape (H A : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hproper : H ≠ (Finset.univ.filter fun x : ZMod p => IsUnit x))
    (himg : H = restrictedSum A) (hd : 3 ≤ H.card) :
    ∃ ξ : ZMod p, ξ ≠ 0 ∧
      Lagrange.nodal A id = X^A.card + C ξ*X^(1-(A.card % 2)) := by
  have hcardA : 2 ≤ A.card := by
    have h : (1 : ZMod p) ∈ restrictedSum A := himg ▸ h1
    obtain ⟨a,ha,b,hb,hab,_⟩ := (mem_restrictedSum A 1).mp h
    exact Finset.one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hp := subgroup_proper_size H hu h1 hmul hinv hproper
  have hle := restricted_decomp_size_le H A hA himg
  have hsmall : A.card < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  let t := A.card/2
  let ε := A.card % 2
  have hAt : A.card = 2*t+ε := by
    simpa only [t, ε, Nat.add_comm] using (Nat.mod_add_div A.card 2).symm
  have hε : ε ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have ht : 0 < t := by dsimp [t]; omega
  have hconst := restricted_aux_identity H A hu h1 hmul hinv himg t ε ht hε hAt
  have hbin : ((H.card+(t-1)).choose (t+1) : ZMod p) ≠ 0 :=
    binomial_ne_zero (by omega) (by omega)
  apply restricted_sparse_shape A t ε ht hε hAt hsmall h2
  intro b hb
  by_cases hzero : b = 0
  · subst b
    have he : (Lagrange.nodal A id).eval 0 = 0 := Lagrange.eval_nodal_at_node (v := id) hb
    simp [he]
  have hmem (a : ZMod p) (ha : a ∈ A) (han : a ≠ b) : a+b ∈ H := by
    rw [himg, mem_restrictedSum]
    exact ⟨a,ha,b,hb,han,rfl⟩
  have hn (a : ZMod p) (ha : a ∈ A) : a+b ≠ 0 := by
    by_cases h : a = b
    · rw [h, ← two_mul]
      exact mul_ne_zero h2 hzero
    · exact (hu _ (hmem a ha h)).ne_zero
  exact restricted_first_local A hA H.card t (by omega) ht (by omega) _ hconst hbin b hb hn
    (fun a ha han => subgroup_elements_pow H hu h1 hmul hinv _ (hmem a ha han))

private theorem restricted_triangular_card (H A : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hproper : H ≠ (Finset.univ.filter fun x : ZMod p => IsUnit x))
    (himg : H = restrictedSum A) (hd : 3 ≤ H.card) :
    H.card = A.card.choose 2 := by
  have hupper : H.card ≤ A.card.choose 2 := himg ▸ card_restricted_le A
  have hA3 : 3 ≤ A.card := by
    by_contra! hh
    have he := Nat.choose_le_choose 2 (show A.card ≤ 2 by omega)
    norm_num at he
    omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let t := A.card/2
  let ε := A.card % 2
  have hAt : A.card = 2*t+ε := by
    simpa only [t, ε, Nat.add_comm] using (Nat.mod_add_div A.card 2).symm
  have hε : ε ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have ht : 0 < t := by dsimp [t]; omega
  have hp := subgroup_proper_size H hu h1 hmul hinv hproper
  have hAp : A.card ≤ p := by simpa only [ZMod.card] using A.card_le_univ
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  obtain ⟨ξ,hξ,hshape⟩ := restricted_decomposition_shape H A hu h1 hmul hinv hproper himg hd
  change Lagrange.nodal A id = X^A.card + C ξ*X^(1-ε) at hshape
  have hzero : (0 : ZMod p) ∈ A ↔ ε = 0 := by
    constructor
    · intro h
      have he : (Lagrange.nodal A id).eval 0 = 0 := Lagrange.eval_nodal_at_node (v := id) h
      by_contra hn
      have hi : 1-ε = 0 := by omega
      rw [hshape, hi, pow_zero, mul_one, eval_add, eval_pow, eval_X, eval_C,
        zero_pow (by omega : A.card ≠ 0), zero_add] at he
      exact hξ he
    · intro h
      by_contra hn
      have he : (Lagrange.nodal A id).eval 0 ≠ 0 :=
        Lagrange.eval_nodal_not_at_node (fun a ha he => by
          change (0 : ZMod p) = a at he
          exact hn (he.symm ▸ ha))
      apply he
      rw [hshape, h]
      simp [zero_pow (by omega : A.card ≠ 0)]
  let T := A.erase 0
  let m := t-1+ε
  have hT : T.card = 2*m+1 := by
    by_cases h : ε=0
    · change (A.erase 0).card = _
      rw [Finset.card_erase_of_mem (hzero.mpr h)]
      dsimp [m]
      omega
    · change (A.erase 0).card = _
      rw [Finset.erase_eq_of_notMem (fun hh => h (hzero.mp hh))]
      dsimp [m]
      omega
  have hm : 0 < m := by dsimp [m]; omega
  have hTP : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTA : T ⊆ A := Finset.erase_subset _ _
  have h0T : (0 : ZMod p) ∉ T := Finset.notMem_erase _ _
  have hmem (a : ZMod p) (ha : a ∈ A) (b : ZMod p) (hb : b ∈ A) (hn : a ≠ b) :
      a+b ∈ H := by rw [himg,mem_restrictedSum]; exact ⟨a,ha,b,hb,hn,rfl⟩
  have hroot (a : ZMod p) (ha : a ∈ A) (b : ZMod p) (hb : b ∈ A) (hn : a ≠ b) :
      (a+b)^H.card = 1 := subgroup_elements_pow H hu h1 hmul hinv _ (hmem a ha b hb hn)
  have hTR (a : ZMod p) (ha : a ∈ T) (b : ZMod p) (hb : b ∈ T) (hn : a ≠ b) :
      (a+b)^H.card = 1 := hroot a (hTA ha) b (hTA hb) hn
  have hc := restricted_aux_identity H A hu h1 hmul hinv himg t ε ht hε hAt
  have hbin : ((H.card+(t-1)).choose t : ZMod p) ≠ 0 :=
    binomial_ne_zero (by omega) (by omega)
  let Ω := mixedResidual T H.card m m
  have hΩ : Ω ≠ 0 := by
    have hex := hTP
    obtain ⟨b,hb⟩ := hex
    have hdiag := mixed_diag_not_root A hA H.card t (by omega) ht (by omega) hroot _ hc hbin b (hTA hb)
    have hbb : b+b ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero h2 (fun he => h0T (he ▸ hb))
    have hW : w T b ≠ 0 := Lagrange.nodalWeight_ne_zero Function.injective_id.injOn hb
    intro hz
    have hh := mixed_equal_at_node T hTP H.card m hm hT hTR b hb
    change (taylor b Ω).coeff m = _ at hh
    rw [hz, map_zero, coeff_zero] at hh
    exact (mul_ne_zero (mul_ne_zero hW (pow_ne_zero m hbb)) (sub_ne_zero.mpr hdiag)) hh.symm
  have hdeg : Ω.natDegree ≤ H.card := by
    have hh := mixed_natDegree_le T (H.card+m) m
    change ((mixed T (H.card+m) m) - C (if m+m=T.card-1 then (-1 : ZMod p)^m else 0)).natDegree ≤ _
    apply (natDegree_sub_le_of_le (show (mixed T (H.card+m) m).natDegree ≤ H.card by omega)
      (show (C (if m+m=T.card-1 then (-1 : ZMod p)^m else 0)).natDegree ≤ H.card by simp)).trans
    simp
  have hmult (b : ZMod p) (hb : b ∈ T) : (X-C b)^m ∣ Ω := by
    have hh : X^m ∣ taylor b Ω :=
      X_pow_dvd_iff.mpr (fun j hj =>
        mixedResidual_coeff_at_node T hTP H.card m m (by omega) hTR b hb j hj.le hj)
    obtain ⟨R,hR⟩ := hh
    refine ⟨R.comp (X-C b), ?_⟩
    have he := congrArg (fun P : (ZMod p)[X] => P.comp (X-C b)) hR
    simpa only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel,
      comp_X, mul_comp, pow_comp] using he
  apply le_antisymm hupper
  by_cases he : ε = 0
  · have hzero' : (0 : ZMod p) ∈ A := hzero.mpr he
    have hTZ (b : ZMod p) (hb : b ∈ T) : b^H.card = 1 := by
      have hh := hroot b (hTA hb) 0 hzero' (fun h => h0T (h ▸ hb))
      simpa only [add_zero] using hh
    let f (b : ZMod p) := if b=0 then T.card else m
    have h0 := mixed_equal_div_zero T hTP H.card m hT hTZ
    have hh := natDegree_ge_sum_multiplicity (insert 0 T) Ω hΩ f (by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa [f] using h0
      · have hne : b ≠ 0 := fun h => h0T (h ▸ hb)
        simpa [f,hne] using hmult b hb)
    have hh' : T.card+T.card*m ≤ Ω.natDegree := by
      rw [Finset.sum_insert h0T, show f 0 = T.card by simp [f]] at hh
      have h : (∑ b ∈ T, f b) = T.card*m := by
        calc
          _ = ∑ _ ∈ T, m := Finset.sum_congr rfl fun b hb => by
            have hne : b ≠ 0 := fun h => h0T (h ▸ hb)
            simp [f,hne]
          _ = _ := by simp
      rwa [h] at hh
    have hch : A.card.choose 2 = T.card+T.card*m := by
      have hAm : A.card = 2*m+2 := by dsimp [m]; omega
      rw [Nat.choose_two_right, hAm, hT, show 2*m+2-1 = 2*m+1 by omega,
        show (2*m+2)*(2*m+1) = ((2*m+1)+(2*m+1)*m)*2 by ring,
        Nat.mul_div_cancel _ (by decide)]
    exact hch ▸ hh'.trans hdeg
  · have hh := natDegree_ge_sum_multiplicity T Ω hΩ (fun _ => m) hmult
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    have hch : A.card.choose 2 = T.card*m := by
      have hAm : A.card = 2*m+1 := by dsimp [m]; omega
      rw [Nat.choose_two_right, hAm, hT, show 2*m+1-1 = 2*m by omega,
        show (2*m+1)*(2*m) = ((2*m+1)*m)*2 by ring,
        Nat.mul_div_cancel _ (by decide)]
    exact hch ▸ hh.trans hdeg

private theorem restricted_card_ne_two (A : Finset (ZMod p)) : (restrictedSum A).card ≠ 2 := by
  intro h
  have hA : 3 ≤ A.card := by
    have hle := card_restricted_le A
    rw [h] at hle
    by_contra! hn
    have hh := Nat.choose_le_choose 2 (show A.card ≤ 2 by omega)
    norm_num at hh
    omega
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq hA
  have hmono : restrictedSum S ⊆ restrictedSum A := by
    intro y hy
    obtain ⟨a,ha,b,hb,hab,hadd⟩ := (mem_restrictedSum S y).mp hy
    exact (mem_restrictedSum A y).mpr ⟨a,hS ha,b,hS hb,hab,hadd⟩
  have hRs : (restrictedSum S).card = 3 := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hSc
    rw [restrictedSum_three a b c hab hac hbc]
    apply Finset.card_eq_three.mpr
    refine ⟨a+b,a+c,b+c,?_,?_,?_,rfl⟩
    · exact fun e => hbc (add_left_cancel e)
    · intro e
      rw [add_comm a b] at e
      exact hac (add_left_cancel e)
    · exact fun e => hab (add_right_cancel e)
  have hc := Finset.card_le_card hmono
  omega

omit [NeZero p] in
private theorem small_cast_nonzero {k : ℕ} (hk : 0 < k) (hp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hp) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))

omit [NeZero p] in
private theorem sparse_taylor_at_reflected (F : (ZMod p)[X]) (b ξ : ZMod p)
    (n t ε : ℕ) (hn : n = 2*t+ε) (ht : 0 < t) (hε : ε ≤ 1)
    (hf : F = X^n+C ξ*X^(1-ε)) (hb : F.eval b = 0) :
    let s := (-1 : ZMod p)^ε
    (taylor (-b) F).coeff 0 = 2*s*b^n ∧
    (taylor (-b) F).coeff 2 = s*(n.choose 2 : ZMod p)*b^(n-2) := by
  let s := (-1 : ZMod p)^ε
  have hs : (-1 : ZMod p)^n = s := by
    rw [hn,pow_add,pow_mul]
    simp [s]
  have hs₂ : (-1 : ZMod p)^(n-2) = s := by
    rw [show n-2 = 2*(t-1)+ε by omega,pow_add,pow_mul]
    simp [s]
  have hsk : (-1 : ZMod p)^(1-ε) = -s := by
    change (-1 : ZMod p)^(1-ε) = -((-1 : ZMod p)^ε)
    interval_cases ε <;> simp
  constructor
  · rw [taylor_coeff_zero]
    rw [hf] at hb ⊢
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hb ⊢
    simp only [neg_eq_neg_one_mul b,mul_pow,hs,hsk]
    change s*b^n+ξ*(-s*b^(1-ε)) = 2*s*b^n
    linear_combination -s*hb
  · rw [hf,map_add,coeff_add,taylor_X_pow,coeff_X_add_C_pow,taylor_mul,taylor_C,taylor_X_pow,
      coeff_C_mul,coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt (by omega : 1-ε < 2)]
    simp only [Nat.cast_zero,mul_zero,add_zero,neg_eq_neg_one_mul b,mul_pow,hs₂]
    ring

omit [NeZero p] in
private theorem final_parameter_cases (d n t ε : ℕ) (hn : n = 2*t+ε)
    (hε : ε ≤ 1) (ht : 2 ≤ t) (hsize : 2*d < p) (hnp : n < p)
    (hd : d = n.choose 2) (h2 : (2 : ZMod p) ≠ 0)
    (hE : ((d : ZMod p)-2)*(n : ZMod p)*((n : ZMod p)-1) =
      (t : ZMod p)*((2*(t : ZMod p)+1)*(d : ZMod p)-3*(t : ZMod p))) :
    d = 6 := by
  have htne : (t : ZMod p) ≠ 0 := small_cast_nonzero (by omega) (by omega)
  by_cases h : ε=0
  · have hnt : n = 2*t := by omega
    have hdt : d = t*(2*t-1) := by
      rw [hd,Nat.choose_two_right,hnt,
        show 2*t*(2*t-1) = (t*(2*t-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
    have hNc : (n : ZMod p) = 2*(t : ZMod p) := by rw [hnt]; push_cast; rfl
    have hDc : (d : ZMod p) = (t : ZMod p)*(2*(t : ZMod p)-1) := by
      rw [hdt]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2*t)]
      rfl
    rw [hNc,hDc] at hE
    have hprod : 2*(t : ZMod p)*((t : ZMod p)-2)*(2*(t : ZMod p)^2-1) = 0 := by
      linear_combination hE
    have hdt' : d+t = 2*t^2 := by
      have hh := congrArg (t*·) (Nat.sub_add_cancel (by omega : 1 ≤ 2*t))
      rw [Nat.mul_add,Nat.mul_one,← hdt] at hh
      nlinarith
    have htd : t ≤ d := by
      have hh := Nat.mul_le_mul_left t (by omega : 1 ≤ 2*t-1)
      simpa only [Nat.mul_one,← hdt] using hh
    have hNat := small_cast_nonzero (p := p) (k := 2*t^2-1) (by omega) (by omega)
    have hLast : (2*(t : ZMod p)^2-1) ≠ 0 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2*t^2)] at hNat
      exact hNat
    have hz : (t : ZMod p)-2 = 0 := by
      exact ((mul_eq_zero.mp hprod).resolve_right hLast
        |> mul_eq_zero.mp).resolve_left (mul_ne_zero h2 htne)
    have ht₂ : t = 2 := by
      by_contra hn
      have hne := small_cast_nonzero (p := p) (k := t-2) (by omega) (by omega)
      apply hne
      rwa [Nat.cast_sub ht, Nat.cast_ofNat]
    rw [hdt,ht₂]
  · have hnt : n = 2*t+1 := by omega
    have hdt : d = t*(2*t+1) := by
      rw [hd,Nat.choose_two_right,hnt,show 2*t+1-1=2*t by omega,
        show (2*t+1)*(2*t) = (t*(2*t+1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
    have hNc : (n : ZMod p) = 2*(t : ZMod p)+1 := by rw [hnt]; push_cast; rfl
    have hDc : (d : ZMod p) = (t : ZMod p)*(2*(t : ZMod p)+1) := by
      rw [hdt]
      push_cast
      rfl
    rw [hNc,hDc] at hE
    have hprod : 4*(t : ZMod p)*((t : ZMod p)-1)*((t : ZMod p)+1)^2 = 0 := by
      linear_combination hE
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = (2 : ZMod p)*2 by ring]
      exact mul_ne_zero h2 h2
    have hm := small_cast_nonzero (p := p) (k := t-1) (by omega) (by omega)
    have hp := small_cast_nonzero (p := p) (k := t+1) (by omega) (by omega)
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hm hp
    exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero h4 htne) hm)
      (pow_ne_zero 2 hp)) hprod)

theorem orders_of_restricted_decomposition (H A : Finset (ZMod p))
    (hu : ∀ x ∈ H, IsUnit x) (h1 : 1 ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hproper : H ≠ (Finset.univ.filter fun x : ZMod p => IsUnit x))
    (himg : H = restrictedSum A) :
    H.card = 1 ∨ H.card = 3 ∨ H.card = 6 := by
  have hd₀ : 0 < H.card := Finset.card_pos.mpr ⟨1,h1⟩
  by_cases hh : H.card = 1
  · exact Or.inl hh
  have hd₂ : H.card ≠ 2 := himg ▸ restricted_card_ne_two A
  have hd : 3 ≤ H.card := by omega
  have htri := restricted_triangular_card H A hu h1 hmul hinv hproper himg hd
  have hA3 : 3 ≤ A.card := by
    by_contra! hx
    have he := Nat.choose_le_choose 2 (show A.card ≤ 2 by omega)
    norm_num at he
    omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let t := A.card/2
  let ε := A.card % 2
  have hAt : A.card = 2*t+ε := by
    simpa only [t, ε, Nat.add_comm] using (Nat.mod_add_div A.card 2).symm
  have hε : ε ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have ht : 0 < t := by dsimp [t]; omega
  by_cases ht₁ : t=1
  · have h3 : A.card = 3 := by omega
    rw [htri,h3]
    exact Or.inr (Or.inl (by decide))
  have ht₂ : 2 ≤ t := by omega
  have hp := subgroup_proper_size H hu h1 hmul hinv hproper
  have hnp : A.card < p := by have hh := restricted_decomp_size_le H A hA himg; omega
  have h2 : (2 : ZMod p) ≠ 0 :=
    small_cast_nonzero (p := p) (k := 2) (by decide) (by omega)
  have hd' : ((H.card : ZMod p)-1) ≠ 0 := by
    have hh := small_cast_nonzero (p := p) (k := H.card-1) (by omega) (by omega)
    simpa [Nat.cast_sub (by omega : 1 ≤ H.card)] using hh
  obtain ⟨b,hb,hb₀⟩ : ∃ b ∈ A, b ≠ 0 := by
    by_contra! hx
    have hle : A ⊆ {0} := fun x hx' => Finset.mem_singleton.mpr (hx x hx')
    have hh := Finset.card_le_card hle
    simp at hh
    omega
  have hmem (a : ZMod p) (ha : a ∈ A) (han : a ≠ b) : a+b ∈ H := by
    rw [himg,mem_restrictedSum]
    exact ⟨a,ha,b,hb,han,rfl⟩
  have hn (a : ZMod p) (ha : a ∈ A) : a+b ≠ 0 := by
    by_cases h : a=b
    · rw [h,← two_mul]
      exact mul_ne_zero h2 hb₀
    · exact (hu _ (hmem a ha h)).ne_zero
  have hc := restricted_aux_identity H A hu h1 hmul hinv himg t ε ht hε hAt
  have hb0 : ((H.card+(t-1)).choose t : ZMod p) ≠ 0 :=
    binomial_ne_zero (by omega) (by omega)
  have hb1 : ((H.card+(t-1)).choose (t+1) : ZMod p) ≠ 0 :=
    binomial_ne_zero (by omega) (by omega)
  have hlocal := restricted_second_local A hA H.card t hd ht₂ (by omega) h2 hd' _ hc hb0 hb1
    b hb hn (fun a ha han => subgroup_elements_pow H hu h1 hmul hinv _ (hmem a ha han))
  obtain ⟨ξ,_,hshape⟩ := restricted_decomposition_shape H A hu h1 hmul hinv hproper himg hd
  have hbroot : (Lagrange.nodal A id).eval b = 0 := Lagrange.eval_nodal_at_node (v := id) hb
  obtain ⟨hF₀,hF₂⟩ := sparse_taylor_at_reflected (Lagrange.nodal A id) b ξ A.card t ε
    hAt ht hε hshape hbroot
  change ((H.card : ZMod p)-2)*(b+b)^2*(taylor (-b) (Lagrange.nodal A id)).coeff 2 =
    (t : ZMod p)*((2*(t : ZMod p)+1)*(H.card : ZMod p)-3*(t : ZMod p))*
      (taylor (-b) (Lagrange.nodal A id)).coeff 0 at hlocal
  rw [hF₀,hF₂] at hlocal
  have hpow : b^A.card = b^2*b^(A.card-2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ A.card)]
  have hE : ((H.card : ZMod p)-2)*(A.card : ZMod p)*((A.card : ZMod p)-1) =
      (t : ZMod p)*((2*(t : ZMod p)+1)*(H.card : ZMod p)-3*(t : ZMod p)) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2
      (pow_ne_zero ε (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero A.card hb₀))
    have hN := double_cast_choose_two (K := ZMod p) A.card (by omega)
    rw [hpow] at hlocal ⊢
    linear_combination hlocal - 2*((H.card : ZMod p)-2)*(-1 : ZMod p)^ε*
      (b^2*b^(A.card-2))*hN
  exact Or.inr (Or.inr (final_parameter_cases H.card A.card t ε hAt hε ht₂ hp hnp htri h2 hE))

end RestrictedIdentity
end GoldbachRestrictedSubgroup

theorem Conjectures.Goldbach.R32FpRestrictedSubgroup : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], p.Prime →
      ∀ (H : Finset (ZMod p)), (∀ x ∈ H, IsUnit x) → (1 : ZMod p) ∈ H →
        (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → (∀ x ∈ H, x⁻¹ ∈ H) →
        H ≠ (Finset.univ.filter (fun x : ZMod p => IsUnit x)) →
        ((∃ A : Finset (ZMod p),
            H = (((A ×ˢ A).filter (fun x : ZMod p × ZMod p => x.1 ≠ x.2)).image
              (fun x : ZMod p × ZMod p => x.1 + x.2))) ↔
          (H.card = 1 ∨ H.card = 3 ∨ H.card = 6))) := by
  classical
  intro p hp0 hp H hu h1 hmul hinv hproper
  let primeFact : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨A, hA⟩
    exact GoldbachRestrictedSubgroup.orders_of_restricted_decomposition H A
      hu h1 hmul hinv hproper hA
  · exact GoldbachRestrictedSubgroup.exists_of_card H hu h1 hmul hinv
