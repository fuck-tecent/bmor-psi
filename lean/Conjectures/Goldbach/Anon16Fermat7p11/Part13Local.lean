import Conjectures.Goldbach.Anon16Fermat7p11.Part12Local

/- Work in a common splitting field of the curve polynomial and the reduced
polynomial. Each root x belongs to a simple extension of degree at most five
by its minimal polynomial. A product over the multiset of roots then includes
each irreducible factor with its multiplicity. -/

noncomputable section
namespace F711.Dyadic
open NumberField IsDedekindDomain WithZero

section
variable {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]

abbrev Place (E : Type) [Field E] := HeightOneSpectrum (𝓞 E)

def UniqueTwo (F : Type) [Field F] : Prop :=
  ∀ v : Place F, (2 : 𝓞 F) ∈ v.asIdeal →
    ∀ P : Ideal (𝓞 F), P.IsMaximal → (2 : 𝓞 F) ∈ P → P = v.asIdeal

theorem two_lt (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal) : w.valuation M 2 < 1 := by
  simpa only [← w.valuation_of_algebraMap (K := M), map_ofNat] using
    (w.intValuation_lt_one_iff_mem _).mpr hw

theorem exists_two (M : Type) [Field M] [NumberField M] :
    ∃ w : Place M, (2:𝓞 M) ∈ w.asIdeal := by
  have h : Ideal.span {(2:𝓞 M)} ≠ ⊤ := by
    intro ht
    have h1 := Ideal.absNorm_eq_one_iff.mpr ht
    have he := Ideal.absNorm_span_natCast (S := 𝓞 M) 2
    rw [Nat.cast_ofNat, RingOfIntegers.rank, h1] at he
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Module.finrank_pos (R := ℚ) (M := M)).ne').ne he
  obtain ⟨P,hp,hh⟩ := Ideal.exists_le_maximal _ h
  have hm := (Ideal.span_singleton_le_iff_mem _).mp hh
  exact ⟨⟨P,hp.isPrime,fun e => by rw [e,Ideal.mem_bot] at hm; norm_num at hm⟩,hm⟩

variable [Algebra F M]

omit [NumberField M] in
theorem restrict_two (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal) (F : Type) [Field F]
    [NumberField F] [Algebra F M] :
    ∃ v : Place F, (2:𝓞 F) ∈ v.asIdeal ∧ w.asIdeal.LiesOver v.asIdeal := by
  have hm : (2:𝓞 F) ∈ Ideal.under (𝓞 F) w.asIdeal := by
    rw [Ideal.mem_under,map_ofNat]; exact hw
  exact ⟨⟨Ideal.under (𝓞 F) w.asIdeal,inferInstance,fun e => by rw [e,Ideal.mem_bot] at hm; norm_num at hm⟩,hm,
    (Ideal.liesOver_iff _ _).mpr rfl⟩

theorem restrict_val (v : Place F) (w : Place M) (h : w.asIdeal.LiesOver v.asIdeal)
    (x : F) : w.valuation M (algebraMap F M x) =
    v.valuation F x ^ w.asIdeal.ramificationIdx (𝓞 F) := by
  exact (v.valuation_liesOver M w x).symm

theorem restrict_le (v : Place F) (w : Place M) (h : w.asIdeal.LiesOver v.asIdeal)
    (x y : F) : w.valuation M (algebraMap F M x) ≤ w.valuation M (algebraMap F M y) ↔
    v.valuation F x ≤ v.valuation F y := by
  rw [restrict_val v w h,restrict_val v w h]
  exact pow_le_pow_iff_left₀ zero_le zero_le (Ideal.ramificationIdx_pos (𝓞 F) w.asIdeal).ne'

theorem approx_int (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal) (x : F)
    (hx : w.valuation M (algebraMap F M x) ≤ 1) :
    ∃ a : 𝓞 F, w.valuation M (algebraMap F M x - algebraMap F M (a:F)) ≤ w.valuation M 2 := by
  obtain ⟨v,_,h⟩ := restrict_two w hw F
  have hv : v.valuation F x ≤ 1 := by
    simpa using (restrict_le v w h x 1).mp (by simpa using hx)
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer hv
    (Units.mk0 _ ((v.valuation F).ne_zero_iff.mpr (by norm_num : (2:F) ≠ 0)))
  refine ⟨a,?_⟩
  rw [(w.valuation M).map_sub_swap,← map_sub,← map_ofNat (algebraMap F M) 2,restrict_le v w h]
  exact ha.le

theorem base_place (v : Place K) (hv : (2:𝓞 K) ∈ v.asIdeal) : basePrime = v.asIdeal :=
  base_maximal.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hv)

theorem base_two (v : Place K) (hv : (2:𝓞 K) ∈ v.asIdeal) :
    v.valuation K 2 = exp (-1) := by
  rw [← map_ofNat (algebraMap (𝓞 K) K) 2, v.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by norm_num : (2:𝓞 K) ≠ 0)]
  change exp (-(multiplicity v.asIdeal basePrime : ℤ)) = _
  rw [base_place v hv,
    v.irreducible.multiplicity_self]
  simp

theorem degree_bound (v : Place K) (w : Place M) [Algebra K M]
    (h : w.asIdeal.LiesOver v.asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 K) ≤ Module.finrank K M := by
  classical
  let _ := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 M))
  let q : v.asIdeal.primesOver (𝓞 M) := ⟨w.asIdeal,w.isPrime,h⟩
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M,← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal]
  exact (Nat.le_mul_of_pos_right _ (w.asIdeal.inertiaDeg_pos (𝓞 K))).trans
    (Finset.single_le_sum (f := fun i : v.asIdeal.primesOver (𝓞 M) =>
      i.val.ramificationIdx (𝓞 K) * i.val.inertiaDeg (𝓞 K)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))

end

section
open Polynomial IntermediateField

variable {M : Type} [Field M] [NumberField M] [Algebra K M]

/-- Restrict first to the point field, then to the cubic field. The exponents
of both coordinates are multiples of the same ramification index r. -/
theorem value_step (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    (E : IntermediateField K M) (hd : Module.finrank K E ≤ 5)
    (x y : E) (hx : (x:M) ≠ 0) (hy : (y:M) ≠ 0) :
    ∃ r d m n : ℤ, 0 < r ∧ d ≤ 5 ∧ w.valuation M 2 = exp (-(r*d)) ∧
      w.valuation M (x:M) = exp (r*m) ∧ w.valuation M (y:M) = exp (r*n) := by
  let _ : NumberField E := NumberField.of_module_finite K E
  obtain ⟨q,hq,h⟩ := restrict_two w hw E
  obtain ⟨p,hp,h'⟩ := restrict_two q hq K
  let r := w.asIdeal.ramificationIdx (𝓞 E)
  let d := q.asIdeal.ramificationIdx (𝓞 K)
  have hr : 0 < r := Ideal.ramificationIdx_pos _ _
  have hd' : d ≤ 5 := (degree_bound p q h').trans hd
  refine ⟨r,d,log (q.valuation E x),log (q.valuation E y),by exact_mod_cast hr,
    by exact_mod_cast hd',?_,?_,?_⟩
  · have he : q.valuation E 2 = exp (-(d:ℤ)) := by
      rw [← map_ofNat (algebraMap K E) 2,restrict_val p q h',base_two p hp,exp_pow]
      simp [d]
    rw [← map_ofNat (algebraMap E M) 2,restrict_val q w h,he,exp_pow,mul_neg]
  · rw [← exp_pow, exp_log ((q.valuation E).ne_zero_iff.mpr
      (show x ≠ 0 from fun e => hx (by simp [e])))]
    exact restrict_val q w h x
  · rw [← exp_pow, exp_log ((q.valuation E).ne_zero_iff.mpr
      (show y ≠ 0 from fun e => hy (by simp [e])))]
    exact restrict_val q w h y

set_option maxHeartbeats 600000 in
theorem root_sizes (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    {u : K[X]} (hu : u.Monic) (hd : u.natDegree ≤ 5) (g : K[X]) (x : M)
    (hx : aeval x u = 0) (hy : aeval x g ≠ 0)
    {a b : M} {e : ℤ} (he : 0 < e) (h2 : w.valuation M 2 = exp (-11*e))
    (ha : w.valuation M a = 1) (hb : w.valuation M b = 1)
    (hc : (aeval x g)^2 = a+4*b*x^11) :
    ∃ X Y : ℤ, w.valuation M x ≤ exp X ∧ w.valuation M (aeval x g) = exp Y ∧ Sizes e X Y := by
  by_cases hz : x = 0
  · have ht := congrArg (w.valuation M) hc
    rw [map_pow,show a+4*b*x^11=a by simp [hz],ha] at ht
    refine ⟨0,0,by simp [hz],?_,Or.inl ⟨le_rfl,rfl⟩⟩
    rw [exp_zero]
    exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ) ≠ 0)).mp (by rw [ht,one_pow])
  let E := K⟮x⟯
  have hd' : Module.finrank K E ≤ 5 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)]
    exact (natDegree_le_of_dvd (minpoly.dvd K x hx) hu.ne_zero).trans hd
  let z : E := ⟨x,mem_adjoin_simple_self K x⟩
  have hval : (↑(aeval z g) : M) = aeval x g := (aeval_algHom_apply E.val z g).symm
  obtain ⟨r,d,m,n,hr,h5,hv,hx',hy'⟩ := value_step w hw E hd' z (aeval z g) hz (hval.symm ▸ hy)
  rw [hval] at hy'
  have heq : r*d = 11*e := by rw [h2,exp_inj] at hv; omega
  exact ⟨_,_,hx'.le,hy',sizes_of_curve _ he hr h5 heq h2 ha hb hc hx' hy'⟩

omit [Algebra K M] in
theorem pi_size (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    {θ c : M} (hc : w.valuation M c = 1) (ht : (2*θ^5)^2*θ = c) :
    ∃ e : ℤ, 0 < e ∧ w.valuation M 2 = exp (-11*e) ∧ w.valuation M (2*θ^5) = exp (-e) := by
  have hn : θ ≠ 0 := by
    intro h
    rw [← ht,h,mul_zero,map_zero] at hc
    exact zero_ne_one hc
  let v := w.valuation M
  have h2 : v 2 = exp (log (v 2)) := (exp_log (v.ne_zero_iff.mpr (by norm_num))).symm
  have hθ : v θ = exp (log (v θ)) := (exp_log (v.ne_zero_iff.mpr hn)).symm
  generalize log (v 2) = A at h2
  generalize log (v θ) = B at hθ
  have hh : v ((2*θ^5)^2*θ) = 1 := ht.symm ▸ hc
  have hl : v 2 < 1 := two_lt w hw
  rw [h2,← exp_zero,exp_lt_exp] at hl
  rw [map_mul,map_pow,map_mul,map_pow,h2,hθ,exp_pow,← exp_add,exp_pow,← exp_add,
    ← exp_zero,exp_inj] at hh
  refine ⟨-(A+5*B),by omega,h2.trans (congrArg exp (by omega)),?_⟩
  change v (2*θ^5) = _
  rw [map_mul,map_pow,h2,hθ,exp_pow,← exp_add,exp_inj]
  omega

end

section
section
variable {F M : Type} [Field F] [Field M] {v : Valuation M ℤᵐ⁰}
  {i : F →+* M} {x y : M}

/-- A congruence modulo two with a locally integral square root in F. -/
def Sqr (i : F →+* M) (v : Valuation M ℤᵐ⁰) (x : M) : Prop :=
  ∃ z : F, v (i z) ≤ 1 ∧ v (x - (i z)^2) ≤ v 2

theorem Sqr.close (h : Sqr i v x) (he : v (y-x) ≤ v 2) : Sqr i v y := by
  obtain ⟨z,hz,ha⟩ := h
  exact ⟨z,hz,by simpa only [sub_add_sub_cancel] using v.map_add_le he ha⟩

theorem Sqr.bound (h : Sqr i v x) (h2 : v 2 ≤ 1) : v x ≤ 1 := by
  obtain ⟨z,hz,ha⟩ := h
  have he := v.map_add_le (ha.trans h2)
    (show v ((i z)^2) ≤ 1 by rw [map_pow]; exact pow_le_one₀ zero_le hz)
  rwa [sub_add_cancel] at he

theorem Sqr.add (hx : Sqr i v x) (hy : Sqr i v y) : Sqr i v (x+y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨a+b,by rw [map_add]; exact v.map_add_le ha hb,?_⟩
  rw [map_add,show x+y-(i a+i b)^2 = (x-(i a)^2)+(y-(i b)^2)-2*i a*i b by ring]
  apply v.map_sub_le (v.map_add_le he hf)
  rw [map_mul,map_mul]
  exact (mul_le_mul (mul_le_mul_right ha _) hb zero_le zero_le).trans (by simp)

theorem Sqr.mul (hx : Sqr i v x) (hy : Sqr i v y) (h2 : v 2 ≤ 1) : Sqr i v (x*y) := by
  have hv := hy.bound h2
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨a*b,by rw [map_mul,map_mul]; exact (mul_le_mul ha hb zero_le zero_le).trans (by simp),?_⟩
  rw [map_mul,show x*y-(i a*i b)^2 = (x-(i a)^2)*y+(i a)^2*(y-(i b)^2) by ring]
  apply v.map_add_le
  · rw [map_mul]; exact (mul_le_mul he hv zero_le zero_le).trans (by simp)
  rw [map_mul,map_pow]
  exact (mul_le_mul (pow_le_one₀ zero_le ha) hf zero_le zero_le).trans (by simp)

theorem Sqr.sq (a : F) (ha : v (i a) ≤ 1) : Sqr i v ((i a)^2) :=
  ⟨a,ha,by simp⟩

theorem Sqr.pow (hx : Sqr i v x) (h2 : v 2 ≤ 1) (n : ℕ) : Sqr i v (x^n) := by
  induction n with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx h2

end

variable {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]

theorem base_sqr [Algebra K M] (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    (x : K) (hx : w.valuation M (algebraMap K M x) ≤ 1) :
    Sqr (algebraMap K M) (w.valuation M) (algebraMap K M x) := by
  let i := algebraMap K M
  let v := w.valuation M
  obtain ⟨r,hr⟩ := approx_int w hw x hx
  obtain ⟨p,_,hp⟩ := restrict_two w hw K
  have hb (a : 𝓞 K) : v (i (a:K)) ≤ 1 := by
    rw [show v (i (a:K)) = _ from restrict_val p w hp _]
    exact pow_le_one₀ zero_le (p.valuation_le_one a)
  have hd : r^8-r ∈ basePrime := Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_sub,map_pow,sub_eq_zero]; exact base_frob r)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hd
  apply Sqr.close _ hr
  refine ⟨(r:K)^4,by rw [map_pow,map_pow]; exact pow_le_one₀ zero_le (hb r),?_⟩
  have h : i (r:K)^8-i (r:K) = 2*i (d:K) := by
    simpa only [map_sub,map_pow,map_mul,map_ofNat] using!
      congrArg (i.comp (algebraMap (𝓞 K) K)) hd
  change v (i (r:K) - i ((r:K)^4)^2) ≤ v 2
  rw [map_pow,← pow_mul,v.map_sub_swap,show 4*2=8 by decide,h,map_mul]
  exact (mul_le_mul_right (hb d) _).trans (by simp)

theorem red_unit (hu : UniqueTwo F) (v : Place F) (hv : (2:𝓞 F) ∈ v.asIdeal)
    {a : 𝓞 F} (ha : v.valuation F (a:F) = 1) : IsUnit (red F a) := by
  have hn : a ∉ v.asIdeal := by
    rw [RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap] at ha
    exact (v.intValuation_eq_one_iff_mem_primeCompl a).mp ha
  by_contra h
  obtain ⟨P,hp,hl⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top h)
  let Q := Ideal.comap (red F) P
  have hm : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective (red F) Ideal.Quotient.mk_surjective
  have h2 : (2:𝓞 F) ∈ Q := by
    change red F 2 ∈ P
    rw [show red F 2 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))]
    exact P.zero_mem
  apply hn
  rw [← hu v hv Q hm h2]
  exact (Ideal.span_singleton_le_iff_mem P).mp hl

/-- Clear the denominator of the difference divided by two. Squaring the
denominator preserves the square class, and uniqueness of the dyadic prime
turns a local unit into a unit in the quotient modulo two. -/
theorem clear_square (hu : UniqueTwo F) (v : Place F) (hv : (2:𝓞 F) ∈ v.asIdeal)
    (x z : F) (r : 𝓞 F) (hx : v.valuation F (x*z^2) = 1)
    (hr : v.valuation F (x*z^2-(r:F)^2) ≤ v.valuation F 2) :
    SquareModTwo x := by
  let V := v.valuation F
  let i := algebraMap (𝓞 F) F
  have hn : x*z^2 ≠ 0 := V.ne_zero_iff.mp (by rw [show V (x*z^2) = 1 from hx]; exact one_ne_zero)
  have hz : z ≠ 0 := fun e => hn (by simp [e])
  have h2 : (2:F) ≠ 0 := by norm_num
  have h : V ((x*z^2-i r^2)/2) ≤ 1 := by
    rw [Valuation.map_div]
    exact (div_le_div_of_nonneg_right hr zero_le).trans (div_self (V.ne_zero_iff.mpr h2)).le
  obtain ⟨a,d,hd⟩ := v.exists_primeCompl_mul_eq_of_integer _ h
  have hd1 : V (i d.val) = 1 := by
    rw [show V (i d.val) = _ from v.valuation_of_algebraMap d.val]
    exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.prop
  have hd0 := V.ne_zero_iff.mp (hd1.symm ▸ one_ne_zero : V (i d.val) ≠ 0)
  let R := (r*d.val)^2+2*a*d.val
  have he : x*(z*i d.val)^2 = i R := by
    change (x*z^2-i r^2)/2*i d.val = i a at hd
    dsimp only [R]
    rw [map_add,map_pow,map_mul,map_mul,map_mul,map_ofNat,← hd]
    ring
  have huR : IsUnit (red F R) := by
    apply red_unit hu v hv
    change V (i R) = 1
    rw [← he,mul_pow,← mul_assoc,map_mul,map_pow,hd1,show V (x*z^2) = 1 from hx,one_pow,one_mul]
  have hre : red F R = red F (r*d.val)^2 := by
    dsimp only [R]
    rw [map_add,map_pow,map_mul,map_mul,map_mul,show red F 2 = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    ring
  rw [hre] at huR
  have hu' := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp huR
  exact square_of_scaled (left_ne_zero_of_mul hn) (mul_ne_zero hz hd0) (r := R) he hu'.unit hre

theorem finish_square [Algebra F M] (hu : UniqueTwo F) (w : Place M)
    (hw : (2:𝓞 M) ∈ w.asIdeal) {x z : F}
    (hx : w.valuation M (algebraMap F M (x*z^2)) = 1)
    (hs : Sqr (algebraMap F M) (w.valuation M) (algebraMap F M (x*z^2))) :
    SquareModTwo x := by
  let i := algebraMap F M
  let V := w.valuation M
  obtain ⟨v,hv,h⟩ := restrict_two w hw F
  obtain ⟨y,hy,he⟩ := hs
  obtain ⟨r,hr⟩ := approx_int w hw y hy
  have hr1 : V (i (r:F)) ≤ 1 := by
    have := V.map_sub_le hy (hr.trans (two_lt w hw).le)
    rwa [sub_sub_cancel] at this
  apply clear_square hu v hv x z r
  · apply le_antisymm
    · simpa only [map_one] using (restrict_le v w h (x*z^2) 1).mp (by rw [hx,map_one,map_one])
    · simpa only [map_one] using (restrict_le v w h 1 (x*z^2)).mp (by rw [hx,map_one,map_one])
  rw [← restrict_le v w h, map_sub,map_pow,map_ofNat]
  have hd : V (i y ^ 2 - i (r:F)^2) ≤ V 2 := by
    rw [sq_sub_sq,map_mul]
    exact (mul_le_mul (V.map_add_le hy hr1) hr zero_le zero_le).trans (by rw [one_mul])
  simpa only [i,V,sub_add_sub_cancel] using V.map_add_le he hd

end

section
open Polynomial

variable {M L : Type} [Field M] [Field L] [Algebra K M]

def line (c x y : M) : M[X] := C ((4*x^11-c)/y^2) + X*C (x/y^2)

omit [Algebra K M] in
theorem line_eval (c x y π : M) : (line c x y).eval (π^2) = approx π c x y := by
  rw [line,eval_add,eval_mul,eval_X,eval_C,eval_C,approx_eq]

omit [Algebra K M] in
theorem prod_bounds (v : Valuation M ℤᵐ⁰) (c : M) (f : M → M) (s : Multiset M)
    (h : ∀ x ∈ s, v ((4*x^11-c)/(f x)^2) ≤ 1 ∧ v (x/(f x)^2) ≤ 1) (n : ℕ) :
    v (((s.map (fun x => line c x (f x))).prod).coeff n) ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split <;> simp
  | cons x s ih =>
    obtain ⟨ha,hb⟩ := h x (Multiset.mem_cons_self _ _)
    have ht := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    rw [Multiset.map_cons,Multiset.prod_cons,line,add_mul,mul_assoc,coeff_add,coeff_C_mul]
    apply v.map_add_le
    · rw [map_mul]; exact (mul_le_mul ha (ht n) zero_le zero_le).trans (by simp)
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul,coeff_C_mul,map_mul]
      exact (mul_le_mul hb (ht n) zero_le zero_le).trans (by simp)

theorem roots_fixed {u : K[X]} (hs : (u.map (algebraMap K M)).Splits) (σ : M ≃ₐ[K] M) :
    (u.aroots M).map σ = u.aroots M := by
  let j : M →+* M := σ.toRingEquiv.toRingHom
  have he : j.comp (algebraMap K M) = algebraMap K M := RingHom.ext σ.commutes
  change ((u.map (algebraMap K M)).roots).map j = _
  rw [← hs.roots_map,Polynomial.map_map,he]

/-- The product of the linear approximations gives the norm polynomial.
The full Galois group permutes the factors, so every coefficient lies in K. -/
theorem prod_coeff [IsGalois K M] [Module.Finite K M]
    {u : K[X]} (hs : (u.map (algebraMap K M)).Splits) (c : K) (g : K[X]) (n : ℕ) :
    ∃ a : K, algebraMap K M a =
      (((u.aroots M).map fun x => line (algebraMap K M c) x (aeval x g)).prod).coeff n := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr
  intro σ
  let j : M →+* M := σ.toRingEquiv.toRingHom
  let f := fun x : M => line (algebraMap K M c) x (aeval x g)
  have h : (Polynomial.map j) ∘ f = f ∘ σ := by
    funext x
    have hc : j (algebraMap K M c) = algebraMap K M c := σ.commutes c
    have hg : j (aeval x g) = aeval (σ x) g := (aeval_algHom_apply σ x g).symm
    simp only [Function.comp_apply,f,line,Polynomial.map_add,Polynomial.map_mul,
      map_C,map_X,map_div₀,map_sub,map_mul,map_ofNat,map_pow,hc,hg]
    rfl
  change j (((u.aroots M).map f).prod.coeff n) = _
  rw [← coeff_map,Polynomial.map_multiset_prod,Multiset.map_map,h,← Multiset.map_map,
    roots_fixed hs σ]

variable [Algebra K L] [Algebra L M] [IsScalarTower K L M]

/-- The scale also involves the curve root. Its product is fixed by the
Galois group over L, giving a single scaling element of L. -/
theorem prod_scale [IsGalois K M] [Module.Finite K M]
    {u : K[X]} (hs : (u.map (algebraMap K M)).Splits) (π : L) (s : K) (g : K[X]) :
    ∃ z : L, algebraMap L M z = ((u.aroots M).map fun x =>
      scale (algebraMap L M π) (algebraMap K M s) x (aeval x g)).prod := by
  let _ := IsGalois.tower_top_of_isGalois K L M
  let _ := Module.Finite.of_restrictScalars_finite K L M
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := L) _).mpr
  intro σ
  let τ := σ.restrictScalars K
  let f := fun x : M => scale (algebraMap L M π) (algebraMap K M s) x (aeval x g)
  have he : σ ∘ f = f ∘ τ := by
    funext x
    have hc : σ (algebraMap K M s) = algebraMap K M s := τ.commutes s
    have hg : σ (aeval x g) = aeval (τ x) g := (aeval_algHom_apply τ x g).symm
    simp only [Function.comp_apply,f,scale,map_add,map_div₀,map_pow,map_mul,map_ofNat,
      map_one,σ.commutes,hc,hg]
    rfl
  change σ (((u.aroots M).map f).prod) = _
  rw [map_multiset_prod σ,Multiset.map_map,he,← Multiset.map_map,roots_fixed hs τ]

theorem base_lift [NumberField M] (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    (L : Type) [Field L] [Algebra K L] [Algebra L M] [IsScalarTower K L M]
    (x : K) (hx : w.valuation M (algebraMap K M x) ≤ 1) :
    Sqr (algebraMap L M) (w.valuation M) (algebraMap K M x) := by
  obtain ⟨z,hz,he⟩ := base_sqr w hw x hx
  exact ⟨algebraMap K L z,by rwa [← IsScalarTower.algebraMap_apply],
    by rwa [← IsScalarTower.algebraMap_apply]⟩

theorem eval_sqr [NumberField M] (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    (π : L) (hπ : w.valuation M (algebraMap L M π) ≤ 1)
    (P : M[X]) (hb : ∀ n, w.valuation M (P.coeff n) ≤ 1)
    (hc : ∀ n, ∃ a : K, algebraMap K M a = P.coeff n) :
    Sqr (algebraMap L M) (w.valuation M) (P.eval ((algebraMap L M π)^2)) := by
  classical
  rw [eval_eq_sum,Polynomial.sum]
  induction P.support using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨0,by simp,by simp⟩
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    apply Sqr.add _ ih
    have h : Sqr (algebraMap L M) (w.valuation M) (P.coeff n) := by
      obtain ⟨a,ha⟩ := hc n
      rw [← ha]
      exact base_lift w hw L a (ha.symm ▸ hb n)
    exact h.mul ((Sqr.sq π hπ).pow (two_lt w hw).le n) (two_lt w hw).le

end

section
open Polynomial

variable {M L : Type} [Field M] [Field L]

theorem unit_product (v : Valuation M ℤᵐ⁰) (h2 : v 2 < 1)
    (s : Multiset M) (f g : M → M) (h : ∀ x ∈ s, v (g x) = 1 ∧ v (f x-g x) ≤ v 2) :
    v (s.map f).prod = 1 ∧ v ((s.map f).prod - (s.map g).prod) ≤ v 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    obtain ⟨ha,hb⟩ := h x (Multiset.mem_cons_self _ _)
    obtain ⟨hc,hd⟩ := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    have hf : v (f x) = 1 := by
      have he := v.map_add_eq_of_lt_right (show v (f x-g x) < v (g x) from
        hb.trans_lt (h2.trans_eq ha.symm))
      rwa [sub_add_cancel,ha] at he
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    refine ⟨by rw [map_mul,hf,hc,one_mul],?_⟩
    rw [show f x*(s.map f).prod-g x*(s.map g).prod =
      (f x-g x)*(s.map f).prod + g x*((s.map f).prod-(s.map g).prod) by ring]
    apply v.map_add_le
    · rwa [map_mul,hc,mul_one]
    rwa [map_mul,ha,one_mul]

variable [Algebra K M] [Algebra K L] [Algebra L M] [IsScalarTower K L M]

theorem prod_diff {u : K[X]} (hs : (u.map (algebraMap K M)).Splits)
    (hu : u.Monic) (θ : L) :
    ((u.aroots M).map fun x => x-algebraMap L M θ).prod =
      algebraMap L M ((-1)^u.natDegree * aeval θ u) := by
  have he : algebraMap L M (aeval θ u) = aeval (algebraMap L M θ) u :=
    (aeval_algHom_apply (IsScalarTower.toAlgHom K L M) θ u).symm
  have hn : (u.aroots M).card = u.natDegree :=
    hs.natDegree_eq_card_roots.symm.trans (natDegree_map _)
  rw [map_mul,he,map_pow,map_neg,map_one,hs.aeval_eq_prod_aroots_of_monic hu]
  let s := (u.aroots M).map fun x => algebraMap L M θ-x
  have h := Multiset.prod_map_neg s
  dsimp only [s] at h
  rw [Multiset.card_map,hn,Multiset.map_map] at h
  simpa only [Function.comp_def,neg_sub] using h

def AtTwo (a : K) : Prop :=
  ∀ v : Place K, (2:𝓞 K) ∈ v.asIdeal → v.valuation K a = 1

variable [NumberField M]

theorem AtTwo.up {a : K} (h : AtTwo a) (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal) :
    w.valuation M (algebraMap K M a) = 1 := by
  obtain ⟨p,hp,h'⟩ := restrict_two w hw K
  rw [restrict_val p w h',h p hp,one_pow]

omit [NumberField M] in
theorem curve_root {p u g : K[X]} (hu : IsCoprime p u) (hg : u ∣ p-g^2)
    {x : M} (hx : aeval x u = 0) :
    (aeval x g)^2 = aeval x p ∧ aeval x g ≠ 0 := by
  have h := map_dvd (aeval x) hg
  rw [hx,zero_dvd_iff,map_sub,map_pow,sub_eq_zero] at h
  have hn := (hu.map (aeval x).toRingHom).ne_zero_or_ne_zero.resolve_right (not_not.mpr hx)
  exact ⟨h.symm,fun e => hn (by change aeval x p = 0; rw [h,e]; simp)⟩

variable [Module.Finite K M] [IsGalois K M]

set_option maxHeartbeats 600000 in
theorem prod_normalized (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    {u : K[X]} (hs : (u.map (algebraMap K M)).Splits) (hu : u.Monic) (g : K[X])
    (θ π : L) (c s : K) (hπ : w.valuation M (algebraMap L M π) ≤ 1)
    (hb : ∀ x ∈ u.aroots M,
      w.valuation M ((4*x^11-algebraMap K M c)/(aeval x g)^2) ≤ 1 ∧
      w.valuation M (x/(aeval x g)^2) ≤ 1)
    (hh : ∀ x ∈ u.aroots M,
      w.valuation M (approx (algebraMap L M π) (algebraMap K M c) x (aeval x g)) = 1 ∧
      w.valuation M ((x-algebraMap L M θ) *
        scale (algebraMap L M π) (algebraMap K M s) x (aeval x g)^2 -
        approx (algebraMap L M π) (algebraMap K M c) x (aeval x g)) ≤ w.valuation M 2) :
    ∃ z : L, w.valuation M (algebraMap L M ((-1)^u.natDegree * aeval θ u * z^2)) = 1 ∧
      Sqr (algebraMap L M) (w.valuation M)
        (algebraMap L M ((-1)^u.natDegree * aeval θ u * z^2)) := by
  let i := algebraMap L M
  let j := algebraMap K M
  let f := fun x : M => scale (i π) (j s) x (aeval x g)
  let P := ((u.aroots M).map fun x => line (j c) x (aeval x g)).prod
  have hP := eval_sqr w hw π hπ P (prod_bounds _ _ _ _ hb) (prod_coeff hs c g)
  dsimp only [P] at hP
  rw [eval_multiset_prod,Multiset.map_map] at hP
  simp only [Function.comp_def,line_eval] at hP
  obtain ⟨z,hz⟩ := prod_scale hs π s g
  have h := unit_product (w.valuation M) (two_lt w hw) (u.aroots M)
    (fun x => (x-i θ)*f x^2) (fun x => approx (i π) (j c) x (aeval x g)) hh
  change i z = ((u.aroots M).map f).prod at hz
  dsimp only [i] at h hz
  rw [Multiset.prod_map_mul,Multiset.prod_map_pow,prod_diff hs hu,← hz,
    ← map_pow,← map_mul] at h
  exact ⟨z,h.1,hP.close h.2⟩

end

section
open Polynomial

variable {L M : Type} [Field L] [Field M] [NumberField M]
  [Algebra K M] [Algebra K L] [Algebra L M] [IsScalarTower K L M]
  [Module.Finite K M] [IsGalois K M]

set_option maxHeartbeats 1000000 in
theorem curve_normal (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    {p u g : K[X]} (hs : (u.map (algebraMap K M)).Splits) (hu : u.Monic)
    (hcop : IsCoprime p u) (hg : u ∣ p-g^2) (hd : u.natDegree ≤ 5)
    {a b : K} (hp : p = C a + C (4*b)*X^11) (ha : AtTwo a) (hb : AtTwo b)
    (θ : L) (ht : aeval θ p = 0) :
    ∃ z : L, w.valuation M (algebraMap L M ((-1)^u.natDegree * aeval θ u * z^2)) = 1 ∧
      Sqr (algebraMap L M) (w.valuation M)
        (algebraMap L M ((-1)^u.natDegree * aeval θ u * z^2)) := by
  let j := algebraMap K M
  let i := algebraMap L M
  let V := w.valuation M
  let c := -a/b
  let π := 2*θ^5
  have ha' : V (j a) = 1 := ha.up w hw
  have hb' : V (j b) = 1 := hb.up w hw
  have hb0 : j b ≠ 0 := V.ne_zero_iff.mp (by rw [hb']; exact one_ne_zero)
  have hc : V (j c) = 1 := by
    dsimp only [c]
    rw [map_div₀,map_neg,Valuation.map_div,Valuation.map_neg,ha',hb',div_one]
  have ht' : (2*(i θ)^5)^2*i θ = j c := by
    have h : aeval (i θ) p = 0 := (aeval_algHom_apply
      (IsScalarTower.toAlgHom K L M) θ p).trans (by rw [ht,map_zero])
    rw [hp,map_add,aeval_C,map_mul,aeval_C,map_mul,map_ofNat,map_pow,aeval_X] at h
    dsimp only [c]
    rw [map_div₀,map_neg,eq_div_iff hb0]
    change j a + 4*j b*(i θ)^11 = 0 at h
    linear_combination h
  obtain ⟨e,he,h2,hπ⟩ := pi_size w hw hc ht'
  have hπ' : V (i π) = exp (-e) := by
    dsimp only [π]; rw [map_mul,map_ofNat,map_pow]; exact hπ
  have hπ0 : i π ≠ 0 := exp_ne V hπ'
  have hθ : j c/(i π)^2 = i θ := by
    rw [div_eq_iff (pow_ne_zero _ hπ0),mul_comm]
    dsimp only [π]
    rw [map_mul,map_ofNat,map_pow]
    exact ht'.symm
  obtain ⟨s,hs1,hs2⟩ := base_sqr w hw (-(c*b))
    (by rw [map_neg,map_mul,Valuation.map_neg,map_mul]; exact (mul_le_mul hc.le hb'.le
      zero_le zero_le).trans (by simp))
  have hsq : V ((j s)^2+j c*j b) ≤ V 2 := by
    change V (j (-(c*b))-(j s)^2) ≤ V 2 at hs2
    rw [map_neg,map_mul,V.map_sub_swap,sub_neg_eq_add] at hs2
    exact hs2
  have hx (x : M) (h : x ∈ u.aroots M) :
      (aeval x g)^2 = j a + 4*j b*x^11 ∧
      ∃ X Y : ℤ, V x ≤ exp X ∧ V (aeval x g) = exp Y ∧ Sizes e X Y := by
    have hz := (mem_aroots.mp h).2
    obtain ⟨h₁,h₂⟩ := curve_root hcop hg hz
    rw [hp,map_add,aeval_C,map_mul,aeval_C,map_mul,map_ofNat,map_pow,aeval_X] at h₁
    exact ⟨h₁,root_sizes w hw hu hd g x hz h₂ he h2 ha' hb' h₁⟩
  refine prod_normalized w hw hs hu g θ π c s ?_ ?_ ?_
  · change V (i π) ≤ 1
    rw [hπ',← exp_zero,exp_le_exp]
    omega
  · intro x h
    obtain ⟨_,X,Y,hX,hY,hsz⟩ := hx x h
    exact coefficient_bounds V he h2 hc hX hY hsz
  intro x h
  obtain ⟨hc',X,Y,hX,hY,hsz⟩ := hx x h
  have H := normalized V he h2 hπ' hc ha' hb' hc' hX hY hsz hs1 hsq
  rw [hθ] at H
  exact H

variable [NumberField L]

theorem split_result (w : Place M) (hw : (2:𝓞 M) ∈ w.asIdeal)
    {p u g : K[X]} (hs : (u.map (algebraMap K M)).Splits) (hu : u.Monic)
    (hcop : IsCoprime p u) (hg : u ∣ p-g^2) (hd : u.natDegree ≤ 5)
    {a b : K} (hp : p = C a + C (4*b)*X^11) (ha : AtTwo a) (hb : AtTwo b)
    (θ : L) (ht : aeval θ p = 0) (hU : UniqueTwo L) (k : K) (hk : AtTwo k)
    {x l : L} (hl : l ≠ 0)
    (hx : x = (-1)^u.natDegree * aeval θ u * (algebraMap K L k)^u.natDegree * l^2) :
    SquareModTwo x := by
  obtain ⟨z,hz,hsq⟩ := curve_normal w hw hs hu hcop hg hd hp ha hb θ ht
  have h1 := hk.up w hw
  have h := (base_lift w hw L k h1.le).pow (two_lt w hw).le u.natDegree
  have he : algebraMap L M (x*(z/l)^2) =
      algebraMap L M ((-1)^u.natDegree * aeval θ u * z^2) * (algebraMap K M k)^u.natDegree := by
    rw [hx,IsScalarTower.algebraMap_apply K L M,← map_pow (algebraMap L M),← map_mul]
    congr 1
    field_simp
  apply finish_square hU w hw (z := z/l)
  · rw [he,map_mul,map_pow,hz,h1,one_pow,one_mul]
  rw [he]
  exact hsq.mul h (two_lt w hw).le

set_option maxHeartbeats 800000 in
theorem local_result {p u g : K[X]} [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
    (hpdeg : p.natDegree = 11) (hu : u.Monic) (hcop : IsCoprime p u)
    (hg : u ∣ p-g^2) (hd : u.natDegree ≤ 5)
    {a b : K} (hp : p = C a + C (4*b)*X^11) (ha : AtTwo a) (hb : AtTwo b)
    (hU : UniqueTwo (AdjoinRoot p)) (k : K) (hk : AtTwo k)
    {x l : AdjoinRoot p} (hl : l ≠ 0)
    (hx : x = (-1)^u.natDegree * AdjoinRoot.mk p u *
      (algebraMap K (AdjoinRoot p) k)^u.natDegree * l^2) : SquareModTwo x := by
  let E := (p*u).SplittingField
  let _ : NumberField E := NumberField.of_module_finite K E
  let _ : IsGalois K E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hp₀ : Irreducible p := Fact.out
  have hn : ((p*u).map (algebraMap K E)) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero hp₀.ne_zero hu.ne_zero)
  have hs : ((p*u).map (algebraMap K E)).Splits := SplittingField.splits _
  have hsp := hs.of_dvd hn (Polynomial.map_dvd (algebraMap K E) (dvd_mul_right p u))
  have hsu := hs.of_dvd hn (Polynomial.map_dvd (algebraMap K E) (dvd_mul_left u p))
  obtain ⟨r,hr⟩ := hsp.exists_eval_eq_zero (degree_ne_of_natDegree_ne
    (by rw [natDegree_map,hpdeg]; decide))
  rw [eval_map] at hr
  let i := AdjoinRoot.lift (algebraMap K E) r hr
  let _ : Algebra (AdjoinRoot p) E := i.toAlgebra
  let _ : IsScalarTower K (AdjoinRoot p) E := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => (AdjoinRoot.lift_of hr (x := x)).symm))
  obtain ⟨w,hw⟩ := exists_two E
  apply split_result w hw hsu hu hcop hg hd hp ha hb (AdjoinRoot.root p) _ hU k hk hl
  · rwa [AdjoinRoot.aeval_eq]
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

end

open Polynomial

theorem at_one : AtTwo 1 := fun v _ => map_one (v.valuation K)

theorem at_factor {a b : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (h : AtTwo (a*b)) :
    AtTwo a := by
  intro v hv
  have ha' : v.valuation K a ≤ 1 := v.valuation_le_one (⟨a,ha⟩ : 𝓞 K)
  have hb' : v.valuation K b ≤ 1 := v.valuation_le_one (⟨b,hb⟩ : 𝓞 K)
  have he := h v hv
  rw [map_mul] at he
  exact le_antisymm ha' (he.symm.le.trans
    ((mul_le_mul_right hb' _).trans (by rw [mul_one])))

theorem at_C : AtTwo Descent.uC := by
  apply at_factor (b := -2*t^2+t+2)
  · exact ((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add (isIntegral_natCast 2)
  · exact ((((isIntegral_natCast 2).neg.mul (t_int.pow 2))).add t_int).add (isIntegral_natCast 2)
  rw [Descent.invC]
  exact at_one

theorem at_D4 : AtTwo (-Descent.uD) := by
  have h : AtTwo Descent.uD := by
    apply at_factor (b := t^2-4*t-2)
    · exact (((isIntegral_natCast 20).mul (t_int.pow 2)).add
        ((isIntegral_natCast 11).mul t_int)).sub (isIntegral_natCast 45)
    · exact ((t_int.pow 2).sub ((isIntegral_natCast 4).mul t_int)).sub (isIntegral_natCast 2)
    rw [Descent.invD]
    exact at_one
  intro v hv
  rw [Valuation.map_neg,h v hv]

theorem at_seven : AtTwo 7 := by
  intro v hv
  have h : (7:𝓞 K) ∉ v.asIdeal := by
    intro hx
    have he := v.asIdeal.sub_mem hx (v.asIdeal.mul_mem_left 3 hv)
    rw [show (7:𝓞 K)-3*2=1 by norm_num] at he
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
  rw [← map_ofNat (algebraMap (𝓞 K) K) 7,v.valuation_of_algebraMap]
  exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr h

theorem at_D0 : AtTwo (-((4*t^2+12*t+9)/7)) := by
  have ht : AtTwo (2*t+3) := by
    apply at_factor (b := -4*t^2+2*t+5)
    · exact ((isIntegral_natCast 2).mul t_int).add (isIntegral_natCast 3)
    · exact (((isIntegral_natCast 4).neg.mul (t_int.pow 2)).add
        ((isIntegral_natCast 2).mul t_int)).add (isIntegral_natCast 5)
    rw [show (2*t+3)*(-4*t^2+2*t+5) = 7 by linear_combination -8*cubic]
    exact at_seven
  intro v hv
  rw [show 4*t^2+12*t+9=(2*t+3)^2 by ring,Valuation.map_neg,Valuation.map_div,
    map_pow,ht v hv,at_seven v hv,one_pow,div_one]

theorem adjusted {p u g : K[X]} [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
    {b : K} (hp : p = C 1 + C (4*b)*X^11) (hb : AtTwo b)
    (hdp : p.natDegree = 11) (hl : p.leadingCoeff = 4*b)
    (hU : UniqueTwo (AdjoinRoot p))
    (hu : u.Monic) (hcop : IsCoprime p u) (hg : u ∣ p-g^2) (hd : u.natDegree ≤ 5) :
    SquareModTwo (AdjoinRoot.mk p (Descent.adjust p u)) := by
  apply local_result hdp hu hcop hg hd hp at_one hb hU b hb
    (l := 2^u.natDegree) (pow_ne_zero _ (by norm_num))
  rw [Descent.adjust,hu.leadingCoeff,one_mul,hl,map_mul]
  change AdjoinRoot.mk p u * algebraMap K (AdjoinRoot p) ((-(4*b))^u.natDegree) = _
  rw [map_pow,map_neg,map_mul,map_ofNat,show (4:AdjoinRoot p)=2^2 by norm_num,
    ← neg_one_mul (2^2 * _),mul_pow,mul_pow,pow_right_comm (2:AdjoinRoot p) 2]
  ring

theorem local_C : LocalC := by
  intro u g hu hc hg hd
  apply adjusted (b := Descent.uC) _ at_C Descent.c3_degree Descent.c3_leading _ hu hc hg hd
  · simp [c3,Descent.uC]
  intro v hv
  simpa using (Descent.unique_above v (p := 2) (Or.inl rfl) (by simpa using hv)).1

theorem local_D4 : LocalD4 := by
  intro u g hu hc hg hd
  apply adjusted (b := -Descent.uD) _ at_D4 D4.degree _ _ hu hc hg hd
  · simp [d4,Descent.uD,sub_eq_add_neg]; ring
  · rw [D4.leading,mul_neg]
  intro v hv
  simpa using (D4.unique_above v (p := 2) (Or.inl rfl) (by simpa using hv)).1

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L

theorem local_D0 : LocalD0 := by
  intro u g hu hc hg hd
  have h49 : AtTwo 49 := by
    intro v hv
    rw [show (49:K)=7^2 by norm_num,map_pow,at_seven v hv,one_pow]
  have hU : UniqueTwo D0.L := by
    intro v hv
    simpa using (D0.unique_above v (p := 2) (Or.inl rfl) (by simpa using hv)).1
  have hp : d0 = C (-((4*t^2+12*t+9)/7)) + C (4*49)*X^11 := by
    rw [d0,show (4:K)*49=196 by norm_num,map_neg,sub_eq_add_neg,add_comm]
  apply local_result D0.d0_degree hu hc hg hd hp at_D0 h49 hU 1 at_one (l := 1) one_ne_zero
  rw [D0.signed,map_mul,map_pow,map_neg,map_one,map_one,one_pow,one_pow,mul_one,mul_one]

end F711.Dyadic

namespace F711.Relay

/-- The dyadic images of all three descent maps have square unit representatives. -/
theorem localImages :
    Dyadic.LocalC ∧ Dyadic.LocalD0 ∧ Dyadic.LocalD4 :=
  ⟨Dyadic.local_C,Dyadic.local_D0,Dyadic.local_D4⟩

end F711.Relay
end
