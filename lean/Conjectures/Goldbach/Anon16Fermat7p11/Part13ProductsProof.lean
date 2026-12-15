import Conjectures.Goldbach.Anon16Fermat7p11.Part13ProductsPacked
import Conjectures.Goldbach.Anon16Fermat7p11.Part12Cover

/- For s the inverse root and w its eleventh power, the polynomial of s
over the rationals is X^33 + a X^22 + b X^11 + c. We evaluate the
resultant modulo a large power of a completely split prime. Equality
of the product of linear polynomials with the reduced polynomial
certifies all 33 lifted roots. The complex bound makes recovery exact. -/

namespace F711.PCert
open Polynomial NumberField

/- Modular resultant verification adapted from quietsmile, Anon16Fermat5p29
Part7DNorm, and bangbangcow, Anon16Fermat5p11 Parts 011 and 031. -/
def atInt (a : List Int) (x : Int) : Int := a.foldr (fun c t => c + x*t) 0

def plus : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::plus u v

def times : List Int → List Int → List Int
  | [], _ => []
  | a::u, v => plus (v.map (a * ·)) (0 :: times u v)

variable {R S : Type*} [CommRing R] [CommRing S]

def valAt (x : R) : List ℤ → R
  | [] => 0
  | a::u => (a:R) + x * valAt x u

theorem valAt_map (h : R →+* S) (x : R) (u : List ℤ) :
    h (valAt x u) = valAt (h x) u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih => simp only [valAt, map_add, map_mul, map_intCast, ih]

theorem valAt_int (x : ℤ) (u : List ℤ) : valAt x u = atInt u x := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [valAt, atInt, ih]

theorem valAt_plus (x : R) (u v : List ℤ) :
    valAt x (plus u v) = valAt x u + valAt x v := by
  induction u generalizing v with
  | nil => simp [plus,valAt]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,valAt]
    | cons b v =>
      rw [plus, valAt, valAt, valAt, ih, Int.cast_add]
      ring

theorem valAt_scale (x : R) (c : ℤ) (u : List ℤ) :
    valAt x (u.map (c * ·)) = (c:R) * valAt x u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.map_cons, valAt, valAt, ih, Int.cast_mul]
    ring

theorem valAt_times (x : R) (u v : List ℤ) :
    valAt x (times u v) = valAt x u * valAt x v := by
  induction u with
  | nil => simp [times,valAt]
  | cons a u ih =>
    rw [times, valAt_plus, valAt_scale, valAt, valAt, ih, Int.cast_zero]
    ring

theorem valAt_append (x : R) (u v : List ℤ) :
    valAt x (u ++ v) = valAt x u + x ^ u.length * valAt x v := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.cons_append, valAt, ih, valAt, List.length_cons, pow_succ]
    ring

def linProd : List ℤ → List ℤ
  | [] => [1]
  | r :: rs => times [-r,1] (linProd rs)


variable {m : ℕ}
abbrev Z (m : ℕ) := ZMod m

theorem cast_val (h : ℤ →+* R) (u : List ℤ) :
    (valAt (X:ℤ[X]) u).map h = valAt (X:R[X]) u := by
  change mapRingHom h _ = _
  rw [valAt_map]
  simp

theorem monoProd (rs : List ℤ) :
    (valAt (X : (Z m)[X]) (linProd rs)).Monic := by
  induction rs with
  | nil => simp [linProd,valAt]
  | cons r rs ih =>
    rw [linProd,valAt_times]
    have h : valAt (X : (Z m)[X]) [-r,1] = X - C (r:Z m) := by
      simp [valAt,sub_eq_add_neg,add_comm]
    rw [h]
    exact (monic_X_sub_C _).mul ih

theorem modVal (u : List ℤ) :
    valAt (X : (Z m)[X]) (u.map (fun c => c % (m:ℤ))) = valAt (X : (Z m)[X]) u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have hc : (((c % (m:ℤ)):ℤ):Z m) = c := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.emod_emod _ _
    have he := congrArg (C : Z m →+* (Z m)[X]) hc
    rw [map_intCast,map_intCast] at he
    rw [List.map_cons,valAt,valAt,ih,he]

def prodAt (u : List ℤ) (rs : List ℤ) := (rs.map (atInt u)).prod

variable [Fact (1 < m)]
theorem resProd (u rs : List ℤ) (n : ℕ) (hn : (valAt (X:(Z m)[X]) u).natDegree ≤ n) :
    let f := valAt (X:(Z m)[X]) (linProd rs)
    resultant f (valAt X u) f.natDegree n = (prodAt u rs:Z m) := by
  induction rs with
  | nil => simp [linProd,valAt,prodAt]
  | cons r rs ih =>
    have h : valAt (X : (Z m)[X]) [-r,1] = X - C (r:Z m) := by
      simp [valAt,sub_eq_add_neg,add_comm]
    dsimp only at ih ⊢
    rw [linProd,valAt_times,h,(monic_X_sub_C _).natDegree_mul (monoProd (m:=m) rs),
      resultant_mul_left _ _ _ _ hn,ih,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hn]
    have he : eval (r:Z m) (valAt (X:(Z m)[X]) u) = (atInt u r:Z m) := by
      change (evalRingHom (r:Z m)) _ = (Int.castRingHom (Z m)) (atInt u r)
      rw [←valAt_int,valAt_map,valAt_map,coe_evalRingHom,eval_X]
      rfl
    rw [he,prodAt,prodAt,List.map_cons,List.prod_cons,Int.cast_mul]


def coeffs (a b c : ℤ) : List ℤ :=
  [c,0,0,0,0,0,0,0,0,0,0,b,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,1]

theorem coeffs_eq (a b c : ℤ) (x : R) :
    valAt x (coeffs a b c) = x^33 + ((a:R)*x^22 + (b:R)*x^11 + (c:R)) := by
  simp [coeffs,valAt]
  ring

theorem coeffs_degree (a b c : ℤ) [Nontrivial R] :
    (valAt (X:R[X]) (coeffs a b c)).natDegree = 33 ∧
    (valAt (X:R[X]) (coeffs a b c)).Monic := by
  rw [coeffs_eq]
  have h : (((a:R[X])*X^22 + (b:R[X])*X^11 + (c:R[X]))).natDegree < 33 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> simp
    · simp
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact h)).trans
    (natDegree_X_pow _), (monic_X_pow _).add_of_left
      (degree_lt_degree (by rw [natDegree_X_pow]; exact h))⟩

def Split (d : Param) (a b c : ℤ) : Prop :=
  (linProd d.roots).map (fun x => x % (d.modulus:ℤ)) =
    (coeffs a b c).map (fun x => x % (d.modulus:ℤ))

variable {E : Type} [Field E] [NumberField E] {s : 𝓞 E} {a b c : ℤ} {d : Param}

theorem norm_res (u : List ℤ) [Fact (1 < d.modulus)]
    (split : Split d a b c) (hd : Module.finrank ℚ E = 33)
    (gen : Algebra.adjoin ℚ {(s:E)} = ⊤)
    (rel : (s:E)^33 + ((a:E)*(s:E)^22 + (b:E)*(s:E)^11 + (c:E)) = 0) :
    (Algebra.norm ℤ (valAt s u) : Z d.modulus) = (prodAt u d.roots:Z d.modulus) := by
  classical
  let g := valAt (X:ℤ[X]) u
  let f := valAt (X:ℤ[X]) (coeffs a b c)
  have H : Algebra.norm ℤ (valAt s u) = resultant f g 33 g.natDegree := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,RingOfIntegers.coe_eq_algebraMap,valAt_map]
    change Algebra.norm ℚ (valAt (s:E) u) = Int.castRingHom ℚ (resultant f g 33 g.natDegree)
    rw [← resultant_map_map]
    let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ (s:E)) gen
    have hx : pb.gen = (s:E) := PowerBasis.ofAdjoinEqTop'_gen _ _
    have hd' := pb.finrank.symm.trans hd
    have hf : f.map (Int.castRingHom ℚ) = minpoly ℚ pb.gen := by
      rw [cast_val]
      apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic pb.isIntegral_gen) (coeffs_degree _ _ _).2
      · apply minpoly.dvd
        rw [coeffs_eq]
        simp only [map_add,map_pow,map_mul,map_intCast,aeval_X,hx,rel]
      · rw [(coeffs_degree _ _ _).1,pb.natDegree_minpoly,hd']
    let A := g.map (Int.castRingHom ℚ)
    have hA : A.natDegree ≤ g.natDegree := natDegree_map_le
    have ha : aeval pb.gen A = valAt (s:E) u := by
      change ((aeval pb.gen).toRingHom.comp (mapRingHom (Int.castRingHom ℚ))) (valAt X u) = _
      rw [valAt_map]
      simp [hx]
    rw [hf,← ha]
    have he := pb.natDegree_minpoly.trans hd'
    have hi := pb.isIntegral_gen
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [Algebra.norm_eq_prod_embeddings,←he,F511Norm.resultant_prod (minpoly.monic hi) _ hA]
    let e := pb.liftEquiv' (B:=AlgebraicClosure ℚ)
    rw [Fintype.prod_equiv e (fun σ => σ (aeval pb.gen A)) (fun z => aeval z.val A) ?_]
    · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
        Finset.prod_eq_multiset_prod, Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
      exact nodup_roots (minpoly.irreducible hi).separable.map
    · intro σ
      rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,aeval_algHom_apply]

  rw [H]
  change Int.castRingHom (Z d.modulus) (resultant f g 33 g.natDegree) = _
  rw [← resultant_map_map,cast_val,cast_val]
  have hle := natDegree_map_le (p:=g) (f:=Int.castRingHom (Z d.modulus))
  rw [cast_val] at hle
  have he := resProd (m:=d.modulus) u d.roots g.natDegree hle
  dsimp only at he
  have hf : valAt (X:(Z d.modulus)[X]) (linProd d.roots) =
      valAt X (coeffs a b c) := by
    unfold Split at split
    rw [← modVal,split,modVal]
  rw [hf,(coeffs_degree _ _ _).1] at he
  exact he

theorem val_le (u : List ℤ) {z : ℂ} (hz' : ‖z‖ ≤ 3) :
    ‖valAt z u‖ ≤ (mass u : ℝ) := by
  induction u with
  | nil => simp [valAt,mass]
  | cons c u ih =>
    rw [valAt,mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
    exact add_le_add le_rfl (mul_le_mul hz' ih (norm_nonneg _) (by norm_num))

theorem norm_le (field_degree : Module.finrank ℚ E = 33) (hs : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (s:E)‖ ≤ 3) (u : List ℤ) :
    (Algebra.norm ℤ (valAt s u)).natAbs ≤ (mass u)^33 := by
  let x := valAt s u
  have he := congrArg (algebraMap ℚ ℂ) (Algebra.coe_norm_int x)
  rw [map_intCast,Algebra.norm_eq_prod_embeddings] at he
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_intCast,norm_prod] at hh
  have hb : ∏ σ : E →ₐ[ℚ] ℂ, ‖σ (x:E)‖ ≤ ∏ _σ : E →ₐ[ℚ] ℂ, (mass u:ℝ) := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun σ _ => ?_)
    let j := σ.toRingHom.comp (algebraMap (𝓞 E) E)
    change ‖j (valAt s u)‖ ≤ _
    rw [valAt_map]
    exact val_le u (hs σ)
  rw [←hh,Finset.prod_const,Finset.card_univ,AlgHom.card,field_degree] at hb
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  exact_mod_cast hb

theorem eval_hor (r : ℕ) (u : List ℤ) :
    (hor m r (u.map fun c => (c % (m:ℤ)).toNat) : Z m) = valAt (r:Z m) u := by
  induction u with
  | nil => simp [hor,valAt]
  | cons c u ih =>
    have hn : 0 ≤ c % (m:ℤ) := Int.emod_nonneg _ (by have : 1 < m := Fact.out; omega)
    have hc : (((c % (m:ℤ)).toNat:ℕ):Z m) = c := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hn,ZMod.intCast_eq_intCast_iff]
      exact Int.emod_emod _ _
    rw [List.map_cons,hor]
    change (((((c % (m:ℤ)).toNat + r * hor m r (u.map fun d => (d % (m:ℤ)).toNat)) % m : ℕ)):Z m) = _
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add,Nat.cast_mul,hc,ih,valAt]

theorem prod_eq (u rs : List ℤ) (hrs : ∀ r ∈ rs, 0 ≤ r) :
    (nprod m (u.map fun c => (c % (m:ℤ)).toNat) rs : Z m) = (prodAt u rs:Z m) := by
  induction rs with
  | nil => simp [nprod,prodAt]
  | cons r rs ih =>
    have hr := hrs r List.mem_cons_self
    rw [nprod]
    let w := u.map fun d => (d % (m:ℤ)).toNat
    change (((hor m r.toNat w * nprod m w rs % m : ℕ)):Z m) = _
    rw [ZMod.natCast_mod,Nat.cast_mul,eval_hor,
      ih (fun i hi => hrs i (List.mem_cons_of_mem _ hi)),←Int.cast_natCast,Int.toNat_of_nonneg hr,
      prodAt,prodAt,List.map_cons,List.prod_cons,Int.cast_mul,←valAt_int]
    exact congrArg (fun z : Z m => z * ↑(List.map (atInt u) rs).prod) (valAt_map (Int.castRingHom (Z m)) r u).symm


theorem size_eq (u : List ℤ) [Fact (1 < d.modulus)]
    (split : Split d a b c) (hd : Module.finrank ℚ E = 33)
    (gen : Algebra.adjoin ℚ {(s:E)} = ⊤)
    (rel : (s:E)^33 + ((a:E)*(s:E)^22 + (b:E)*(s:E)^11 + (c:E)) = 0)
    (hs : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (s:E)‖ ≤ 3)
    (hrs : ∀ r ∈ d.roots, 0 ≤ r)
    (h : 2 * mass u ^ 33 < d.modulus) :
    d.size u = (Algebra.norm ℤ (valAt s u)).natAbs := by
  have he := (norm_res u split hd gen rel).trans (prod_eq (m:=d.modulus) u d.roots hrs).symm
  change _ = (d.residue u : Z d.modulus) at he
  have hr : d.residue u < d.modulus := by
    unfold Param.residue
    have hm : 1 < d.modulus := Fact.out
    clear hrs he split
    generalize d.roots = rs
    cases rs with
    | nil => exact hm
    | cons r rs => exact Nat.mod_lt _ (by omega)
  have hl := norm_le hd hs u
  rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff] at he
  unfold Param.size
  generalize Algebra.norm ℤ (valAt s u) = x at *
  generalize d.residue u = y at *
  clear * - he hr hl h
  generalize d.modulus = m at *
  change x % (m:ℤ) = (y:ℤ) % (m:ℤ) at he
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ y) (by omega : (y:ℤ) < m)] at he
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)] at he
    omega
  · have h' := Int.add_emod_right x (m:ℤ)
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ x+(m:ℤ)) (by omega),he] at h'
    omega


end F711.PCert

/- A certificate at q = p^f handles three possibilities. The cubic can
have no fixed point under Frobenius, or the equation for s can have
no solution. Otherwise we either recover s as a cubic expression from
the inverse of 11 modulo q-1, or factor the cubic and test the product
modulo s^11 - w separately on each fibre. Cubing the product allows
nilpotents in the cubic algebra over the ramified prime 7. -/

namespace F711.PCert

variable {R : Type*} [CommRing R] {x y : R} {p q : ℕ}

def ev (x : R) (u : Tri) := (u.x:R) + x * u.y + x^2 * u.z
def value (x y : R) : List Tri → R
  | [] => 0
  | u::us => ev x u + y * value x y us

def Cub (x : R) : Prop := x^3+x^2-2*x-1 = 0

theorem ev_mul (h : Cub x) (a b : Tri) : ev x (a.mul b) = ev x a * ev x b := by
  unfold ev Tri.mul
  dsimp
  push_cast
  unfold Cub at h
  linear_combination -((a.y:R)*b.z+a.z*b.y+a.z*b.z*(x-1))*h

theorem ev_add (a b : Tri) : ev x (a.add b) = ev x a + ev x b := by
  simp only [Tri.add,ev,Int.cast_add]
  ring

theorem valAp (u v : List ℤ) :
    valAt x (addPoly u v) = valAt x u + valAt x v := by
  induction u generalizing v with
  | nil => simp [addPoly,valAt]
  | cons a u ih =>
    cases v with
    | nil => simp [addPoly,valAt]
    | cons b v =>
      rw [addPoly,valAt,valAt,valAt,ih,Int.cast_add]
      ring

theorem valMp (u v : List ℤ) :
    valAt x (mulPoly u v) = valAt x u * valAt x v := by
  induction u with
  | nil => simp [mulPoly,valAt]
  | cons a u ih =>
    rw [mulPoly,valAp,valAt_scale,valAt,valAt,ih,Int.cast_zero]
    ring

theorem valFp {w : ℤ} (h : y^11 = (w:R)) (v : List ℤ) :
    valAt y (foldPoly w v) = valAt y v := by
  rw [foldPoly,valAp,valAt_scale]
  have e := valAt_append y (v.take 11) (v.drop 11)
  rw [List.take_append_drop] at e
  by_cases hc : 11 ≤ v.length
  · rw [List.length_take_of_le hc,h] at e
    exact e.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at e ⊢
    exact e.symm

theorem valSub (t : ℤ) (v : List Tri) :
    valAt y (v.map (subAt t)) = value (t:R) y v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [List.map_cons,valAt,value,ih,subAt,ev,Int.cast_add,Int.cast_pow,Int.cast_mul]

theorem valProd {w : ℤ} (h : y^11 = (w:R)) (t : ℤ) (vs : List (List Tri)) :
    valAt y (product t w vs) = (vs.map (value (t:R) y)).prod := by
  induction vs with
  | nil => simp [product,valAt]
  | cons v vs ih => rw [product,valFp h,valMp,valSub,ih,List.map_cons,List.prod_cons]

variable [IsDomain R]

theorem nonzero_pow (hq : 1 < q) (hy : y^q = y) (hn : y ≠ 0) :
    y^(q-1) = 1 := by
  apply mul_right_cancel₀ hn
  rw [← pow_succ,Nat.sub_add_cancel (by omega),hy,one_mul]

theorem undo (hq : 1 < q) (hy : y^q = y) {k : ℕ} (hk : 0 < k)
    (he : (11*k-1) % (q-1) = 0) : (y^11)^k = y := by
  by_cases hn : y = 0
  · simp [hn,hk.ne']
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero he
  rw [← pow_mul,show 11*k = (q-1)*m+1 by omega,pow_succ,pow_mul,
    nonzero_pow hq hy hn,one_pow,one_mul]

theorem kill (hq : 1 < q) (hy : y^q = y) (hd : (q-1) % 11 = 0) :
    y^11*((y^11)^((q-1)/11)-1) = 0 := by
  by_cases hn : y = 0
  · simp [hn]
  rw [←pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd),nonzero_pow hq hy hn,
    sub_self,mul_zero]

section
variable [CharP R p]
include p
omit [IsDomain R] in
theorem vanish (v : List ℤ) (h : (v.all fun c => c % (p:ℤ) == 0) = true) :
    valAt y v = 0 := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    have hc := (CharP.intCast_eq_zero_iff R p c).mpr (Int.dvd_of_emod_eq_zero h.1)
    rw [valAt,ih h.2,hc,mul_zero,zero_add]

omit [IsDomain R] in
theorem cast_eq (z : ℤ) : ((z % (p:ℤ) : ℤ):R) = z := by
  rw [Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero R p,
    zero_mul,sub_zero]

omit [IsDomain R] in
theorem ev_rem (a : Tri) : ev x (a.rem p) = ev x a := by
  simp only [ev,Tri.rem,cast_eq (p:=p)]

omit [IsDomain R] in
theorem ev_is {a : Tri} {n : ℤ} (h : a.is p n = true) : ev x a = (n:R) := by
  simp only [Tri.is,Bool.and_eq_true,beq_iff_eq] at h
  rw [←ev_rem (p:=p)]
  simp [ev,Tri.rem,h.1.1,h.1.2,h.2]

omit [IsDomain R] in
theorem ev_pow (h : Cub x) (a : Tri) (k n : ℕ) (hn : n < 2^k) :
    ev x (Tri.pow p a k n) = ev x a ^ n := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn,Tri.pow,ev]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [Tri.pow,ev_rem,ev_mul h,ev_mul h,ih _ (by omega),←pow_add]
    simp only [beq_iff_eq]
    split
    · rw [←pow_succ]; congr 1; omega
    · simp only [ev,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one]
      congr 1
      omega

theorem fibre_ok (hq : 1 < q) (hy : y^q = y) (hd : (q-1) % 11 = 0)
    {t w : ℤ} (hw : y^11 = (w:R)) (vs : List (List Tri)) (hp : p.Prime)
    (h : fibre p q w t vs = true) : (vs.map (value (t:R) y)).prod = 0 := by
  rw [←valProd hw]
  simp only [fibre,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at h
  rcases h with ⟨ha,hb⟩|h
  · have e := kill hq hy hd
    rw [hw] at e
    rcases mul_eq_zero.mp e with h|h
    · exact (ha (Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff R p _).mp h))).elim
    · rw [←Int.cast_pow,←Int.cast_one (R:=R),←Int.cast_sub] at h
      have hm := Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff R p _).mp h)
      have h1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
      apply False.elim
      apply hb
      rw [←Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) h1]
      exact (Int.modEq_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hm)).symm
  · exact vanish _ h
end

omit [IsDomain R] in
theorem ev_fold (h : Cub x) (y : Tri) (vs : List (List Tri)) :
    ev x ((vs.map (evalTri y)).foldr Tri.mul ⟨1,0,0⟩) =
    (vs.map (value x (ev x y))).prod := by
  have he (v : List Tri) : ev x (evalTri y v) = value x (ev x y) v := by
    induction v with
    | nil => simp [evalTri,ev,value]
    | cons a v ih => rw [evalTri,ev_add,ev_mul h,ih,value]
  induction vs with
  | nil => simp [ev]
  | cons v vs ih => rw [List.map_cons,List.foldr_cons,ev_mul h,he,ih,List.map_cons,List.prod_cons]

open Polynomial

/- The first Dickson sequence is seven-periodic at the cubic generator.
At a prime power its value is precisely the Frobenius image. -/
omit [IsDomain R] in
theorem inert [CharP R p] (hp : p.Prime) (f : ℕ) (hx : Cub x)
    (hy : x^(p^f) = x) (h1 : 1 < p^f % 7) (h2 : p^f % 7 < 6) : False := by
  let D (n : ℕ) := eval x (dickson 1 (1:R) n)
  have e0 : D 0 = 2 := by norm_num [D,dickson_zero]
  have e1 : D 1 = x := by simp [D,dickson_one]
  have step (n : ℕ) : D (n+2) = x*D (n+1)-D n := by
    simp only [D,dickson_add_two,eval_sub,eval_mul,eval_C,eval_X,one_mul]
  unfold Cub at hx
  have e2 : D 2 = x^2 - 2 := by rw [step 0,e1,e0];ring
  have e3 : D 3 = x^3 - 3*x := by rw [step 1,e2,e1];ring
  have e4 : D 4 = D 3 := by rw [step 2,e3,e2]; linear_combination (x-2)*hx
  have e5 : D 5 = D 2 := by rw [step 3,e4,e3,e2]; linear_combination (x-2)*hx
  have e6 : D 6 = x := by rw [step 4,e5,e4,e3,e2];ring
  have e7 : D 7 = D 0 := by rw [step 5,e6,e5,e2,e0];ring
  have e8 : D 8 = D 1 := by rw [step 6,e7,e6,e0,e1];ring
  have periodic (n : ℕ) : D (7+n) = D n := by
    induction n using Nat.twoStepInduction with
    | zero => exact e7
    | one => exact e8
    | more n h k => rw [←Nat.add_assoc,step,step n,h,show 7+n+1 = 7+(n+1) by omega,k]
  have red (n : ℕ) : D (n % 7) = D n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n < 7
      · rw [Nat.mod_eq_of_lt he]
      rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega),←periodic (n-7),Nat.add_sub_of_le (by omega)]
  let : Fact p.Prime := ⟨hp⟩
  have hf (i : ℕ) : D (p^i) = x^(p^i) := by
    induction i with
    | zero => simpa using e1
    | succ i ih =>
      unfold D at *
      rw [pow_succ',dickson_one_one_mul,dickson_one_one_charP,eval_comp,eval_pow,eval_X,ih,
        Nat.mul_comm p,pow_mul]
  have eq := (red (p^f)).trans ((hf f).trans hy)
  have h7 : (7:R) ≠ 0 := by
    intro h
    have h' : p ∣ 7 := (CharP.cast_eq_zero_iff R p 7).mp (by simpa)
    have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h'
    have ep := e.resolve_left hp.ne_one
    subst p
    cases f with
    | zero => simp at h1
    | succ f => simp [pow_succ] at h1
  apply h7
  have hor : D 2 = x ∨ D 3 = x := by
    generalize p^f % 7 = r at h1 h2 eq
    interval_cases r
    · exact Or.inl eq
    · exact Or.inr eq
    · exact Or.inr (e4.symm.trans eq)
    · exact Or.inl (e5.symm.trans eq)
  rcases hor with h|h
  · rw [e2] at h
    linear_combination (5-2*x)*hx + (2*x^2-x-6)*h
  · rw [e3] at h
    linear_combination (x^2+2*x-7)*hx + (-x^2-3*x+3)*h

theorem test_ok [CharP R p] {d : Param} (hp : p.Prime) (hq : 1 < q) (hb : q < 2^17)
    (hqf : ∃ f : ℕ, q = p^f) (H : ∀ z : R, z^q = z) (hx : Cub x) (hy : y^11 = ev x d.w)
    {vs : List (List Tri)} {c : Case} (h : test d p q vs c = true) :
    (vs.map (value x y)).prod = 0 := by
  unfold test at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨f,rfl⟩ := hqf
    exact (inert hp f hx (H x) h.1 h.2).elim
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hd,ha⟩,hb'⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩ := h
    have cz (n : ℤ) (hn : n % (p:ℤ) = 0) : (n:R) = 0 :=
      (CharP.intCast_eq_zero_iff R p _).mpr (Int.dvd_of_emod_eq_zero hn)
    have a := cz _ ha
    have b := cz _ hb'
    have e := cz _ hc
    push_cast at a b e
    have fact : (x-c.2.x)*(x-c.2.y)*(x-c.2.z) = 0 := by
      unfold Cub at hx
      linear_combination hx - x^2*a + x*b - e
    have go (t : ℤ) (ht : x = t) (hf : fibre p q (subAt t d.w) t vs = true) :
        (vs.map (value x y)).prod = 0 := by
      subst x
      apply fibre_ok hq (H y) hd _ vs hp hf
      simp only [hy,subAt,ev,Int.cast_add,Int.cast_mul,Int.cast_pow]
    rcases mul_eq_zero.mp fact with a|a
    · rcases mul_eq_zero.mp a with e|e
      · exact go _ (sub_eq_zero.mp e) h₁
      · exact go _ (sub_eq_zero.mp e) h₂
    · exact go _ (sub_eq_zero.mp a) h₃
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    have e := ev_is (x:=x) h.2
    rw [ev_mul hx,ev_mul hx,ev_add,ev_pow hx _ _ _ (by omega),←hy] at e
    have h0 := kill hq (H y) h.1
    rw [show ev x ⟨-1,0,0⟩ = -1 by simp [ev],←sub_eq_add_neg,h0,zero_mul,Int.cast_one] at e
    exact (zero_ne_one e).elim
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    have he := ev_is (x:=x) h.2.1
    rw [ev_add,ev_pow hx _ _ _ (by decide),Int.cast_zero] at he
    have hn : ev x ⟨-d.w.x,-d.w.y,-d.w.z⟩ = -ev x d.w := by simp [ev]; ring
    rw [hn,← sub_eq_add_neg,sub_eq_zero] at he
    have hk : 0 < c.1 := by simp_all only [beq_iff_eq]; omega
    have e : y = ev x c.2 := by
      rw [←undo hq (H y) hk h.1,hy,←he,undo hq (H (ev x c.2)) hk h.1]
    have hh := ev_is (x:=x) h.2.2
    rw [ev_mul hx,ev_mul hx,ev_fold hx,← e,Int.cast_zero] at hh
    simpa only [mul_eq_zero,or_self] using hh

end F711.PCert

/- The j-th block of three digits is multiplied by the j-th scale in
the cubic algebra. The common denominator is 2 for the two unit
twists and 98 for the middle field. The eleventh-power divisibility
test proves integrality without assuming that this is a full basis.
The matrix then expresses the scaled element as a polynomial in s. -/

namespace F711.PCert
open NumberField

variable {E : Type} [Field E] [NumberField E] {d : Param}
variable {R S : Type*} [CommRing R] [CommRing S] {x y : R}

theorem map_ev (f : R →+* S) (a : Tri) : f (ev x a) = ev (f x) a := by
  simp only [ev,map_add,map_mul,map_pow,map_intCast]

theorem map_value (f : R →+* S) (v : List Tri) :
    f (value x y v) = value (f x) (f y) v := by
  induction v with
  | nil => simp [value]
  | cons a v ih => rw [value,value,map_add,map_mul,map_ev,ih]

def expTri (a : Tri) : ℕ → Tri
 | 0 => ⟨1,0,0⟩
 | n+1 => (expTri a n).mul a

theorem ev_exp (hx : Cub x) (a : Tri) (n : ℕ) : ev x (expTri a n) = ev x a ^ n := by
  induction n with
  | zero => simp [ev,expTri]
  | succ n ih => rw [expTri,ev_mul hx,ih,pow_succ]

def scaleOK (d : Param) : ℕ → List Tri → Bool
 | _, [] => true
 | j, a::as =>
   ((expTri d.w j).mul (expTri a 11)).is (d.denom^11) 0 && scaleOK d (j+1) as

theorem dvd_ev {a : Tri} {n : ℕ} (h : a.is n 0 = true) : (n:R) ∣ ev x a := by
  simp only [Tri.is,Bool.and_eq_true,beq_iff_eq] at h
  have go (u : ℤ) (hu : u % (n:ℤ) = 0) : (n:R) ∣ (u:R) := by
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hu
    exact ⟨b,by rw [hb,Int.cast_mul,Int.cast_natCast]⟩
  exact dvd_add (dvd_add (go _ h.1.1) (dvd_mul_of_dvd_right (go _ h.1.2) _))
    (dvd_mul_of_dvd_right (go _ h.2) _)

theorem dvd_pow {a : 𝓞 E} {n : ℕ} (hn : 0 < n) (h : (n:𝓞 E)^11 ∣ a^11) :
    (n:𝓞 E) ∣ a := by
  obtain ⟨b,hb⟩ := h
  have hn' : (n:E) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : IsIntegral ℤ ((a:E) / n) := by
    apply IsIntegral.of_pow (by decide : 0 < 11)
    have h' := congrArg (algebraMap (𝓞 E) E) hb
    rw [map_pow,map_mul,map_pow,map_natCast] at h'
    rw [div_pow,RingOfIntegers.coe_eq_algebraMap,h',mul_div_cancel_left₀ _ (pow_ne_zero _ hn')]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨⟨_,hi⟩,?_⟩
  apply RingOfIntegers.ext
  change (a:E) = ((n:𝓞 E):E) * ((a:E) / n)
  rw [RingOfIntegers.coe_eq_algebraMap (x := (n:𝓞 E)),map_natCast]
  exact (mul_div_cancel₀ _ hn').symm

theorem dvd_decode {x y : 𝓞 E} (hx : Cub x) (hy : y^11 = ev x d.w)
    (hd : 0 < d.denom) (b : ℕ) (as : List Tri) (j n : ℕ) (h : scaleOK d j as = true) :
    (d.denom:𝓞 E) ∣ y^j * value x y (decode b as n) := by
  induction as generalizing j n with
  | nil => simp [decode,value]
  | cons a as ih =>
    rw [scaleOK,Bool.and_eq_true] at h
    have e := dvd_ev (x:=x) h.1
    rw [ev_mul hx,ev_exp hx,ev_exp hx,←hy,Nat.cast_pow,←pow_mul,Nat.mul_comm 11,
      pow_mul,←mul_pow] at e
    rw [decode,value,ev_mul hx,mul_add,← mul_assoc (y^j) y,←pow_succ,
      mul_left_comm (y^j)]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hd e) _) (ih _ _ h.2)

def compat (d : Param) (x y : R) : Prop :=
  ∀ u : Tri, (d.mat.1.dot u:R) + y^11 * ((d.mat.2.1.dot u:R) + y^11 * (d.mat.2.2.dot u:R))
    = (d.mat.1.x.toNat:R) * ev x u

theorem poly_val (hd : compat d x y) (v : List Tri) (hv : v.length = 11) :
    valAt y (d.poly v) = (d.mat.1.x.toNat:R) * value x y v := by
  rw [Param.poly,List.append_assoc,valAt_append,valAt_append,List.length_map,List.length_map,hv]
  clear hv
  induction v with
  | nil => simp [valAt,value]
  | cons a v ih =>
    simp only [List.map_cons,valAt,value]
    linear_combination hd a + y * ih

structure Model (d : Param) (E : Type) [Field E] [NumberField E] where
  x : 𝓞 E
  y : 𝓞 E
  hx : Cub x
  hy : y^11 = ev x d.w
  row : ∀ n q : ℕ, d.good q n = true →
    ∃ z : 𝓞 E, value x y (d.vec n) = d.denom * z ∧ (Algebra.norm ℤ z).natAbs = q

theorem mkModel {a b c : ℤ} {x y : 𝓞 E}
    (hx : Cub x) (hy : y^11 = ev x d.w)
    (hc : compat d x y) (hl : d.scales.length = 11)
    (hsc : scaleOK d 0 d.scales = true)
    (hd : 0 < d.denom) (he : 0 < d.mat.1.x.toNat)
    (hm : 1 < d.modulus) (hs : Split d a b c) (hr : ∀ r ∈ d.roots, 0 ≤ r)
    (deg : Module.finrank ℚ E = 33)
    (gen : Algebra.adjoin ℚ {(y:E)} = ⊤)
    (rel : (y:E)^33 + ((a:E)*(y:E)^22 + (b:E)*(y:E)^11 + (c:E)) = 0)
    (bound : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (y:E)‖ ≤ 3) : Nonempty (Model d E) := by
  refine ⟨⟨x,y,hx,hy,?_⟩⟩
  intro n q h
  have hv : (d.denom:𝓞 E) ∣ value x y (d.vec n) := by
    simpa only [Param.vec,pow_zero,one_mul] using
      dvd_decode hx hy hd (n % 2^64) d.scales 0 (n / 2^64) hsc
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,hz,?_⟩
  let : Fact (1 < d.modulus) := ⟨hm⟩
  simp only [Param.good,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at h
  have hn := h.2
  rw [size_eq _ hs deg gen rel bound hr h.1,poly_val hc _ ((scale_length _ _).trans hl),
    hz,←mul_assoc,mul_comm (d.mat.1.x.toNat:𝓞 E),←Nat.cast_mul,map_mul,
    Algebra.norm_natCast,RingOfIntegers.rank,deg,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast] at hn
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hn

end F711.PCert

/- The quotient by the Frobenius ideal is reduced, so membership can
be checked in all prime quotients. The chosen product may include
additional generators of smaller norm, which preserve vanishing. -/

namespace F711.PCert
open NumberField Ideal
variable {E : Type} [Field E] [NumberField E] {d : Param} {n b p q : ℕ}

theorem tests_get {rs : Rows} (cs : List Case) (k f : ℕ) (h : tests d n p rs (p^k) cs = true)
    (hkn : k ≤ f) (hf : p^f ≤ n) (hp : p.Prime) :
    ∃ c, test d p (p^f) ((select (p^f) rs).map fun r => d.vec r.2) c = true := by
  induction cs generalizing k with
  | nil =>
    have h' := (Nat.pow_le_pow_right hp.pos hkn).trans hf
    simp [tests,not_lt.mpr h'] at h
  | cons c cs ih =>
    rw [tests,Bool.and_eq_true] at h
    rcases hkn.eq_or_lt with rfl|he
    · exact ⟨c,h.1⟩
    exact ih (k+1) (by rw [pow_succ];exact h.2) he

theorem realize (m : Model d E) (hq : 1 < q) (rs : Rows)
    (h : ∀ r ∈ rs, d.good r.1 r.2 = true ∧ 0 < r.1 ∧ r.1 ≤ q) :
    ∃ l : List (𝓞 E),
      (((rs.map fun r => d.vec r.2).map (value m.x m.y)).prod =
        (d.denom:𝓞 E)^rs.length * l.prod) ∧
      ∀ a ∈ l, a ≠ 0 ∧ (Algebra.norm ℤ a).natAbs < q^2 := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨hg,hp,hle⟩ := h r List.mem_cons_self
    obtain ⟨z,hz,hn⟩ := m.row _ _ hg
    obtain ⟨l,hl,ha⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨z::l,?_,?_⟩
    · rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,hz,hl,List.length_cons,pow_succ]
      ring
    intro a he
    rcases List.mem_cons.mp he with rfl|e
    · refine ⟨?_,by rw [hn];exact lt_of_le_of_lt hle (by nlinarith)⟩
      rintro rfl
      simp at hn
      omega
    exact ha _ e

theorem vanish_prime (m : Model d E) {vs : List (List Tri)} {c : Case}
    (hp : p.Prime) (hq : 1 < q) (hl : q < 2^17) (hf : ∃ f, q = p^f)
    (ht : test d p q vs c = true)
    (I : Ideal (𝓞 E)) (hi : Short.frobIdeal E p q ≤ I) [I.IsPrime] :
    (vs.map (value m.x m.y)).prod ∈ I := by
  let j := Ideal.Quotient.mk I
  have he (z : 𝓞 E) : z^q-z ∈ I := hi (Ideal.subset_span (Set.mem_insert_of_mem _
    (Set.mem_range_self z)))
  have H (x : 𝓞 E ⧸ I) : x^q = x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (he y)
    rwa [map_sub,map_pow,sub_eq_zero] at hh
  let : CharP (𝓞 E ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast j,Ideal.Quotient.eq_zero_iff_mem]
    exact hi (Ideal.subset_span (Set.mem_insert _ _)))
  have hx : Cub (j m.x) := by
    have h := congrArg j m.hx
    simpa only [Cub,map_sub,map_add,map_one,map_zero,map_mul,map_pow,map_ofNat] using h
  have hy : (j m.y)^11 = ev (j m.x) d.w := by rw [←map_pow,m.hy,map_ev]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_list_prod,List.map_map]
  simpa only [Function.comp_def,map_value] using test_ok hp hq hl hf H hx hy ht

theorem products (m : Model d E) (h : Covered d n b 3 (n+1))
    (hn : n < 2^17) (he : 2 ∣ b)
    (hd : ∀ p : ℕ, p.Prime → p ∣ d.denom → p ∣ b) :
    Short.Products E n b := by
  intro p f hp hb hf hq
  have ho := hp.eq_two_or_odd.resolve_left (fun e => hb (e.symm ▸ he))
  have h1 := hp.one_lt
  have h2 : p ≤ p^f := Nat.le_self_pow hf.ne' _
  obtain ⟨rs,hr,cs,hc⟩ := h p (by omega) (by omega) ho hp hb
  obtain ⟨c,ht⟩ := tests_get cs 1 f (by rw [pow_one];exact hc) hf hq hp
  have hq' : 1 < p^f := h1.trans_le h2
  obtain ⟨l,hprod,hgood⟩ := realize m hq' (select (p^f) rs) (by
    intro r e
    obtain ⟨a,b⟩ := List.mem_filter.mp e
    exact ⟨List.all_eq_true.mp hr r a,of_decide_eq_true b⟩)
  refine ⟨l,?_,hgood⟩
  let J := Short.frobIdeal E p (p^f)
  have hj : J.IsRadical := by
    apply (Ideal.isRadical_iff_pow_one_lt _ hq').mpr
    intro a ha
    have hh : a^(p^f)-a ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _
      (Set.mem_range_self a))
    simpa using J.sub_mem ha hh
  change l.prod ∈ J
  rw [← hj.radical,Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro I ⟨hi,hi'⟩
  let : I.IsPrime := hi'
  have hz := vanish_prime m hp hq' (hq.trans_lt hn) ⟨f,rfl⟩ ht I hi
  rw [hprod] at hz
  refine (hi'.mem_or_mem hz).resolve_left fun e => ?_
  have hd' := hi'.mem_of_pow_mem _ e
  have hpm : (p:𝓞 E) ∈ I := hi (Ideal.subset_span (Set.mem_insert _ _))
  let : CharP (𝓞 E ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
  exact hb (hd p hp ((CharP.cast_eq_zero_iff (𝓞 E ⧸ I) p _).mp (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hd')))

end F711.PCert

/- The matrix recovers t from the inverse root, so s generates the full
degree-33 extension. Its conjugates are bounded via the cubic equation. -/

namespace F711.PCert
open NumberField Polynomial

variable {E : Type} [Field E] [NumberField E] {d : Param}

theorem adjoin_root_mem {k : Type} [Field k] (g : k[X]) [Fact (Irreducible g)]
    (j : AdjoinRoot g →+* E) (S : Subalgebra ℚ E) (hr : j (AdjoinRoot.root g) ∈ S)
    (hb : ∀ a : k, j (algebraMap k (AdjoinRoot g) a) ∈ S) (a : AdjoinRoot g) :
    j a ∈ S := by
  have h : a ∈ Algebra.adjoin k ({AdjoinRoot.root g} : Set (AdjoinRoot g)) := by
    rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  induction h using Algebra.adjoin_induction with
  | mem a h => rw [Set.mem_singleton_iff.mp h]; exact hr
  | algebraMap a => exact hb a
  | add _ _ _ _ h k => rw [map_add];exact S.add_mem h k
  | mul _ _ _ _ h k => rw [map_mul];exact S.mul_mem h k

theorem generates {g : K[X]} [Fact (Irreducible g)] [NumberField (AdjoinRoot g)]
    {y : AdjoinRoot g} (hy : y = (AdjoinRoot.root g)⁻¹)
    (hc : compat d (algebraMap K (AdjoinRoot g) t) y) (he : 0 < d.mat.1.x.toNat) :
    Algebra.adjoin ℚ {y} = ⊤ := by
  let S := Algebra.adjoin ℚ ({y} : Set (AdjoinRoot g))
  have mem : y ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have ht : algebraMap K (AdjoinRoot g) t ∈ S := by
    have h := hc ⟨0,1,0⟩
    simp only [ev,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at h
    have hn : (d.mat.1.x.toNat : AdjoinRoot g) ≠ 0 := by exact_mod_cast he.ne'
    rw [mul_left_cancel₀ hn (show (d.mat.1.x.toNat : AdjoinRoot g) *
        algebraMap K (AdjoinRoot g) t = d.mat.1.x.toNat *
        ((d.mat.1.x.toNat : AdjoinRoot g)⁻¹ *
          ((d.mat.1.dot ⟨0,1,0⟩:AdjoinRoot g) + y^11 *
            ((d.mat.2.1.dot ⟨0,1,0⟩:AdjoinRoot g) + y^11 *
            (d.mat.2.2.dot ⟨0,1,0⟩:AdjoinRoot g)))) by rw [← h,mul_inv_cancel_left₀ hn])]
    apply S.mul_mem
    · have hm := S.algebraMap_mem ((d.mat.1.x.toNat:ℚ)⁻¹)
      rwa [map_inv₀,map_natCast] at hm
    exact S.add_mem (S.intCast_mem _) (S.mul_mem (S.pow_mem mem _) (S.add_mem (S.intCast_mem _)
      (S.mul_mem (S.pow_mem mem _) (S.intCast_mem _))))
  have hr : AdjoinRoot.root g ∈ S := by
    have h : y⁻¹ ∈ IntermediateField.adjoin ℚ ({y} : Set (AdjoinRoot g)) :=
      IntermediateField.inv_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    change y⁻¹ ∈ (IntermediateField.adjoin ℚ ({y} : Set (AdjoinRoot g))).toSubalgebra at h
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_finite ℚ y).isAlgebraic] at h
    simpa only [S,hy,inv_inv] using h
  apply top_unique
  intro a _
  apply adjoin_root_mem g (RingHom.id _) S hr _ a
  intro b
  apply adjoin_root_mem f (algebraMap K (AdjoinRoot g)) S _ _ b
  · have e : AdjoinRoot.root f = 2-t := by unfold t;ring
    rw [e,map_sub,map_ofNat]
    exact S.sub_mem (by simp) ht
  · intro r
    rw [←IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem _

theorem bound_x {x : ℂ} (h : Cub x) : ‖x‖ ≤ 3 := by
  unfold Cub at h
  have he : x^3 = (1+2*x)-x^2 := by linear_combination h
  have hl := norm_sub_le (1+2*x) (x^2)
  rw [← he,norm_pow,norm_pow] at hl
  have hu := norm_add_le (1:ℂ) (2*x)
  rw [norm_one,norm_mul,Complex.norm_ofNat] at hu
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg ‖x‖)]

theorem bound_y {x y : E} (hx : Cub x) (hy : y^11 = ev x d.w)
    (hu : d.w.x.natAbs + 3*d.w.y.natAbs + 9*d.w.z.natAbs ≤ 3^11)
    (σ : E →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ 3 := by
  have h : Cub (σ x) := by
    unfold Cub at *
    simpa only [map_add,map_mul,map_pow,map_sub,map_one,map_ofNat,map_zero] using congrArg σ hx
  have hb := bound_x h
  apply le_of_pow_le_pow_left₀ (n:=11) (by norm_num) (by norm_num)
  rw [←norm_pow,←map_pow,hy]
  change ‖σ.toRingHom _‖ ≤ _
  rw [map_ev,ev]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,Complex.norm_intCast]
  have he : (d.w.x.natAbs:ℝ) + 3*d.w.y.natAbs + 9*d.w.z.natAbs ≤ 3^11 := by exact_mod_cast hu
  rw [Nat.cast_natAbs,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,Int.cast_abs] at he
  apply le_trans _ he
  have h2 : ‖σ.toRingHom x‖^2 ≤ 9 := by
    change ‖σ x‖^2 ≤ 9
    nlinarith [norm_nonneg (σ x)]
  gcongr
  exact hb

theorem make {a b c : ℤ} (g : K[X]) [Fact (Irreducible g)] [NumberField (AdjoinRoot g)]
    (deg : Module.finrank ℚ (AdjoinRoot g) = 33)
    (hy : ((AdjoinRoot.root g)⁻¹)^11 = ev (algebraMap K (AdjoinRoot g) t) d.w)
    (hc : ∀ {R : Type} [CommRing R] {x y : R}, Cub x → y^11 = ev x d.w → compat d x y)
    (rel : ∀ {x : AdjoinRoot g}, Cub x →
      (ev x d.w)^3 + ((a:AdjoinRoot g)*(ev x d.w)^2 + (b:AdjoinRoot g)*ev x d.w + c) = 0)
    (hl : d.scales.length = 11)
    (hsc : scaleOK d 0 d.scales = true)
    (hd : 0 < d.denom) (he : 0 < d.mat.1.x.toNat)
    (hu : d.w.x.natAbs + 3*d.w.y.natAbs + 9*d.w.z.natAbs ≤ 3^11)
    (hm : 1 < d.modulus) (hs : Split d a b c) (hr : ∀ r ∈ d.roots, 0 ≤ r) :
    Nonempty (Model d (AdjoinRoot g)) := by
  let j := algebraMap K (AdjoinRoot g)
  have hx : Cub (j t) := by
    unfold Cub
    simpa only [map_add,map_pow,map_mul,map_sub,map_ofNat,map_one,map_zero] using congrArg j cubic
  have hx' : IsIntegral ℤ (j t) := t_int.map (IsScalarTower.toAlgHom ℤ K (AdjoinRoot g))
  let x : 𝓞 (AdjoinRoot g) := ⟨j t,hx'⟩
  let y : 𝓞 (AdjoinRoot g) := ⟨(AdjoinRoot.root g)⁻¹,IsIntegral.of_pow (by decide : 0 < 11) (by
    rw [hy,←show algebraMap (𝓞 (AdjoinRoot g)) (AdjoinRoot g) x = j t from rfl,←map_ev]
    exact RingOfIntegers.isIntegral_coe _)⟩
  have hx0 : Cub x := by
    apply (IsFractionRing.injective (𝓞 (AdjoinRoot g)) (AdjoinRoot g))
    rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,map_zero]
    exact hx
  have hy0 : y^11 = ev x d.w := by
    apply (IsFractionRing.injective (𝓞 (AdjoinRoot g)) (AdjoinRoot g))
    rw [map_pow,map_ev]
    exact hy
  refine mkModel hx0 hy0 (hc hx0 hy0) hl hsc hd he hm hs hr deg
    (generates rfl (hc hx hy) he) ?_ (bound_y hx hy hu)
  have e : (y:AdjoinRoot g)^11 = ev (j t) d.w := hy
  rw [show 33=11*3 by decide,show 22=11*2 by decide,pow_mul,pow_mul,e]
  exact rel hx

end F711.PCert

namespace F711.PCert
open NumberField Polynomial

set_option maxHeartbeats 1200000 in
theorem compat1 {R : Type} [CommRing R] {x y : R} (hx : Cub x)
    (hy : y^11 = ev x param1.w) : compat param1 x y := by
  intro u
  rw [hy]
  unfold Cub at hx
  norm_num [Tri.dot,ev,param1]
  linear_combination (-80*(u.y:R) + 240*(u.z:R) + x*(-16*(u.y:R) + 48*(u.z:R))) * hx

theorem identity1 : ((AdjoinRoot.root c3)⁻¹)^11 =
    ev (algebraMap K Descent.L t) param1.w := by
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  have h : AdjoinRoot.mk c3 (1 + C (4*Descent.uC)*X^11) = 0 := AdjoinRoot.mk_self
  rw [map_add,map_one,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  change 1 + algebraMap K Descent.L (4*Descent.uC)*AdjoinRoot.root c3^11 = 0 at h
  simp only [Descent.uC,map_mul,map_ofNat,map_add,map_pow] at h
  norm_num only [ev,param1,Int.cast_neg,Int.cast_ofNat]
  linear_combination -h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem split1 : Split param1 (32) (80) (-64) := by
  unfold Split
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem model1 : Nonempty (Model param1 Descent.L) := by
  refine make c3 Descent.absolute_degree identity1 compat1 ?_ (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    split1 (by decide +kernel)
  intro x hx
  unfold Cub at hx
  norm_num [param1,ev]
  linear_combination (-64*x^3 - 512*x^2 - 1216*x - 832) * hx

end F711.PCert

namespace F711.PCert
open NumberField Polynomial
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L

set_option maxHeartbeats 1200000 in
theorem compat2 {R : Type} [CommRing R] {x y : R} (hx : Cub x)
    (hy : y^11 = ev x param2.w) : compat param2 x y := by
  intro u
  rw [hy]
  unfold Cub at hx
  norm_num [Tri.dot,ev,param2]
  linear_combination (-1843968*(u.y:R) - 1843968*(u.z:R) + x*(614656*(u.y:R) + 614656*(u.z:R))) * hx

theorem identity2 : ((AdjoinRoot.root d0)⁻¹)^11 =
    ev (algebraMap K D0.L t) param2.w := by
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  have e : ev (algebraMap K D0.L t) param2.w = algebraMap K D0.L (784*t^2-784*t-196) := by
    norm_num only [param2,ev,Int.cast_neg,Int.cast_ofNat,map_sub,map_mul,map_pow,map_ofNat]
    ring
  rw [e]
  apply mul_left_cancel₀ (by norm_num : (196:D0.L) ≠ 0)
  rw [←mul_assoc,D0.root_ident,←map_mul,mul_one]
  have hx : (2*t+3)^2/7*(784*t^2-784*t-196) = 196 := by
    linear_combination (448*t+448)*cubic
  rw [hx,map_ofNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem split2 : Split param2 (-4116) (1344560) (-52706752) := by
  unfold Split
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem model2 : Nonempty (Model param2 D0.L) := by
  refine make d0 D0.absolute_degree identity2 compat2 ?_ (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    split2 (by decide +kernel)
  intro x hx
  unfold Cub at hx
  norm_num only [param2,ev,Int.cast_neg,Int.cast_ofNat,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination (481890304*x^3 - 1927561216*x^2 + 1445670912*x + 481890304) * hx

end F711.PCert

namespace F711.PCert
open NumberField Polynomial

set_option maxHeartbeats 1200000 in
theorem compat3 {R : Type} [CommRing R] {x y : R} (hx : Cub x)
    (hy : y^11 = ev x param3.w) : compat param3 x y := by
  intro u
  rw [hy]
  unfold Cub at hx
  norm_num [Tri.dot,ev,param3]
  linear_combination (-12800*(u.y:R) + 7040*(u.z:R) + x*(-128000*(u.y:R) + 70400*(u.z:R))) * hx

theorem identity3 : ((AdjoinRoot.root d4)⁻¹)^11 =
    ev (algebraMap K D4.L t) param3.w := by
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  have h := D4.root_ident
  simp only [Descent.uD,map_mul,map_ofNat,map_add,map_sub,map_pow] at h
  norm_num only [ev,param3,Int.cast_neg,Int.cast_ofNat]
  linear_combination h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem split3 : Split param3 (184) (48) (-64) := by
  unfold Split
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem model3 : Nonempty (Model param3 D4.L) := by
  refine make d4 D4.absolute_degree identity3 compat3 ?_ (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    split3 (by decide +kernel)
  intro x hx
  unfold Cub at hx
  norm_num [param3,ev]
  linear_combination (512000*x^3 + 332800*x^2 - 1122560*x - 120896) * hx

end F711.PCert
