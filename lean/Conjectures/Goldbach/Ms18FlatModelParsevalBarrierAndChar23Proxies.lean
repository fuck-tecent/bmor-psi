import Mathlib
namespace Ms18FlatModelParsevalBarrierAndChar23Proxies_aux
open Finset AddChar
open scoped ComplexConjugate
noncomputable section
theorem energy {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    ∑ ψ : AddChar G ℂ, ‖∑ x, (f x : ℂ) * ψ x‖ ^ 2 =
    Fintype.card G * ∑ x, f x ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, Complex.conj_ofReal, ← map_neg_eq_conj, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) by intros; ring,
    ← AddChar.map_add_eq_mul]
  simp_rw [show ∀ x : G, (∑ ψ : AddChar G ℂ, ∑ y, (f y : ℂ) * f x * ψ (y + -x)) =
      (f x : ℂ)^2 * Fintype.card G by
    intro x
    rw [sum_comm]
    simp only [← mul_sum, sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero, mul_ite, mul_zero]
    simp [sq]]
  simp [mul_comm]
theorem part0 : (letI := Classical.propDecidable;
(∀ (G : Type) [AddCommGroup G] [Fintype G] (w : G → ℝ) (C N : ℝ),
  let X : ℝ := (Fintype.card G : ℝ)
  0 ≤ C → 0 ≤ N →
  (∀ g : G, 0 ≤ w g) →
  Finset.univ.sum w = X →
  (∀ ψ : AddChar G ℂ, ψ ≠ 1 →
    ‖Finset.univ.sum (fun g : G => (w g : ℂ) * ψ g)‖ ≤ C * Real.sqrt (N * X)) →
  (((Finset.univ.filter (fun t : G =>
      Finset.univ.sum (fun x : G => w x * w (t - x)) = 0)).card : ℕ) : ℝ) ≤
    C ^ 4 * N ^ 2)) := by
  classical
  intro G _ _ w C N X hC hN hw hs hψ
  let f := fun t : G => ∑ x, w x * w (t - x)
  have hx : 0 < X := by unfold X; positivity
  have ht (ψ : AddChar G ℂ) :
      ∑ t, ((f t - X : ℝ) : ℂ) * ψ t =
        (∑ x, (w x : ℂ) * ψ x)^2 - X * ∑ t, ψ t := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum]
    congr 1
    simp only [f, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    rw [sum_comm, sq, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun t => by
      simp only [Equiv.subRight_apply, show ψ t = ψ x * ψ (t - x) from
        (congrArg ψ (show t = x + (t-x) by abel)).trans (ψ.map_add_eq_mul _ _)]
      ring
  have h := energy (fun t => f t - X)
  have hu : (Fintype.card G : ℝ) * ∑ t, (f t - X)^2 ≤
      (Fintype.card G : ℝ) * (C^4 * N^2 * X^2) := by
    rw [← h, ← AddChar.card_eq (α := G), ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro ψ _
    rw [ht]
    by_cases he : ψ = 1
    · subst ψ
      simp [← Complex.ofReal_sum, hs, X, sq]
      positivity
    rw [sum_eq_zero_of_ne_one he, mul_zero, sub_zero, norm_pow]
    calc
      _ ≤ ((C * Real.sqrt (N * X)) ^ 2)^2 := by gcongr; exact hψ ψ he
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  apply le_of_mul_le_mul_right _ (show 0 < X^2 by positivity)
  refine le_trans ?_ (le_of_mul_le_mul_left hu hx)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t => f t = 0) univ) (fun i _ _ => sq_nonneg (f i - X)))
  apply sum_le_sum
  intro t ht'
  have he : f t = 0 := (mem_filter.mp ht').2
  simp [he]
end
open Finset AddChar
open scoped ComplexConjugate
noncomputable section
theorem part1 : (letI := Classical.propDecidable;
(∀ (F : Type) [Field F] [Fintype F] [CharP F 2]
   (K : Type) [Field K] [Fintype K] [Algebra F K]
   (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
   (L0 : K →ₗ[F] V),
  Function.Surjective L0 →
  let X : ℝ := (Fintype.card (K × K × V) : ℝ)
  let M : ℝ := (Fintype.card V : ℝ)
  let w : K × K × V → ℝ := fun p => if p.2.2 = L0 (p.1 * p.2.1) then M else 0
  (Finset.univ.sum w = X) ∧
  (∀ z : V, z ≠ 0 →
    Finset.univ.sum (fun p : K × K × V => w p * w ((0, 0, z) - p)) = 0) ∧
  (∀ ψ : AddChar (K × K × V) ℂ, ψ ≠ 1 →
    ((∀ z : V, ψ (0, 0, z) = 1) →
      Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p) = 0) ∧
    ((∃ z : V, ψ (0, 0, z) ≠ 1) →
      ‖Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p)‖ = Real.sqrt (X * M))))) := by
  classical
  intro F _ _ _ K _ _ _ V _ _ _ L sur X M w
  refine ⟨?_, ?_, ?_⟩
  · simp [Fintype.sum_prod_type, w, X, M, Fintype.card_prod]
  · intro z hz
    apply sum_eq_zero
    rintro ⟨x,y,v⟩ _
    have hn (a : V) : -a = a := by
      simpa using congrArg (fun c : F => c • a) (CharTwo.neg_eq (1 : F))
    by_cases h : v = L (x*y)
    · subst v
      simp [w, sub_eq_add_neg, hn, hz]
    · simp [w, h]
  intro ψ hp
  have he : ∑ p, (w p : ℂ) * ψ p =
      M * ∑ x : K, ∑ y : K, ψ (x,y,L (x*y)) := by
    simp [Fintype.sum_prod_type, w, apply_ite Complex.ofReal, ite_mul, mul_sum]
  rw [he]
  constructor
  · intro h
    have hh (x y : K) (v : V) : ψ (x,y,v) = ψ (x,y,L (x*y)) := by
      have aux (a : V) : ψ (x,y,a) = ψ (x,y,0) := by
        simpa [h] using ψ.map_add_eq_mul (x,y,0) (0,0,a)
      exact (aux v).trans (aux _).symm
    have t := sum_eq_zero_of_ne_one hp
    simp only [Fintype.sum_prod_type] at t
    simpa only [hh, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, M, Complex.ofReal_natCast] using t
  rintro ⟨z,hz⟩
  let r : K → AddChar K ℂ := fun x =>
    ⟨fun y => ψ (0,y,L (x*y)), by simp; exact ψ.map_zero_eq_one, fun a b => by
      simpa [mul_add] using ψ.map_add_eq_mul (0,a,L (x*a)) (0,b,L (x*b))⟩
  have inj : Function.Injective r := by
    intro x y h
    by_contra hn
    obtain ⟨t,ht⟩ := sur z
    let a := t / (x-y)
    have ha : x*a = y*a + t := by
      have : (x-y)*a = t := mul_div_cancel₀ t (sub_ne_zero.mpr hn)
      rw [sub_mul] at this
      exact (sub_eq_iff_eq_add'.mp this)
    have eq : ψ (0,a,L (x*a)) = ψ (0,a,L (y*a)) := congrArg (fun c : AddChar K ℂ => c a) h
    rw [ha, map_add, ht] at eq
    have e := ψ.map_add_eq_mul (0,a,L (y*a)) (0,0,z)
    simp only [Prod.mk_add_mk, add_zero, eq] at e
    exact hz (mul_left_cancel₀ (show ψ (0,a,L (y*a)) ≠ 0 by intro hzero; have := ψ.norm_apply (0,a,L (y*a)); simp [hzero] at this) (e.symm.trans (mul_one _).symm))
  obtain ⟨x,hx⟩ := (Fintype.bijective_iff_injective_and_card r).mpr ⟨inj, by simp⟩ |>.2 1
  have row (a : K) : ∑ y, ψ (a,y,L (a*y)) = ψ (a,0,0) * ∑ y, r a y := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by
      simpa [r] using ψ.map_add_eq_mul (a,0,0) (0,y,L (a*y))
  simp_rw [row]
  rw [sum_eq_single x, hx]
  · simp [norm_apply, X, M, Fintype.card_prod,
      show ∀ a b : ℝ, a * (a * b) * b = (b*a)^2 by intros; ring, Real.sqrt_sq_eq_abs]
  · intro y _ hn
    rw [sum_eq_zero_of_ne_one (show r y ≠ 1 from fun h => hn (inj (h.trans hx.symm))), mul_zero]
  · simp
end
open Finset AddChar
open scoped ComplexConjugate
noncomputable section
theorem gnorm (z : ℂ) (q : ℝ) (hq : 0 < q) (h : z^2 = -(q : ℂ)) :
    ‖z - 1‖ = Real.sqrt (q+1) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq] at hr hi
  have hz : z.re = 0 := by
    have : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with he|he
    · exact he
    · rw [he] at hr
      nlinarith
  rw [hz] at hr
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [hz]
  linarith
set_option maxHeartbeats 800000 in
theorem part2 : (letI := Classical.propDecidable;
(∀ (K : Type) [Field K] [Fintype K] (V : Type) [AddCommGroup V] [Fintype V],
  Fintype.card K % 4 = 3 →
  let Q : ℝ := (Fintype.card K : ℝ)
  let M : ℝ := (Fintype.card V : ℝ)
  let X : ℝ := (Fintype.card (K × V) : ℝ)
  let w : K × V → ℝ := fun p =>
    if p.1 ≠ 0 ∧ IsSquare p.1 then (2 * Q) / (Q - 1) else 0
  (Finset.univ.sum w = X) ∧
  (∀ z : V,
    Finset.univ.sum (fun p : K × V => w p * w ((0, z) - p)) = 0) ∧
  (∀ ψ : AddChar (K × V) ℂ, ψ ≠ 1 →
    ((∃ z : V, ψ (0, z) ≠ 1) →
      Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p) = 0) ∧
    ((∀ z : V, ψ (0, z) = 1) →
      ‖Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p)‖ =
        (Q * Real.sqrt (Q + 1) / (Q - 1)) * M)))) := by
  classical
  intro K _ _ V _ _ hk Q M X w
  have hq : 1 < Q := by unfold Q; exact_mod_cast Fintype.one_lt_card
  have ht : ringChar K ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two]; omega
  have hn : quadraticChar K (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [FiniteField.isSquare_neg_one_iff]; simp [hk])
  have hw (x : K) (v : V) : w (x,v) =
      Q / (Q-1) * (((if x = 0 then 0 else 1) : ℝ) + (quadraticChar K x : ℝ)) := by
    by_cases hx : x = 0
    · simp [w,hx]
    by_cases hs : IsSquare x
    · simp [w,hx,hs,(quadraticChar_one_iff_isSquare hx).mpr hs]
      ring
    · simp [w,hx,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  refine ⟨?_, ?_, ?_⟩
  · have hs : ∑ x : K, (quadraticChar K x : ℝ) = 0 := by exact_mod_cast quadraticChar_sum_zero ht
    have he : ∑ x : K, ((if x = 0 then 0 else 1) : ℝ) = Q-1 := by
      simp_rw [show ∀ x : K, ((if x = 0 then 0 else 1) : ℝ) = 1 - (if x = 0 then 1 else 0) by
        intro x; split <;> simp]
      simp [sum_sub_distrib,Q]
    rw [Fintype.sum_prod_type, sum_comm]
    have inner (v : V) : ∑ x : K, w (x,v) = Q := by
      simp_rw [hw]
      rw [← mul_sum, sum_add_distrib, hs, he, add_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')]
    change (∑ v : V, ∑ x : K, w (x,v)) = X
    simp_rw [inner]
    simp [Q,X,Fintype.card_prod,mul_comm]
  · intro z
    apply sum_eq_zero
    rintro ⟨x,v⟩ _
    by_cases h : x ≠ 0 ∧ IsSquare x
    · have hm : ¬ IsSquare (-x) := quadraticChar_neg_one_iff_not_isSquare.mp (by
        rw [← neg_one_mul x, map_mul, hn, (quadraticChar_one_iff_isSquare h.1).mpr h.2, mul_one])
      simp [w,hm]
    · simp [w,h]
  intro ψ hp
  let a : AddChar K ℂ := ⟨fun x => ψ (x,0), ψ.map_zero_eq_one, fun x y => by
    simpa using ψ.map_add_eq_mul (x,0) (y,0)⟩
  let d : AddChar V ℂ := ⟨fun v => ψ (0,v), ψ.map_zero_eq_one, fun x y => by
    simpa using ψ.map_add_eq_mul (0,x) (0,y)⟩
  have dec (x : K) (v : V) : ψ (x,v) = a x * d v := by
    simpa [a,d] using ψ.map_add_eq_mul (x,0) (0,v)
  have fac : ∑ p, (w p : ℂ) * ψ p = (∑ x, (w (x,0) : ℂ) * a x) * ∑ v, d v := by
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    simp only [w,dec,mul_assoc]
  rw [fac]
  constructor
  · rintro ⟨v,hv⟩
    rw [sum_eq_zero_of_ne_one (show d ≠ 1 from fun h => hv (congrArg (fun c : AddChar V ℂ => c v) h)), mul_zero]
  intro hv
  have hd : d = 1 := AddChar.ext _ _ hv
  have ha : a ≠ 1 := by
    intro he
    apply hp
    apply AddChar.ext
    rintro ⟨x,v⟩
    simp [dec,he,hd]
  let χ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have hc : χ (-1) = -1 := by simp [χ,hn]
  have hχ : χ ≠ 1 := by
    intro e
    rw [e, MulChar.one_apply (isUnit_one.neg)] at hc
    norm_num at hc
  have hg := gaussSum_sq hχ ((quadraticChar_isQuadratic K).comp _) (IsPrimitive.of_ne_one ha)
  rw [hc, neg_one_mul] at hg
  have hh : (∑ x, (w (x,0) : ℂ) * a x) =
      ((Q / (Q-1) : ℝ) : ℂ) * (gaussSum χ a - 1) := by
    rw [sub_eq_add_neg (gaussSum χ a), ← gaussSum_one_left ha]
    unfold gaussSum
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [hw]
    by_cases hx : x = 0
    · simp [hx,MulChar.map_zero]
    simp [hx,χ,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    ring
  rw [hh,hd,norm_mul,norm_mul,gnorm _ Q (by linarith) (by simpa [Q] using hg),
    Complex.norm_real, Real.norm_of_nonneg (by exact div_nonneg (by linarith) (by linarith))]
  simp [M]
  ring
end
open Finset AddChar Polynomial
noncomputable section
namespace Resid
variable {F : Type} [Field F]
def vec (d : ℕ) (a : Fin d → F) : F[X] := ∑ i, C (a i) * X ^ (i : ℕ)
lemma vdef {d : ℕ} (a : Fin d → F) :
    vec d a = ((degreeLTEquiv F d).symm a : F[X]) := by
  simp only [vec, C_mul_X_pow_eq_monomial]
  rfl
lemma vlt {d : ℕ} (a : Fin d → F) : (vec d a).degree < d := by
  rw [vdef]
  exact mem_degreeLT.mp (Subtype.property _)
lemma vext {d : ℕ} : Function.Injective (vec (F := F) d) := by
  intro a b e
  rw [vdef,vdef] at e
  exact (degreeLTEquiv F d).symm.injective (Subtype.ext e)
lemma vsur {d : ℕ} (p : F[X]) (hp : p.degree < d) : ∃ a, vec d a = p := by
  refine ⟨degreeLTEquiv F d ⟨p,mem_degreeLT.mpr hp⟩, ?_⟩
  rw [vdef, LinearEquiv.symm_apply_apply]
lemma vz (d : ℕ) : vec d (0 : Fin d → F) = 0 := by simp [vec]
lemma va {d : ℕ} (a b : Fin d → F) : vec d (a+b) = vec d a + vec d b := by
  simp [vec,add_mul,sum_add_distrib]
lemma rem {Q : F[X]} (h : Q.Monic) (a p : F[X]) :
    (a*p) %ₘ Q = (a*(p %ₘ Q)) %ₘ Q := by
  conv => lhs; rw [← modByMonic_add_div p Q, mul_add, add_modByMonic]
  rw [((modByMonic_eq_zero_iff_dvd h).mpr (show Q ∣ a * (Q * (p /ₘ Q)) by
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)), add_zero]
variable [Fintype F] (ψ : AddChar F ℂ)
def ph (Q p : F[X]) (a : Fin Q.natDegree → F) : ℂ :=
  ψ (((vec Q.natDegree a * p) %ₘ Q).coeff (Q.natDegree-1))
lemma orth (hp : ψ ≠ 1) {Q : F[X]} (hm : Q.Monic) (p : F[X]) :
    (letI := Classical.propDecidable; ∑ a, ph ψ Q p a =
      if Q ∣ p then ((Fintype.card F ^ Q.natDegree : ℕ) : ℂ) else 0) := by
  classical
  letI : DecidableEq (Fin Q.natDegree) := fun a b => Classical.propDecidable (a=b)
  split
  · rename_i hd
    have h (a : Fin Q.natDegree → F) : ph ψ Q p a = 1 := by
      unfold ph
      rw [(modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_of_dvd_right hd _)]
      simp
    simp [h]
  rename_i hd
  let r := p %ₘ Q
  have hr : r ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hm).mp hd
  have hl := natDegree_lt_natDegree hr (degree_modByMonic_lt p hm)
  let n := Q.natDegree - 1 - r.natDegree
  have hn : r.natDegree + n = Q.natDegree - 1 := by unfold n; omega
  have hs : ∃ z, ψ z ≠ 1 := by
    by_contra! he
    exact hp (AddChar.ext _ _ he)
  obtain ⟨z,hz⟩ := hs
  let c := z / r.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (by intro e; simp [e] at hz) (leadingCoeff_ne_zero.mpr hr)
  have hdg : (C c * X^n : F[X]).natDegree = n := by simp [hc]
  obtain ⟨a,ha⟩ := vsur (C c * X^n) (d := Q.natDegree) (by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_lt_degree (by omega))
  let χ : AddChar (Fin Q.natDegree → F) ℂ :=
    ⟨ph ψ Q p, by simp [ph,vz], fun x y => by
      simp only [ph,va,add_mul,add_modByMonic,coeff_add,map_add_eq_mul]⟩
  apply sum_eq_zero_of_ne_one (ψ := χ)
  intro e
  have he : ph ψ Q p a = 1 := congrArg (fun t : AddChar (Fin Q.natDegree → F) ℂ => t a) e
  unfold ph at he
  rw [ha, rem hm] at he
  have hlt : (C c * X^n * r).degree < Q.degree := by
    apply degree_lt_degree
    rw [natDegree_mul (by simp [hc]) hr, hdg]
    omega
  rw [(modByMonic_eq_self_iff hm).mpr hlt, mul_assoc, mul_comm (X^n), coeff_C_mul,
    ← hn, coeff_mul_X_pow] at he
  change ψ (c * r.leadingCoeff) = 1 at he
  rw [show c * r.leadingCoeff = z from div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hr)] at he
  exact hz he
lemma liftlt {A Q r : F[X]} (ha : A.Monic) (h : r.degree < Q.degree) :
    (A*r).degree < (A*Q).degree := by
  rw [degree_mul, degree_mul, degree_eq_natDegree ha.ne_zero]
  exact WithBot.add_lt_add_left (by simp) h
lemma liftrem {A Q : F[X]} (ha : A.Monic) (hq : Q.Monic) (p : F[X]) :
    (A*p) %ₘ (A*Q) = A*(p %ₘ Q) := by
  conv => lhs; rw [← modByMonic_add_div p Q, mul_add, ← mul_assoc, add_modByMonic]
  rw [self_mul_modByMonic (ha.mul hq), add_zero,
    (modByMonic_eq_self_iff (ha.mul hq)).mpr (liftlt ha (degree_modByMonic_lt p hq))]
lemma top {A Q : F[X]} (ha : A.Monic) (hq : Q.Monic) (hpos : 0 < Q.natDegree) (p : F[X]) :
    ((A*p) %ₘ (A*Q)).coeff ((A*Q).natDegree-1) = (p %ₘ Q).coeff (Q.natDegree-1) := by
  rw [liftrem ha hq, natDegree_mul ha.ne_zero hq.ne_zero, Nat.add_sub_assoc hpos]
  let r := p %ₘ Q
  by_cases hr : r = 0
  · change (A*r).coeff _ = r.coeff _
    simp [hr]
  have hl := natDegree_lt_natDegree hr (degree_modByMonic_lt p hq)
  rcases (show r.natDegree ≤ Q.natDegree-1 by omega).eq_or_lt with e|e
  · rw [← e, coeff_mul_degree_add_degree, ha.leadingCoeff, one_mul]
    rfl
  rw [coeff_eq_zero_of_natDegree_lt (show (A*r).natDegree < _ by
    rw [natDegree_mul ha.ne_zero hr]; omega), coeff_eq_zero_of_natDegree_lt e]
variable {I : Type} [Fintype I] (m : I → F[X]) (w : F[X] → ℝ)
def hat (Q : F[X]) (a : Fin Q.natDegree → F) := ∑ i, (w (m i) : ℂ) * ph ψ Q (m i) a
lemma multiples {A Q : F[X]} (ha : A.Monic) (hq : Q.Monic) (hpos : 0 < Q.natDegree)
    (T : F[X]) (et : T = A*Q) :
    (letI := Classical.propDecidable;
    (∑ a : Fin Q.natDegree → F with vec _ a ≠ 0, hat ψ m w Q a) =
    ∑ b : Fin T.natDegree → F with vec _ b ≠ 0 ∧ A ∣ vec _ b, hat ψ m w T b) := by
  classical
  letI := Classical.propDecidable
  subst T
  have lift (a : Fin Q.natDegree → F) : ∃ b, vec (A*Q).natDegree b = A*vec _ a := by
    apply vsur
    rw [← degree_eq_natDegree (ha.mul hq).ne_zero]
    apply liftlt ha
    rw [degree_eq_natDegree hq.ne_zero]
    exact vlt a
  choose f hf using lift
  apply sum_bij (fun a _ => f a)
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,by rw [hf]; exact ⟨mul_ne_zero ha.ne_zero (mem_filter.mp h).2,dvd_mul_right _ _⟩⟩
  · intro a _ b _ h
    apply vext
    apply mul_left_cancel₀ ha.ne_zero
    rw [← hf, ← hf, h]
  · intro b hb
    obtain ⟨hn,t,ht⟩ := (mem_filter.mp hb).2
    have ht0 : t ≠ 0 := by intro h; simp [ht,h] at hn
    have hl := vlt b
    rw [ht, ← degree_eq_natDegree (ha.mul hq).ne_zero] at hl
    have lt := natDegree_lt_natDegree (mul_ne_zero ha.ne_zero ht0) hl
    rw [natDegree_mul ha.ne_zero ht0, natDegree_mul ha.ne_zero hq.ne_zero] at lt
    obtain ⟨a,e⟩ := vsur (d := Q.natDegree) t (by
      rw [degree_eq_natDegree ht0]; exact_mod_cast Nat.lt_of_add_lt_add_left lt)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩, vext (by rw [hf,e,ht])⟩
  · intro a _
    unfold hat
    apply sum_congr rfl
    intro i _
    unfold ph
    rw [hf,mul_assoc,top ha hq hpos]
lemma mass (hp : ψ ≠ 1) {Q : F[X]} (hm : Q.Monic) :
    (letI := Classical.propDecidable;
    ((Fintype.card F ^ Q.natDegree : ℕ) : ℂ) *
      ∑ i with Q ∣ m i, (w (m i) : ℂ) = ∑ a, hat ψ m w Q a) := by
  classical
  letI := Classical.propDecidable
  unfold hat
  rw [sum_comm (s := (univ : Finset (Fin Q.natDegree → F))), sum_filter, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,orth ψ hp hm]
  split <;> simp [mul_comm]
lemma bound {Q : F[X]} {X E : ℝ} (hq : 0 < Q.natDegree)
    (g : (Fin Q.natDegree → F) → ℂ)
    (h : ∀ a, vec _ a ≠ 0 →
      ‖g a - (-(X : ℂ) / (((Fintype.card F ^ Q.natDegree : ℕ) : ℂ) - 1))‖ ≤ E) :
    (letI := Classical.propDecidable;
      (∑ a with vec _ a ≠ 0, g a).re ≤
        ((Fintype.card F ^ Q.natDegree : ℕ) - 1 : ℝ) * E - X) := by
  classical
  letI := Classical.propDecidable
  let n := Fintype.card F ^ Q.natDegree
  have hn : 1 < n := one_lt_pow₀ Fintype.one_lt_card hq.ne'
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  let s := univ.filter (fun a : Fin Q.natDegree → F => vec _ a ≠ 0)
  have hc : (s.card : ℝ) = n - 1 := by
    have he : s = univ.erase 0 := by
      ext a
      simp [s,show vec _ a = 0 ↔ a = 0 from ⟨fun e => vext (e.trans (vz _).symm),by rintro rfl; exact vz _⟩]
    rw [he,card_erase_of_mem (mem_univ _),card_univ]
    have hcard : Fintype.card (Fin Q.natDegree → F) = n := by simp [n]
    rw [hcard,Nat.cast_sub hn.le,Nat.cast_one]
  have hu (a) (ha : a ∈ s) : (g a).re ≤ E + (-X / ((n:ℝ)-1)) := by
    have t := (Complex.re_le_norm _).trans (h a (mem_filter.mp ha).2)
    have e : (-(X : ℂ) / ((n : ℂ)-1)) = ((-X / ((n:ℝ)-1) : ℝ) : ℂ) := by simp
    rw [Complex.sub_re,e,Complex.ofReal_re] at t
    exact sub_le_iff_le_add.mp t
  rw [Complex.re_sum]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,hc,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr hn'.ne')]
  exact le_of_eq (sub_eq_add_neg _ _).symm
end Resid
open Resid
set_option maxHeartbeats 1000000 in
theorem part3 : (letI := Classical.propDecidable;
(∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
  ψ ≠ 1 →
  ∀ (N b : ℕ) (P P' : Polynomial F) (w : Polynomial F → ℝ),
    1 ≤ b →
    P.Monic → P'.Monic →
    Irreducible P → Irreducible P' →
    P ≠ P' →
    P.natDegree = b → P'.natDegree = b →
    let q : ℕ := Fintype.card F
    let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
      (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
    let monicN : (Fin N → F) → Polynomial F := fun c => Polynomial.X ^ N + ofVec N c
    let X : ℝ := (Finset.univ : Finset (Fin N → F)).sum (fun c => w (monicN c))
    let hatW : ∀ (Q : Polynomial F), (Fin Q.natDegree → F) → ℂ := fun Q a =>
      (Finset.univ : Finset (Fin N → F)).sum (fun c =>
        (w (monicN c) : ℂ) *
          ψ (((ofVec Q.natDegree a * monicN c).modByMonic Q).coeff (Q.natDegree - 1)))
    let S_P : ℂ := ((Finset.univ : Finset (Fin P.natDegree → F)).filter
      (fun a => ofVec P.natDegree a ≠ 0)).sum (fun a => hatW P a)
    let S_Pp : ℂ := ((Finset.univ : Finset (Fin P'.natDegree → F)).filter
      (fun a => ofVec P'.natDegree a ≠ 0)).sum (fun a => hatW P' a)
    let S_PPp : ℂ := ((Finset.univ : Finset (Fin (P * P').natDegree → F)).filter
      (fun a => ¬ (P ∣ ofVec (P * P').natDegree a) ∧ ¬ (P' ∣ ofVec (P * P').natDegree a))).sum
      (fun a => hatW (P * P') a)
    (((q ^ (2 * b) : ℕ) : ℂ) *
      ((Finset.univ : Finset (Fin N → F)).filter (fun c => P * P' ∣ monicN c)).sum
        (fun c => (w (monicN c) : ℂ)) =
      (X : ℂ) + S_P + S_Pp + S_PPp) ∧
    ((∀ c : Fin N → F, 0 ≤ w (monicN c)) →
      0 ≤ ((X : ℂ) + S_P + S_Pp + S_PPp).re ∧
      (∀ E1 : ℝ,
        (∀ a : Fin P.natDegree → F, ofVec P.natDegree a ≠ 0 →
          ‖hatW P a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
        (∀ a : Fin P'.natDegree → F, ofVec P'.natDegree a ≠ 0 →
          ‖hatW P' a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
        X - 2 * (((q ^ b : ℕ) : ℝ) - 1) * E1 ≤ S_PPp.re)))) := by
  classical
  intro F _ _ ψ hp N b P R w hb hm hr hi hj hne hd he q v m X g S T U
  letI := Classical.propDecidable
  have pd : 0 < P.natDegree := hd.symm ▸ hb
  have rd : 0 < R.natDegree := he.symm ▸ hb
  have H : ((q ^ (2*b) : ℕ) : ℂ) * ∑ i with P*R ∣ m i, (w (m i) : ℂ) =
      (X:ℂ) + S + T + U := by
    have dg : (P*R).natDegree = 2*b := by rw [Polynomial.natDegree_mul hm.ne_zero hr.ne_zero,hd,he,two_mul]
    rw [← dg,mass ψ m w hp (hm.mul hr)]
    have hs : S = ∑ a : Fin (P*R).natDegree → F with vec _ a ≠ 0 ∧ R ∣ vec _ a, hat ψ m w (P*R) a :=
      multiples ψ m w hr hm pd _ (mul_comm _ _)
    have ht : T = ∑ a : Fin (P*R).natDegree → F with vec _ a ≠ 0 ∧ P ∣ vec _ a, hat ψ m w (P*R) a :=
      multiples ψ m w hm hr rd _ rfl
    have hx : (X:ℂ) = ∑ a : Fin (P*R).natDegree → F with vec _ a = 0, hat ψ m w (P*R) a := by
      have ez (a : Fin (P*R).natDegree → F) : vec _ a = 0 ↔ a = 0 :=
        ⟨fun e => vext (e.trans (vz _).symm),by rintro rfl; exact vz _⟩
      rw [sum_eq_single (0 : Fin (P*R).natDegree → F)]
      · simp [hat,ph,vz,X,Complex.ofReal_sum]
      · intro a h hn; exact (hn ((ez a).mp (mem_filter.mp h).2)).elim
      · simp [vz]
    rw [hs,ht,hx]
    unfold U
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    change _ = _ + (if ¬ P ∣ vec _ a ∧ ¬ R ∣ vec _ a then hat ψ m w (P*R) a else 0)
    by_cases hz : vec _ a = 0
    · simp [hz]
    have no : ¬ (P ∣ vec _ a ∧ R ∣ vec _ a) := by
      rintro ⟨⟨t,ht⟩,hR⟩
      rw [ht] at hR
      have hn : ¬ R ∣ P := fun h => hne (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hr hm h (by rw [hd,he]))
      obtain ⟨u,hu⟩ := (hj.prime.dvd_or_dvd hR).resolve_left hn
      have dv : P*R ∣ vec _ a := ⟨u,by rw [ht,hu,mul_assoc]⟩
      exact (Polynomial.modByMonic_eq_self_iff (hm.mul hr) |>.mpr (by
        rw [Polynomial.degree_eq_natDegree (hm.mul hr).ne_zero]; exact vlt a)).symm.trans
          ((Polynomial.modByMonic_eq_zero_iff_dvd (hm.mul hr)).mpr dv) |> hz
    by_cases h1 : P ∣ vec _ a <;> by_cases h2 : R ∣ vec _ a <;> simp_all only [and_true, and_false,
      not_true_eq_false,not_false_eq_true,ite_true,ite_false,zero_add,add_zero,ne_eq]
  refine ⟨H,fun hw => ?_⟩
  have pos : 0 ≤ ((X:ℂ) + S + T + U).re := by
    rw [← H]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
      Complex.re_sum,Complex.ofReal_re]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hw i)
  refine ⟨pos,?_⟩
  intro E h1 h2
  have hs : S.re ≤ ((q^P.natDegree : ℕ) - 1 : ℝ)*E-X :=
    bound (Q := P) pd (g P) (X := X) (E := E) (by intro a h; rw [hd]; exact h1 a h)
  have ht : T.re ≤ ((q^R.natDegree : ℕ) - 1 : ℝ)*E-X :=
    bound (Q := R) rd (g R) (X := X) (E := E) (by intro a h; rw [he]; exact h2 a h)
  rw [hd] at hs
  rw [he] at ht
  simp only [Complex.add_re,Complex.ofReal_re] at pos
  linarith
end
end Ms18FlatModelParsevalBarrierAndChar23Proxies_aux
open Ms18FlatModelParsevalBarrierAndChar23Proxies_aux

theorem Conjectures.Goldbach.Ms18FlatModelParsevalBarrierAndChar23Proxies : (letI := Classical.propDecidable;
(∀ (G : Type) [AddCommGroup G] [Fintype G] (w : G → ℝ) (C N : ℝ),
  let X : ℝ := (Fintype.card G : ℝ)
  0 ≤ C → 0 ≤ N →
  (∀ g : G, 0 ≤ w g) →
  Finset.univ.sum w = X →
  (∀ ψ : AddChar G ℂ, ψ ≠ 1 →
    ‖Finset.univ.sum (fun g : G => (w g : ℂ) * ψ g)‖ ≤ C * Real.sqrt (N * X)) →
  (((Finset.univ.filter (fun t : G =>
      Finset.univ.sum (fun x : G => w x * w (t - x)) = 0)).card : ℕ) : ℝ) ≤
    C ^ 4 * N ^ 2) ∧
(∀ (F : Type) [Field F] [Fintype F] [CharP F 2]
   (K : Type) [Field K] [Fintype K] [Algebra F K]
   (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
   (L0 : K →ₗ[F] V),
  Function.Surjective L0 →
  let X : ℝ := (Fintype.card (K × K × V) : ℝ)
  let M : ℝ := (Fintype.card V : ℝ)
  let w : K × K × V → ℝ := fun p => if p.2.2 = L0 (p.1 * p.2.1) then M else 0
  (Finset.univ.sum w = X) ∧
  (∀ z : V, z ≠ 0 →
    Finset.univ.sum (fun p : K × K × V => w p * w ((0, 0, z) - p)) = 0) ∧
  (∀ ψ : AddChar (K × K × V) ℂ, ψ ≠ 1 →
    ((∀ z : V, ψ (0, 0, z) = 1) →
      Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p) = 0) ∧
    ((∃ z : V, ψ (0, 0, z) ≠ 1) →
      ‖Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p)‖ = Real.sqrt (X * M)))) ∧
(∀ (K : Type) [Field K] [Fintype K] (V : Type) [AddCommGroup V] [Fintype V],
  Fintype.card K % 4 = 3 →
  let Q : ℝ := (Fintype.card K : ℝ)
  let M : ℝ := (Fintype.card V : ℝ)
  let X : ℝ := (Fintype.card (K × V) : ℝ)
  let w : K × V → ℝ := fun p =>
    if p.1 ≠ 0 ∧ IsSquare p.1 then (2 * Q) / (Q - 1) else 0
  (Finset.univ.sum w = X) ∧
  (∀ z : V,
    Finset.univ.sum (fun p : K × V => w p * w ((0, z) - p)) = 0) ∧
  (∀ ψ : AddChar (K × V) ℂ, ψ ≠ 1 →
    ((∃ z : V, ψ (0, z) ≠ 1) →
      Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p) = 0) ∧
    ((∀ z : V, ψ (0, z) = 1) →
      ‖Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p)‖ =
        (Q * Real.sqrt (Q + 1) / (Q - 1)) * M))) ∧
(∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
  ψ ≠ 1 →
  ∀ (N b : ℕ) (P P' : Polynomial F) (w : Polynomial F → ℝ),
    1 ≤ b →
    P.Monic → P'.Monic →
    Irreducible P → Irreducible P' →
    P ≠ P' →
    P.natDegree = b → P'.natDegree = b →
    let q : ℕ := Fintype.card F
    let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
      (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
    let monicN : (Fin N → F) → Polynomial F := fun c => Polynomial.X ^ N + ofVec N c
    let X : ℝ := (Finset.univ : Finset (Fin N → F)).sum (fun c => w (monicN c))
    let hatW : ∀ (Q : Polynomial F), (Fin Q.natDegree → F) → ℂ := fun Q a =>
      (Finset.univ : Finset (Fin N → F)).sum (fun c =>
        (w (monicN c) : ℂ) *
          ψ (((ofVec Q.natDegree a * monicN c).modByMonic Q).coeff (Q.natDegree - 1)))
    let S_P : ℂ := ((Finset.univ : Finset (Fin P.natDegree → F)).filter
      (fun a => ofVec P.natDegree a ≠ 0)).sum (fun a => hatW P a)
    let S_Pp : ℂ := ((Finset.univ : Finset (Fin P'.natDegree → F)).filter
      (fun a => ofVec P'.natDegree a ≠ 0)).sum (fun a => hatW P' a)
    let S_PPp : ℂ := ((Finset.univ : Finset (Fin (P * P').natDegree → F)).filter
      (fun a => ¬ (P ∣ ofVec (P * P').natDegree a) ∧ ¬ (P' ∣ ofVec (P * P').natDegree a))).sum
      (fun a => hatW (P * P') a)
    (((q ^ (2 * b) : ℕ) : ℂ) *
      ((Finset.univ : Finset (Fin N → F)).filter (fun c => P * P' ∣ monicN c)).sum
        (fun c => (w (monicN c) : ℂ)) =
      (X : ℂ) + S_P + S_Pp + S_PPp) ∧
    ((∀ c : Fin N → F, 0 ≤ w (monicN c)) →
      0 ≤ ((X : ℂ) + S_P + S_Pp + S_PPp).re ∧
      (∀ E1 : ℝ,
        (∀ a : Fin P.natDegree → F, ofVec P.natDegree a ≠ 0 →
          ‖hatW P a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
        (∀ a : Fin P'.natDegree → F, ofVec P'.natDegree a ≠ 0 →
          ‖hatW P' a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
        X - 2 * (((q ^ b : ℕ) : ℝ) - 1) * E1 ≤ S_PPp.re)))) := by
  exact ⟨part0, part1, part2, part3⟩
