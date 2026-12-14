import Mathlib

namespace Rankin
open Finset
noncomputable section
def forms (k n : ℕ) :=
  (Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
    (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)

def tau (k n : ℕ) := (forms k n).card

lemma dvd {k n : ℕ} (f : Fin k → Finset.Icc 1 n) (hf : f ∈ forms k n) (i : Fin k) :
    (f i).val ∣ n := by
  have hh := dvd_prod_of_mem (fun j => (f j).val) (mem_univ i)
  rw [(mem_filter.mp hf).2] at hh
  exact hh

lemma tau_mul {a b : ℕ} (k : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (h : Nat.Coprime a b) :
    tau k a * tau k b ≤ tau k (a*b) := by
  let F (x : (Fin k → Icc 1 a) × (Fin k → Icc 1 b)) (i : Fin k) : ↥(Icc 1 (a*b)) :=
    ⟨(x.1 i).val * (x.2 i).val,mem_Icc.mpr
      ⟨Nat.mul_pos (mem_Icc.mp (x.1 i).property).1 (mem_Icc.mp (x.2 i).property).1,
        Nat.mul_le_mul (mem_Icc.mp (x.1 i).property).2 (mem_Icc.mp (x.2 i).property).2⟩⟩
  unfold tau
  rw [← card_product]
  apply card_le_card_of_injOn F
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(prod_mul_distrib.trans
      (congrArg₂ _ (mem_filter.mp h1).2 (mem_filter.mp h2).2))⟩
  · intro x hx y hy he
    obtain ⟨hx1,hx2⟩ := mem_product.mp hx
    obtain ⟨hy1,hy2⟩ := mem_product.mp hy
    have hh (i : Fin k) : (x.1 i).val * (x.2 i).val = (y.1 i).val * (y.2 i).val :=
      congrArg Subtype.val (congrFun he i)
    have h1 (i : Fin k) : (x.1 i).val = (y.1 i).val := by
      apply Nat.dvd_antisymm
      · exact (Nat.Coprime.of_dvd (dvd _ hx1 i) (dvd _ hy2 i) h).dvd_of_dvd_mul_right
          (by rw [← hh]; exact dvd_mul_right _ _)
      · exact (Nat.Coprime.of_dvd (dvd _ hy1 i) (dvd _ hx2 i) h).dvd_of_dvd_mul_right
          (by rw [hh]; exact dvd_mul_right _ _)
    refine Prod.ext (funext fun i => Subtype.ext (h1 i)) (funext fun i => Subtype.ext ?_)
    exact Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (x.1 i).property).1 (by rw [hh,h1])

lemma powers {α : Type} (t : Finset α) {p : ℕ} (hp : p.Prime) (r k : ℕ)
    (e : α → Fin k → ℕ) (h : ∀ x ∈ t, ∑ i, e x i = r)
    (hi : Set.InjOn e ↑t) : t.card ≤ tau k (p^r) := by
  let F (x : α) (i : Fin k) : ↥(Icc 1 (p^r)) := ⟨p^min (e x i) r,
    mem_Icc.mpr ⟨pow_pos hp.pos _,Nat.pow_le_pow_right hp.pos (min_le_right _ _)⟩⟩
  have he (x : α) (hx : x ∈ t) (i : Fin k) : (F x i).val = p ^ (e x i) := by
    have hle : e x i ≤ r := (single_le_sum (f:=e x) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq (h x hx)
    simp only [F,min_eq_left hle]
  refine card_le_card_of_injOn F ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [he x hx,prod_pow_eq_pow_sum,h x hx]
  · intro x hx y hy hh
    apply hi hx hy
    funext i
    apply Nat.pow_right_injective hp.two_le
    exact (he x hx i).symm.trans ((congrArg Subtype.val (congrFun hh i)).trans (he y hy i))

lemma tau3 {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (∑ i ∈ Finset.Icc 0 r, (Finset.Icc 0 (r-i)).card) ≤ tau 3 (p^r) := by
  let e (x : Σ _ : ℕ, ℕ) : Fin 3 → ℕ := ![x.1,x.2,r-x.1-x.2]
  rw [← card_sigma]
  apply powers _ hp r 3 e
  · intro x hx
    have hi := (mem_Icc.mp (mem_sigma.mp hx).1).2
    have hj := (mem_Icc.mp (mem_sigma.mp hx).2).2
    simp [e,Fin.sum_univ_succ]
    omega
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ hh
    have h1 : i = i' := congrFun hh 0
    have h2 : j = j' := congrFun hh 1
    subst i' j'
    rfl

lemma tau4 {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (Finset.Icc 0 r).card ^ 2 ≤ tau 4 (p^r) := by
  let e (x : ℕ × ℕ) : Fin 4 → ℕ := ![min x.1 x.2,x.1-x.2,x.2-x.1,r-max x.1 x.2]
  rw [sq,← card_product]
  apply powers _ hp r 4 e
  · intro x hx
    have hi := (mem_Icc.mp (mem_product.mp hx).1).2
    have hj := (mem_Icc.mp (mem_product.mp hx).2).2
    simp [e,Fin.sum_univ_succ]
    omega
  · intro x _ y _ hh
    have h0 : min x.1 x.2 = min y.1 y.2 := congrFun hh 0
    have h1 : x.1 - x.2 = y.1 - y.2 := congrFun hh 1
    have h2 : x.2 - x.1 = y.2 - y.1 := congrFun hh 2
    exact Prod.ext (by omega) (by omega)

end
end Rankin

namespace Rankin
open Finset ArithmeticFunction
noncomputable section

def Sq (n : ℕ) : ℝ := by
  classical
  exact if ∃ m : ℕ, m*m=n then (moebius n.sqrt:ℝ) else 0

lemma Sq_sq (a : ℕ) : Sq (a*a) = moebius a := by
  rw [Sq,ite_eq_left ⟨a,rfl⟩,Nat.sqrt_eq]

lemma Sq_one : Sq 1 = 1 := by
  simpa using Sq_sq 1

lemma Sq_other {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (ht : k ≠ 2) : Sq (p^k) = 0 := by
  by_cases he : ∃ m : ℕ, m*m=p^k
  · obtain ⟨m,hm⟩ := he
    have hm0 : m ≠ 0 := left_ne_zero_of_mul (hm.trans_ne (pow_ne_zero _ hp.ne_zero))
    have hh : k = m.factorization p + m.factorization p := by
      rw [← Nat.factorization_pow_self (n := k) hp,←hm,Nat.factorization_mul hm0 hm0,
        Finsupp.add_apply]
    rw [hh,pow_add,Sq_sq,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega)]
    simp
  exact ite_eq_right he

lemma Sq_two {p : ℕ} (hp : p.Prime) : Sq (p^2) = -1 := by
  rw [sq,Sq_sq,moebius_apply_prime hp]
  norm_num

def Mult (f : ℕ → ℝ) :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → f (a*b) = f a * f b

lemma Sq_mult : Mult Sq := by
  intro a b _ _ hab
  by_cases he : ∃ m : ℕ, m*m=a*b
  · obtain ⟨m,hm⟩ := he
    have h (a b : ℕ) (hab : a.Coprime b) (he : m*m=a*b) : ∃ c, a = c^2 := by
      have hu : IsUnit (gcd a b) := by
        change IsUnit (Nat.gcd a b)
        rw [hab.gcd_eq_one]
        exact isUnit_one
      exact exists_eq_pow_of_mul_eq_pow hu (by rw [sq,he] : a*b=m^2)
    obtain ⟨c,ha⟩ := h a b hab hm
    obtain ⟨d,hb⟩ := h b a hab.symm (hm.trans (mul_comm _ _))
    rw [sq] at ha hb
    rw [ha,hb] at hab ⊢
    have hc : c.Coprime d := (hab.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _)
    rw [mul_mul_mul_comm,Sq_sq,Sq_sq,Sq_sq,isMultiplicative_moebius.2 hc,Int.cast_mul]
  rw [Sq,ite_eq_right he]
  by_cases ha : ∃ c : ℕ, c*c=a
  · have hb : ¬∃ d : ℕ, d*d=b := by
      rintro ⟨d,hd⟩
      obtain ⟨c,hc⟩ := ha
      exact he ⟨c*d,by rw [←hc,←hd];ring⟩
    rw [show Sq b = 0 from ite_eq_right hb,mul_zero]
  rw [show Sq a = 0 from ite_eq_right ha,zero_mul]

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ n.divisors, f i * g (n/i)

lemma conv_mult {f g : ℕ → ℝ} (hf : Mult f) (hg : Mult g) : Mult (conv f g) := by
  intro a b ha hb h
  unfold conv
  rw [h.divisors_mul,Finset.sum_map]
  calc
    _ = ∑ t ∈ (a.divisors ×ˢ b.divisors).attach,
        (f t.val.1 * g (a/t.val.1)) * (f t.val.2 * g (b/t.val.2)) := by
      apply sum_congr rfl
      intro t _
      obtain ⟨hi,hj⟩ := mem_product.mp t.property
      have hd := Nat.dvd_of_mem_divisors hi
      have he := Nat.dvd_of_mem_divisors hj
      have hi' := Nat.div_dvd_of_dvd hd
      have hj' := Nat.div_dvd_of_dvd he
      change f (t.val.1*t.val.2)*g (a*b/(t.val.1*t.val.2)) = _
      rw [hf _ _ (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj)
          ((h.of_dvd_left hd).of_dvd_right he), Nat.mul_div_mul_comm hd he,
        hg _ _ (Nat.pos_of_dvd_of_pos hi' ha) (Nat.pos_of_dvd_of_pos hj' hb)
          ((h.of_dvd_left hi').of_dvd_right hj'),mul_mul_mul_comm]
    _ = _ := by
      rw [sum_attach _ (fun t : ℕ × ℕ => (f t.1 * g (a/t.1)) * (f t.2 * g (b/t.2))),
        sum_product,Finset.sum_mul]
      simp_rw [Finset.mul_sum]

def pref (A : ℕ → ℝ) (n : ℕ) := ∑ i ∈ n.divisors, A i

lemma pref_mult {A : ℕ → ℝ} (ha : Mult A) : Mult (pref A) := by
  have he : pref A = conv A (fun _ => 1) := by funext n; simp [pref,conv]
  rw [he]
  exact conv_mult ha (by intro a b _ _ _;simp)

lemma pref_pow (A : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pref A (p^(k+1)) = pref A (p^k) + A (p^(k+1)) := by
  simp only [pref,Nat.divisors_prime_pow hp,sum_map,Function.Embedding.coeFn_mk]
  rw [sum_range_succ]

lemma conv_pow (A : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    conv Sq (pref A) (p^(k+1)) = A (p^(k+1)) + A (p^k) := by
  rw [conv,Nat.divisors_prime_pow hp,sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_range_succ',sum_range_succ',pow_zero,Sq_one,Nat.div_one,one_mul,
    Nat.zero_add,Sq_other hp (by decide) (by decide),zero_mul,add_zero]
  obtain _ | k := k
  · rw [pref_pow A hp 0]
    simp [pref,add_comm]
  rw [sum_range_succ']
  have ht : ∑ i ∈ range k,
      Sq (p^(i+1+1+1)) * pref A (p^(k+1+1) / p^(i+1+1+1)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [Sq_other hp (by omega) (by omega),zero_mul]
  rw [ht,zero_add,Nat.zero_add,Sq_two hp,Nat.pow_div (by omega) hp.pos,
    show k+1+1-2 = k by omega,pref_pow A hp (k+1),pref_pow A hp k]
  ring

end
end Rankin

namespace Rankin
open Finset Complex
noncomputable section

def trin (q s : ℂ) (r : ℕ) := ∑ i ∈ Icc 0 r, ∑ j ∈ Icc 0 (r-i), q^i * s^j
def rect (r : ℕ) := (Icc 0 r) ×ˢ (Icc 0 r)
def lower (r : ℕ) := (rect r).filter (fun x => x.1 + x.2 ≤ r)
def upper (r : ℕ) := (rect r).filter (fun x => ¬x.1 + x.2 ≤ r)

lemma trin_eq (q s : ℂ) (r : ℕ) :
    trin q s r = ∑ x ∈ lower r, q^x.1 * s^x.2 := by
  rw [trin,lower,rect,sum_filter,sum_product]
  refine sum_congr rfl ?_
  intro i hi
  dsimp only
  have he : (Icc 0 r).filter (fun j => i+j ≤ r) = Icc 0 (r-i) := by
    have := (mem_Icc.mp hi).2
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [←sum_filter,he]

lemma upper_eq (q s : ℂ) (hu : q*s = 1) (k : ℕ) :
    ∑ x ∈ upper (k+1), q^x.1 * s^x.2 = trin q s k := by
  rw [trin_eq]
  let rev := fun t : ℕ × ℕ => (k+1-t.2,k+1-t.1)
  refine sum_bij' (fun t _ => rev t) (fun t _ => rev t) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [upper,lower,rect,rev,mem_filter,mem_product,mem_Icc] at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp only [upper,lower,rect,rev,mem_filter,mem_product,mem_Icc] at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp only [upper,rect,rev,mem_filter,mem_product,mem_Icc,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp only [lower,rect,rev,mem_filter,mem_product,mem_Icc,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp only [upper,rect,rev,mem_filter,mem_product,mem_Icc] at h ⊢
    let d := a+b-(k+1)
    have h1 : q^a = q^(k+1-b)*q^d := by rw [←pow_add];congr 1;unfold d;omega
    have h2 : s^b = s^(k+1-a)*s^d := by rw [←pow_add];congr 1;unfold d;omega
    rw [h1,h2,mul_mul_mul_comm,←mul_pow,hu,one_pow,mul_one]

lemma squares (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    let q := a * star b
    let s := b * star a
    ‖∑ i ∈ Icc 0 (k+1), a^i*b^(k+1-i)‖ ^ 2 =
      (trin q s (k+1)).re + (trin q s k).re := by
  intro q s
  have aa : a * star a = 1 := by rw [star_def,mul_conj',ha];simp
  have bb : b * star b = 1 := by rw [star_def,mul_conj',hb];simp
  have hq : q * b = a := by rw [show q = a * star b by rfl,mul_assoc,mul_comm (star b),bb,mul_one]
  have hs : star q = s := by simp [q,s,star_mul]
  have hu : q*s = 1 := by
    unfold s
    rw [←mul_assoc,hq,aa]
  let n := k+1
  have he : (∑ i ∈ Icc 0 n, a^i*b^(n-i)) = (∑ i ∈ Icc 0 n, q^i)*b^n := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have hh : n-i+i=n := Nat.sub_add_cancel (mem_Icc.mp hi).2
    calc
      _ = (q*b)^i * b^(n-i) := by rw [hq]
      _ = _ := by rw [mul_pow,mul_assoc,mul_comm (b^i),←pow_add,hh]
  have hp : (∑ i ∈ Icc 0 n, q^i) * star (∑ i ∈ Icc 0 n, q^i) =
      trin q s (k+1) + trin q s k := by
    rw [star_sum]
    simp_rw [star_pow,hs]
    rw [Finset.sum_mul, trin_eq q s (k+1),←upper_eq q s hu k]
    simp_rw [Finset.mul_sum]
    unfold upper lower
    rw [sum_filter_add_sum_filter_not,rect,sum_product]
  rw [he,norm_mul,norm_pow,hb,one_pow,mul_one,← add_re,← hp,star_def,mul_conj,
    ofReal_re,normSq_eq_norm_sq]

lemma trin_bound (q s : ℂ) (hq : ‖q‖ = 1) (hs : ‖s‖ = 1) (r : ℕ) :
    |(trin q s r).re| ≤ ((∑ i ∈ Icc 0 r, (Icc 0 (r-i)).card : ℕ):ℝ) := by
  apply (abs_re_le_norm _).trans
  unfold trin
  rw [Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  exact (norm_sum_le _ _).trans (by simp [norm_pow,hq,hs])

lemma rect_bound (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (r : ℕ) :
    ‖∑ i ∈ Icc 0 r, a^i*b^(r-i)‖ ^ 2 ≤ ((Icc 0 r).card:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sum_le _ _).trans (by simp [norm_pow,ha,hb])

end
end Rankin

namespace Rankin
open Real MeasureTheory
noncomputable section

def base (x : ℝ) := (4 * cos x ^ 2 - 1) * sin x ^ 2
def primitive (x : ℝ) := sin (2*x)/4 - sin (4*x)/8

lemma integrate (a b : ℝ) : (∫ x in a..b, base x) = primitive b - primitive a := by
  have eq : base = fun x => (cos (2*x) - cos (4*x))/2 := by
    funext x
    rw [show 4*x = 2*(2*x) by ring,cos_two_mul (2*x),cos_two_mul,base,sin_sq]
    ring
  rw [eq,intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ => cos (2*x))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => cos (4*x))).intervalIntegrable _ _),
    intervalIntegral.integral_comp_mul_left cos (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left cos (by norm_num : (4:ℝ) ≠ 0),
    integral_cos,integral_cos,smul_eq_mul,smul_eq_mul,primitive,primitive]
  ring

lemma trig : ((2 / Real.pi) *
  intervalIntegral (fun t : ℝ => |4 * (Real.cos t) ^ 2 - 1| * (Real.sin t) ^ 2)
    0 Real.pi MeasureTheory.volume =
  3 * Real.sqrt 3 / (2 * Real.pi)) := by
  let a := π/3
  let b := π-a
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ b := by unfold b a; linarith [pi_pos]
  have hb : b ≤ π := by unfold b;linarith
  have ca : cos a = 1/2 := cos_pi_div_three
  have cb : cos b = -(1/2) := by rw [show b = π-a from rfl,cos_pi_sub,ca]
  let f (x : ℝ) := |4*cos x^2-1| * sin x^2
  have hf (u v : ℝ) : IntervalIntegrable f volume u v :=
    (by unfold f;fun_prop : Continuous f).intervalIntegrable u v
  have c1 : (∫ x in (0:ℝ)..a, f x) = ∫ x in (0:ℝ)..a, base x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have hc := cos_le_cos_of_nonneg_of_le_pi hx.1 (hab.trans hb) hx.2
    unfold f base
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (cos x - 1/2)] : 0 ≤ 4*cos x^2-1)]
  have c2 : (∫ x in a..b, f x) = -(∫ x in a..b, base x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hc := cos_le_cos_of_nonneg_of_le_pi ha (hx.2.trans hb) hx.1
    have hd := cos_le_cos_of_nonneg_of_le_pi (ha.trans hx.1) hb hx.2
    unfold f base
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)] :
      4*cos x^2-1 ≤ 0), neg_mul]
  have c3 : (∫ x in b..π, f x) = ∫ x in b..π, base x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    have hc := cos_le_cos_of_nonneg_of_le_pi (ha.trans hab) hx.2 hx.1
    unfold f base
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (cos x + 1/2)] : 0 ≤ 4*cos x^2-1)]
  have s1 : sin (2*a) = √3/2 := by
    rw [show 2*a = π-π/3 by unfold a;ring,sin_pi_sub,sin_pi_div_three]
  have s2 : sin (4*a) = -(√3/2) := by
    rw [show 4*a = π/3+π by unfold a;ring,sin_add_pi,sin_pi_div_three]
  have s3 : sin (2*b) = -(√3/2) := by
    rw [show 2*b = 4*a by unfold b a;ring,s2]
  have s4 : sin (4*b) = √3/2 := by
    rw [show 4*b = 2*a+2*π by unfold b a;ring,sin_add_two_pi,s1]
  change 2 / π * (∫ x in (0:ℝ)..π, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a π),
    ← intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b π),c1,c2,c3,integrate,
    integrate,integrate]
  simp only [primitive,s1,s2,s3,s4,mul_zero,sin_zero,show 4*π = 2*π + 2*π by ring,
    sin_add_two_pi,sin_two_pi]
  ring
end
end Rankin

open Finset Rankin

namespace Conjectures.Goldbach

theorem Ms06RankinSelbergDiagonalConvAndAdjointMean :
  letI := Classical.propDecidable;
  (∀ (lam : ℕ → ℂ) (F A : ℕ → ℝ) (alpha beta : ℕ → ℂ),
    lam 1 = 1 → A 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      lam (m * n) = lam m * lam n ∧ A (m * n) = A m * A n) →
    (∀ p : ℕ, p.Prime → ‖alpha p‖ = 1 ∧ ‖beta p‖ = 1) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r →
      lam (p ^ r) = (Finset.Icc 0 r).sum (fun j => (alpha p) ^ j * (beta p) ^ (r - j)) ∧
      A (p ^ r) =
        ((Finset.Icc 0 r).sum (fun i =>
          (Finset.Icc 0 (r - i)).sum (fun j =>
            (alpha p * star (beta p)) ^ i * (beta p * star (alpha p)) ^ j))).re) →
    (∀ n : ℕ, 1 ≤ n → F n = ‖lam n‖ ^ 2) →
    let h_sq : ℕ → ℝ := fun d =>
      if ∃ m : ℕ, m * m = d then (ArithmeticFunction.moebius (Nat.sqrt d) : ℝ) else 0
    let d_piltz : ℕ → ℕ → ℕ := fun k n =>
      ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
        (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
    ∀ n : ℕ, 1 ≤ n →
      (Nat.divisors n).sum (fun d => ((Nat.divisors (n / d)).sum A) * h_sq d) = F n ∧
      |A n| ≤ (d_piltz 3 n : ℝ) ∧
      F n ≤ (d_piltz 4 n : ℝ)) ∧
  ((2 / Real.pi) *
    intervalIntegral (fun t : ℝ => |4 * (Real.cos t) ^ 2 - 1| * (Real.sin t) ^ 2)
      0 Real.pi MeasureTheory.volume =
    3 * Real.sqrt 3 / (2 * Real.pi)) := by
  refine ⟨?_,Rankin.trig⟩
  intro L F A a b hl ha hm hab hp hF h d
  have hh : h = Rankin.Sq := by
    funext i
    unfold h Rankin.Sq
    congr 1
  have hd : d = Rankin.tau := by
    funext j n
    unfold d Rankin.tau Rankin.forms
    congr 2
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hh,hd]
  have hA : Mult A := fun m n hu hv hc => (hm m n hu hv hc).2
  have hC := conv_mult Sq_mult (pref_mult hA)
  have hmul : Mult F := by
    intro m n hu hv hc
    rw [hF _ (Nat.mul_pos hu hv),hF _ hu,hF _ hv,(hm m n hu hv hc).1,norm_mul,mul_pow]
  have hT (p r : ℕ) (hpr : p.Prime) :
      A (p^r) = (trin (a p * star (b p)) (b p * star (a p)) r).re := by
    obtain _ | r := r
    · simp [trin,ha]
    exact (hp _ _ hpr (Nat.succ_pos _)).2
  intro n hn
  have he : (∑ i ∈ n.divisors, (∑ t ∈ (n/i).divisors,A t) * Sq i) =
      conv Sq (pref A) n := by
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  clear he
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have ht : 1 ≤ tau 3 1 := by simpa using tau3 Nat.prime_two 0
    have hu : 1 ≤ tau 4 1 := by simpa using tau4 Nat.prime_two 0
    simp [conv,pref,Sq_one,hF 1 le_rfl,hl,ha,ht,hu]
  | coprime m n hu hv hc ih ih' =>
    have hm' : 1 ≤ m := by omega
    have hn' : 1 ≤ n := by omega
    obtain ⟨h1,h2,h3⟩ := ih hm'
    obtain ⟨g1,g2,g3⟩ := ih' hn'
    rw [hC m n hm' hn' hc,h1,g1,hmul m n hm' hn' hc,hA m n hm' hn' hc,abs_mul]
    refine ⟨rfl,?_,?_⟩
    · apply (mul_le_mul h2 g2 (abs_nonneg _) (by positivity)).trans
      exact_mod_cast tau_mul 3 hm' hn' hc
    · have h0 : 0 ≤ F n := by rw [hF _ hn']; positivity
      apply (mul_le_mul h3 g3 h0 (by positivity)).trans
      exact_mod_cast tau_mul 4 hm' hn' hc
  | prime_pow p r hpr hr =>
    obtain _ | k := r
    · omega
    obtain ⟨hpa,hpb⟩ := hab p hpr
    have hL := (hp p (k+1) hpr hr).1
    rw [conv_pow A hpr k,hT p (k+1) hpr,hT p k hpr,hF _ hn,hL]
    refine ⟨(squares _ _ hpa hpb k).symm,?_,?_⟩
    · apply (trin_bound _ _ (by simp [hpa,hpb]) (by simp [hpa,hpb]) (k+1)).trans
      exact_mod_cast tau3 hpr (k+1)
    · apply (rect_bound _ _ hpa hpb (k+1)).trans
      exact_mod_cast tau4 hpr (k+1)

end Conjectures.Goldbach
