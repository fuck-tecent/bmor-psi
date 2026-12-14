import Mathlib
open Finset
open scoped Classical
noncomputable section
namespace SelbergSegment
open ArithmeticFunction
def M (d : ℕ) : ℝ := moebius d
def F (d : ℕ) : ℝ := d.totient
def A (d : ℕ) : ℝ := M d ^ 2 / F d
def U (R : ℕ) := Icc 1 R
def G (R : ℕ) := ∑ q ∈ U R, A q
def J (R d : ℕ) := (U (R/d)).filter fun j => j.Coprime d
def C (R d : ℕ) := M d * d / (F d * G R) * ∑ j ∈ J R d, A j
def Y (R r : ℕ) := (∑ q ∈ U R, M q *
  (∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d:ℝ)*M (q/d)) / F q) / G R

lemma apos (d : ℕ) : 0 ≤ A d := by unfold A F; positivity

lemma gpos {R : ℕ} (h : 0<R) : 0<G R := by
  apply sum_pos' (fun d _ => apos d)
  exact ⟨1,mem_Icc.mpr ⟨le_rfl,h⟩,by simp [A,F,M]⟩

lemma cmul {d j : ℕ} (h : j.Coprime d) :
    A (j*d) = A j * A d := by
  unfold A F M
  rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  ring

lemma fac {d : ℕ} (hs : Squarefree d) :
    (∑ e ∈ d.divisors,A e) = (d:ℝ)/F d := by
  have h : (∑ e ∈ d.divisors,F (d/e)) = d := by
    rw [Nat.sum_div_divisors d F]
    unfold F
    exact_mod_cast Nat.sum_totient d
  conv_rhs => lhs;rw [←h]
  rw [sum_div]
  refine sum_congr rfl fun e he => ?_
  have hd := Nat.dvd_of_mem_divisors he
  have hsf := hs.squarefree_of_dvd hd
  have hc : e.Coprime (d/e) := Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' hd];exact hs)
  have hp : 0<F (d/e) := by
    unfold F
    exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd)
      (Nat.pos_of_mem_divisors he))
  have heq : F d = F e * F (d/e) := by
    unfold F
    rw [← Nat.cast_mul,← Nat.totient_mul hc,Nat.mul_div_cancel' hd]
  have hm : M e ^ 2 = 1 := by unfold M;exact_mod_cast moebius_sq_eq_one_of_squarefree hsf
  rw [A,hm,heq]
  simpa only [one_mul] using (mul_div_mul_right 1 (F e) hp.ne').symm

lemma major {d R : ℕ} (hd : 0<d) (hs : Squarefree d) :
    ((d:ℝ)/F d) * (∑ j∈J R d,A j) ≤ G R := by
  rw [←fac hs,mul_comm,sum_mul_sum]
  let S := J R d ×ˢ d.divisors
  let f := fun t : ℕ × ℕ => t.1*t.2
  have sub : S.image f ⊆ U R := by
    intro x hx
    obtain ⟨⟨j,e⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hj,he⟩ := mem_product.mp h
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have he1 := Nat.pos_of_mem_divisors he
    have he2 := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he)
    exact mem_Icc.mpr ⟨Nat.mul_pos hj1 he1,(Nat.mul_le_mul_right _ hj2).trans
      ((Nat.mul_le_mul_left _ he2).trans (Nat.div_mul_le_self _ _))⟩
  have inj : Set.InjOn f S := by
    rintro ⟨j,e⟩ h ⟨i,t⟩ h' heq
    obtain ⟨hj,he⟩ := mem_product.mp h
    obtain ⟨hi,ht⟩ := mem_product.mp h'
    change j*e=i*t at heq
    have he' : e=t := by
      have hz := congrArg (fun x => Nat.gcd x d) heq
      rwa [Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hj).2 (Nat.dvd_of_mem_divisors he),
        Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hi).2 (Nat.dvd_of_mem_divisors ht)] at hz
    subst t
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors he) heq) rfl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=A) (fun x _ _ => apos x))
  rw [sum_image inj]
  unfold S
  rw [sum_product]
  exact le_of_eq (sum_congr rfl fun j hj => sum_congr rfl fun e he =>
    (cmul ((mem_filter.mp hj).2.of_dvd_right (Nat.dvd_of_mem_divisors he))).symm)

lemma bound {R d : ℕ} (hr : 0<R) (hd : 0<d) : |C R d| ≤ 1 := by
  by_cases hs : Squarefree d
  · have hp := gpos hr
    have hf : 0 ≤ F d := Nat.cast_nonneg _
    have ha : |M d| = 1 := by unfold M;exact_mod_cast abs_moebius_eq_one_of_squarefree hs
    rw [C,abs_mul,abs_div,abs_mul,ha,abs_mul,abs_of_nonneg hf,abs_of_pos hp,
      abs_of_nonneg (Nat.cast_nonneg d),one_mul,abs_of_nonneg (sum_nonneg fun j _ => apos j),
      div_mul_eq_div_div,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    exact major hd hs
  simp [C,M,moebius_eq_zero_of_not_squarefree hs]

lemma first {R : ℕ} (hr : 0<R) : C R 1 = 1 := by
  have he : J R 1 = U R := by simp [J]
  rw [C,he,show M 1 = 1 by simp [M],show F 1 = 1 by simp [F]]
  simp only [Nat.cast_one,one_mul]
  exact one_div_mul_cancel (gpos hr).ne'

def D (R d q : ℕ) := M q * (d*M (q/d)) / F q / G R

lemma column {R d : ℕ} (hd : 0<d) :
    (∑ q∈(U R).filter (fun q => d∣q), D R d q) = C R d := by
  have he : (U R).filter (fun q => d∣q) = (U (R/d)).image fun j => j*d := by
    ext q
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hq,h⟩
      obtain ⟨hq',hqr⟩ := mem_Icc.mp hq
      exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq' h) hd,
        Nat.div_le_div_right hqr⟩,Nat.div_mul_cancel h⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hj1 hd,(Nat.le_div_iff_mul_le hd).mp hj2⟩,dvd_mul_left _ _⟩
  rw [he,sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hd h),C,J,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.Coprime d
  · rw [ite_eq_left hj,D,Nat.mul_div_cancel _ hd]
    unfold M F A
    unfold M F
    rw [isMultiplicative_moebius.map_mul_of_coprime hj,Nat.totient_mul hj]
    push_cast
    ring
  have hn : ¬Squarefree (j*d) := fun h => hj (Nat.coprime_of_squarefree_mul h)
  simp [D,M,hj,moebius_eq_zero_of_not_squarefree hn]

lemma expand (R r : ℕ) : Y R r = ∑ d∈(U R).filter (fun d => d∣r),C R d := by
  let V := (U R).filter (fun d => d∣r)
  have he (q : ℕ) (hq : q∈U R) :
      q.divisors.filter (fun d => d∣r) = V.filter (fun d => d∣q) := by
    obtain ⟨hp,hu⟩ := mem_Icc.mp hq
    ext d
    unfold V;rw [mem_filter,mem_filter,mem_filter]
    exact ⟨fun h => ⟨⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h.1,
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors h.1)).trans hu⟩,h.2⟩,Nat.dvd_of_mem_divisors h.1⟩,
      fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,by omega⟩,h.1.2⟩⟩
  rw [Y,sum_div]
  calc
    _ = ∑ q∈U R,∑ d∈V, if d∣q then D R d q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [he q hq,←sum_filter,mul_sum,sum_div,sum_div]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [←sum_filter]
      exact column (mem_Icc.mp (mem_filter.mp hd).1).1

lemma unit_weight {R r : ℕ} (hr : 0<R)
    (hh : ∀ p ∈ U R, Nat.Prime p → ¬ p∣r) : (Y R r)^2=1 := by
  have hs : (U R).filter (fun d => d∣r) = {1} := by
    ext d
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hd,hdr⟩
      by_contra h
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨hdp,hdu⟩ := mem_Icc.mp hd
      exact hh p (mem_Icc.mpr ⟨hp.one_le,(Nat.le_of_dvd hdp hpd).trans hdu⟩) hp (dvd_trans hpd hdr)
    · rintro rfl
      exact ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,one_dvd _⟩
  rw [expand,hs,sum_singleton,first hr,one_pow]

def cnt (s : Finset ℕ) (l : ℕ) : ℝ := ((s.filter fun r => l∣r).card:ℝ)
def L (k d e : ℕ) := Nat.lcm k (Nat.lcm d e)

lemma count (s : Finset ℕ) (R k : ℕ) :
    (∑ r∈s.filter (fun r => k∣r),(Y R r)^2) =
      ∑ d∈U R, ∑ e∈U R, C R d*C R e * cnt s (L k d e) := by
  let v := fun r d => if d ∣ r then C R d else 0
  have he (r : ℕ) : Y R r = ∑ d∈U R,v r d := by rw [expand,sum_filter]
  simp_rw [he,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hi : ((s.filter fun r => k∣r).filter fun r => d∣r ∧ e∣r) =
      (s.filter fun r => L k d e ∣ r) := by
    ext r
    simp [L,Nat.lcm_dvd_iff,and_assoc]
  calc
    _ = ∑ r ∈ ((s.filter fun r => k∣r).filter fun r => d∣r ∧ e∣r), C R d*C R e := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hd : d∣r <;> by_cases hh : e∣r <;> simp [v,hd,hh]
    _ = _ := by rw [hi,sum_const,nsmul_eq_mul,mul_comm];rfl

lemma interval (b H : ℕ) {l T : ℕ} (ht : 0<T) (hl : l∣T) :
    |cnt (Ioc b (b+H)) l - (H:ℝ)/T * cnt (Icc 1 T) l| ≤ 1 := by
  have hp : 0<l := Nat.pos_of_dvd_of_pos hl ht
  have hl' : 0<(l:ℝ) := by positivity
  have h : ((Ioc b (b+H)).filter fun r => l∣r) =
      ((Ioc 0 (b+H)).filter fun r => l∣r) \ ((Ioc 0 b).filter fun r => l∣r) := by
    ext r; simp only [mem_filter,mem_Ioc,mem_sdiff];omega
  have sub : ((Ioc 0 b).filter fun r => l∣r) ⊆ ((Ioc 0 (b+H)).filter fun r => l∣r) := by
    intro r hr
    obtain ⟨hm,hd⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (by omega)⟩,hd⟩
  have hi : Icc 1 T = Ioc 0 T := by ext;rw [mem_Icc,mem_Ioc];omega
  unfold cnt
  rw [h,hi,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  simp only [Nat.Ioc_filter_dvd_card_eq_div]
  have hx (x : ℕ) : ((x/l:ℕ):ℝ)*l ≤ x ∧ (x:ℝ)<(((x/l:ℕ):ℝ)+1)*l := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self x l
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x/l))
  have he : ((T/l:ℕ):ℝ)*l = T := by exact_mod_cast Nat.div_mul_cancel hl
  have hz : (H:ℝ)/T * ((T/l:ℕ):ℝ) * l = H := by
    rw [mul_assoc,he,div_mul_cancel₀ _ (by positivity)]
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_left₀ hl').mp <;> linarith only [(hx b).1,(hx b).2,(hx (b+H)).1,(hx (b+H)).2,hz,Nat.cast_add (R:=ℝ) b H]

lemma estimate {R T : ℕ} (hr : 0<R) (ht : 0<T) (hd : ∀ d∈U R,d∣T)
    (k : ℕ) (hk : k∈U R) (b H : ℕ) :
      |(∑ r ∈ (Ioc b (b+H)).filter (fun r => k∣r), (Y R r)^2) -
          (H : ℝ) / (T : ℝ) * (∑ r ∈ (Icc 1 T).filter (fun r => k∣r), (Y R r)^2)| ≤ (R : ℝ)^2 := by
  rw [count,count,mul_sum,←sum_sub_distrib]
  have h : (∑ _d∈U R,∑ _e∈U R,(1:ℝ)) = (R:ℝ)^2 := by simp [U,Nat.card_Icc,sq]
  rw [←h]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd' => ?_
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e he' => ?_
  have hl : L k d e ∣ T := Nat.lcm_dvd (hd _ hk) (Nat.lcm_dvd (hd _ hd') (hd _ he'))
  have hi := interval b H ht hl
  rw [mul_left_comm ((H:ℝ)/T),←mul_sub,abs_mul,abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (bound hr (mem_Icc.mp hd').1) (abs_nonneg _)
    (bound hr (mem_Icc.mp he').1)) (abs_nonneg _) hi

end SelbergSegment
open SelbergSegment

theorem Conjectures.Goldbach.FixedEvenSelbergIntervalDivisorRemainder : (by
  classical
  exact ∀ (R T : ℕ), 0 < R → 0 < T →
    let U := Finset.Icc 1 R
    (∀ d ∈ U, d ∣ T) →
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let φ := fun d : ℕ => (d.totient : ℝ)
    let c := fun q r : ℕ =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℝ) * μ (q/d)
    let G := ∑ q ∈ U, (μ q)^2 / φ q
    let g := fun r : ℕ => (∑ q ∈ U, μ q * c q r / φ q) / G
    let W := fun r : ℕ => (g r)^2
    let I := Finset.Icc 1 T
    let γ := fun d : ℕ =>
      μ d * (d : ℝ) / (φ d * G) *
        (∑ j ∈ (Finset.Icc 1 (R/d)).filter (fun j => Nat.Coprime j d), (μ j)^2 / φ j)
    γ 1 = 1 ∧ (∀ d ∈ U, |γ d| ≤ 1) ∧
    (∀ r : ℕ, g r = ∑ d ∈ U.filter (fun d => d ∣ r), γ d) ∧
    (∀ r : ℕ, (∀ p ∈ U, Nat.Prime p → ¬ p ∣ r) → W r = 1) ∧
    (∀ k ∈ U, ∀ b H : ℕ,
      |(∑ r ∈ (Finset.Ioc b (b+H)).filter (fun r => k ∣ r), W r) -
          (H : ℝ) / (T : ℝ) * (∑ r ∈ I.filter (fun r => k ∣ r), W r)| ≤ (R : ℝ)^2)) := by
  intro R T hr ht
  change (∀ d ∈ U R, d ∣ T) →
    C R 1 = 1 ∧ (∀ d ∈ U R, |C R d| ≤ 1) ∧
    (∀ r : ℕ, Y R r = ∑ d∈(U R).filter (fun d => d∣r), C R d) ∧
    (∀ r : ℕ, (∀ p ∈ U R, Nat.Prime p → ¬ p∣r) → (Y R r)^2 = 1) ∧
    (∀ k ∈ U R, ∀ b H : ℕ,
      |(∑ r ∈ (Ioc b (b+H)).filter (fun r => k∣r), (Y R r)^2) -
          (H : ℝ) / (T : ℝ) * (∑ r ∈ (Icc 1 T).filter (fun r => k∣r), (Y R r)^2)| ≤ (R : ℝ)^2)
  intro hd
  refine ⟨first hr, fun d h => bound hr (mem_Icc.mp h).1, expand R,
    fun _ h => unit_weight hr h, ?_⟩
  intro k hk b H
  exact estimate hr ht hd k hk b H

end
