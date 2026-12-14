import Conjectures.Goldbach.Anon01Shift.Modular
import Conjectures.Goldbach.Anon01Shift.Uniform

/- Work at scale R = T^500 and truncate the damped Fourier series at T^501.
The modular estimate saves four powers of T on an off-diagonal pair.
The sum of the diagonal costs is controlled by the second moment. -/



noncomputable section
open Finset Complex Filter
open scoped Real
namespace DeltaShift

lemma polynomial_energy {N : ℕ} {b : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ r : ℕ, ∀ u : ℤ, ‖polynomial N b r u‖ ≤ A) :
    ∑ n ∈ Icc 1 N, ‖b n‖^2 ≤ A^2 := by
  let c : ℤ → ℂ := fun j => if 1 ≤ j then b j.toNat else 0
  let F := (spectrum N).filter fun j => 1 ≤ j
  have him : F = (Icc 1 N).image (fun n : ℕ => (n:ℤ)) := by
    ext j
    simp only [F,mem_filter,spectrum,mem_Icc,mem_image]
    constructor
    · intro h
      exact ⟨j.toNat,by omega,by omega⟩
    · rintro ⟨n,hn,rfl⟩
      omega
  have h (f : ℤ → ℂ → ℝ) (hf : ∀ j, f j 0 = 0) :
      ∑ j ∈ spectrum N, f j (c j) = ∑ n ∈ Icc 1 N, f n (b n) := by
    rw [← sum_subset (filter_subset (fun j => 1 ≤ j) (spectrum N))
      (fun j hj hn => by
        dsimp only [c]
        rw [ite_eq_right (fun h => hn (mem_filter.mpr ⟨hj,h⟩)),hf]),
      show ((spectrum N).filter fun j => 1 ≤ j) = _ from him,
      sum_image (by exact fun a _ d _ eq => Int.ofNat_inj.mp eq)]
    refine sum_congr rfl fun n hn => ?_
    simp only [c, ite_eq_left (show (1:ℤ) ≤ n by exact_mod_cast (mem_Icc.mp hn).1),
      Int.toNat_natCast]
  rw [← h (fun _ z => ‖z‖^2) (fun _ => by simp)]
  refine coeff_energy hA (fun r m _ => le_trans (le_of_eq (congrArg norm ?_)) (hp r m))
  rw [evaluate, ← sum_subset (filter_subset (fun j => 1 ≤ j) (spectrum N))
    (fun j hj hn => by
      dsimp only [c]
      rw [ite_eq_right (fun h => hn (mem_filter.mpr ⟨hj,h⟩)), zero_mul]),
    show ((spectrum N).filter fun j => 1 ≤ j) = _ from him,
    sum_image (by exact fun a _ d _ eq => Int.ofNat_inj.mp eq)]
  refine sum_congr rfl fun n hn => ?_
  simp only [c, ite_eq_left (show (1:ℤ) ≤ n by exact_mod_cast (mem_Icc.mp hn).1),
    Int.toNat_natCast, mul_comm (n:ℤ)]

def smooth (R : ℝ) (n : ℕ) : ℝ :=
  ((DeltaMean.tau n:ℝ)*Real.exp (-(2*π*n*(1/R)))) / R^(11/2:ℝ)

lemma smooth_cast {R : ℝ} {n : ℕ} (hn : 0 < n) :
    (smooth R n : ℂ) = damped (1/R) n / ((R^(11/2:ℝ):ℝ):ℂ) := by
  rw [smooth,damped,DeltaProof.tpoly n hn,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_intCast]
  rfl

lemma smooth_sq {R : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n) :
    smooth R n ^ 2 = ‖damped (1/R) n‖^2 / R^11 := by
  have hpow : (R^(11/2:ℝ))^2 = R^11 := by
    rw [← Real.rpow_mul_natCast hR.le]
    norm_num
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, smooth_cast hn, norm_div, div_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), hpow]

lemma smooth_conv {R : ℝ} (hR : 0 < R) (N p q : ℕ) (H : ℤ) :
    |convolution (smooth R) N p q H| =
      ‖coeff (damped (1/R)) N p q H 0‖ / R^11 := by
  have hpow : (R^(11/2:ℝ))^2 = R^11 := by
    rw [← Real.rpow_mul_natCast hR.le]
    norm_num
  have h : (convolution (smooth R) N p q H : ℂ) =
      coeff (damped (1/R)) N p q H 0 / ((R^11:ℝ):ℂ) := by
    rw [convolution, coeff, Complex.ofReal_sum, sum_div]
    simp only [sub_eq_zero]
    refine sum_congr rfl fun uv huv => ?_
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    rw [Complex.ofReal_mul,smooth_cast (mem_Icc.mp hu).1,smooth_cast (mem_Icc.mp hv).1,
      div_mul_div_comm, ← sq, ← Complex.ofReal_pow, hpow]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

set_option maxRecDepth 8192 in
theorem smooth_l2 : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
    ∑ n ∈ Icc 1 (T^501), smooth ((T:ℝ)^500) n ^ 2 ≤ K * (T:ℝ)^500 := by
  obtain ⟨C,hC,hpoly⟩ := polynomial_uniform
  refine ⟨C^2,by positivity,?_⟩
  filter_upwards [hpoly,eventually_ge_atTop 1] with T hp ht
  have hx : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hR : 0 < (T:ℝ)^500 := by positivity
  have hb := polynomial_energy (by positivity) hp
  calc
    _ = (∑ n ∈ Icc 1 (T^501), ‖damped (1/(T:ℝ)^500) n‖^2) / ((T:ℝ)^500)^11 := by
      rw [sum_div]
      exact sum_congr rfl fun n hn => smooth_sq hR (mem_Icc.mp hn).1
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_mul, ← pow_add]
      rw [mul_pow, ← pow_mul] at hb
      exact hb

lemma displacement_small {p q T h : ℕ} (hp : p ≤ T) (hq : q ≤ T) (hh : h ≤ T^501) :
    (displacement p q h).natAbs ≤ 2*T^502 := by
  have hm : ((p:ℤ)-q).natAbs ≤ 2*T := by omega
  rw [displacement, Int.natAbs_mul, Int.natAbs_natCast, show 502 = 501+1 by decide,
    pow_succ', ← Nat.mul_assoc]
  exact Nat.mul_le_mul hm hh

set_option maxRecDepth 8192 in
theorem smooth_pairs : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∀ p q h : ℕ,
    p.Prime → p ≤ T → q.Prime → q ≤ T → p ≠ q → 1 ≤ h → h ≤ T^501 →
    |pairSum (smooth ((T:ℝ)^500)) (T^501) h (T^501+h) p q| ≤ K * (T:ℝ)^496 := by
  obtain ⟨K,hK,hconv⟩ := smooth_convolution
  refine ⟨K,hK,?_⟩
  filter_upwards [hconv,eventually_ge_atTop 1] with T hc ht p q h hp hp' hq hq' hne hh hh'
  have hx : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  rw [pair_eq_convolution _ hp hq hne (Nat.div_le_self _ _), smooth_conv (by positivity),
    div_le_iff₀ (by positivity), mul_assoc, ← pow_mul, ← pow_add]
  exact hc p q hp.pos hp' hq.pos hq' _ (shift_nonzero hh hne) (displacement_small hp' hq' hh')

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

def block (f : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (p a b : ℕ) :=
  ∑ m ∈ Ioc a b, w m * f p m

def Frame (Q : Finset ℕ) (f : ℕ → ℕ → ℝ) (E : ℕ → ℝ) : Prop :=
  (∀ p, 0 ≤ E p) ∧ ∀ S ⊆ Q, ∀ a b : ℕ,
    ∑ m ∈ Ioc a b, (∑ p ∈ S, f p m)^2 ≤ ∑ p ∈ S, E p

lemma abs_mass {P : Finset ℕ} {v : ℕ → ℝ} {B : ℝ}
    (hv : ∀ S ⊆ P, |∑ p ∈ S, v p| ≤ B) : ∑ p ∈ P, |v p| ≤ 2*B := by
  rw [← sum_filter_add_sum_filter_not P (fun p => 0 ≤ v p), two_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (hv _ (filter_subset (fun p => 0 ≤ v p) P))
    exact (le_of_eq (sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2)).trans
      (le_abs_self _)
  · refine le_trans ?_ (hv _ (filter_subset (fun p => ¬ 0 ≤ v p) P))
    calc
      _ = ∑ p ∈ P with ¬ 0 ≤ v p, -v p :=
        sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
      _ ≤ _ := by rw [sum_neg_distrib]; exact neg_le_abs _

lemma Frame.block_le {Q P : Finset ℕ} {f : ℕ → ℕ → ℝ} {E w : ℕ → ℝ}
    (h : Frame Q f E) (hw : ∀ m, |w m| ≤ 1) (hP : P ⊆ Q) (a b : ℕ) :
    ∑ p ∈ P, |block f w p a b| ≤ 2 * (Real.sqrt (↑(b-a):ℝ) * Real.sqrt (∑ p ∈ P, E p)) := by
  refine abs_mass fun S hS => ?_
  simp only [block]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply le_of_sq_le_sq _ (by positivity)
  have hE : 0 ≤ ∑ p ∈ P, E p := sum_nonneg fun i _ => h.1 i
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans_eq ?_
    · intro m _
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw m) 2
    · rw [nsmul_eq_mul, mul_one, Nat.card_Ioc]
  · exact (h.2 S (hS.trans hP) a b).trans
      (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => h.1 i))

lemma join_sqrt {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt x * Real.sqrt u + Real.sqrt x * Real.sqrt v ≤
      Real.sqrt (x+x) * Real.sqrt (u+v) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← mul_add, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← two_mul, mul_right_comm]
  have he : (Real.sqrt u + Real.sqrt v)^2 ≤ 2*(u+v) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, sq_nonneg (Real.sqrt u - Real.sqrt v)]
  exact (mul_le_mul_of_nonneg_left he hx).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem Frame.dyadic {Q P : Finset ℕ} {f : ℕ → ℕ → ℝ} {E w : ℕ → ℝ}
    (h : Frame Q f E) (hw : ∀ m, |w m| ≤ 1) (t : ℕ → ℕ) (a j : ℕ) (hP : P ⊆ Q) :
    ∑ p ∈ P, |block f w p a (min (a+2^j) (t p))| ≤
      2*((j:ℝ)+1) * (Real.sqrt ((2:ℝ)^j) * Real.sqrt (∑ p ∈ P, E p)) := by
  induction j generalizing a P with
  | zero =>
    have hb := h.block_le hw hP a (a+1)
    simp only [Nat.add_sub_cancel_left, Nat.cast_one] at hb
    simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
    refine le_trans (sum_le_sum fun p _ => ?_) hb
    by_cases ht : a+1 ≤ t p
    · rw [min_eq_left ht]
    · rw [block, Ioc_eq_empty_of_le (show min (a+1) (t p) ≤ a by omega),
        sum_empty, abs_zero]
      exact abs_nonneg _
  | succ j ih =>
    let b := a + 2^j
    let c := b + 2^j
    let A := P.filter fun p => t p ≤ b
    let B := P.filter fun p => ¬ t p ≤ b
    have ha : A ⊆ P := filter_subset _ _
    have hb : B ⊆ P := filter_subset _ _
    have h1 := ih a (ha.trans hP)
    have h2 := ih b (hb.trans hP)
    have hc : a + 2^(j+1) = c := by unfold c b; rw [pow_succ]; omega
    have he : (∑ p ∈ A, E p) + ∑ p ∈ B, E p = ∑ p ∈ P, E p :=
      sum_filter_add_sum_filter_not P (fun p => t p ≤ b) E
    have hAB := join_sqrt (x := (2:ℝ)^j) (by positivity)
      (show 0 ≤ ∑ p ∈ A, E p from sum_nonneg fun i _ => h.1 i)
      (show 0 ≤ ∑ p ∈ B, E p from sum_nonneg fun i _ => h.1 i)
    rw [he, ← two_mul, ← pow_succ'] at hAB
    have h3 := h.block_le hw (hb.trans hP) a b
    rw [show b-a=2^j from Nat.add_sub_cancel_left _ _, Nat.cast_pow, Nat.cast_ofNat] at h3
    have h4 := h3.trans (show _ ≤ 2*(Real.sqrt ((2:ℝ)^(j+1)) * Real.sqrt (∑ p ∈ P, E p)) from
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt
        (pow_le_pow_right₀ (by norm_num) (by omega))) (Real.sqrt_le_sqrt
          (sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => h.1 i))) (by positivity)
          (by positivity)) (by norm_num))
    rw [hc, ← sum_filter_add_sum_filter_not P (fun p => t p ≤ b)]
    calc
      _ ≤ ((∑ p ∈ A, |block f w p a (min b (t p))|) +
          ∑ p ∈ B, |block f w p b (min c (t p))|) + ∑ p ∈ B, |block f w p a b| := by
        rw [add_assoc, ← sum_add_distrib]
        apply add_le_add
        · refine sum_le_sum fun p hp => ?_
          have ht := (mem_filter.mp hp).2
          have ht' : t p ≤ c := ht.trans (Nat.le_add_right _ _)
          rw [min_eq_right ht, min_eq_right ht']
        · refine sum_le_sum fun p hp => ?_
          have ht := (mem_filter.mp hp).2
          rw [block, ← sum_Ioc_consecutive _ (show a ≤ b from Nat.le_add_right _ _)
            (show b ≤ min c (t p) from le_min (Nat.le_add_right _ _) (le_of_not_ge ht)),add_comm]
          exact abs_add_le _ _
      _ ≤ _ := by
        have hv := add_le_add h1 h2
        rw [← mul_add] at hv
        have hl := hv.trans (mul_le_mul_of_nonneg_left hAB (by positivity))
        exact (add_le_add hl h4).trans_eq (by push_cast; ring)

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

lemma abel_range {f g : ℕ → ℝ} {A B : ℝ} {M : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hmono : Monotone f ∨ Antitone f) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ A)
    (hg : ∀ t ≤ M, |∑ i ∈ range t, g i| ≤ B) (t : ℕ) (ht : t ≤ M) :
    |∑ i ∈ range t, f i * g i| ≤ 2*A*B := by
  have hv : ∑ i ∈ range (t-1), |f (i+1) - f i| ≤ A := by
    rcases hmono with h | h
    · simp_rw [abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ _)))]
      rw [sum_range_sub]
      exact (sub_le_self _ (hf 0).1).trans (hf _).2
    · have H (i : ℕ) : |f (i+1) - f i| = f i - f (i+1) := by
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ _)))]
      simp_rw [H]
      rw [sum_range_sub']
      exact (sub_le_self _ (hf _).1).trans (hf _).2
  have hs := sum_range_by_parts f g t
  simp only [smul_eq_mul] at hs
  rw [hs]
  refine (abs_sub _ _).trans ?_
  rw [two_mul,add_mul,abs_mul,abs_of_nonneg (hf _).1]
  refine add_le_add (mul_le_mul (hf _).2 (hg t ht) (abs_nonneg _) ha) ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hb)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg (i+1) (by have := mem_range.mp hi; omega))
    (abs_nonneg _)

lemma sum_Ioc_zero_eq (f : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Ioc 0 M, f i = ∑ i ∈ range M, f (i+1) := by
  rw [show Ioc 0 M = Ico 1 (M+1) by ext i; rw [mem_Ioc,mem_Ico]; omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => congrArg f (Nat.add_comm 1 i)

lemma abel {f g : ℕ → ℝ} {A B : ℝ} {M : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hmono : Monotone f ∨ Antitone f) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ A)
    (hg : ∀ t ≤ M, |∑ i ∈ Ioc 0 t, g i| ≤ B) (t : ℕ) (ht : t ≤ M) :
    |∑ i ∈ Ioc 0 t, f i * g i| ≤ 2*A*B := by
  simp_rw [sum_Ioc_zero_eq] at hg ⊢
  refine abel_range (f := fun i => f (i+1)) (g := fun i => g (i+1)) ha hb ?_
    (fun i => hf (i+1)) hg t ht
  rcases hmono with h | h
  · exact Or.inl fun _ _ h' => h (Nat.add_le_add_right h' 1)
  · exact Or.inr fun _ _ h' => h (Nat.add_le_add_right h' 1)

lemma pick_max (v : ℕ → ℝ) (M : ℕ) :
    ∃ t ≤ M, ∀ j ≤ M, |v j| ≤ |v t| := by
  obtain ⟨t,ht,h⟩ := exists_max_image (Iic M) (fun j => |v j|) ⟨M,mem_Iic.mpr le_rfl⟩
  exact ⟨t,mem_Iic.mp ht,fun j hj => h j (mem_Iic.mpr hj)⟩

set_option maxHeartbeats 600000 in
theorem Frame.sharp {Q : Finset ℕ} {f u v : ℕ → ℕ → ℝ} {E w : ℕ → ℝ} {A B : ℝ}
    (h : Frame Q f E) (hw : ∀ m, |w m| ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : ∀ p, Monotone (u p)) (hv : ∀ p, Antitone (v p))
    (hu' : ∀ p m, 0 ≤ u p m ∧ u p m ≤ A) (hv' : ∀ p m, 0 ≤ v p m ∧ v p m ≤ B)
    (M : ℕ) :
    |∑ p ∈ Q, ∑ m ∈ Ioc 0 M, v p m * (u p m * (w m * f p m))| ≤
    2*B*(2*A)*(2*((M.log2:ℝ)+2)) * (Real.sqrt (2*M) * Real.sqrt (∑ p ∈ Q, E p)) := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp
  choose t ht hmax using fun p => pick_max (block f w p 0) M
  have hloc (p : ℕ) :
      |∑ m ∈ Ioc 0 M, v p m * (u p m * (w m * f p m))| ≤
        2*B*(2*A)*|block f w p 0 (t p)| := by
    rw [mul_assoc (2*B)]
    have h1 := abel (g := fun m => w m * f p m) ha (abs_nonneg _) (Or.inl (hu p))
      (hu' p) (hmax p)
    exact abel hb (by positivity) (Or.inr (hv p)) (hv' p) h1 M le_rfl
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => hloc p).trans ?_)
  rw [← mul_sum, mul_assoc (2*B*(2*A))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdy := h.dyadic hw t 0 (M.log2+1) (Subset.refl Q)
  have he (p : ℕ) : min (0+2^(M.log2+1)) (t p) = t p :=
    min_eq_right ((ht p).trans (by rw [zero_add]; exact Nat.lt_log2_self.le))
  simp_rw [he] at hdy
  rw [Nat.cast_add,Nat.cast_one,add_assoc ((M.log2):ℝ),one_add_one_eq_two] at hdy
  refine hdy.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (by positivity)) (by positivity))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log2_self_le hM.ne') (by norm_num)

end DeltaShift
end

noncomputable section
open Finset Filter
namespace DeltaShift

def rowEnergy (a : ℕ → ℝ) (N h T : ℕ) (D : ℝ) (p : ℕ) :=
  (∑ m ∈ Icc 1 (N+h), row a N h p m ^ 2) + T * D

lemma small_set {Q : Finset ℕ} {T : ℕ} (h : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ T) :
    Q.card ≤ T := by
  refine (card_le_card (show Q ⊆ Icc 1 T from fun p hp =>
    mem_Icc.mpr ⟨(h p hp).1.pos,(h p hp).2⟩)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]

lemma square_interval (a : ℕ → ℝ) {S : Finset ℕ} {N h : ℕ} (u v : ℕ)
    (hS : ∀ p ∈ S, 0 < p) :
    ∑ m ∈ Ioc u v, (∑ p ∈ S, row a N h p m)^2 ≤ diag a S N h (N+h) + off a S N h (N+h) := by
  rw [← square_expand]
  let F := fun m : ℕ => (∑ p ∈ S, row a N h p m)^2
  change ∑ m ∈ Ioc u v, F m ≤ ∑ m ∈ Icc 1 (N+h), F m
  refine le_trans (le_of_eq (sum_subset (show Ioc u v ∩ Icc 1 (N+h) ⊆ Ioc u v from inter_subset_left) ?_).symm)
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _))
  intro m hm hmn
  have hm1 := (mem_Ioc.mp hm).1
  have hmn' : m ∉ Icc 1 (N+h) := fun hi => hmn (mem_inter.mpr ⟨hm,hi⟩)
  have hm' : N+h < m := by rw [mem_Icc] at hmn'; omega
  have hr (p : ℕ) (hp : p ∈ S) : row a N h p m = 0 := by
    have ht := hm'.trans_le (Nat.le_mul_of_pos_left m (hS p hp))
    exact ite_eq_right fun h0 => ht.not_ge h0.2
  unfold F
  rw [show (∑ p ∈ S, row a N h p m) = 0 from sum_eq_zero hr]
  norm_num

lemma frame_of_pairs {a : ℕ → ℝ} {N h T : ℕ} {D : ℝ} {Q : Finset ℕ} (hD : 0 ≤ D)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ T)
    (hpairs : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → |pairSum a N h (N+h) p q| ≤ D) :
    Frame Q (row a N h) (rowEnergy a N h T D) := by
  refine ⟨fun p => add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity),?_⟩
  intro S hS u v
  have hs := small_set (Q := S) fun p hp => hQ p (hS hp)
  refine (square_interval a u v (fun p hp => (hQ p (hS hp)).1.pos)).trans ?_
  rw [diag,off,← sum_add_distrib]
  refine sum_le_sum fun p hp => add_le_add le_rfl ?_
  refine (sum_le_card_nsmul _ _ D ?_).trans ?_
  · intro q hq
    obtain ⟨hne,hqS⟩ := mem_erase.mp hq
    exact (le_abs_self _).trans (hpairs p (hS hp) q (hS hqS) (Ne.symm hne))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card (erase_subset p S)).trans hs)) hD

lemma energy_total {a : ℕ → ℝ} {N h T : ℕ} {D : ℝ} {Q : Finset ℕ}
    (hD : 0 ≤ D) (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ T)
    (hN : 1 ≤ Real.log N) (hh : h ≤ N) :
    ∑ p ∈ Q, rowEnergy a N h T D p ≤
      4*Real.log N * (∑ n ∈ Icc 1 N, a n^2) + (T:ℝ)^2*D := by
  unfold rowEnergy
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sq (T:ℝ),mul_assoc (T:ℝ) (T:ℝ)]
  exact add_le_add (diag_le a Q (fun p hp => (hQ p hp).1) (fun p _ => Nat.div_le_self _ _) hN hh)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_set hQ)) (by positivity))

end DeltaShift
end

noncomputable section
open Finset Filter
namespace DeltaShift

def root (X : ℕ) : ℕ := ⌈(X:ℝ)^(1/500:ℝ)⌉₊

lemma root_atTop : Tendsto root atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/500)).comp
    tendsto_natCast_atTop_atTop)

lemma root_pos {X : ℕ} (hx : 0 < X) : 0 < root X := Nat.ceil_pos.mpr (by positivity)

lemma root_le {X : ℕ} (hx : 1 ≤ X) : root X ≤ X := by
  unfold root
  rw [Nat.ceil_le]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ X by exact_mod_cast hx) (by norm_num : (1/500:ℝ) ≤ 1)

lemma root_pow (X : ℕ) : ((X:ℝ)^(1/500:ℝ))^500 = X := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

set_option maxRecDepth 4096 in
lemma le_root_pow (X : ℕ) : (X:ℝ) ≤ (root X:ℝ)^500 := by
  exact (root_pow X).symm.le.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)

set_option maxRecDepth 4096 in
lemma le_root_pow' (X : ℕ) : X ≤ root X^500 := by
  exact_mod_cast le_root_pow X

set_option maxRecDepth 4096 in
lemma root_pow_le {X : ℕ} (hx : 1 ≤ X) : (root X:ℝ)^500 ≤ (2:ℝ)^500 * X := by
  have h : (1:ℝ) ≤ (X:ℝ)^(1/500:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have h' : (root X:ℝ) ≤ 2 * (X:ℝ)^(1/500:ℝ) := by
    refine (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/500:ℝ))).le.trans ?_
    linarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h' 500).trans_eq ?_
  rw [mul_pow,root_pow]

lemma log2_le {X M : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) (hm : M ≤ 2*X) :
    (M.log2:ℝ)+2 ≤ 6 * Real.log X := by
  rcases M.eq_zero_or_pos with rfl | h
  · rw [show Nat.log2 0 = 0 by rfl,Nat.cast_zero]; linarith
  have h2 : (2:ℝ)^M.log2 ≤ 2*X := by exact_mod_cast (Nat.log2_self_le h.ne').trans hm
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hh := Real.log_le_log (by positivity) h2
  rw [Real.log_pow,Real.log_mul (by norm_num) hx.ne'] at hh
  have hm0 : 0 ≤ (M.log2:ℝ) := Nat.cast_nonneg _
  linarith only [hh, hl, Real.log_two_lt_d9, mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hm0]

def massBound (a : ℕ → ℝ) (N h : ℕ) (Q : Finset ℕ) (K : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Frame Q (row a N h) E ∧ ∑ p ∈ Q, E p ≤ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem uniform_frame : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, Nat.Prime p ∧ p ≤ root X) → ∀ h : ℕ, 1 ≤ h → h ≤ X →
    massBound (smooth ((root X:ℝ)^500)) ((root X)^501) h Q (C*X*Real.log X) := by
  obtain ⟨K,hK,hpair⟩ := smooth_pairs
  obtain ⟨B,hB,hsq⟩ := smooth_l2
  refine ⟨(4*501*B+K)*2^500,by positivity,?_⟩
  filter_upwards [root_atTop.eventually hpair,root_atTop.eventually hsq,
    log_atTop.eventually_ge_atTop 1,eventually_ge_atTop 1] with X hp hb hl hx Q hQ h hh hh'
  let T := root X
  let N := T^501
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have ht : 1 ≤ T := root_pos hx
  have ht0 : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have htX : T ≤ X := root_le hx
  have hxN : X ≤ N := (le_root_pow' X).trans (Nat.pow_le_pow_right ht (by decide))
  have hhN := hh'.trans hxN
  have hN := hl.trans (Real.log_le_log hx0 (Nat.cast_le.mpr hxN))
  have hlu : Real.log N ≤ 501*Real.log X := by
    unfold N
    rw [Nat.cast_pow,Real.log_pow]
    refine mul_le_mul ?_ (Real.log_le_log (by linarith : 0 < (T:ℝ)) (Nat.cast_le.mpr htX))
      (Real.log_natCast_nonneg _) (by norm_num)
    norm_num
  have hD : 0 ≤ K*(T:ℝ)^496 := by positivity
  have hfr := frame_of_pairs (a := smooth ((T:ℝ)^500)) (N := N) (h := h) hD hQ
    (fun p hp' q hq hne => hp p q h (hQ p hp').1 (hQ p hp').2
      (hQ q hq).1 (hQ q hq).2 hne hh hhN)
  refine ⟨_,hfr,(energy_total hD hQ hN hhN).trans ?_⟩
  have hl0 : 0 < Real.log X := by linarith
  have h1 : (T:ℝ)^2*(K*(T:ℝ)^496) ≤ K * (T:ℝ)^500 * Real.log X := by
    rw [mul_left_comm, ← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht0 (by decide)) hK.le).trans
      (le_mul_of_one_le_right (by positivity) hl)
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hlu (by norm_num)) hb
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) h1).trans ?_
  calc
    _ = (4*501*B+K)*(T:ℝ)^500*Real.log X := by ring
    _ ≤ _ := by
      rw [mul_assoc (4*501*B+K) ((2:ℝ)^500)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (root_pow_le hx)
        (by positivity)) hl0.le

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Real
namespace DeltaShift

def cut (X : ℕ) (n : ℕ) : ℝ :=
  if (X:ℝ) / Real.log X ^ 4 ≤ n then DeltaMean.a n else 0

def rising (R X Y : ℝ) (n : ℕ) : ℝ :=
  if Y ≤ (n:ℝ) then Real.exp (2*π*min (n:ℝ) X*(1/R)) else 0

def falling (R X Y : ℝ) (n : ℕ) : ℝ :=
  if (n:ℝ) ≤ X then (R / max Y (n:ℝ)) ^ (11/2:ℝ) else 0

lemma rising_mono {R : ℝ} (hR : 0 < R) (X Y : ℝ) : Monotone (rising R X Y) := by
  intro n m hnm
  have hn : (n:ℝ) ≤ m := Nat.cast_le.mpr hnm
  unfold rising
  split
  · rename_i h
    rw [ite_eq_left (h.trans hn), Real.exp_le_exp]
    gcongr
  · split <;> positivity

lemma falling_anti {R Y : ℝ} (hR : 0 < R) (hY : 0 < Y) (X : ℝ) :
    Antitone (falling R X Y) := by
  intro n m hnm
  have hn : (n:ℝ) ≤ m := Nat.cast_le.mpr hnm
  unfold falling
  split
  · rename_i h
    rw [ite_eq_left (hn.trans h)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact div_le_div_of_nonneg_left hR.le (by positivity) (max_le_max_left Y hn)
  · split <;> positivity

lemma rising_bounds {R X : ℝ} (hR : 0 < R) (hX : X ≤ R) (Y : ℝ) (n : ℕ) :
    0 ≤ rising R X Y n ∧ rising R X Y n ≤ Real.exp (2*π) := by
  unfold rising
  split
  · refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
    rw [mul_one_div, div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hX) (by positivity)
  · exact ⟨le_rfl,(Real.exp_pos _).le⟩

lemma falling_bounds {R X L D : ℝ} (hR : 0 < R) (hX : 0 < X) (hL : 0 < L)
    (hD : 0 < D) (hr : R ≤ D*X) (n : ℕ) :
    0 ≤ falling R X (X/L^4) n ∧ falling R X (X/L^4) n ≤ D^(11/2:ℝ)*L^22 := by
  unfold falling
  split
  · refine ⟨by positivity,?_⟩
    have h : R/max (X/L^4) (n:ℝ) ≤ D*L^4 := by
      refine (div_le_div_of_nonneg_left hR.le (by positivity) (le_max_left _ _)).trans ?_
      rw [div_le_iff₀ (by positivity), mul_assoc, mul_div_cancel₀ _ (by positivity)]
      exact hr
    refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 11/2)).trans_eq ?_
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast_mul hL.le]
    norm_num
  · exact ⟨le_rfl,by positivity⟩

lemma restore {R X Y : ℝ} {n : ℕ} (hR : 0 < R) (hY : Y ≤ n)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ X) :
    falling R X Y n * (rising R X Y n * smooth R n) = DeltaMean.a n := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hRp := Real.rpow_pos_of_pos hR (11/2)
  rw [falling, rising, ite_eq_left hn', ite_eq_left hY, min_eq_left hn', max_eq_right hY,
    Real.div_rpow hR.le hn0.le, smooth, Real.exp_neg, DeltaMean.a]
  have he := Real.exp_pos (2*π*n*(1/R))
  field_simp

lemma row_restore {R : ℝ} {X N : ℕ} (hR : 0 < R) (hN : X ≤ N) (h p m : ℕ) (w : ℝ) :
    w * row (cut X) X h p m =
      falling R X ((X:ℝ)/Real.log X^4) (p*m-h) *
        (rising R X ((X:ℝ)/Real.log X^4) (p*m-h) * (w * row (smooth R) N h p m)) := by
  let n := p*m-h
  let Y := (X:ℝ)/Real.log X^4
  by_cases hp : h < p*m
  · by_cases hx : p*m ≤ X+h
    · rw [row, ite_eq_left ⟨hp,hx⟩, row, ite_eq_left ⟨hp,show p*m ≤ N+h by omega⟩,cut]
      by_cases hY : Y ≤ n
      · rw [ite_eq_left hY, ← restore hR hY (by unfold n; omega)
          (show (n:ℝ) ≤ X from Nat.cast_le.mpr (by unfold n; omega))]
        unfold n Y
        ring
      · rw [ite_eq_right hY, rising, ite_eq_right hY]
        ring
    · rw [row, ite_eq_right (fun h => hx h.2), falling,
        ite_eq_right (show ¬ ((p*m-h:ℕ):ℝ) ≤ X from mt Nat.cast_le.mp (by omega))]
      ring
  · rw [row,ite_eq_right (fun h => hp h.1),row,ite_eq_right (fun h => hp h.1)]
    ring

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Real
namespace DeltaShift

lemma scale_budget {X L M E C : ℝ} (hl : 1 ≤ L) (hx : 0 ≤ X) (hc : 0 ≤ C)
    (hm : 0 ≤ M) (hm' : M ≤ 2*X/L^51) (he : 0 ≤ E) (he' : E ≤ C*X*L) :
    Real.sqrt (2*M) * Real.sqrt E ≤ 2*(C+1)*X/L^25 := by
  have hl0 : 0 < L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) he' he (by positivity)).trans ?_
  calc
    _ = 4*C*(X/L^25)^2 := by field_simp; ring
    _ ≤ (2*(C+1))^2*(X/L^25)^2 := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg C]) (sq_nonneg _)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

def wide (X : ℕ) := ⌈Real.log X ^ 52⌉₊

lemma wide_pos {X : ℕ} (hl : 1 ≤ Real.log X) : 0 < wide X :=
  Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < Real.log X) 52)

lemma wide_ge {X k : ℕ} (hl : 1 ≤ Real.log X) (hk : k ≤ 52) :
    Real.log X ^ k ≤ (wide X : ℝ) :=
  (pow_le_pow_right₀ hl hk).trans (Nat.le_ceil _)

lemma size_small {X h : ℕ} (hl : 1 ≤ Real.log X) (hh : h ≤ X) :
    (((X+h)/wide X:ℕ):ℝ) ≤ 2*X/Real.log X^51 := by
  have hl0 : 0 < Real.log X := by linarith
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_add]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (wide_ge hl (by decide)))
  linarith [Nat.cast_le (α := ℝ) |>.mpr hh]

lemma scaled_mark {R D C : ℝ} {Q : Finset ℕ} {X N h : ℕ} (hx : 0 < X)
    (hl : 1 ≤ Real.log X) (hh : h ≤ X) (hN : X ≤ N)
    (hX : (X:ℝ) ≤ R) (hD : 0 < D) (hR : R ≤ D*X) (hc : 0 < C)
    (hf : massBound (smooth R) N h Q (C*X*Real.log X)) :
    |markedSum (cut X) Q X h ((X+h)/wide X)| ≤
      (2*D^(11/2:ℝ)*(2*Real.exp (2*π))*12*(2*(C+1))) * X / Real.log X^2 := by
  obtain ⟨E,hf,hE⟩ := hf
  let M := (X+h)/wide X
  let Y := (X:ℝ)/Real.log X^4
  let u := fun p m : ℕ => rising R X Y (p*m-h)
  let v := fun p m : ℕ => falling R X Y (p*m-h)
  have hl0 : 0 < Real.log X := by linarith
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have hr := hx0.trans_le hX
  have hu (p : ℕ) : Monotone (u p) :=
    (rising_mono hr X Y).comp (fun _ _ he => Nat.sub_le_sub_right (Nat.mul_le_mul_left p he) h)
  have hv (p : ℕ) : Antitone (v p) :=
    (falling_anti hr (by unfold Y; positivity : 0 < Y) X).comp_monotone
      (fun _ _ he => Nat.sub_le_sub_right (Nat.mul_le_mul_left p he) h)
  have hsum := hf.sharp (weight_le Q) (Real.exp_pos _).le (by positivity) hu hv
    (fun p m => rising_bounds hr hX Y (p*m-h))
    (fun p m => falling_bounds hr hx0 hl0 hD hR (p*m-h)) M
  have he : markedSum (cut X) Q X h M =
      ∑ p ∈ Q, ∑ m ∈ Ioc 0 M, v p m * (u p m * (weight Q m * row (smooth R) N h p m)) := by
    rw [markedSum, show Icc 1 M = Ioc 0 M by ext i; rw [mem_Icc,mem_Ioc]; omega]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun m _ => row_restore hr hN h p m _
  have hsize : M ≤ 2*X := (Nat.div_le_self _ _).trans (by omega)
  have hu' := scale_budget hl hx0.le hc.le (Nat.cast_nonneg _) (size_small hl hh)
    (sum_nonneg fun p _ => hf.1 p) hE
  rw [he]
  refine hsum.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (log2_le hx hl hsize) (by norm_num)) (by positivity)) hu' (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

set_option maxRecDepth 8192 in
theorem marked_cut_bound : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, Nat.Prime p ∧ p ≤ root X) → ∀ h : ℕ, 1 ≤ h → h ≤ X →
    |markedSum (cut X) Q X h ((X+h)/wide X)| ≤ A * X / Real.log X^2 := by
  obtain ⟨C,hC,hf⟩ := uniform_frame
  refine ⟨2*((2:ℝ)^500)^(11/2:ℝ)*(2*Real.exp (2*π))*12*(2*(C+1)),by positivity,?_⟩
  filter_upwards [hf,log_atTop.eventually_ge_atTop 1,eventually_ge_atTop 1] with
    X hframe hl hx Q hQ h hh hh'
  have hN : X ≤ (root X)^501 :=
    (le_root_pow' X).trans (Nat.pow_le_pow_right (root_pos hx) (by decide))
  exact scaled_mark hx hl hh' hN (le_root_pow X) (by positivity) (root_pow_le hx) hC
    (hframe Q hQ h hh hh')

end DeltaShift
end

noncomputable section
open Finset Filter
namespace DeltaShift

lemma short_sum {X : ℕ} {L B : ℝ} {v : ℕ → ℝ} (hl : 0 < L) (hb : 0 < B)
    (hm : ∑ n ∈ Icc 1 X, DeltaMean.a n ^ 2 ≤ B * X)
    (hv : ∀ n ∈ Icc 1 X, |v n| ≤ |DeltaMean.a n|) :
    |∑ n ∈ Icc 1 X with ((n:ℕ):ℝ) < X/L^4, v n| ≤ (B+1)*X/L^2 := by
  let S := (Icc 1 X).filter fun n => ((n:ℕ):ℝ) < X/L^4
  have hcard : (S.card:ℝ) ≤ X/L^4 := by
    have hsub : S ⊆ Icc 1 ⌊(X:ℝ)/L^4⌋₊ := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp hn1).1, Nat.le_floor hn2.le⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hsq : ∑ n ∈ S, v n^2 ≤ B*X := by
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
      (show S ⊆ Icc 1 X from filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hm)
    intro n hn
    exact sq_le_sq.mpr (hv n (mem_filter.mp hn).1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul hcard hsq
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  calc
    _ = B * ((X:ℝ)/L^2)^2 := by field_simp
    _ ≤ (B+1)^2 * ((X:ℝ)/L^2)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

lemma marked_diff {X h M : ℕ} {Q : Finset ℕ} {B : ℝ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hM : ∀ p ∈ Q, (X+h)/p ≤ M)
    (hl : 0 < Real.log X) (hb : 0 < B) (hm : ∑ n ∈ Icc 1 X, DeltaMean.a n ^ 2 ≤ B * X) :
    |markedSum DeltaMean.a Q X h M - markedSum (cut X) Q X h M| ≤
      (B+1)*X/Real.log X^2 := by
  let v (n : ℕ) := density Q (n+h) * (DeltaMean.a n * sign (n+h))
  have hv (n : ℕ) (_ : n ∈ Icc 1 X) : |v n| ≤ |DeltaMean.a n| := by
    rw [show v n = density Q (n+h)*(DeltaMean.a n*sign (n+h)) from rfl,
      abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg (density_bounds hQ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (density_bounds hQ _).2
  refine le_trans (le_of_eq (congrArg abs ?_)) (short_sum hl hb hm hv)
  rw [marked_eq _ Q hQ hM,marked_eq _ Q hQ hM, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hx : (n:ℝ) < (X:ℝ)/Real.log X^4
  · rw [cut,ite_eq_right hx.not_ge, ite_eq_left hx,zero_mul,mul_zero,sub_zero]
  · rw [cut,ite_eq_left (le_of_not_gt hx), ite_eq_right hx,sub_self]

def band (X : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ p ∈ Q, Nat.Prime p ∧ wide X < p ∧ p ≤ root X

theorem marked_uniform : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Q : Finset ℕ, band X Q → ∀ h : ℕ, 1 ≤ h → h ≤ X →
    |corr DeltaMean.a X h - unmarkedSum DeltaMean.a Q X h| ≤ C * X / Real.log X ^ 2 := by
  obtain ⟨A,hA,hcut⟩ := marked_cut_bound
  obtain ⟨B,hB,hmean⟩ := delta_mean
  refine ⟨A+2*(B+1),by positivity,?_⟩
  filter_upwards [hcut,log_atTop.eventually_ge_atTop 1] with X ha hl Q hq h hh hh'
  let M := (X+h)/wide X
  have hl0 : 0 < Real.log X := by linarith
  have hw := wide_pos hl
  have hp : ∀ p ∈ Q, Nat.Prime p := fun p h => (hq p h).1
  have hM : ∀ p ∈ Q, (X+h)/p ≤ M := fun p h => Nat.div_le_div_left (hq p h).2.1.le hw
  have h1 := ha Q (fun p h => ⟨hp p h,(hq p h).2.2⟩) h hh hh'
  have h2 := marked_diff hp hM hl0 hB (hmean X)
  have h3 : |errorSum DeltaMean.a Q X h| ≤ (B+1)*X / Real.log X ^ 2 := by
    refine sq_to_log hl (wide_ge hl (by decide)) (by positivity) hB.le
      ((error_sq DeltaMean.a Q X h hp).trans ?_)
    exact mul_le_mul (repeat_count Q hw hh' (fun p h => (hq p h).2.1))
      ((hmean X).trans (le_mul_of_one_le_right (by positivity) hl))
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have he : corr DeltaMean.a X h - unmarkedSum DeltaMean.a Q X h =
      markedSum (cut X) Q X h M +
        (markedSum DeltaMean.a Q X h M - markedSum (cut X) Q X h M) + errorSum DeltaMean.a Q X h := by
    rw [split_identity _ Q hp hM]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq ?_)
  ring

end DeltaShift
end
