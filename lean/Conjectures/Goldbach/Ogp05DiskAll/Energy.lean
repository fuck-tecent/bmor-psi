import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Transfer

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def prodG (s : Finset G) := ∏ p ∈ s, p
def padMass (s : Finset G) := ∏ p ∈ s, (1 + 4/N p)

theorem padMass_one (s : Finset G) : 1 ≤ padMass s := by
  apply one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (N_nn _))

theorem padMass_eq (s : Finset G) :
    padMass s = ∑ t ∈ s.powerset, (4:ℝ)^t.card / N (prodG t) := by
  rw [padMass,prod_one_add]
  apply sum_congr rfl
  intro t _
  rw [prodG,N_prod,prod_div_distrib,prod_const]

theorem prodG_dvd {s : Finset G} (h : ∀ p ∈ s, IsPrimaryPrime p) (n : G) :
    prodG s ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  rw [prodG,squarefree_divisor_iff _ (canonical_prod h),Zsqrtd.primeFactors,
    gPrimeFactors_prod_of_primaryPrimes h]

theorem prodG_room {L : ℝ} (hl : 1 ≤ L) {s : Finset G}
    (h : ∀ p ∈ s, N p ≤ exp L) :
    N (prodG s) ≤ exp (s.card * L) := by
  rw [prodG,N_prod,exp_nat_mul]
  simpa using prod_le_prod₀ (fun p _ => N_nn p) h

theorem large_room {L : ℝ} (hl : 1000 ≤ L) :
    exp (L^3) ≤ exp (L^200000 / 2) := by
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 4 ≤ 200000 by decide))
  rw [show (4:ℕ) = 3+1 by rfl,pow_succ L 3]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith : 0 ≤ L) _)

def truncWeight (Qp : Finset G) (L : ℝ) (n : G) : ℝ :=
  if actualPaddingDegreeCut Qp L n then actualPaddingWeight Qp n else 0

theorem truncWeight_le {Qp : Finset G} (hp : ∀ p ∈ Qp, IsPrimaryPrime p) (L : ℝ) (n : G) :
    truncWeight Qp L n ≤ ∑ s ∈ Qp.powerset.filter (fun s => (s.card:ℝ) ≤ 400 * log L),
      if prodG s ∣ n then (4:ℝ) ^ s.card else 0 := by
  unfold truncWeight
  rw [← sum_filter]
  split_ifs with hc
  · let T := Qp.filter (fun p => p ∣ n)
    have he : actualPaddingWeight Qp n = ∑ s ∈ T.powerset, (4:ℝ) ^ s.card := by
      rw [actualPaddingWeight,show actualPaddingDegree Qp n = T.card from rfl,
        show (5:ℝ) = 1 + 4 by norm_num, ← prod_const, prod_one_add]
      simp
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro s hs
    have hs' := mem_powerset.mp hs
    have hsQ : s ⊆ Qp := hs'.trans (filter_subset ..)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsQ, (Nat.cast_le.mpr
      (card_le_card hs')).trans hc⟩, (prodG_dvd (fun p h => hp p (hsQ h)) n).mpr
        (fun p h => (mem_filter.mp (hs' h)).2)⟩
  · exact sum_nonneg fun _ _ => by positivity

theorem truncWeight_sum {Qp : Finset G} (hp : ∀ p ∈ Qp, IsPrimaryPrime p)
    {L X : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000 / 2) ≤ X)
    (hu : ∀ p ∈ Qp, N p ≤ exp L) (i : G) :
    ∑ t ∈ disk X, truncWeight Qp L (i+t) ≤ 47 * X * padMass Qp := by
  have hl0 : 0 ≤ L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  have hcard (s : Finset G) (hs : s ∈ Qp.powerset.filter (fun s => (s.card:ℝ) ≤ 400 * log L)) :
      ∑ t ∈ disk X, (if prodG s ∣ i+t then (4:ℝ)^s.card else 0) ≤
        47 * X * ((4:ℝ)^s.card / N (prodG s)) := by
    obtain ⟨hs',hsb⟩ := mem_filter.mp hs
    have hsQ := mem_powerset.mp hs'
    have hn : prodG s ≠ 0 := (canonical_prod (fun p h => hp p (hsQ h))).ne_zero
    have hr : N (prodG s) ≤ X := by
      refine (prodG_room (by linarith : 1 ≤ L) (fun p h => hu p (hsQ h))).trans ?_
      refine le_trans ?_ ((large_room hl).trans hx)
      apply exp_le_exp.mpr
      rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
      apply mul_le_mul_of_nonneg_right _ hl0
      nlinarith [Real.log_le_self hl0]
    have hb := coset_le hx0 hn (-i) ((one_le_div (N_pos hn)).mpr hr) le_rfl
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have he : (disk X).filter (fun t => prodG s ∣ i+t) = coset X (prodG s) (-i) := by
      ext t
      simp [add_comm i,sub_neg_eq_add]
    rw [he]
    exact (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 4^s.card)).trans_eq (by ring)
  refine (sum_le_sum (fun t _ => truncWeight_le hp L (i+t))).trans ?_
  rw [sum_comm,padMass_eq,mul_sum]
  refine (sum_le_sum hcard).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intro s _ _
  have := N_nn (prodG s)
  positivity

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

theorem test_energy (hl : 1000 ≤ L) (S : Finset G) {X : ℝ}
    (hx : exp (L^200000 / 2) ≤ X) (f : G → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (s : Finset ↥(disk X)) :
    ∑ t ∈ s, ‖u.test S t.val f‖^2 ≤ S.card * (47 * X * padMass u.data.Q) := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : S, 47 * X * padMass u.data.Q := by
      apply sum_le_sum
      intro i _
      have hb := truncWeight_sum u.data.primeQ hl hx
        (fun p hp => by rw [N_nat]; exact u.up _ (mem_union_right _ hp)) i.val
      rw [← sum_coe_sort (disk X)] at hb
      refine le_trans ?_ hb
      refine le_trans (b := ∑ t ∈ s, truncWeight u.data.Q L (i.val+t.val)) ?_ ?_
      · apply sum_le_sum
        intro t _
        have hw := zero_le_one.trans (actualPaddingWeight_one_le u.data.Q (i.val+t.val))
        by_cases hi : i ∈ u.sites S t.val
        · have hq := (mem_filter.mp hi).2.2
          simp only [test, WithLp.ofLp_toLp, hi, ite_true, truncWeight, degreeCut] at *
          simp only [hq, ite_true,norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, g, actualPaddingVertex_sq]
          exact mul_le_of_le_one_right hw (pow_le_one₀ (norm_nonneg _) (hf _))
        · simp only [test,WithLp.ofLp_toLp,hi,ite_false,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,truncWeight]
          split <;> simp [hw]
      · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro t _ _
        unfold truncWeight
        split
        · exact zero_le_one.trans (actualPaddingWeight_one_le _ _)
        · exact le_rfl
    _ = _ := by simp

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real WithLp
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def edgeKeep (d n : G) := integerEdgeKeep u.Q actualPaddingCoefficient (u.pair d) u.g
  L u.K u.degreeCut n

def valid (d n : G) : Prop := u.goodDegree n ∧ u.keep n ∧ u.edgeKeep d n

def enabled (d q n : G) : Prop :=
  u.pair d q ∧ q ∣ n ∧ u.valid d n ∧ u.valid d (n + u.h*q*d)

def term (a : Amplitude) (f g : G → ℂ) (d q n : G) : ℂ :=
  if u.enabled d q n then
    ((actualPaddingCoefficient q * center d n : ℝ) : ℂ) * a d q * f n * g (n + u.h*q*d)
  else 0

lemma site_iff (S : Finset G) (t : G) (i : S) (d : G) :
    u.keep (i.val+t) ∧ u.edgeKeep d (i.val+t) ∧ i ∈ u.sites S t ↔ u.valid d (i.val+t) := by
  rw [sites,mem_filter,valid]
  unfold edgeKeep integerEdgeKeep
  simp only [mem_univ, true_and]
  tauto

lemma edge_as_ite (S : Finset G) (t : G) (i j : S) (d q : G) (hq : q ∈ u.Q) :
    u.edge d q (i.val+t) (j.val+t) =
    if j.val = i.val + u.h*q*d ∧ u.pair d q ∧ q ∣ i.val+t ∧ u.keep (i.val+t) ∧
      u.edgeKeep d (i.val+t) ∧ u.keep (j.val+t) ∧ u.edgeKeep d (j.val+t)
    then L * actualPaddingCoefficient q * center d (i.val+t) / (u.g (i.val+t)*u.g (j.val+t))
    else 0 := by
  have he : j.val + t = i.val + t + u.h*q*d ↔ j.val = i.val + u.h*q*d := by
    rw [add_right_comm,add_left_inj]
  unfold edge vertexIndicator directedIntegerEdge edgeKeep
  simp only [he,hq,true_and]
  by_cases hi : u.keep (i.val+t)
  · by_cases hj : u.keep (j.val+t)
    · simp only [ite_eq_left hi, ite_eq_left hj,one_mul,mul_one]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · simp [hj]
  · simp [hi]

lemma weighted_edge (a : Amplitude) (S : Finset G) (t : G) (f g : G → ℂ) (i j : S)
    (d q : G) (hq : q ∈ u.Q) :
    a d q * (u.edge d q (i.val+t) (j.val+t) : ℂ) * u.test S t g j *
      star (u.test S t (fun n => star (f n)) i) =
    if j.val = i.val + u.h*q*d then (L : ℂ) * u.term a f g d q (i.val+t) else 0 := by
  rw [u.edge_as_ite S t i j d q hq]
  by_cases he : j.val = i.val + u.h*q*d
  · have hn : i.val + t + u.h*q*d = j.val+t := by rw [he,add_right_comm]
    have hk : u.enabled d q (i.val+t) ↔ u.pair d q ∧ q ∣ i.val+t ∧
        u.keep (i.val+t) ∧ u.edgeKeep d (i.val+t) ∧ i ∈ u.sites S t ∧
        u.keep (j.val+t) ∧ u.edgeKeep d (j.val+t) ∧ j ∈ u.sites S t := by
      rw [enabled, hn, ← u.site_iff S t i d, ← u.site_iff S t j d]
      tauto
    rw [ite_eq_left he]
    simp only [and_iff_right he, term, test, ofLp_toLp, hk, hn]
    by_cases hi : i ∈ u.sites S t
    · by_cases hj : j ∈ u.sites S t
      · simp only [hi,hj,ite_true,true_and,and_true,Complex.star_def,map_mul,
          Complex.conj_conj,Complex.conj_ofReal]
        split_ifs
        · simp only [Complex.ofReal_div,Complex.ofReal_mul]
          have nz (n : G) : (u.g n : ℂ) ≠ 0 := by exact_mod_cast actualPaddingVertex_ne_zero _ _
          field_simp [nz]
        · simp
      · simp [hj]
    · simp [hi]
  · simp [he]

def blockSum (a : Amplitude) (S : Finset G) (t : G) (f g : G → ℂ) :=
  ∑ i ∈ S, ∑ d : u.Label, ∑ q ∈ u.Q,
    if i + u.h*q*u.tuple d ∈ S then u.term a f g (u.tuple d) q (i+t) else 0

lemma form_eq (a : Amplitude) (S : Finset G) (t : G) (f g : G → ℂ) :
    u.form a S t f g = (L : ℂ) * u.blockSum a S t f g := by
  unfold form formOp blockSum
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,forward,Matrix.sum_apply,Pi.star_apply,sum_mul,mul_sum]
  conv_rhs => rw [← sum_coe_sort S]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  simp_rw [u.weighted_edge a S t f g i _ (u.tuple d) q hq]
  rw [sum_coe_sort S (fun j => if j = i.val + u.h*q*u.tuple d then
    (L:ℂ)*u.term a f g (u.tuple d) q (i.val+t) else 0)]
  simp [mul_ite]

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

lemma eventually_log_thousand :
    ∀ᶠ L : ℝ in atTop, 1000 * log L ≤ L := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/1000 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with L h hl
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hl), Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ L)] at h
  linarith

lemma coeff_le (hl : 1000 ≤ L) (hlog : 1000 * log L ≤ L)
    {d q : G} (he : u.pair d q) : actualPaddingCoefficient q ≤ exp L := by
  have hp : (q.primeFactors.card:ℝ) ≤ 100 * log L :=
    (Nat.cast_le.mpr (u.data.padding_card (d,q) he)).trans
      (Nat.floor_le (by have := log_nonneg (by linarith : 1 ≤ L); positivity))
  unfold actualPaddingCoefficient
  have h4 : 4 ≤ exp 4 := by linarith [Real.add_one_le_exp 4]
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 _).trans
  rw [← exp_nat_mul, exp_le_exp]
  linarith

lemma term_le (hl : 1000 ≤ L) (hlog : 1000 * log L ≤ L)
    {a : Amplitude} (ha : PhaseBound a) {f g : G → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (d q n : G) :
    ‖u.term a f g d q n‖ ≤ exp L := by
  unfold term
  split_ifs with he
  · have hq := actualPaddingCoefficient_nonneg q
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (actualPaddingCoefficient_nonneg q)]
    refine (mul_le_of_le_one_right (by positivity) (hg _)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (hf _)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (ha _ _)).trans ?_
    exact (mul_le_of_le_one_right (actualPaddingCoefficient_nonneg q) (center_one _ _)).trans
      (u.coeff_le hl hlog he.1)
  · simpa using (exp_pos L).le

lemma family_bound (hl : 1000 ≤ L) (F : u.Label → G → ℂ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ d, ∀ q ∈ u.Q, ‖F d q‖ ≤ C) :
    ‖∑ d, ∑ q ∈ u.Q, F d q‖ ≤ exp (105*L) * C := by
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _d : u.Label, ∑ _q ∈ u.Q, C) ?_ ?_
  · exact sum_le_sum fun d _ => (norm_sum_le _ _).trans (sum_le_sum (hb d))
  simp only [sum_const,nsmul_eq_mul,card_univ]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hc
  have hp := u.card_padding hl
  rw [Fintype.card_coe] at hp
  exact (mul_le_mul (u.card_label hl) hp (by positivity) (exp_pos _).le).trans_eq
    (by rw [← exp_add,show 3*L+102*L = 105*L by ring])

lemma block_le (hl : 1000 ≤ L) (hlog : 1000 * log L ≤ L) (S : Finset G) (t : G)
    {a : Amplitude} (ha : PhaseBound a) {f g : G → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖u.blockSum a S t f g‖ ≤ S.card * exp (106 * L) := by
  unfold blockSum
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _i ∈ S, exp (105*L)*exp L) ?_ ?_
  · apply sum_le_sum
    intro i _
    apply u.family_bound hl _ (exp_pos _).le
    intro d q _
    split
    · exact u.term_le hl hlog ha hf hg _ _ _
    · simpa using (exp_pos L).le
  rw [sum_const,nsmul_eq_mul,← exp_add,show 105*L+L=106*L by ring]

lemma good_blocks (hl : 1000 ≤ L) (S : Finset G) {X : ℝ}
    (hx : exp (L^200000 / 2) ≤ X) {a : Amplitude} (ha : PhaseBound a) {f g : G → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (s : Finset ↥(disk X)) (hok : ∀ t ∈ s, ¬ u.bad a S t.val) :
    L * ‖∑ t ∈ s, u.blockSum a S t.val f g‖ ≤
      141 * (threshold u.J : ℝ) * X * padMass u.data.Q * S.card := by
  have hL : 0 < L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  have hw := zero_le_one.trans (padMass_one u.data.Q)
  have h := u.good_test hL ha S f g s hok
  simp only [form_eq, ← mul_sum,norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at h
  apply h.trans
  have h1 := u.test_energy hl S hx (fun n => star (f n)) (fun n => by simpa only [norm_star] using
    (show ‖star (f n)‖ ≤ 1 by rw [norm_star]; exact hf n)) s
  have h2 := u.test_energy hl S hx g hg s
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (sqrt_le_sqrt h1) (sqrt_le_sqrt h2) (sqrt_nonneg _) (sqrt_nonneg _))
    (by positivity)) ?_
  rw [← sq,sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma threshold_one (J : ℕ) : 1 ≤ (threshold J : ℝ) := by
  have := cap_one J
  exact le_trans (by linarith : 1 ≤ 2 * paddingCap J) (two_cap _)

lemma bad_blocks (hl : 1000 ≤ L) (hlog : 1000 * log L ≤ L) (S : Finset G) {X : ℝ}
    (hx : exp (L^200000 / 2) ≤ X) {a : Amplitude} (ha : PhaseBound a) {f g : G → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (s : Finset ↥(disk X)) (hb : (s.card:ℝ) ≤ 2 * exp (-(200*L)) * (disk X).card) :
    L * ‖∑ t ∈ s, u.blockSum a S t.val f g‖ ≤
      (threshold u.J : ℝ) * X * padMass u.data.Q * S.card := by
  have hL : 0 < L := by linarith
  have hx1 : 1 ≤ X := (one_le_exp (by positivity)).trans hx
  have hx0 := zero_le_one.trans hx1
  have h := (norm_sum_le _ _).trans (sum_le_sum (s:=s) (fun t _ =>
    u.block_le hl hlog S t.val ha hf hg))
  rw [sum_const,nsmul_eq_mul] at h
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (disk_le hx1) (by positivity))
  have hr : L * 94 ≤ exp (94*L) := by linarith [Real.add_one_le_exp (94*L)]
  calc
    _ ≤ L * (2 * exp (-(200*L)) * (47*X) * (S.card * exp (106*L))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hb' (by positivity))) hL.le
    _ = (L * 94) * exp (-(94*L)) * X * S.card := by
      rw [show -(94*L) = -(200*L) + (106*L) by ring,exp_add]
      ring
    _ ≤ 1 * X * S.card := by
      have ht := (mul_le_mul_of_nonneg_right hr (exp_pos (-(94*L))).le).trans_eq
        (by rw [← exp_add,add_neg_cancel,exp_zero])
      gcongr
    _ ≤ _ := by
      have := padMass_one u.data.Q
      have := threshold_one u.J
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (threshold_one _) hx0).trans
        (le_mul_of_one_le_right (by positivity) (padMass_one _))

theorem eventually_block :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ (S : Finset G), (S.card : ℝ) ≤ exp (415 * L) → ∀ (a : Amplitude), PhaseBound a →
      ∀ f g : G → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      L * ‖∑ t ∈ disk X, u.blockSum a S t f g‖ ≤
        142 * (threshold u.J : ℝ) * X * padMass u.data.Q * S.card := by
  filter_upwards [eventually_bad,eventually_log_thousand,eventually_ge_atTop (1000:ℝ)]
    with L hb hlog hl
  intro u X hx S hs a ha f g hf hg
  have hb' := u.bad_blocks hl hlog S hx ha hf hg _ (hb u X hx S hs a ha)
  have hg' := u.good_blocks hl S hx ha hf hg
    (univ.filter (fun t : disk X => ¬u.bad a S t.val)) (fun _ ht => (mem_filter.mp ht).2)
  rw [← sum_coe_sort (disk X), ← sum_filter_add_sum_filter_not _ (fun t => u.bad a S t.val)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith : 0 ≤ L)).trans
  rw [mul_add]
  exact (add_le_add hb' hg').trans_eq (by ring)

end ShiftGraph
