import Conjectures.Goldbach.Ogp12SmallPrimes.Residue

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset ArithmeticFunction
noncomputable section

lemma root_parameter_unit {δ p r : ℕ} (h : r ∈ roots δ p) : p.Coprime δ := by
  have hd : p ∣ δ * r ^ 2 + 1 := by
    simpa [form, add_comm] using Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp h).2
  exact (root_coprime hd).symm

lemma twist_mul_all (δ m n : ℕ) : twist δ (m * n) = twist δ m * twist δ n := by
  have hz : twist δ 0 = 0 := by simp [twist]
  rcases eq_zero_or_pos m with rfl | hm
  · simp [hz]
  rcases eq_zero_or_pos n with rfl | hn
  · simp [hz]
  exact twist_mul δ hm hn

def siftMask (δ q : ℕ) (t : Bool) : ℕ →* ℝ where
  toFun n := if n.Coprime (δ * q) then (if t then twist δ n else 1) else 0
  map_one' := by simp [twist]
  map_mul' m n := by
    simp only [Nat.coprime_mul_iff_left, twist_mul_all]
    split_ifs <;> first | tauto | simp

lemma masked_bound (δ q : ℕ) (t : Bool) (n : ℕ) : |siftMask δ q t n| ≤ 1 := by
  change |if n.Coprime (δ * q) then (if t then twist δ n else 1) else 0| ≤ 1
  split_ifs <;> first | exact twist_bound _ _ | simp

def restrictAF (f : ℕ →* ℝ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * g n, by simp⟩

lemma restrictAF_mul (f : ℕ →* ℝ) (g h : ArithmeticFunction ℝ) :
    restrictAF f g * restrictAF f h = restrictAF f (g * h) := by
  apply ArithmeticFunction.ext
  intro n
  change (restrictAF f g * restrictAF f h) n = f n * (g * h) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  change f p.1 * g p.1 * (f p.2 * h p.2) = _
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, map_mul]; ring

lemma restrictAF_one (f : ℕ →* ℝ) : restrictAF f 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [restrictAF, hn, one_apply_ne]

def maskedMu (δ q : ℕ) (t : Bool) := restrictAF (siftMask δ q t) moebius

def maskedZ (δ q : ℕ) (t : Bool) := restrictAF (siftMask δ q t) zeta

lemma maskedZ_inverse (δ q : ℕ) (t : Bool) : maskedZ δ q t * maskedMu δ q t = 1 := by
  rw [maskedZ, maskedMu, restrictAF_mul, coe_zeta_mul_coe_moebius, restrictAF_one]

lemma maskedMu_bound (δ q : ℕ) (t : Bool) (n : ℕ) : |maskedMu δ q t n| ≤ 1 := by
  simp only [maskedMu, restrictAF, coe_mk, intCoe_apply, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (masked_bound _ _ _ _)
  exact_mod_cast abs_moebius_le_one (n := n)

lemma maskedZ_apply (δ q : ℕ) (t : Bool) {n : ℕ} (hn : n ≠ 0) :
    maskedZ δ q t n = siftMask δ q t n := by
  simp [maskedZ, restrictAF, zeta_apply, hn]

lemma maskedZ_mult (δ q : ℕ) (t : Bool) : (maskedZ δ q t).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by rw [maskedZ_apply _ _ _ one_ne_zero, map_one], ?_⟩
  intro m n hm hn _
  rw [maskedZ_apply _ _ _ (mul_ne_zero hm hn), maskedZ_apply _ _ _ hm,
    maskedZ_apply _ _ _ hn, map_mul]

def rootAF (δ q : ℕ) : ArithmeticFunction ℝ := ⟨rootMu δ q, by simp [rootMu]⟩

lemma rootAF_mult (δ q : ℕ) : (rootAF δ q).IsMultiplicative := by
  refine ⟨by simp [rootAF, rootMu, roots_one], ?_⟩
  intro m n hc
  simpa [rootD, rootAF] using rootD_mul δ q 0 hc

def correction (δ q : ℕ) := rootAF δ q * maskedZ δ q false * maskedZ δ q true

lemma correction_mult (δ q : ℕ) : (correction δ q).IsMultiplicative :=
  ((rootAF_mult δ q).mul (maskedZ_mult δ q false)).mul (maskedZ_mult δ q true)

theorem rootAF_eq (δ q : ℕ) : rootAF δ q =
    correction δ q * (maskedMu δ q false * maskedMu δ q true) := by
  unfold correction
  calc
    _ = rootAF δ q * (maskedZ δ q false * maskedMu δ q false) *
        (maskedZ δ q true * maskedMu δ q true) := by rw [maskedZ_inverse, maskedZ_inverse]; simp
    _ = _ := by ac_rfl

lemma rootAF_prime (δ q : ℕ) {p : ℕ} (hp : p.Prime) :
    rootAF δ q p = -(siftMask δ q false p + siftMask δ q true p) := by
  simp only [rootAF, coe_mk, rootMu, moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
    siftMask, MonoidHom.coe_mk, OneHom.coe_mk, Nat.coprime_mul_iff_right, Bool.false_eq_true,
    ite_false, ite_true]
  by_cases hq : p.Coprime q
  · by_cases hd : p.Coprime δ
    · have he : ((roots δ p).card : ℝ) = twist δ p + 1 := by
        rcases hp.eq_two_or_odd with rfl | ho
        · simp [roots_two, Nat.coprime_two_left.mp hd, twist, Nat.coprime_mul_iff_right,
            show ¬Odd 4 by decide]
        · exact twist_prime hp (Nat.coprime_mul_iff_right.mpr ⟨by
            rw [show 4 = 2 ^ 2 by decide]
            exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).pow_right 2, hd⟩)
      rw [ite_eq_left hq, ite_eq_left (And.intro hd hq), ite_eq_left (And.intro hd hq), he]; ring
    · have hr : roots δ p = ∅ := eq_empty_of_forall_notMem fun _ h =>
        hd (root_parameter_unit h)
      simp [hr, hd]
  · simp [hq]

lemma conv_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun m n => f m * g n),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

lemma conv_prime (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  simpa [sum_range_succ] using conv_pow f g hp 1

lemma correction_prime (δ q : ℕ) {p : ℕ} (hp : p.Prime) : correction δ q p = 0 := by
  rw [correction, conv_prime _ _ hp, conv_prime _ _ hp, ArithmeticFunction.mul_apply_one,
    (rootAF_mult δ q).map_one, (maskedZ_mult δ q false).map_one, (maskedZ_mult δ q true).map_one,
    rootAF_prime δ q hp, maskedZ_apply _ _ _ hp.ne_zero, maskedZ_apply _ _ _ hp.ne_zero]
  ring

lemma correction_bound (δ q : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |correction δ q (p ^ k)| ≤ 3 * ((k : ℝ) + 1) := by
  have hz (t : Bool) (n : ℕ) : |maskedZ δ q t (p ^ n)| ≤ 1 := by
    rw [maskedZ_apply _ _ _ (pow_ne_zero _ hp.ne_zero)]; exact masked_bound ..
  have hb (n : ℕ) : |(rootAF δ q * maskedZ δ q false) (p ^ n)| ≤ 3 := by
    rw [conv_pow _ _ hp, sum_range_succ']
    have he : ∀ i : ℕ, 1 ≤ i → rootAF δ q (p ^ (i + 1)) = 0 := by
      intro i hi
      simp [rootAF, rootMu, moebius_apply_prime_pow hp (Nat.succ_ne_zero i),
        show i ≠ 0 by omega]
    rw [pow_zero, (rootAF_mult δ q).map_one, one_mul]
    refine (abs_add_le _ _).trans ?_
    cases n with
    | zero => simpa using (hz false (0 - 0)).trans (by norm_num : (1 : ℝ) ≤ 3)
    | succ n =>
      rw [sum_range_succ', sum_eq_zero (fun i _ => by rw [he (i + 1) (by omega), zero_mul]),
        zero_add, pow_one, rootAF_prime δ q hp, abs_mul, abs_neg]
      have ha := (abs_add_le _ _).trans (add_le_add (masked_bound δ q false p) (masked_bound δ q true p))
      exact (add_le_add (mul_le_mul ha (hz _ _) (abs_nonneg _) (by norm_num)) (hz _ _)).trans
        (by norm_num)
  rw [correction, conv_pow _ _ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (3 : ℝ)) ?_).trans ?_)
  · intro i _
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hz _ _) |>.trans (hb _)
  · simp [mul_comm]


def residualMass (δ q n : ℕ) := |correction δ q n| / (n : ℝ) ^ (15 / 16 : ℝ)

lemma residualMass_nonneg (δ q n : ℕ) : 0 ≤ residualMass δ q n := by unfold residualMass; positivity

lemma mass_one (δ q : ℕ) : residualMass δ q 1 = 1 := by
  simp [residualMass, (correction_mult δ q).map_one]

lemma mass_mul (δ q : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    residualMass δ q (m * n) = residualMass δ q m * residualMass δ q n := by
  rw [residualMass, residualMass, residualMass, (correction_mult δ q).map_mul_of_coprime hc,
    abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]

def envelope (n : ℕ) := 3 * ((n : ℝ) + 3) * (1 / (2 : ℝ) ^ (15 / 16 : ℝ)) ^ n

lemma envelope_sum : Summable envelope := by
  let r := 1 / (2 : ℝ) ^ (15 / 16 : ℝ)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by unfold r; positivity)]
    exact (div_lt_iff₀ (by positivity)).mpr (by rw [one_mul]; exact Real.one_lt_rpow (by norm_num) (by norm_num))
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  refine ((hs.add ((summable_geometric_of_norm_lt_one hr).mul_left 3)).mul_left 3).congr ?_
  intro n; unfold envelope r; ring

lemma envelope_bound (δ q : ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    residualMass δ q (p ^ (n + 2)) ≤ envelope n * (1 / (p : ℝ) ^ (15 / 8 : ℝ)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p : ℝ) := by linarith
  have hh := pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by norm_num) hp' (by norm_num : (0 : ℝ) ≤ 15 / 16))) n
  rw [residualMass, Nat.cast_pow, ← Real.rpow_natCast_mul h0.le, Nat.cast_add, Nat.cast_ofNat,
    show ((n : ℝ) + 2) * (15 / 16) = 15 / 16 * n + 15 / 8 by ring, Real.rpow_add h0,
    Real.rpow_mul_natCast h0.le]
  refine (div_le_div_of_nonneg_right (correction_bound δ q hp (n + 2)) (by positivity)).trans ?_
  rw [Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 1 = n + 3 by ring, div_mul_eq_div_div,
    ← mul_one_div, ← mul_one_div]
  rw [div_pow, one_pow] at hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)

lemma mass_local (δ q : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun n : ℕ => ‖residualMass δ q (p ^ n)‖) ∧
    (∑' n : ℕ, residualMass δ q (p ^ n)) ≤
      Real.exp ((∑' n : ℕ, envelope n) * (1 / (p : ℝ) ^ (15 / 8 : ℝ))) := by
  let f := fun n : ℕ => residualMass δ q (p ^ n)
  have hs := envelope_sum.mul_right (1 / (p : ℝ) ^ (15 / 8 : ℝ))
  have ht : Summable (fun n : ℕ => f (n + 2)) :=
    Summable.of_nonneg_of_le (fun _ => residualMass_nonneg ..) (envelope_bound δ q hp) hs
  have hf : Summable f := (summable_nat_add_iff 2).mp ht
  refine ⟨hf.norm, ?_⟩
  change (∑' n, f n) ≤ _
  have hv := ht.tsum_le_tsum (envelope_bound δ q hp) hs
  rw [envelope_sum.tsum_mul_right] at hv
  have he : f 0 = 1 := by simp [f, mass_one]
  have hz : f 1 = 0 := by simp [f, residualMass, correction_prime δ q hp]
  rw [← hf.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one, hz, he, add_zero, add_comm]
  exact (add_le_add_left hv 1).trans (Real.add_one_le_exp _)

def massConstant := Real.exp ((∑' n : ℕ, envelope n) * (∑' n : ℕ, 1 / (n : ℝ) ^ (15 / 8 : ℝ)))

lemma massConstant_pos : 0 < massConstant := Real.exp_pos _

theorem mass_bound (δ q N : ℕ) : (∑ n ∈ Ioc 0 N, residualMass δ q n) ≤ massConstant := by
  classical
  let S := Ioc 0 N
  let f := residualMass δ q
  have hf : ∀ n, 0 ≤ f n := residualMass_nonneg δ q
  obtain ⟨_, hh⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (mass_one δ q) (fun h => mass_mul δ q h) (fun h => (mass_local δ q h).1) S
  let ι : S → Nat.factoredNumbers S := fun n => ⟨n, by
    obtain ⟨hn, hn'⟩ := mem_Ioc.mp n.prop
    exact Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨hn.ne', fun p h hp _ =>
      mem_Ioc.mpr ⟨hp.pos, h.trans hn'⟩⟩⟩
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext
    (congrArg (fun a : Nat.factoredNumbers S => a.val) h)
  have hm := hh.summable.sum_le_tsum (S.attach.image ι) (fun _ _ => hf _)
  rw [hh.tsum_eq, sum_image hi.injOn] at hm
  have he : ∑ n ∈ S.attach, f (ι n) = ∑ n ∈ S, f n := S.sum_attach f
  refine (he.symm.le.trans hm).trans ?_
  refine (prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => hf _) (fun p hp =>
    (mass_local δ q (mem_filter.mp hp).2).2)).trans ?_
  rw [← Real.exp_sum, ← mul_sum, massConstant]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left ((Real.summable_one_div_nat_rpow.mpr (by norm_num :
    (1 : ℝ) < 15 / 8)).sum_le_tsum _ (fun _ _ => by positivity)) (tsum_nonneg fun _ => by
      unfold envelope; positivity)


def afSum (f : ArithmeticFunction ℝ) (N : ℕ) := ∑ n ∈ Ioc 0 N, f n

def initial (f : ArithmeticFunction ℝ) (M : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ M then f n else 0, by simp⟩

lemma prefix_initial (f : ArithmeticFunction ℝ) (M N : ℕ) :
    afSum (initial f M) N = afSum f (min M N) := by
  simp only [afSum, initial, coe_mk, ← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, le_min_iff]; tauto

lemma prefix_sub (f g : ArithmeticFunction ℝ) (N : ℕ) :
    afSum (f - g) N = afSum f N - afSum g N := by
  rw [afSum, afSum, afSum, ← sum_sub_distrib]; rfl

def PowerPrefix (f : ArithmeticFunction ℝ) (B : ℝ) : Prop :=
  ∀ N : ℕ, |afSum f N| ≤ B * (N : ℝ) ^ (13 / 16 : ℝ)

lemma prefix_complement {f : ArithmeticFunction ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : PowerPrefix f B) (M : ℕ) : PowerPrefix (f - initial f M) (2 * B) := by
  intro N
  rw [prefix_sub, prefix_initial]
  refine (abs_sub _ _).trans ((add_le_add (hf N) (hf (min M N))).trans ?_)
  rw [mul_assoc, two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (min_le_right M N)) (by norm_num)) hb)

def hyperbolaCost := ∑' n : ℕ, 1 / (n : ℝ) ^ (17 / 16 : ℝ)

lemma hyperbolaCost_nonneg : 0 ≤ hyperbolaCost := tsum_nonneg fun _ => by positivity

lemma hyperbola_scale {d N : ℕ} (hd : 0 < d) (hs : d * d ≤ N) :
    ((N / d : ℕ) : ℝ) ^ (13 / 16 : ℝ) ≤
      (N : ℝ) ^ (15 / 16 : ℝ) * (1 / (d : ℝ) ^ (17 / 16 : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hd hd).trans_le hs)
  have hdN : (d : ℝ) * d ≤ N := by exact_mod_cast hs
  have ha := Real.rpow_le_rpow (by positivity) hdN (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [Real.mul_rpow hd'.le hd'.le, ← Real.rpow_add hd'] at ha
  have he : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  refine (Real.rpow_le_rpow (by positivity) he (by norm_num : (0 : ℝ) ≤ 13 / 16)).trans ?_
  rw [Real.div_rpow hN.le hd'.le, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    show (17 / 16 : ℝ) = 1 / 8 + 1 / 8 + 13 / 16 by norm_num, Real.rpow_add hd',
    show (15 / 16 : ℝ) = 13 / 16 + 1 / 8 by norm_num, Real.rpow_add hN, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)

lemma hyperbola_arm {f g : ArithmeticFunction ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ d, |f d| ≤ 1) (hg : PowerPrefix g B) (N : ℕ)
    (hzero : ∀ d, N < d * d → f d = 0 ∨ afSum g (N / d) = 0) :
    |afSum (f * g) N| ≤ B * (N : ℝ) ^ (15 / 16 : ℝ) * hyperbolaCost := by
  rw [afSum, sum_Ioc_mul_eq_sum_sum]
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ (17 / 16 : ℝ) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Ioc 0 N) (fun _ _ => by positivity)) (by positivity : 0 ≤ B * (N : ℝ) ^ (15 / 16 : ℝ))))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  change |f d * afSum g (N / d)| ≤ _
  rcases le_or_gt (d * d) N with hdN | hdN
  · rw [abs_mul, mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf d)).trans ((hg _).trans
      (mul_le_mul_of_nonneg_left (hyperbola_scale (mem_Ioc.mp hd).1 hdN) hb))
  · rcases hzero d hdN with hz | hz <;> rw [hz] <;> simp only [mul_zero, zero_mul, abs_zero] <;>
      positivity

theorem hyperbola {f g : ArithmeticFunction ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ d, |f d| ≤ 1) (hg : ∀ d, |g d| ≤ 1) (hf' : PowerPrefix f B) (hg' : PowerPrefix g B)
    (N : ℕ) : |afSum (f * g) N| ≤ 3 * B * (N : ℝ) ^ (15 / 16 : ℝ) * hyperbolaCost := by
  let M := Nat.sqrt N
  have h₁ := hyperbola_arm (f := initial f M) hb (by
    intro d; simp only [initial, coe_mk]; split <;> first | exact hf _ | simp) hg' N (by
    intro d hd
    have hn : ¬d ≤ M := fun h => hd.not_ge (Nat.le_sqrt.mp h)
    exact Or.inl (by simp [initial, hn]))
  have h₂ := hyperbola_arm (by positivity) hg (prefix_complement hb hf' M) N (by
    intro d hd
    have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have hdiv := (Nat.div_lt_iff_lt_mul hd').mpr hd
    have hl : N / d ≤ M := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hdiv.le).trans
      (Nat.div_mul_le_self N d))
    right; rw [prefix_sub, prefix_initial, min_eq_right hl, sub_self])
  have he : f * g = initial f M * g + g * (f - initial f M) := by ring
  rw [he, afSum]
  simp only [add_apply, sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
