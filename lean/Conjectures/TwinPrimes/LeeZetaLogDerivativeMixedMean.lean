import Mathlib

namespace LeeMixed
noncomputable section

def P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)

def A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1

def iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹

def Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d

def Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)

def H := fun (θ ν : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ a b c d : ℂ,
        (∀ z ∈ ({a,b,c,d} : Set ℂ), 3 / 64 ≤ z.re ∧ z.re ≤ 5 / 64 ∧ |z.im| ≤ U ^ ν) →
        let f := fun x : ℝ => Z a x * Z b (-x) / (Z c x * Z d (-x))
        IntervalIntegrable f MeasureTheory.volume 0 U ∧
        ‖(∫ x in (0 : ℝ)..U, f x) - (U : ℂ) * Y a b c d -
          (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-a-b) * Y (-b) (-a) c d)‖ ≤ C * U ^ (θ + ε)

def D := fun z : ℂ => ∑' n : ℕ, if n=0 then 0 else
      ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)^2/(n:ℂ)^(1+z)

def A₀ := fun z : ℂ => ∏' p : ℕ, if Nat.Prime p then
      1-((p:ℂ)^(-z)-1)^2/((p:ℂ)-1)^2 else 1

def C₀ := fun z : ℂ => riemannZeta (1+z)*riemannZeta (1-z)*A₀ z

def LD := fun z : ℂ => deriv riemannZeta z / riemannZeta z

def mix (F : ℂ → ℂ → ℂ) (a b : ℂ) : ℂ :=
  deriv (fun v => deriv (fun u => F u v) a) b

def moment (U : ℝ) (c d u v : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..U, Z u x * Z v (-x) / (Z c x * Z d (-x))

def reflected (U : ℝ) (c d u v : ℂ) : ℂ :=
  (2*(Real.pi:ℂ))^(u+v) * (U:ℂ)^(1-(u+v)) / (1-(u+v)) * Y (-v) (-u) c d

def Box (u : ℂ) := 3/64 < u.re ∧ u.re < 5/64

end
end LeeMixed

namespace LeeMixed
open Complex ArithmeticFunction

-- Summability argument adapted from Conjectures.Goldbach.LiLiuHypothesisSRefutation (tonymtu, subfish-zhou and contributors).
private lemma sqSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (vonMangoldt n : ℂ)^2) s := by
  have hf := LSeriesSummable_logMul_of_lt_re (f := LSeries.logMul 1)
    (s := s) (by rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  rw [LSeriesSummable, ← summable_norm_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le (n := n) s ?_)
  change ‖(vonMangoldt n : ℂ)^2‖ ≤ ‖Complex.log n * (Complex.log n * 1)‖
  simp only [norm_pow, mul_one, norm_mul]
  have hh : ‖(vonMangoldt n : ℂ)‖ ≤ ‖Complex.log n‖ := by
    simpa [abs_of_nonneg, vonMangoldt_nonneg, ← Complex.natCast_log, Real.log_natCast_nonneg]
      using (vonMangoldt_le_log (n := n))
  nlinarith [norm_nonneg (vonMangoldt n : ℂ), norm_nonneg (Complex.log n)]

theorem prime_D (z : ℂ) (hz : 0 < z.re) :
    (∑' p : Nat.Primes, (Complex.log (p:ℂ))^2 * P p.val z / (1 - P p.val z)) = D z := by
  let s := 1 + z
  have hs : 1 < s.re := by simpa [s] using hz
  let r := riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)
  let f := LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)^2) s
  have he : D z = ∑' n, f n := by
    apply tsum_congr
    intro n
    by_cases h : n = 0 <;> simp [f, s, h]
  rw [he, tsum_eq_tsum_primes_of_support_subset_prime_powers (sqSummable hs)]
  · apply tsum_congr
    intro p
    have hp : ‖r p‖ < 1 := (summable_riemannZetaSummand hs).of_norm.norm_lt_one
      (f := r.toMonoidHom) p.property.one_lt
    have hr : P p.val z = r p := by
      change (p:ℂ)^(-1-z) = (p:ℂ)^(-(1+z))
      congr 1
      ring
    rw [hr]
    symm
    have hg := (hasSum_geometric_of_norm_lt_one hp).mul_left ((Complex.log (p:ℂ))^2 * r p)
    rw [div_eq_mul_inv]
    apply (hg.congr_fun ?_).tsum_eq
    intro k
    have heq (n : ℕ) : LSeries.term (fun m : ℕ => (vonMangoldt m : ℂ)^2) s n =
        (vonMangoldt n : ℂ)^2 * r n := by
      rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), div_eq_mul_inv]
      change _ = _ * (_ : ℂ)^(-s)
      rw [Complex.cpow_neg]
    rw [heq, map_pow r, vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.property,
      Complex.natCast_log, pow_succ]
    ring
  · intro n hn
    by_contra hc
    exact hn (by simp [LSeries.term, vonMangoldt_eq_zero_iff.mpr hc])

end LeeMixed

namespace LeeMixed
noncomputable section
open Complex Filter
open scoped Topology

def directDomain : Set ℂ := {z | 1/32 < z.re}

lemma directDomain_open : IsOpen directDomain :=
  isOpen_lt continuous_const Complex.continuous_re

lemma directDomain_box {z : ℂ} (h : Box z) : z ∈ directDomain := by
  have := h.1
  change 1/32 < z.re
  linarith

lemma directDomain_center {z : ℂ} (h : z.re = 1/16) : z ∈ directDomain := by
  change 1/32 < z.re
  rw [h]
  norm_num

def dMajor (p : Nat.Primes) : ℝ := (p.val : ℝ)^(-(17/16 : ℝ))

lemma dMajor_sum : Summable dMajor :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(17/16 : ℝ) < -1)).subtype Nat.Prime

lemma dMajor_half (p : Nat.Primes) : dMajor p ≤ 1/2 := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    dMajor p ≤ (p.val : ℝ)^(-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (p.val : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
    _ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp

lemma directP_bound (p : Nat.Primes) {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    ‖P p.val (u+v)‖ ≤ dMajor p := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  change ‖((p.val : ℝ) : ℂ)^(-1-(u+v))‖ ≤ _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  change 1/32 < u.re at hu
  change 1/32 < v.re at hv
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.add_re]
  linarith

lemma directP_denom (p : Nat.Primes) {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    1/2 ≤ ‖1-P p.val (u+v)‖ := by
  have h := (directP_bound p hu hv).trans (dMajor_half p)
  have hl := norm_sub_norm_le (1 : ℂ) (P p.val (u+v))
  rw [norm_one] at hl
  linarith

lemma directP_ne (p : Nat.Primes) {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    1-P p.val (u+v) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (directP_denom p hu hv))

def dErr (p : Nat.Primes) (a b u v : ℂ) : ℂ :=
  (P p.val (u+v) - P p.val (u+b) - P p.val (v+a) + P p.val (a+b)) /
    (1-P p.val (u+v))

def dJ (p : Nat.Primes) (a b u v : ℂ) : ℂ := 1 + dErr p a b u v

lemma dErr_bound (p : Nat.Primes) {a b u v : ℂ}
    (ha : a ∈ directDomain) (hb : b ∈ directDomain)
    (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    ‖dErr p a b u v‖ ≤ 8*dMajor p := by
  rw [dErr, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (directP_denom p hu hv))]
  have hm : 0 ≤ dMajor p := by unfold dMajor; positivity
  have h₁ := directP_bound p hu hv
  have h₂ := directP_bound p hu hb
  have h₃ := directP_bound p hv ha
  have h₄ := directP_bound p ha hb
  have h₅ := norm_sub_le (P p.val (u+v)) (P p.val (u+b))
  have h₆ := norm_sub_le (P p.val (u+v) - P p.val (u+b)) (P p.val (v+a))
  have h₇ := norm_add_le (P p.val (u+v) - P p.val (u+b) - P p.val (v+a)) (P p.val (a+b))
  nlinarith [mul_nonneg hm (sub_nonneg.mpr (directP_denom p hu hv))]

lemma directP_diff (p : Nat.Primes) : Differentiable ℂ (P p.val) := by
  intro z
  exact ((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr p.property.ne_zero))

lemma dErr_diff (p : Nat.Primes) (a b : ℂ) {u v : ℂ → ℂ} {z : ℂ}
    (du : DifferentiableAt ℂ u z) (dv : DifferentiableAt ℂ v z)
    (hu : u z ∈ directDomain) (hv : v z ∈ directDomain) :
    DifferentiableAt ℂ (fun w => dErr p a b (u w) (v w)) z := by
  have h₁ := (directP_diff p).differentiableAt.comp z (du.add dv)
  have h₂ := (directP_diff p).differentiableAt.comp z (du.add_const b)
  have h₃ := (directP_diff p).differentiableAt.comp z (dv.add_const a)
  exact (((h₁.sub h₂).sub h₃).add_const _).div
    ((differentiableAt_const (1 : ℂ)).sub h₁) (directP_ne p hu hv)

lemma dJ_loc {a b : ℂ} (ha : a ∈ directDomain) (hb : b ∈ directDomain)
    {u v : ℂ → ℂ} (du : DifferentiableOn ℂ u directDomain) (dv : DifferentiableOn ℂ v directDomain)
    (hu : Set.MapsTo u directDomain directDomain) (hv : Set.MapsTo v directDomain directDomain) :
    HasProdLocallyUniformlyOn (fun p z => dJ p a b (u z) (v z))
      (fun z => ∏' p, dJ p a b (u z) (v z)) directDomain := by
  apply Summable.hasProdLocallyUniformlyOn_one_add directDomain_open (dMajor_sum.mul_left 8)
  · exact .of_forall fun p x hx => dErr_bound p ha hb (hu hx) (hv hx)
  · intro p
    apply DifferentiableOn.continuousOn (𝕜 := ℂ)
    intro x hx
    exact (dErr_diff p a b ((du x hx).differentiableAt (directDomain_open.mem_nhds hx))
      ((dv x hx).differentiableAt (directDomain_open.mem_nhds hx)) (hu hx) (hv hx)).differentiableWithinAt

private lemma dZre {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) : 1 < (1+u+v).re := by
  change 1/32 < u.re at hu
  change 1/32 < v.re at hv
  simp only [Complex.add_re, Complex.one_re]
  linarith

private lemma dZprod {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    HasProd (fun p : Nat.Primes => (1-P p.val (u+v))⁻¹) (riemannZeta (1+u+v)) := by
  apply (riemannZeta_eulerProduct_hasProd (dZre hu hv)).congr_fun
  intro p
  unfold P
  rw [show -1-(u+v) = -(1+u+v) by ring]

private lemma dZne {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    riemannZeta (1+u+v) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (dZre hu hv)

private lemma diz {u v : ℂ} (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    iz (1+u+v) = (riemannZeta (1+u+v))⁻¹ := by
  have hh : 1+u+v ≠ 1 := by
    intro he
    have hk := dZre hu hv
    rw [he,Complex.one_re] at hk
    exact (lt_irrefl _ hk)
  simp [iz, hh]

lemma directEuler {a b u v : ℂ} (ha : a ∈ directDomain) (hb : b ∈ directDomain)
    (hu : u ∈ directDomain) (hv : v ∈ directDomain) :
    Y u v a b = ∏' p, dJ p a b u v := by
  have hJ : Multipliable (fun p => dJ p a b u v) :=
    multipliable_one_add_of_summable ((dMajor_sum.mul_left 8).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun p => dErr_bound p ha hb hu hv))
  let F := fun p : ℕ => ((1 - P p (a+b)) * (1 - P p (v+a) - P p (u+b) + P p (a+b))) /
      ((1 - P p (v+a)) * (1 - P p (u+b)))
  have H := (((hJ.hasProd.mul (dZprod hu hb)).mul (dZprod hv ha)).div₀
    ((dZprod hu hv).mul (dZprod ha hb)) (mul_ne_zero (dZne hu hv) (dZne ha hb)))
  have HH := H.congr_fun (g := fun p : Nat.Primes => F p.val) (by
    intro p
    have h₁ := directP_ne p hu hv
    have h₂ := directP_ne p ha hb
    have h₃ := directP_ne p hu hb
    have h₄ := directP_ne p hv ha
    dsimp only [F, dJ, dErr]
    field_simp [h₁,h₂,h₃,h₄]
    ring)
  have hA : A u v a b = ∏' p : Nat.Primes, F p.val := by
    change (∏' p : ℕ, if p.Prime then F p else 1) = ∏' p : {n : ℕ // n.Prime}, F p.val
    calc
      _ = ∏' n : ℕ, ({p : ℕ | p.Prime} : Set ℕ).mulIndicator F n := by
        apply tprod_congr
        intro n
        by_cases h : n.Prime <;> simp [Set.mulIndicator, h]
      _ = _ := (tprod_subtype {p : ℕ | p.Prime} F).symm
  rw [Y, hA, HH.tprod_eq, diz hu hb, diz hv ha]
  field_simp [dZne hu hv, dZne ha hb, dZne hu hb, dZne hv ha]

lemma direct_hol_paired {a b : ℂ} (ha : a ∈ directDomain) (hb : b ∈ directDomain)
    {u v : ℂ → ℂ} (du : DifferentiableOn ℂ u directDomain) (dv : DifferentiableOn ℂ v directDomain)
    (hu : Set.MapsTo u directDomain directDomain) (hv : Set.MapsTo v directDomain directDomain) :
    DifferentiableOn ℂ (fun x => Y (u x) (v x) a b) directDomain := by
  have h := dJ_loc ha hb du dv hu hv
  have hF : ∀ p, DifferentiableOn ℂ (fun x => dJ p a b (u x) (v x)) directDomain := by
    intro p x hx
    apply DifferentiableAt.differentiableWithinAt
    exact (differentiableAt_const (1 : ℂ)).add (dErr_diff p a b
      ((du x hx).differentiableAt (directDomain_open.mem_nhds hx))
      ((dv x hx).differentiableAt (directDomain_open.mem_nhds hx)) (hu hx) (hv hx))
  apply DifferentiableOn.congr _ (fun x hx => directEuler ha hb (hu hx) (hv hx))
  exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h).differentiableOn
    (.of_forall fun s => DifferentiableOn.fun_finsetProd (fun p _ => hF p)) directDomain_open

lemma direct_hol₁ (a b u v : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16) (hu : Box u) (hv : Box v) :
    DifferentiableAt ℂ (fun w => Y w v a b) u :=
  (direct_hol_paired (directDomain_center ha) (directDomain_center hb) (u := id) (v := fun _ => v)
    differentiableOn_id (differentiableOn_const v) (fun _ h => h) (fun _ _ => directDomain_box hv)
    u (directDomain_box hu)).differentiableAt (directDomain_open.mem_nhds (directDomain_box hu))

lemma direct_hol₂ (a b u v : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16) (hu : Box u) (hv : Box v) :
    DifferentiableAt ℂ (fun w => Y u w a b) v :=
  (direct_hol_paired (directDomain_center ha) (directDomain_center hb) (u := fun _ => u) (v := id)
    (differentiableOn_const u) differentiableOn_id (fun _ _ => directDomain_box hu) (fun _ h => h)
    v (directDomain_box hv)).differentiableAt (directDomain_open.mem_nhds (directDomain_box hv))

end
end LeeMixed

namespace LeeMixed
noncomputable section
open Complex Filter
open scoped Topology

def dK (p : Nat.Primes) (a b v : ℂ) : ℂ :=
  Complex.log (p : ℂ) * (P p.val (a+b) - P p.val (a+v)) / (1-P p.val (a+v))

private lemma dJ_center (p : Nat.Primes) (a b v : ℂ) : dJ p a b a v = 1 := by
  unfold dJ dErr
  rw [add_comm v a]
  ring_nf

private lemma dP_has (p : Nat.Primes) (x v : ℂ) :
    HasDerivAt (fun w => P p.val (w+v)) (-(P p.val (x+v) * Complex.log (p : ℂ))) x := by
  have h := ((hasDerivAt_const x (-1 : ℂ)).sub ((hasDerivAt_id x).add_const v)).const_cpow
    (c := (p : ℂ)) (.inl (Nat.cast_ne_zero.mpr p.property.ne_zero))
  simpa [P] using h

private lemma dJ_has (p : Nat.Primes) {a b v : ℂ} (ha : a ∈ directDomain) (hv : v ∈ directDomain) :
    HasDerivAt (fun u => dJ p a b u v) (dK p a b v) a := by
  have h₁ := dP_has p a v
  have h₂ := dP_has p a b
  have hn := directP_ne p ha hv
  unfold dJ dErr
  convert! (hasDerivAt_const a (1:ℂ)).add
    (((((h₁.sub h₂).sub_const (P p.val (v+a))).add_const (P p.val (a+b))).div
      ((hasDerivAt_const a (1:ℂ)).sub h₁) hn)) using 1
  simp only [Pi.sub_apply]
  unfold dK
  rw [show v+a = a+v by ring]
  field_simp [hn]
  ring

private lemma dK_diff (p : Nat.Primes) {a b : ℂ} (ha : a ∈ directDomain) :
    DifferentiableOn ℂ (dK p a b) directDomain := by
  intro v hv
  have h := (directP_diff p).differentiableAt.comp v
    ((differentiableAt_const a).add differentiableAt_id)
  exact (((differentiableAt_const (Complex.log (p : ℂ))).mul
    ((differentiableAt_const (P p.val (a+b))).sub h)).div
    ((differentiableAt_const (1:ℂ)).sub h) (directP_ne p ha hv)).differentiableWithinAt

private lemma dK_has (p : Nat.Primes) {a b : ℂ} (ha : a ∈ directDomain) (hb : b ∈ directDomain) :
    HasDerivAt (dK p a b) (Complex.log (p : ℂ)^2 * P p.val (a+b) / (1-P p.val (a+b))) b := by
  have h₁ : HasDerivAt (fun v => P p.val (a+v)) (-(P p.val (a+b) * Complex.log (p : ℂ))) b := by
    simpa only [add_comm] using dP_has p b a
  have hn := directP_ne p ha hb
  unfold dK
  convert! (((hasDerivAt_const b (P p.val (a+b))).sub h₁).const_mul (Complex.log (p : ℂ))).div
    ((hasDerivAt_const b (1:ℂ)).sub h₁) hn using 1
  simp only [Pi.sub_apply]
  field_simp [hn]
  ring

private def dMinor (p : Nat.Primes) : ℝ := 128 * (p.val : ℝ)^(-(33/32 : ℝ))

private lemma dMinor_sum : Summable dMinor :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(33/32 : ℝ) < -1)).mul_left 128).subtype Nat.Prime

private lemma dK_bound (p : Nat.Primes) {a b v : ℂ}
    (ha : a ∈ directDomain) (hb : b ∈ directDomain) (hv : v ∈ directDomain) :
    ‖dK p a b v‖ ≤ dMinor p := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hpp : 0 < (p.val:ℝ) := by linarith
  have hg : ‖Complex.log (p:ℂ)‖ = Real.log (p.val:ℝ) := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.log_nonneg (by linarith))]
  have hsub := (norm_sub_le (P p.val (a+b)) (P p.val (a+v))).trans
    (add_le_add (directP_bound p ha hb) (directP_bound p ha hv))
  have hg' := Real.log_le_rpow_div hpp.le (by norm_num : 0 < (1/32 : ℝ))
  have hlarge : 0 ≤ dMajor p := by unfold dMajor; positivity
  have hden := directP_denom p ha hv
  rw [dK, norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
  calc
    _ ≤ (32*(p.val:ℝ)^(1/32 : ℝ))*(dMajor p + dMajor p) := by
      apply mul_le_mul _ hsub (norm_nonneg _) (by positivity)
      rw [hg]; linarith
    _ = dMinor p * (1/2) := by
      unfold dMinor dMajor
      rw [show -(33/32:ℝ) = 1/32 + -(17/16:ℝ) by norm_num, Real.rpow_add hpp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by unfold dMinor; positivity)

lemma direct_first {a b v : ℂ} (ha : a ∈ directDomain) (hb : b ∈ directDomain) (hv : v ∈ directDomain) :
    deriv (fun u => Y u v a b) a = ∑' p : Nat.Primes, dK p a b v := by
  let F (p : Nat.Primes) (u : ℂ) := dJ p a b u v
  have heq : (fun u => Y u v a b) =ᶠ[nhds a] (fun u => ∏' p, F p u) := by
    filter_upwards [directDomain_open.mem_nhds ha] with u hu using directEuler ha hb hu hv
  rw [heq.deriv_eq]
  have hloc := dJ_loc ha hb (u := id) (v := fun _ => v) differentiableOn_id (differentiableOn_const v)
    (fun _ h => h) (fun _ _ => hv)
  have hd (p : Nat.Primes) : DifferentiableOn ℂ (F p) directDomain := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    exact (differentiableAt_const (1:ℂ)).add (dErr_diff p a b
      (u := id) (v := fun _ => v) differentiableAt_id (differentiableAt_const v) hu hv)
  have hF (p : Nat.Primes) : F p a = 1 := dJ_center p a b v
  have hFa : ∏' p : Nat.Primes, F p a = 1 := by simp [hF]
  have hLD (p : Nat.Primes) : logDeriv (F p) a = dK p a b v := by
    rw [logDeriv_apply, hF, div_one]
    exact (dJ_has p ha hv).deriv
  have hsum : Summable (fun p : Nat.Primes => dK p a b v) :=
    (dMinor_sum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => dK_bound p ha hb hv)).of_norm
  have h := logDeriv_tprod_eq_tsum directDomain_open ha (f := F) (fun p => (hF p).symm ▸ one_ne_zero)
    hd (hsum.congr fun p => (hLD p).symm) hloc.multipliableLocallyUniformlyOn (hFa.symm ▸ one_ne_zero)
  simp_rw [hLD] at h
  simpa only [logDeriv_apply, hFa, div_one] using h

lemma direct_outer (a b : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16) :
    HasDerivAt (fun v => deriv (fun u => Y u v a b) a)
      (∑' p : Nat.Primes, Complex.log (p:ℂ)^2 * P p.val (a+b)/(1-P p.val (a+b))) b := by
  have ha' := directDomain_center ha
  have hb' := directDomain_center hb
  have hd := Complex.differentiableOn_tsum_of_summable_norm dMinor_sum
    (fun p => dK_diff (b := b) p ha') directDomain_open (fun p _ hv => dK_bound p ha' hb' hv)
  have he := Complex.hasSum_deriv_of_summable_norm dMinor_sum (fun p => dK_diff (b := b) p ha')
    directDomain_open (fun p _ hv => dK_bound p ha' hb' hv) hb'
  have he' := he.congr_fun (fun p => (dK_has p ha' hb').deriv.symm)
  rw [he'.tsum_eq]
  apply ((hd b hb').differentiableAt (directDomain_open.mem_nhds hb')).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [directDomain_open.mem_nhds hb'] with v hv using direct_first ha' hb' hv

end
end LeeMixed

namespace LeeMixed
noncomputable section
open Filter Complex
open scoped Topology

private theorem ref_iz_one : HasDerivAt iz 1 1 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := riemannZeta_residue_one.inv₀ (by norm_num)
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 1 := hs
  simp [slope_def_field, iz, hn, div_eq_mul_inv, mul_comm]

theorem reflected_radius : ∃ r : ℝ, 0 < r ∧
    ∀ w : ℂ, dist w 1 < r → DifferentiableAt ℂ iz w := by
  have he : ∀ᶠ w in 𝓝[≠] (1:ℂ), (w-1) * riemannZeta w ≠ 0 :=
    riemannZeta_residue_one.eventually_ne one_ne_zero
  have hz : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 1 → riemannZeta w ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with w hw hn
    exact (mul_ne_zero_iff.mp (hw hn)).2
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hz
  refine ⟨r,hr,?_⟩
  intro w hw
  by_cases h : w = 1
  · subst w; exact ref_iz_one.differentiableAt
  · have eqn : iz =ᶠ[𝓝 w] fun s => (riemannZeta s)⁻¹ := by
      filter_upwards [eventually_ne_nhds h] with s hs
      simp [iz, hs]
    exact ((differentiableAt_riemannZeta h).inv (hh hw h)).congr_of_eventuallyEq eqn

private def refLocal (p : ℕ) (a b c d : ℂ) : ℂ :=
  if p.Prime then ((1-P p (c+d)) * (1-P p (b+c)-P p (a+d)+P p (c+d))) /
    ((1-P p (b+c))*(1-P p (a+d))) else 1

private lemma ref_bound_P {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : -(1/4 : ℝ) ≤ s.re) :
    ‖P p s‖ ≤ (p:ℝ)^(-(3/4) : ℝ) := by
  unfold P
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  linarith

private lemma ref_small_P {p : ℕ} (hp : p.Prime) :
    (p:ℝ)^(-(3/4) : ℝ) ≤ 3/4 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p:ℝ)^(-(3/4):ℝ) ≤ (p:ℝ)^(-(1/2):ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt p)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    _ ≤ 3/4 := by
      have hs := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
      have hpos := Real.sqrt_pos.2 (show 0 < (p:ℝ) by positivity)
      rw [← one_div, div_le_iff₀ hpos]
      nlinarith [Real.sqrt_nonneg (p:ℝ)]

-- Euler factor estimates adapted from Conjectures.Goldbach.GouDirichletRemovableMainTerm (sepolian).
private lemma ref_local_control (p : ℕ) {f g : ℂ → ℂ} {c d z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hx : -(1/4 : ℝ) < (f z+d).re) (hy : -(1/4 : ℝ) < (g z+c).re)
    (hc : -(1/4 : ℝ) < (c+d).re) :
    DifferentiableAt ℂ (fun v => refLocal p (f v) (g v) c d - 1) z ∧
      ‖refLocal p (f z) (g z) c d - 1‖ ≤ 64 * (p:ℝ)^(-(3/2):ℝ) := by
  by_cases hp : p.Prime
  · let X := fun v => P p (f v + d)
    let Yp := fun v => P p (g v + c)
    let B := P p (c+d)
    let r := (p:ℝ)^(-(3/4):ℝ)
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have dx : DifferentiableAt ℂ X z :=
      (((hf.add_const d).const_sub (-1)).const_cpow (.inl hp0))
    have dy : DifferentiableAt ℂ Yp z :=
      (((hg.add_const c).const_sub (-1)).const_cpow (.inl hp0))
    have hX : ‖X z‖ ≤ r := ref_bound_P hp hx.le
    have hY : ‖Yp z‖ ≤ r := ref_bound_P hp hy.le
    have hB : ‖B‖ ≤ r := ref_bound_P hp hc.le
    have lower (v : ℂ) (hv : ‖v‖ ≤ r) : (1/4:ℝ) ≤ ‖1-v‖ := by
      have h := norm_sub_norm_le (1:ℂ) v
      rw [norm_one] at h
      linarith [show r ≤ 3/4 from ref_small_P hp]
    have hxden := lower _ hX
    have hyden := lower _ hY
    have hx0 : 1-X z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hy0 : 1-Yp z ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [refLocal, ite_eq_left hp]
    constructor
    · change DifferentiableAt ℂ (fun v => (1-B)*(1-Yp v-X v+B) /
          ((1-Yp v)*(1-X v))-1) z
      exact (((differentiableAt_const (1-B)).mul
        ((((differentiableAt_const (1:ℂ)).sub dy).sub dx).add_const B)).div
          (((differentiableAt_const (1:ℂ)).sub dy).mul ((differentiableAt_const (1:ℂ)).sub dx))
          (mul_ne_zero hy0 hx0)).sub_const 1
    · change ‖(1-B)*(1-Yp z-X z+B) / ((1-Yp z)*(1-X z))-1‖ ≤ _
      rw [show (1-B)*(1-Yp z-X z+B) / ((1-Yp z)*(1-X z))-1 =
          -((X z-B)*(Yp z-B) / ((1-Yp z)*(1-X z))) by field_simp [hx0,hy0]; ring,
        norm_neg, norm_div, norm_mul, norm_mul]
      apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
      have hden := mul_le_mul hyden hxden (by norm_num : (0:ℝ) ≤ 1/4) (norm_nonneg _)
      have hxc : ‖X z-B‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)
      have hyc : ‖Yp z-B‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)
      have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
      have hrpow : (p:ℝ)^(-(3/2):ℝ) = r*r := by
        dsimp only [r]
        rw [← Real.rpow_add (show 0 < (p:ℝ) by exact_mod_cast hp.pos)]
        norm_num
      rw [hrpow]
      calc ‖X z-B‖ * ‖Yp z-B‖ ≤ (2*r)*(2*r) :=
             mul_le_mul hxc hyc (norm_nonneg _) (by positivity)
        _ = (64*(r*r))*((1/4)*(1/4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  · simp only [refLocal, ite_eq_right hp, sub_self, norm_zero]
    exact ⟨differentiableAt_const (0:ℂ), by positivity⟩

private lemma ref_A_diff {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {c d z : ℂ} (hx : -(1/4 : ℝ) < (f z+d).re) (hy : -(1/4 : ℝ) < (g z+c).re)
    (hc : -(1/4 : ℝ) < (c+d).re) :
    DifferentiableAt ℂ (fun v => A (f v) (g v) c d) z := by
  let V : Set ℂ := {v | -(1/4:ℝ) < (f v+d).re} ∩ {v | -(1/4:ℝ) < (g v+c).re}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (hf.continuous.add continuous_const))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (hg.continuous.add continuous_const)))
  have hin : z ∈ V := ⟨hx,hy⟩
  let F (p : ℕ) (v : ℂ) := refLocal p (f v) (g v) c d - 1
  have hd (p : ℕ) : DifferentiableOn ℂ (F p) V :=
    fun v hv => (ref_local_control p (hf v) (hg v) hv.1 hv.2 hc).1.differentiableWithinAt
  have hsum : Summable (fun p : ℕ => 64 * (p:ℝ)^(-(3/2):ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  have hprod : HasProdLocallyUniformlyOn (fun p v => 1 + F p v)
      (fun v => ∏' p : ℕ, (1+F p v)) V :=
    hsum.hasProdLocallyUniformlyOn_nat_one_add ho
      (.of_forall fun p v hv => (ref_local_control p (hf v) (hg v) hv.1 hv.2 hc).2)
      (fun p => (hd p).continuousOn)
  have hhol := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod).differentiableOn
      (.of_forall fun S => DifferentiableOn.fun_finsetProd
        (fun p _ => (differentiableOn_const (1:ℂ)).add (hd p))) ho
  have he : (fun v => ∏' p : ℕ, (1+F p v)) = fun v => A (f v) (g v) c d := by
    funext v
    apply tprod_congr
    intro p
    change 1 + (refLocal p (f v) (g v) c d - 1) = _
    rw [add_sub_cancel]
    rfl
  rw [he] at hhol
  exact (hhol z hin).differentiableAt (ho.mem_nhds hin)

private def refK (U : ℝ) (a b u v : ℂ) : ℂ :=
  (2*(Real.pi:ℂ))^(u+v) * (U:ℂ)^(1-(u+v)) / (1-(u+v)) *
    riemannZeta (1-v-u) * riemannZeta (1+a+b) * A (-v) (-u) a b

private def refI (a u : ℂ) : ℂ := iz (1-u+a)

private lemma ref_split (U : ℝ) (a b u v : ℂ) :
    reflected U a b u v = refK U a b u v * refI b v * refI a u := by
  simp only [reflected, refK, refI, Y, sub_eq_add_neg]
  ring

private lemma refK_diff (U : ℝ) (hU : 2 ≤ U) (a b : ℂ)
    (ha : a.re=1/16) (hb : b.re=1/16)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℂ} (hu : Box (f z)) (hv : Box (g z)) :
    DifferentiableAt ℂ (fun t => refK U a b (f t) (g t)) z := by
  obtain ⟨hu₁,hu₂⟩ := hu
  obtain ⟨hv₁,hv₂⟩ := hv
  have hne : 1 - (f z + g z) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  have hzone : (1:ℂ) - g z - f z ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at h'
    linarith
  have hpi : 2*(Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show 2*Real.pi ≠ 0 by positivity)
  have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast (show U ≠ 0 by linarith)
  have hfg := (hf z).add (hg z)
  have hA := ref_A_diff hg.neg hf.neg (z:=z) (c:=a) (d:=b)
    (by simp only [Pi.neg_apply, Complex.add_re, Complex.neg_re]; linarith)
    (by simp only [Pi.neg_apply, Complex.add_re, Complex.neg_re]; linarith)
    (by simp only [Complex.add_re]; linarith)
  exact (((((hfg.const_cpow (.inl hpi)).mul ((hfg.const_sub 1).const_cpow (.inl hU'))).div
    (hfg.const_sub 1) hne).mul ((differentiableAt_riemannZeta hzone).comp z
      (((hg z).const_sub 1).sub (hf z)))).mul_const (riemannZeta (1+a+b))).mul hA

private lemma refI_diag (a : ℂ) : HasDerivAt (refI a) (-1) a := by
  have h : HasDerivAt (fun u : ℂ => 1-u+a) (-1) a := by
    simpa using (((hasDerivAt_id a).const_sub 1).add_const a)
  have hpoint : (1:ℂ)-a+a = 1 := by ring
  have hi : HasDerivAt iz 1 (1-a+a) := by rw [hpoint]; exact ref_iz_one
  unfold refI
  have hd := hi.scomp (h := fun u : ℂ => 1-u+a) a h
  simpa only [Function.comp_def, smul_eq_mul, mul_one] using hd

private lemma refI_diff (r : ℝ) (hr : ∀ w : ℂ, dist w 1 < r → DifferentiableAt ℂ iz w)
    (a u : ℂ) (hu : dist u a < r) : DifferentiableAt ℂ (refI a) u := by
  have hd : dist (1-u+a) 1 = dist u a := by
    rw [dist_eq_norm, dist_eq_norm, show (1:ℂ)-u+a-1 = -(u-a) by ring, norm_neg]
  exact (hr _ (hd ▸ hu)).comp u (((differentiableAt_id.const_sub 1).add_const a))

theorem reflected_hol₁ (U : ℝ) (hU : 2≤U) (a b u v : ℂ)
    (ha : a.re=1/16) (hb : b.re=1/16) (hu : Box u) (hv : Box v)
    (r : ℝ) (hr : ∀ w : ℂ, dist w 1 < r → DifferentiableAt ℂ iz w)
    (hua : dist u a < r) (_hvb : dist v b < r) :
    DifferentiableAt ℂ (fun t => reflected U a b t v) u := by
  simp_rw [ref_split]
  exact ((refK_diff U hU a b ha hb (f:=id) (g:=fun _ => v)
    differentiable_id (differentiable_const _) hu hv).mul_const _).mul (refI_diff r hr a u hua)

theorem reflected_hol₂ (U : ℝ) (hU : 2≤U) (a b u v : ℂ)
    (ha : a.re=1/16) (hb : b.re=1/16) (hu : Box u) (hv : Box v)
    (r : ℝ) (hr : ∀ w : ℂ, dist w 1 < r → DifferentiableAt ℂ iz w)
    (_hua : dist u a < r) (hvb : dist v b < r) :
    DifferentiableAt ℂ (fun t => reflected U a b u t) v := by
  simp_rw [ref_split]
  exact ((refK_diff U hU a b ha hb (f:=fun _ => u) (g:=id)
    (differentiable_const _) differentiable_id hu hv).mul (refI_diff r hr b v hvb)).mul_const _

private lemma ref_diag_A (a b : ℂ) : A (-b) (-a) a b = A₀ (a+b) := by
  apply tprod_congr
  intro p
  by_cases hp : p.Prime
  · simp only [ite_eq_left hp, neg_add_cancel]
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hn' : (p:ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hp.one_lt)
    have hP : P p (a+b) = (p:ℂ)⁻¹ * (p:ℂ)^(-(a+b)) := by
      rw [P, sub_eq_add_neg, Complex.cpow_add _ _ hn, Complex.cpow_neg_one]
    have hP₀ : P p 0 = (p:ℂ)⁻¹ := by simp [P, Complex.cpow_neg_one]
    rw [hP,hP₀]
    have hd : 1-(p:ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have h' := congrArg (fun x : ℂ => x*(p:ℂ)) h
      simp [hn] at h'
      exact (ne_of_gt hp.one_lt) h')
    field_simp [hn,hd,sub_ne_zero.mpr hn']
    ring
  · simp [hp]

private lemma ref_box (a : ℂ) (ha : a.re=1/16) : Box a := by
  dsimp [Box]
  rw [ha]
  norm_num

private lemma ref_open : IsOpen {a : ℂ | Box a} :=
  (isOpen_lt (continuous_const (y := (3/64:ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (5/64:ℝ))))

private lemma refI_zero (a : ℂ) : refI a a = 0 := by
  simp [refI, iz]

private lemma ref_inner (U : ℝ) (hU : 2≤U) (a b v : ℂ)
    (ha : a.re=1/16) (hb : b.re=1/16) (hv : Box v) :
    deriv (fun u => reflected U a b u v) a = -(refK U a b a v * refI b v) := by
  simp_rw [ref_split]
  have hK := (refK_diff U hU a b ha hb (f:=id) (g:=fun _ => v)
    differentiable_id (differentiable_const _) (ref_box a ha) hv).mul_const (refI b v)
  have h := (hK.hasDerivAt.mul (refI_diag a)).deriv
  simpa only [Pi.neg_def, Pi.mul_def, id_eq, refI_zero, mul_zero, zero_add, mul_neg, mul_one] using h

theorem reflected_outer (U : ℝ) (hU : 2≤U) (a b : ℂ) (ha : a.re=1/16) (hb : b.re=1/16) :
    HasDerivAt (fun v => deriv (fun u => reflected U a b u v) a)
      ((2*(Real.pi:ℂ))^(a+b)*C₀ (a+b)*(U:ℂ)^(1-(a+b))/(1-(a+b))) b := by
  have hK := (refK_diff U hU a b ha hb (f:=fun _ => a) (g:=id)
    (differentiable_const _) differentiable_id (ref_box a ha) (ref_box b hb)).hasDerivAt
  have h := (hK.mul (refI_diag b)).neg
  have h' : HasDerivAt (fun v => -(refK U a b a v * refI b v)) (refK U a b a b) b := by
    simpa only [Pi.neg_def, Pi.mul_def, id_eq, refI_zero, mul_zero, zero_add, mul_neg, mul_one, neg_neg] using h
  have h'' : HasDerivAt (fun v => deriv (fun u => reflected U a b u v) a) (refK U a b a b) b :=
    h'.congr_of_eventuallyEq (by
      filter_upwards [ref_open.mem_nhds (ref_box b hb)] with v hv
      exact ref_inner U hU a b v ha hb hv)
  convert h'' using 1
  rw [refK, C₀, ref_diag_A]
  rw [show (1:ℂ)-b-a = 1-(a+b) by ring, add_assoc (1:ℂ) a b]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem reflected_mix (U : ℝ) (hU : 2≤U) (a b : ℂ) (ha : a.re=1/16) (hb : b.re=1/16) :
    mix (reflected U a b) a b =
      (2*(Real.pi:ℂ))^(a+b)*C₀ (a+b)*(U:ℂ)^(1-(a+b))/(1-(a+b)) :=
  (reflected_outer U hU a b ha hb).deriv

end
end LeeMixed

namespace LeeMixed

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

private def momentArg (u : ℂ) (t : ℝ) : ℂ := 1 / 2 + u + (t : ℂ) * I

private lemma momentArg_re (u : ℂ) (t : ℝ) : (momentArg u t).re = 1/2 + u.re := by
  simp [momentArg, Complex.add_re, Complex.mul_re]

private lemma momentArg_ne {u : ℂ} (hu : u.re < 1/2) (t : ℝ) : momentArg u t ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  rw [momentArg_re, Complex.one_re] at hr
  linarith

private lemma momentArg_const_cont (u : ℂ) {e : ℝ → ℝ} (he : Continuous e) :
    Continuous (fun t => momentArg u (e t)) := by
  unfold momentArg
  fun_prop

private lemma momentZ_cont {u : ℂ} (hu : u.re < 1/2) {e : ℝ → ℝ} (he : Continuous e) :
    Continuous (fun t => Z u (e t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (differentiableAt_riemannZeta (momentArg_ne hu (e t))).continuousAt.comp
    (f := fun t => momentArg u (e t)) (x := t) (momentArg_const_cont u he).continuousAt

private lemma momentZ'_cont {u : ℂ} (hu : u.re < 1/2) {e : ℝ → ℝ} (he : Continuous e) :
    Continuous (fun t => deriv riemannZeta (momentArg u (e t))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (analyticOn_riemannZeta _ (momentArg_ne hu (e t))).deriv.continuousAt.comp
    (f := fun t => momentArg u (e t)) (x := t) (momentArg_const_cont u he).continuousAt

private lemma momentZ_has {u : ℂ} (hu : u.re < 1/2) (t : ℝ) :
    HasDerivAt (fun w => Z w t) (deriv riemannZeta (momentArg u t)) u := by
  have hs : HasDerivAt (fun w : ℂ => momentArg w t) 1 u := by
    change HasDerivAt (fun w : ℂ => 1/2 + w + (t : ℂ)*I) 1 u
    apply HasDerivAt.add_const
    apply HasDerivAt.const_add
    exact hasDerivAt_id' u
  have h := (differentiableAt_riemannZeta (momentArg_ne hu t)).hasDerivAt.comp
    (h := fun w : ℂ => momentArg w t) u hs
  simpa only [mul_one, Z, momentArg, Function.comp_def] using h


theorem moment_inverse_int (U : ℝ) (a b : ℂ)
    (hprobe : ∀ s : ℝ, 3/64 ≤ s → s ≤ 5/64 →
      IntervalIntegrable (fun t : ℝ => Z (s:ℂ) t * Z (s:ℂ) (-t) / (Z a t * Z b (-t)))
        volume 0 U) :
    IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U := by
  let bad := (fun s : ℂ => s.re - 1/2) '' riemannZetaZeros
  have hbad : bad.Countable := ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    isDiscrete_riemannZetaZeros).image _
  have hsub : ¬ Ioo (3/64 : ℝ) (5/64) ⊆ bad := by
    intro hs
    have := Cardinal.Real.Ioo_countable_iff.mp (hbad.mono hs)
    norm_num at this
  obtain ⟨r, hr, hrb⟩ := Set.not_subset.mp hsub
  have hnr (t : ℝ) : Z (r:ℂ) t ≠ 0 := by
    intro he
    apply hrb
    refine ⟨momentArg (r:ℂ) t, mem_riemannZetaZeros.mpr he, ?_⟩
    dsimp
    rw [momentArg_re, ofReal_re]
    ring
  have hlt : (r:ℂ).re < 1/2 := by rw [ofReal_re]; linarith [hr.2]
  have hw : Continuous (fun t : ℝ => (Z (r:ℂ) t * Z (r:ℂ) (-t))⁻¹) :=
    ((momentZ_cont hlt (e := fun t => t) continuous_id).mul
      (momentZ_cont hlt (e := fun t => -t) continuous_neg)).inv₀ (fun t => mul_ne_zero (hnr t) (hnr (-t)))
  have hh := (hprobe r hr.1.le hr.2.le).mul_continuousOn hw.continuousOn
  convert hh using 1
  funext t
  field_simp [hnr]

private lemma moment_weighted_has (U : ℝ) {x : ℂ} (hx : x.re < 1/2)
    (e : ℝ → ℝ) (he : Continuous e) (w : ℝ → ℂ) (hw : IntervalIntegrable w volume 0 U) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..U, Z u (e t) * w t)
      (∫ t in (0:ℝ)..U, deriv riemannZeta (momentArg x (e t)) * w t) x := by
  have hstrip : {u : ℂ | u.re < 1/2} ∈ 𝓝 x :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hstrip
  let K := Metric.closedBall x r ×ˢ uIcc (0:ℝ) U
  let F' (u : ℂ) (t : ℝ) := deriv riemannZeta (momentArg u (e t))
  have hj : Continuous (fun p : ℂ × ℝ => momentArg p.1 (e p.2)) := by
    unfold momentArg
    fun_prop
  have hc : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) K := by
    intro p hp
    exact (((analyticOn_riemannZeta _ (momentArg_ne (hsub hp.1) (e p.2))).deriv.continuousAt.comp
      (f := fun p : ℂ × ℝ => momentArg p.1 (e p.2)) (x := p) hj.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x r).prod (isCompact_uIcc (a:=0) (b:=U))).exists_bound_of_continuousOn hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => Z u (e t) * w t) (F' := fun u t => F' u t * w t) (bound := fun t => B * ‖w t‖)
    (Metric.closedBall_mem_nhds x hr) ?_ ?_ ?_ ?_ (hw.norm.const_mul B) ?_).2
  · filter_upwards [hstrip] with u hu
    exact (intervalIntegrable_iff.mp (hw.continuousOn_mul (momentZ_cont hu he).continuousOn)).aestronglyMeasurable
  · exact hw.continuousOn_mul (momentZ_cont hx he).continuousOn
  · exact (intervalIntegrable_iff.mp (hw.continuousOn_mul (momentZ'_cont hx he).continuousOn)).aestronglyMeasurable
  · filter_upwards with t ht u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (u,t) ⟨hu, uIoc_subset_uIcc ht⟩) (norm_nonneg _)
  · filter_upwards with t _ u hu
    exact (momentZ_has (hsub hu) (e t)).mul_const (w t)
private lemma moment_first_int (U : ℝ) {a b u v : ℂ} (_ha : a.re = 1/16) (_hb : b.re = 1/16)
    (hn : IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U)
    (hu : u.re < 1/2) (hv : v.re < 1/2) :
    HasDerivAt (fun w => moment U a b w v)
      (∫ t in (0:ℝ)..U, deriv riemannZeta (momentArg u t) *
        (Z v (-t) * (Z a t * Z b (-t))⁻¹)) u := by
  have hA := momentZ_cont hv (e := fun t => -t) continuous_neg
  have h := moment_weighted_has U hu id continuous_id _ (hn.continuousOn_mul hA.continuousOn)
  simpa only [moment, Pi.mul_apply, id_eq, div_eq_mul_inv, mul_assoc] using h

theorem moment_hol₁_int (U : ℝ) (a b u v : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16)
    (hn : IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U)
    (hu : Box u) (hv : Box v) : DifferentiableAt ℂ (fun w => moment U a b w v) u :=
  (moment_first_int U ha hb hn (by linarith [hu.2]) (by linarith [hv.2])).differentiableAt

theorem moment_hol₂_int (U : ℝ) (a b u v : ℂ) (_ha : a.re = 1/16) (_hb : b.re = 1/16)
    (hn : IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U)
    (hu : Box u) (hv : Box v) : DifferentiableAt ℂ (fun w => moment U a b u w) v := by
  have hA := momentZ_cont (u := u) (by linarith [hu.2]) (e := fun t => t) continuous_id
  have h := (moment_weighted_has U (x := v) (by linarith [hv.2]) (fun t => -t)
    continuous_neg _ (hn.continuousOn_mul hA.continuousOn)).differentiableAt
  simpa only [moment, Pi.mul_apply, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm] using h

theorem moment_outer_int (U : ℝ) (a b : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16)
    (hn : IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U) :
    HasDerivAt (fun v => deriv (fun u => moment U a b u v) a)
      (∫ t in (0:ℝ)..U, LD (1/2+a+(t:ℂ)*I)*LD (1/2+b-(t:ℂ)*I)) b := by
  let w (t : ℝ) := deriv riemannZeta (momentArg a t) * (Z a t * Z b (-t))⁻¹
  have hw : IntervalIntegrable w volume 0 U :=
    hn.continuousOn_mul (momentZ'_cont (u := a) (by linarith) (e := fun t => t) continuous_id).continuousOn
  have hh := moment_weighted_has U (x := b) (by linarith) (fun t => -t) continuous_neg w hw
  have h1 : (fun v => deriv (fun u => moment U a b u v) a) =ᶠ[𝓝 b]
      (fun v => ∫ t in (0:ℝ)..U, Z v (-t) * w t) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show b.re < 1/2 by linarith)] with v hv
    rw [(moment_first_int U ha hb hn (by linarith) hv).deriv]
    congr 1
    funext t
    dsimp only [w]
    ring
  have h2 : (∫ t in (0:ℝ)..U, LD (1/2+a+(t:ℂ)*I)*LD (1/2+b-(t:ℂ)*I)) =
      ∫ t in (0:ℝ)..U, deriv riemannZeta (momentArg b (-t)) * w t := by
    congr 1
    funext t
    simp only [LD, Z, momentArg, w, Complex.ofReal_neg, neg_mul, sub_eq_add_neg,
      div_eq_mul_inv, mul_inv_rev]
    ring
  rw [h2]
  exact hh.congr_of_eventuallyEq h1

theorem moment_mix_int (U : ℝ) (_hU : 2 ≤ U) (a b : ℂ) (ha : a.re = 1/16) (hb : b.re = 1/16)
    (hn : IntervalIntegrable (fun t : ℝ => (Z a t * Z b (-t))⁻¹) volume 0 U) :
    mix (moment U a b) a b = ∫ t in (0:ℝ)..U, LD (1/2+a+(t:ℂ)*I)*LD (1/2+b-(t:ℂ)*I) :=
  (moment_outer_int U a b ha hb hn).deriv

end
end LeeMixed

namespace LeeMixed
open Metric Filter
open scoped Topology

private lemma cauchy_bound {f : ℂ → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ closedBall a r, DifferentiableAt ℂ f z)
    (hm : ∀ z ∈ sphere a r, ‖f z‖ ≤ M) :
    ‖deriv f a‖ ≤ M / r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr _ hm
  exact DifferentiableOn.diffContOnCl_ball (U := closedBall a r)
    (fun z hz => (hd z hz).differentiableWithinAt) Set.Subset.rfl

theorem mixed_bound (F : ℂ → ℂ → ℂ) (a b : ℂ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ∀ u ∈ closedBall a (2*r), ∀ v ∈ closedBall b (2*r),
      DifferentiableAt ℂ (fun w => F w v) u ∧ DifferentiableAt ℂ (F u) v ∧ ‖F u v‖ ≤ M) :
    ‖mix F a b‖ ≤ (M / r) / r := by
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [ball_mem_nhds b hr] with v hv
  have hb : b ∈ closedBall b r := mem_closedBall_self hr.le
  have hv' := ball_subset_closedBall hv
  have small {u : ℂ} (hu : u ∈ closedBall a r) : u ∈ closedBall a (2*r) :=
    closedBall_subset_closedBall (by linarith) hu
  have small' {v : ℂ} (hv : v ∈ closedBall b r) : v ∈ closedBall b (2*r) :=
    closedBall_subset_closedBall (by linarith) hv
  have hdiff (u : ℂ) (hu : u ∈ closedBall a r) :
      ‖F u v - F u b‖ ≤ (M / r) * ‖v-b‖ := by
    apply (convex_closedBall b r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf u (small hu) w (small' hw)).2.1) _ hb hv'
    intro w hw
    have sub : closedBall w r ⊆ closedBall b (2*r) := by
      intro y hy
      exact (dist_triangle y w b).trans (by linarith [mem_closedBall.mp hw, mem_closedBall.mp hy])
    exact cauchy_bound hr (fun y hy => (hf u (small hu) y (sub hy)).2.1)
      (fun y hy => (hf u (small hu) y (sub (sphere_subset_closedBall hy))).2.2)
  have ca : a ∈ closedBall a (2*r) := mem_closedBall_self (by positivity)
  rw [← deriv_sub (hf a ca v (small' hv')).1 (hf a ca b (small' hb)).1]
  refine (cauchy_bound hr (fun u hu => (hf u (small hu) v (small' hv')).1.sub
    (hf u (small hu) b (small' hb)).1) (fun u hu => hdiff u (sphere_subset_closedBall hu))).trans ?_
  exact le_of_eq (by ring)

end LeeMixed

namespace LeeMixed
open Metric Set Filter
open scoped Topology

theorem reflected_integral (U : ℝ) (hU : 0 ≤ U) (a b u v : ℂ) (hu : Box u) (hv : Box v) :
    (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-u-v) * Y (-v) (-u) a b) =
      reflected U a b u v := by
  have he : (-u-v) = -(u+v) := by ring
  have hr : -1 < (-(u+v)).re := by
    simp only [Complex.neg_re, Complex.add_re]
    linarith [hu.2, hv.2]
  have hn : -(u+v)+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [intervalIntegral.integral_mul_const, he]
  have hfac : (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ)^(-(u+v))) =
      (∫ x in (0 : ℝ)..U, (x:ℂ)^(-(u+v)) * (2*(Real.pi:ℂ))^(u+v)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hU] at hx
    dsimp only
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.1 (by positivity),
      Complex.cpow_neg ((↑(2*Real.pi) : ℂ)) (u+v), div_inv_eq_mul]
    push_cast
    rfl
  rw [hfac, intervalIntegral.integral_mul_const, integral_cpow (Or.inl hr), Complex.ofReal_zero,
    Complex.zero_cpow hn, sub_zero]
  unfold reflected
  rw [show -(u+v)+1 = 1-(u+v) by ring]
  ring

private lemma bidisc_control {a u : ℂ} {R T : ℝ} (hR : R ≤ 1/128)
    (hT : 1 ≤ T) (ha : a.re=1/16) (hia : |a.im|≤T/2)
    (hu : u ∈ closedBall a R) : Box u ∧ |u.im| ≤ T := by
  have hr := Complex.abs_re_le_norm (u-a)
  have hi := Complex.abs_im_le_norm (u-a)
  rw [Complex.sub_re, ha] at hr
  rw [Complex.sub_im] at hi
  have hn : ‖u-a‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hu
  obtain ⟨hl,hh⟩ := abs_le.mp (hr.trans hn)
  obtain ⟨il,ih⟩ := abs_le.mp (hi.trans hn)
  obtain ⟨al,ah⟩ := abs_le.mp hia
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

def ProbeInt (U : ℝ) (a b : ℂ) : Prop :=
  ∀ s : ℝ, 3/64 ≤ s → s ≤ 5/64 →
    IntervalIntegrable (fun t : ℝ => Z (s:ℂ) t * Z (s:ℂ) (-t) / (Z a t * Z b (-t)))
      MeasureTheory.volume 0 U

theorem analytic_estimate (θ ν ε : ℝ) (hν : 0 < ν) (hH : H θ ν) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) (hrb : 2*r ≤ 1/128)
    (hhol : ∀ (U : ℝ), 2 ≤ U → ∀ a b u v : ℂ, a.re=1/16 → b.re=1/16 →
      Box u → Box v → dist u a ≤ 2*r → dist v b ≤ 2*r → ProbeInt U a b →
      let F := fun w y => moment U a b w y - (U:ℂ)*Y w y a b - reflected U a b w y
      DifferentiableAt ℂ (fun w => F w v) u ∧ DifferentiableAt ℂ (F u) v) :
    ∃ E U₀ : ℝ, 0 < E ∧ 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ a b : ℂ, a.re=1/16 → b.re=1/16 → |a.im| ≤ U^ν/2 → |b.im| ≤ U^ν/2 →
        ProbeInt U a b ∧
        ‖mix (fun w y => moment U a b w y - (U:ℂ)*Y w y a b - reflected U a b w y) a b‖
          ≤ E * U^(θ+ε) := by
  obtain ⟨C, V, hC, _, hbound⟩ := hH ε hε
  refine ⟨C/r/r, max 2 V, by positivity, le_max_left _ _, ?_⟩
  intro U hU a b ha hb hia hib
  have hU₂ := (le_max_left 2 V).trans hU
  have hU₁ : 1 ≤ U := by linarith
  have hT := Real.one_le_rpow hU₁ hν.le
  have hprobe : ProbeInt U a b := by
    intro s hlo hhi
    apply (hbound U ((le_max_right 2 V).trans hU) (s:ℂ) (s:ℂ) a b ?_).1
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa using And.intro hlo (And.intro hhi (by linarith : 0 ≤ U^ν))
    · simpa using And.intro hlo (And.intro hhi (by linarith : 0 ≤ U^ν))
    · exact ⟨by rw [ha]; norm_num, by rw [ha]; norm_num, by linarith⟩
    · exact ⟨by rw [hb]; norm_num, by rw [hb]; norm_num, by linarith⟩
  refine ⟨hprobe, ?_⟩
  have h := mixed_bound (fun w y => moment U a b w y - (U:ℂ)*Y w y a b - reflected U a b w y)
    a b hr (M := C * U^(θ+ε)) (by positivity) (by
      intro u hu v hv
      obtain ⟨bu, iu⟩ := bidisc_control hrb hT ha hia hu
      obtain ⟨bv, iv⟩ := bidisc_control hrb hT hb hib hv
      have hd := hhol U hU₂ a b u v ha hb bu bv hu hv hprobe
      refine ⟨hd.1, hd.2, ?_⟩
      have hh := hbound U ((le_max_right 2 V).trans hU) u v a b (by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨bu.1.le,bu.2.le,iu⟩
        · exact ⟨bv.1.le,bv.2.le,iv⟩
        · exact ⟨by rw [ha]; norm_num, by rw [ha]; norm_num, by linarith⟩
        · exact ⟨by rw [hb]; norm_num, by rw [hb]; norm_num, by linarith⟩)
      simpa only [moment, reflected_integral U (by linarith : 0 ≤ U) a b u v bu bv] using hh.2)
  calc
    _ ≤ _ := h
    _ = _ := by ring

end LeeMixed

namespace LeeMixed

open Filter
open scoped Topology

theorem mix_linear (F G J : ℂ → ℂ → ℂ) (k a b x y z : ℂ)
    (hinner : ∀ᶠ v in 𝓝 b, DifferentiableAt ℂ (fun u => F u v) a ∧
      DifferentiableAt ℂ (fun u => G u v) a ∧ DifferentiableAt ℂ (fun u => J u v) a)
    (hF : HasDerivAt (fun v => deriv (fun u => F u v) a) x b)
    (hG : HasDerivAt (fun v => deriv (fun u => G u v) a) y b)
    (hJ : HasDerivAt (fun v => deriv (fun u => J u v) a) z b) :
    mix (fun u v => F u v - k*G u v - J u v) a b = x-k*y-z := by
  have h := (hF.sub (hG.const_mul k)).sub hJ
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [hinner] with v hv
  obtain ⟨du,dv,dw⟩ := hv
  exact ((du.hasDerivAt.sub (dv.hasDerivAt.const_mul k)).sub dw.hasDerivAt).deriv

end LeeMixed

namespace LeeMixed
open Filter Set Metric
open scoped Topology
noncomputable section

private theorem finish (θ ν ε : ℝ) (hν : 0 < ν) (hH : H θ ν) (hε : 0 < ε) :
    ∃ E U₀ : ℝ, 0 < E ∧ 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ a b : ℂ, a.re=1/16 → b.re=1/16 → |a.im|≤U^ν/2 → |b.im|≤U^ν/2 →
        ‖(∫ x in (0:ℝ)..U, LD (1/2+a+(x:ℂ)*Complex.I)*LD (1/2+b-(x:ℂ)*Complex.I)) -
          (U:ℂ)*D (a+b) - (2*(Real.pi:ℂ))^(a+b)*C₀ (a+b)*(U:ℂ)^(1-(a+b))/(1-(a+b))‖ ≤
            E*U^(θ+ε) := by
  obtain ⟨R, hR, hreg⟩ := reflected_radius
  let r := min (1/256 : ℝ) (R/4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hsmall : 2*r ≤ 1/128 := by linarith [min_le_left (1/256 : ℝ) (R/4)]
  have hR' : 2*r < R := by linarith [min_le_right (1/256 : ℝ) (R/4)]
  obtain ⟨E,V,hE,hV,hest⟩ := analytic_estimate θ ν ε hν hH hε r hr hsmall (by
    intro U hU a b u v ha hb hu hv hdist₁ hdist₂ hprobe
    have hi := moment_inverse_int U a b hprobe
    have d₁ := direct_hol₁ a b u v ha hb hu hv
    have d₂ := direct_hol₂ a b u v ha hb hu hv
    have r₁ := reflected_hol₁ U hU a b u v ha hb hu hv R hreg (hdist₁.trans_lt hR') (hdist₂.trans_lt hR')
    have r₂ := reflected_hol₂ U hU a b u v ha hb hu hv R hreg (hdist₁.trans_lt hR') (hdist₂.trans_lt hR')
    exact ⟨((moment_hol₁_int U a b u v ha hb hi hu hv).sub (d₁.const_mul _)).sub r₁,
      ((moment_hol₂_int U a b u v ha hb hi hu hv).sub (d₂.const_mul _)).sub r₂⟩)
  refine ⟨E,V,hE,hV,?_⟩
  intro U hU a b ha hb hia hib
  obtain ⟨hprobe, hh⟩ := hest U hU a b ha hb hia hib
  have hi := moment_inverse_int U a b hprobe
  have hu := hV.trans hU
  have hba : Box a := ⟨by rw [ha]; norm_num, by rw [ha]; norm_num⟩
  have hbb : Box b := ⟨by rw [hb]; norm_num, by rw [hb]; norm_num⟩
  have bop : IsOpen {v : ℂ | Box v} :=
    (isOpen_lt (continuous_const (y := (3/64:ℝ))) Complex.continuous_re).inter (isOpen_lt Complex.continuous_re (continuous_const (y := (5/64:ℝ))))
  have hm := moment_outer_int U a b ha hb hi
  have hd := direct_outer a b ha hb
  rw [prime_D (a+b) (by rw [Complex.add_re, ha, hb]; norm_num)] at hd
  have hf := reflected_outer U hu a b ha hb
  rw [mix_linear (moment U a b) (fun u v => Y u v a b) (reflected U a b) (U:ℂ) a b _ _ _ ?_ hm hd hf] at hh
  · exact hh
  · filter_upwards [bop.mem_nhds hbb, ball_mem_nhds b hR] with v hv hvR
    exact ⟨moment_hol₁_int U a b a v ha hb hi hba hv, direct_hol₁ a b a v ha hb hba hv,
      reflected_hol₁ U hu a b a v ha hb hba hv R hreg (by simpa) hvR⟩

end
end LeeMixed


theorem Conjectures.TwinPrimes.LeeZetaLogDerivativeMixedMean : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let H := fun (θ ν : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ a b c d : ℂ,
        (∀ z ∈ ({a,b,c,d} : Set ℂ), 3 / 64 ≤ z.re ∧ z.re ≤ 5 / 64 ∧ |z.im| ≤ U ^ ν) →
        let f := fun x : ℝ => Z a x * Z b (-x) / (Z c x * Z d (-x))
        IntervalIntegrable f MeasureTheory.volume 0 U ∧
        ‖(∫ x in (0 : ℝ)..U, f x) - (U : ℂ) * Y a b c d -
          (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-a-b) * Y (-b) (-a) c d)‖ ≤ C * U ^ (θ + ε)
    
    let D := fun z : ℂ => ∑' n : ℕ, if n=0 then 0 else
      ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)^2/(n:ℂ)^(1+z)
    let A₀ := fun z : ℂ => ∏' p : ℕ, if Nat.Prime p then
      1-((p:ℂ)^(-z)-1)^2/((p:ℂ)-1)^2 else 1
    let C₀ := fun z : ℂ => riemannZeta (1+z)*riemannZeta (1-z)*A₀ z
    let LD := fun z : ℂ => deriv riemannZeta z / riemannZeta z
    ∀ θ ν : ℝ, 1 / 2 ≤ θ → θ < (39 - Real.sqrt 177) / 32 → 0 < ν → ν ≤ 1 / 4 → H θ ν →
      ∀ ε : ℝ, 0<ε → ∃ E U₀ : ℝ, 0<E ∧ 2≤U₀ ∧ ∀ U : ℝ, U₀≤U →
        ∀ a b : ℂ, a.re=1/16 → b.re=1/16 → |a.im|≤U^ν/2 → |b.im|≤U^ν/2 →
          let z := a+b
          ‖(∫ x in (0:ℝ)..U, LD (1/2+a+(x:ℂ)*Complex.I)*LD (1/2+b-(x:ℂ)*Complex.I)) -
            (U:ℂ)*D z - (2*(Real.pi:ℂ))^z*C₀ z*(U:ℂ)^(1-z)/(1-z)‖ ≤ E*U^(θ+ε)) := by
  dsimp only
  intro θ ν _ _ hν _ hH ε hε
  exact LeeMixed.finish θ ν ε hν hH hε
